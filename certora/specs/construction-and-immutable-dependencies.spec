/*
 * Unit: construction-and-immutable-dependencies
 * Contract: src/SavingsDai.sol:SavingsDai (the only real code in the scene).
 * Maker's Pot, Vat, DaiJoin and Dai are the CVL model in maker_model.spec (dss @ fa4f663).
 *
 * Constructor facts are stated as invariants: an invariant's base case runs the constructor with
 * arbitrary arguments and checks the post-state (docs: "Invariants are the only mechanism in CVL for
 * specifying properties of constructors"). Facts that hold only right after construction (an empty
 * ledger, the chain id seen by the constructor) are invariants whose preservation step is filtered out
 * for every method (`filtered { f -> false }`): only the constructor (base) step is checked, which is
 * exactly the claim "immediately after construction".
 *
 * Which external calls SavingsDai makes is observed with CALL / STATICCALL / DELEGATECALL / CALLCODE
 * opcode hooks (executingContract == currentContract), recorded into persistent "event" ghosts.
 *
 * Spec-only contracts in this unit's scene (certora/mocks/):
 *  - VatHopeMock: declared (`using VatHopeMock as vatHopeMock`), with the constructor-scoped dispatch entry and the
 *    Sstore hook into vatCan, in invariants.spec (owned by the invariants unit; imported here). With the mock in
 *    `files`, the constructor's two vat.hope calls are resolved (selector 0xa3b22fc4) and summarized by
 *    maker_model.spec's `_.hope => vatHopeCVL` (invariants unit, call-resolution report of job a87580c9); the
 *    dispatch entry is only a fallback that is not applied.
 *  - DomainDigestHelper: pure EIP-712 reference computations (domain separator, permit digest, string hashes).
 */
import "summaries/SavingsDai_base_summaries.spec";
import "summaries/SavingsDai_call_resolution.spec";
import "maker_model.spec";
import "invariants.spec";

using DomainDigestHelper as helper;

methods {
    function totalSupply() external returns (uint256) envfree;
    function balanceOf(address) external returns (uint256) envfree;
    function allowance(address, address) external returns (uint256) envfree;
    function nonces(address) external returns (uint256) envfree;
    function vat() external returns (address) envfree;
    function daiJoin() external returns (address) envfree;
    function dai() external returns (address) envfree;
    function pot() external returns (address) envfree;
    function deploymentChainId() external returns (uint256) envfree;
    function asset() external returns (address) envfree;
    function decimals() external returns (uint8) envfree;
    function name() external returns (string) envfree;
    function symbol() external returns (string) envfree;
    function version() external returns (string) envfree;

    function helper.domainSeparator(uint256, address) external returns (bytes32) envfree;
    function helper.digestWithSeparator(bytes32, address, address, uint256, uint256, uint256) external returns (bytes32) envfree;
    function helper.hashOf(string) external returns (bytes32) envfree;
    function helper.nameHash() external returns (bytes32) envfree;
    function helper.versionHash() external returns (bytes32) envfree;
    function helper.symbolHash() external returns (bytes32) envfree;

    // EIP-1271 wallet of a permit owner (an arbitrary, unknown contract). The call is a STATICCALL, so it
    // cannot change any state; its answer is an arbitrary value: an uninterpreted function of everything a
    // wallet can observe in a staticcall (its address, the digest, chain id, timestamp, origin). The CVL
    // function also records the digest it was asked about, which is how the permit digest is observed
    // (permit_digest_uses_domain_separator_view).
    function _.isValidSignature(bytes32 h, bytes sg) external with (env e) =>
        isValidSignatureCVL(calledContract, h, chainIdG, e.block.timestamp, e.tx.origin) expect bytes4;
}

/* ------------------------------------------------------------------------------------------------ */
/* Constants                                                                                         */
/* ------------------------------------------------------------------------------------------------ */

// Function selectors (cast sig).
definition SEL_HOPE() returns uint32 = 0xa3b22fc4;          // hope(address)
definition SEL_APPROVE() returns uint32 = 0x095ea7b3;       // approve(address,uint256)
definition SEL_TRANSFERFROM() returns uint32 = 0x23b872dd;  // transferFrom(address,address,uint256)
definition SEL_DJ_JOIN() returns uint32 = 0x3b4da69f;       // join(address,uint256)
definition SEL_DJ_EXIT() returns uint32 = 0xef693bed;       // exit(address,uint256)
definition SEL_DRIP() returns uint32 = 0x9f678cca;          // drip()
definition SEL_POT_JOIN() returns uint32 = 0x049878f3;      // join(uint256)
definition SEL_POT_EXIT() returns uint32 = 0x7f8661a1;      // exit(uint256)
definition SEL_CHI() returns uint32 = 0xc92aecc4;           // chi()
definition SEL_RHO() returns uint32 = 0x20aba08b;           // rho()
definition SEL_DSR() returns uint32 = 0x487bf082;           // dsr()
definition SEL_VAT() returns uint32 = 0x36569e77;           // vat()
definition SEL_DAI() returns uint32 = 0xf4b9fa75;           // dai()
definition SEL_1271() returns uint32 = 0x1626ba7e;          // isValidSignature(bytes32,bytes)

// The ecrecover precompile (address 1): a stateless precompile, not an external contract.
definition ECRECOVER_PRECOMPILE() returns address = 1;

/* ------------------------------------------------------------------------------------------------ */
/* Ghosts and hooks                                                                                  */
/* ------------------------------------------------------------------------------------------------ */

// vatOfG[x]: the Vat that contract x reports through its `vat()` getter (dss pot.sol and join.sol both have
// `VatLike public vat`, set in the constructor, no setter). The shared model answers every `vat()` query with
// daiJoinVatG, whatever the callee (maker_model.spec `_.vat() => daiJoinVatG`); the STATICCALL hook below ties
// the per-callee answer to it: for every `vat()` query SavingsDai actually makes to an address x, vatOfG[x] is
// the answer it received. For an address SavingsDai never queries, vatOfG[x] is unconstrained (any Vat).
// So a constructor that checked `PotLike(_pot).vat() == vat` would force vatOfG[pot] == vat(), and one that never
// queries the Pot leaves it free: the verdict of deployedPotUsesVaultVat depends on what the contract does.
ghost mapping(address => address) vatOfG;

// The chain id of the transaction under analysis (`env` has no chain id field). EVM: CHAINID returns the same
// value for every execution of the opcode within one transaction; the CHAINID hook below pins every read to
// this ghost, and a rule that wants a particular chain id sets it before the call.
persistent ghost uint256 chainIdG;

hook CHAINID uint v {
    require v == chainIdG, "EVM: block.chainid is the same for every CHAINID within the transaction";
}

// --- events recorded by the call-opcode hooks (persistent: they record that a call happened) ---
persistent ghost mathint extCallCount;        // every call opcode executed by SavingsDai's code
persistent ghost bool badCallSeen;            // a CALL that is not one of the six whitelisted (target, selector)
persistent ghost bool authorityCallSeen;      // a CALL with selector approve / hope (any target)
persistent ghost bool badStaticSeen;          // a STATICCALL that is not a Pot view, 1271 query or ecrecover
persistent ghost bool delegateSeen;           // any DELEGATECALL / CALLCODE
persistent ghost mathint transferFromCalls;   // CALLs with selector transferFrom
persistent ghost bool transferFromToNonAsset; // a transferFrom CALL whose target is not asset()
persistent ghost mathint sigQueryCount;       // STATICCALLs with the 1271 selector
persistent ghost address sigQueryTarget;      // target of the last such STATICCALL

// --- constructor observations ---
persistent ghost address ctorVatQueryTarget { init_state axiom ctorVatQueryTarget == 0; }
persistent ghost address ctorDaiQueryTarget { init_state axiom ctorDaiQueryTarget == 0; }
persistent ghost mathint hopeCount { init_state axiom hopeCount == 0; }
persistent ghost bool hopeToNonVat { init_state axiom !hopeToNonVat; }

// --- 1271 digest capture ---
persistent ghost bytes32 lastDigest;
persistent ghost bool digestSeen;
ghost walletAnswerG(address, bytes32, uint256, uint256, address) returns bytes4;

function isValidSignatureCVL(address wallet, bytes32 h, uint256 chainId, uint256 ts, address origin) returns bytes4 {
    lastDigest = h;
    digestSeen = true;
    return walletAnswerG(wallet, h, chainId, ts, origin);
}

function isWhitelistedCall(address addr, uint32 sel) returns bool {
    return (addr == currentContract.dai && sel == SEL_TRANSFERFROM())
        || (addr == currentContract.daiJoin && (sel == SEL_DJ_JOIN() || sel == SEL_DJ_EXIT()))
        || (addr == currentContract.pot && (sel == SEL_DRIP() || sel == SEL_POT_JOIN() || sel == SEL_POT_EXIT()));
}

hook CALL(uint g, address addr, uint value, uint argsOffset, uint argsLength, uint retOffset, uint retLength) uint rc {
    if (executingContract == currentContract) {
        extCallCount = extCallCount + 1;
        if (selector == SEL_APPROVE() || selector == SEL_HOPE()) {
            authorityCallSeen = true;
        }
        if (selector == SEL_HOPE()) {
            hopeCount = hopeCount + 1;
            if (addr != daiJoinVatG) { hopeToNonVat = true; }
        }
        if (selector == SEL_TRANSFERFROM()) {
            transferFromCalls = transferFromCalls + 1;
            if (addr != currentContract.dai) { transferFromToNonAsset = true; }
        }
        if (!isWhitelistedCall(addr, selector)) {
            badCallSeen = true;
        }
    }
}

hook STATICCALL(uint g, address addr, uint argsOffset, uint argsLength, uint retOffset, uint retLength) uint rc {
    if (executingContract == currentContract) {
        extCallCount = extCallCount + 1;
        // permit's ecrecover call (precompile at address 1, 128 bytes of input: digest, v, r, s) carries no function
        // selector (`selector` is the first 4 bytes of the digest), so the selector-based classification below does
        // not apply to it. A 4-byte call to address 1 (e.g. a constructor with _daiJoin == 1) is classified normally.
        bool precompile = addr == ECRECOVER_PRECOMPILE() && argsLength == 128;
        if (!precompile && (selector == SEL_VAT() || selector == SEL_DAI())) {
            // EVM fact: a STATICCALL to an account without code (address 0 has none) returns no data, and the
            // ABI decoder of `daiJoin.vat()` / `daiJoin.dai()` (address return, solc 0.8.17) reverts when
            // returndatasize < 32. The CVL model of DaiJoin answers for any target, so this restores the revert.
            require addr != 0, "call to codeless address 0 returns no data; SavingsDai's ABI decoding of vat()/dai() reverts";
            if (selector == SEL_VAT()) {
                ctorVatQueryTarget = addr;
                // The answer the model gave to this query (daiJoinVatG, maker_model.spec `_.vat()`) is the Vat
                // that `addr` reports (see vatOfG).
                require vatOfG[addr] == daiJoinVatG, "the model's answer to x.vat() is x's Vat (definition of vatOfG)";
            }
            if (selector == SEL_DAI()) { ctorDaiQueryTarget = addr; }
        }
        if (!precompile && selector == SEL_1271()) {
            sigQueryCount = sigQueryCount + 1;
            sigQueryTarget = addr;
        }
        bool potView = addr == currentContract.pot && (selector == SEL_CHI() || selector == SEL_RHO() || selector == SEL_DSR());
        if (!potView && selector != SEL_1271() && !precompile) {
            badStaticSeen = true;
        }
    }
}

hook DELEGATECALL(uint g, address addr, uint argsOffset, uint argsLength, uint retOffset, uint retLength) uint rc {
    if (executingContract == currentContract) { delegateSeen = true; extCallCount = extCallCount + 1; }
}

hook CALLCODE(uint g, address addr, uint value, uint argsOffset, uint argsLength, uint retOffset, uint retLength) uint rc {
    if (executingContract == currentContract) { delegateSeen = true; extCallCount = extCallCount + 1; }
}

function resetCallGhosts() {
    require extCallCount == 0 && !badCallSeen && !authorityCallSeen && !badStaticSeen && !delegateSeen
        && transferFromCalls == 0 && !transferFromToNonAsset && sigQueryCount == 0 && !digestSeen,
        "event ghosts start cleared at the beginning of the observed call";
}

// Function-group predicates.
definition isDepositOrMint(method f) returns bool =
    f.selector == sig:deposit(uint256,address).selector || f.selector == sig:deposit(uint256,address,uint16).selector ||
    f.selector == sig:mint(uint256,address).selector || f.selector == sig:mint(uint256,address,uint16).selector;
definition isWithdrawOrRedeem(method f) returns bool =
    f.selector == sig:withdraw(uint256,address,address).selector || f.selector == sig:redeem(uint256,address,address).selector;
definition isLedgerFunction(method f) returns bool =
    f.selector == sig:transfer(address,uint256).selector || f.selector == sig:transferFrom(address,address,uint256).selector ||
    f.selector == sig:approve(address,uint256).selector || f.selector == sig:increaseAllowance(address,uint256).selector ||
    f.selector == sig:decreaseAllowance(address,uint256).selector;

/* ------------------------------------------------------------------------------------------------ */
/* Constructor invariants                                                                            */
/* ------------------------------------------------------------------------------------------------ */

/// @property constructor_derives_vat_and_dai_and_asset_from_daijoin
invariant constructorDerivesVatAndDaiFromDaiJoin()
    vat() == daiJoinVatG && dai() == daiJoinDaiG
    && ctorVatQueryTarget == daiJoin() && ctorDaiQueryTarget == daiJoin();

/// @property constructor_hopes_daijoin_and_pot, fresh_deployment_full_lifecycle_reachable
invariant constructorHopesDaiJoinAndPot()
    vatCan[currentContract][currentContract.daiJoin] && vatCan[currentContract][currentContract.pot]
    && hopeCount == 2 && !hopeToNonVat
    {
        preserved constructor() {
            require (forall address y. !vatCan[currentContract][y]),
                "dss vat.sol: can[a][b] is written only by hope/nope with a == msg.sender; no code runs at SavingsDai's address before its constructor";
            require hopeCount == 0 && !hopeToNonVat, "event ghosts start cleared (init_state)";
        }
    }

/// @property vault_never_grants_dai_or_vat_authority_to_others
invariant onlyDaiJoinAndPotAreVatAuthorised(address x)
    vatCan[currentContract][x] <=> (x == currentContract.daiJoin || x == currentContract.pot)
    {
        preserved constructor() {
            require (forall address y. !vatCan[currentContract][y]),
                "dss vat.sol: can[a][b] is written only by hope/nope with a == msg.sender; no code runs at SavingsDai's address before its constructor";
        }
    }

/// @property vault_never_grants_dai_or_vat_authority_to_others
invariant onlyDaiJoinIsApprovedForVaultDai(address x)
    x != currentContract.daiJoin => daiAllow[currentContract][x] == 0
    {
        preserved constructor() {
            require (forall address y. daiAllow[currentContract][y] == 0),
                "dss dai.sol: allowance[o][s] is written by approve (o == msg.sender), permit (o's ECDSA signature) and transferFrom/burn (decrease only); SavingsDai's address has no code and no key before its constructor";
        }
    }

/// @property mismatched_pot_or_zero_dependency_deployment
invariant deployedPotIsNonZero()
    pot() != 0;

/// @property mismatched_pot_or_zero_dependency_deployment
invariant deployedDaiJoinIsNonZero()
    daiJoin() != 0;

// A deployed (nonzero) Pot reports the same Vat as the vault's vat() (= daiJoin.vat()). Pot == 0 is the separate
// finding deployedPotIsNonZero. vatOfG[pot()] is constrained only if SavingsDai itself queries pot.vat().
/// @property mismatched_pot_or_zero_dependency_deployment
invariant deployedPotUsesVaultVat()
    pot() != 0 => vatOfG[pot()] == vat();

// The constructor grants Vat authority over the vault's internal DAI to whatever _pot is, without checking it: with
// _pot == address(0) the vault ends up authorising address 0 (a "wrong address" in the property's sense).
/// @property mismatched_pot_or_zero_dependency_deployment
invariant vaultNeverAuthorisesZeroAddress()
    !vatCan[currentContract][0]
    {
        preserved constructor() {
            require (forall address y. !vatCan[currentContract][y]),
                "dss vat.sol: can[a][b] is written only by hope/nope with a == msg.sender; no code runs at SavingsDai's address before its constructor";
        }
    }

/// @property initial_state_is_empty, fresh_deployment_full_lifecycle_reachable
invariant initialStateIsEmpty(address a, address b)
    totalSupply() == 0 && balanceOf(a) == 0 && allowance(a, b) == 0 && nonces(a) == 0
    && potPie[currentContract] == 0
    filtered { f -> false }   // constructor-only claim: only the base (constructor) step is checked
    {
        preserved constructor() {
            require potPie[currentContract] == 0,
                "dss pot.sol: pie[a] is written only by join/exit with a == msg.sender; no code runs at SavingsDai's address before its constructor";
        }
    }

// The constructor's DAI approval to daiJoin (base case) is never lowered or revoked (induction step). Also the premise
// "right after construction" of the lifecycle rules.
/// @property vault_never_grants_dai_or_vat_authority_to_others, fresh_deployment_full_lifecycle_reachable
invariant daiJoinApprovalStaysMax()
    daiAllow[currentContract][currentContract.daiJoin] == max_uint256;

/// @property cached_domain_separator_matches_recomputation_on_deployment_chain
invariant deploymentChainIdIsConstructionChainId()
    deploymentChainId() == chainIdG
    filtered { f -> false }   // constructor-only claim ("at construction"): only the base step is checked

/// @property cached_domain_separator_matches_recomputation_on_deployment_chain, token_metadata_constant_and_matches_domain
invariant cachedDomainSeparatorIsDomainHash()
    currentContract._DOMAIN_SEPARATOR == helper.domainSeparator(currentContract.deploymentChainId, currentContract);

/* ------------------------------------------------------------------------------------------------ */
/* Rules                                                                                             */
/* ------------------------------------------------------------------------------------------------ */

/// @property cached_domain_separator_matches_recomputation_on_deployment_chain, token_metadata_constant_and_matches_domain
rule domainSeparatorOnDeploymentChainIsDomainHash(env e) {
    requireInvariant cachedDomainSeparatorIsDomainHash();
    require chainIdG == deploymentChainId(), "premise: block.chainid == deploymentChainId";
    assert DOMAIN_SEPARATOR(e) == helper.domainSeparator(chainIdG, currentContract);
}

/// @property permit_digest_uses_domain_separator_view
rule permitDigestUsesDomainSeparatorView(env e, address owner, address spender, uint256 value, uint256 deadline,
                                         bytes signature, uint8 v, bytes32 r, bytes32 s, bool vrsOverload) {
    // Any chain id (chainIdG is unconstrained: equal to deploymentChainId or not).
    bytes32 ds = DOMAIN_SEPARATOR(e);         // view, same state and chain id as the permit below
    uint256 nonce = nonces(owner);
    require !digestSeen, "digest capture starts cleared";
    if (vrsOverload) {
        permit@withrevert(e, owner, spender, value, deadline, v, r, s);
    } else {
        permit@withrevert(e, owner, spender, value, deadline, signature);
    }
    // The digest is computed once, before the ECDSA / EIP-1271 branch, and both branches use that variable. It is
    // observable when the 1271 query carries it (ECDSA failed or signature.length != 65).
    assert digestSeen => lastDigest == helper.digestWithSeparator(ds, owner, spender, value, nonce, deadline);
}

// Helpers (no property): the digest is observed on both chain-id paths, so the assert above is not vacuous there.
rule permitDigestCaptureReachableOffDeploymentChain(env e, address owner, address spender, uint256 value, uint256 deadline, bytes signature) {
    resetCallGhosts();
    require chainIdG != deploymentChainId();
    permit@withrevert(e, owner, spender, value, deadline, signature);
    satisfy digestSeen && sigQueryCount == 1;
}

rule permitDigestCaptureReachableOnDeploymentChain(env e, address owner, address spender, uint256 value, uint256 deadline, bytes signature) {
    resetCallGhosts();
    require chainIdG == deploymentChainId();
    permit@withrevert(e, owner, spender, value, deadline, signature);
    satisfy digestSeen && sigQueryCount == 1;
}

/// @property token_metadata_constant_and_matches_domain
rule tokenMetadataValues() {
    // helper.nameHash() etc. hash the literal strings "Savings Dai", "sDAI", "1"; equal hashes of the returned
    // strings mean equal strings (keccak256 is injective in the Prover's hashing model).
    assert helper.hashOf(name()) == helper.nameHash();
    assert helper.hashOf(symbol()) == helper.symbolHash();
    assert helper.hashOf(version()) == helper.versionHash();
    // dss dai.sol: `uint8 public constant decimals = 18;` (a constant in Maker's code, not part of the CVL model).
    assert decimals() == 18;
}

/// @property token_metadata_constant_and_matches_domain
rule tokenMetadataNeverChanges(method f, env e, calldataarg args) {
    bytes32 n0 = helper.hashOf(name()); bytes32 s0 = helper.hashOf(symbol()); bytes32 v0 = helper.hashOf(version());
    uint8 d0 = decimals();
    f(e, args);
    assert helper.hashOf(name()) == n0 && helper.hashOf(symbol()) == s0 && helper.hashOf(version()) == v0 && decimals() == d0;
}

/// @property immutable_dependencies_never_change, no_privileged_role_exists
rule immutableDependenciesNeverChange(method f, env e, calldataarg args) {
    address vat0 = vat(); address dj0 = daiJoin(); address dai0 = dai(); address pot0 = pot();
    uint256 cid0 = deploymentChainId();
    f(e, args);
    assert vat() == vat0 && daiJoin() == dj0 && dai() == dai0 && pot() == pot0 && deploymentChainId() == cid0;
}

/// @property constructor_derives_vat_and_dai_and_asset_from_daijoin
rule assetIsDaiDerivedFromDaiJoin() {
    requireInvariant constructorDerivesVatAndDaiFromDaiJoin();
    assert asset() == dai() && asset() == daiJoinDaiG;
}

/// @property external_calls_only_to_immutable_dependencies, vault_never_grants_dai_or_vat_authority_to_others, constructor_derives_vat_and_dai_and_asset_from_daijoin
rule externalCallsOnlyToImmutableDependencies(method f, env e, calldataarg args) {
    resetCallGhosts();
    f(e, args);
    assert !badCallSeen, "a state-changing call went to something other than dai.transferFrom, daiJoin.join/exit, pot.drip/join/exit";
    assert !authorityCallSeen, "approve or hope called after deployment";
    assert !badStaticSeen, "a staticcall other than Pot views, the EIP-1271 query or ecrecover";
    assert !delegateSeen, "delegatecall/callcode";
    assert !transferFromToNonAsset, "DAI pulled from a token other than asset()";
}

// Helper (no property): the CALL hook does observe the summarized Maker calls (non-vacuity of the rule above).
rule callHooksObserveDeposit(env e, uint256 assets, address receiver) {
    resetCallGhosts();
    deposit(e, assets, receiver);
    satisfy transferFromCalls == 1 && extCallCount >= 4;
}

/// @property external_calls_only_to_immutable_dependencies
rule permitStaticcallOnlyToOwner(env e, address owner, address spender, uint256 value, uint256 deadline, bytes signature) {
    resetCallGhosts();
    permit(e, owner, spender, value, deadline, signature);
    assert !badCallSeen && !delegateSeen && !badStaticSeen;
    assert sigQueryCount <= 1 && (sigQueryCount == 1 => sigQueryTarget == owner);
}

/// @property external_calls_only_to_immutable_dependencies
rule permitVrsStaticcallOnlyToOwner(env e, address owner, address spender, uint256 value, uint256 deadline, uint8 v, bytes32 r, bytes32 s) {
    resetCallGhosts();
    permit(e, owner, spender, value, deadline, v, r, s);
    assert !badCallSeen && !delegateSeen && !badStaticSeen;
    assert sigQueryCount <= 1 && (sigQueryCount == 1 => sigQueryTarget == owner);
}

/* ---------------- DAI pulled exactly; vault DAI never extracted ---------------- */

/// @property entry_pulls_exact_caller_dai_and_strands_none
rule depositPullsExactCallerDai(env e, uint256 assets, address receiver, uint16 referral, bool withReferral) {
    require e.msg.sender != currentContract, "SavingsDai never calls itself";
    address caller = e.msg.sender;
    mathint callerBefore = daiBal[caller];
    mathint vaultBefore = daiBal[currentContract];
    if (withReferral) { deposit(e, assets, receiver, referral); } else { deposit(e, assets, receiver); }
    assert daiBal[caller] == callerBefore - assets;
    assert daiBal[currentContract] == vaultBefore;
}

/// @property entry_pulls_exact_caller_dai_and_strands_none
rule mintPullsExactCallerDai(env e, uint256 shares, address receiver, uint16 referral, bool withReferral) {
    require e.msg.sender != currentContract, "SavingsDai never calls itself";
    address caller = e.msg.sender;
    mathint callerBefore = daiBal[caller];
    mathint vaultBefore = daiBal[currentContract];
    uint256 assets;
    if (withReferral) { assets = mint(e, shares, receiver, referral); } else { assets = mint(e, shares, receiver); }
    assert daiBal[caller] == callerBefore - assets;
    assert daiBal[currentContract] == vaultBefore;
}

/// @property entry_pulls_exact_caller_dai_and_strands_none
rule vaultDaiBalanceNeverDecreases(method f, env e, calldataarg args) {
    require e.msg.sender != currentContract, "SavingsDai never calls itself";
    mathint before = daiBal[currentContract];
    f(e, args);
    assert daiBal[currentContract] >= before;
}

/* ---------------- supply / pie / Vat DAI only via vault operations ---------------- */

/// @property pie_supply_and_maker_state_change_only_via_vault_operations
rule supplyAndPieChangeOnlyViaVaultOperations(method f, env e, calldataarg args, address u) {
    requireInvariant totalSupplyIsSumOfBalances();
    requireInvariant totalSupplyEqualsVaultPie();
    require e.msg.sender != currentContract, "SavingsDai never calls itself";
    mathint ts0 = totalSupply();
    mathint pie0 = potPie[currentContract];
    mathint vd0 = vatDai[currentContract];
    mathint db0 = daiBal[u];
    mathint shares;
    if (f.selector == sig:deposit(uint256,address).selector) {
        uint256 a; address r; shares = deposit(e, a, r);
    } else if (f.selector == sig:deposit(uint256,address,uint16).selector) {
        uint256 a; address r; uint16 ref; shares = deposit(e, a, r, ref);
    } else if (f.selector == sig:mint(uint256,address).selector) {
        uint256 s; address r; mint(e, s, r); shares = s;
    } else if (f.selector == sig:mint(uint256,address,uint16).selector) {
        uint256 s; address r; uint16 ref; mint(e, s, r, ref); shares = s;
    } else if (f.selector == sig:withdraw(uint256,address,address).selector) {
        uint256 a; address r; address o; shares = withdraw(e, a, r, o);
    } else if (f.selector == sig:redeem(uint256,address,address).selector) {
        uint256 s; address r; address o; redeem(e, s, r, o); shares = s;
    } else {
        resetCallGhosts();
        f(e, args);
        shares = 0;
    }
    if (isDepositOrMint(f)) {
        assert totalSupply() == ts0 + shares && potPie[currentContract] == pie0 + shares;
    } else if (isWithdrawOrRedeem(f)) {
        assert totalSupply() == ts0 - shares && potPie[currentContract] == pie0 - shares;
    } else {
        assert totalSupply() == ts0 && potPie[currentContract] == pie0;
        assert vatDai[currentContract] == vd0 && daiBal[u] == db0;
        assert isLedgerFunction(f) => extCallCount == 0, "ledger functions make no external call";
        assert extCallCount > 0 => !badCallSeen && !delegateSeen;
    }
}

/// @property vat_dust_exact_and_never_decreases
rule vatDustExactAndNeverDecreases(method f, env e, calldataarg args) {
    require depsDistinct(), "deployment fact (Deploy.s.sol, chainlog MCD_JOIN_DAI / MCD_POT / MCD_VAT / MCD_DAI): four distinct contracts, none is SavingsDai; not checked by the constructor";
    require e.msg.sender != currentContract, "SavingsDai never calls itself";
    mathint vd0 = vatDai[currentContract];
    mathint assets; mathint shares;
    if (f.selector == sig:deposit(uint256,address).selector) {
        uint256 a; address r; shares = deposit(e, a, r); assets = a;
    } else if (f.selector == sig:deposit(uint256,address,uint16).selector) {
        uint256 a; address r; uint16 ref; shares = deposit(e, a, r, ref); assets = a;
    } else if (f.selector == sig:mint(uint256,address).selector) {
        uint256 s; address r; assets = mint(e, s, r); shares = s;
    } else if (f.selector == sig:mint(uint256,address,uint16).selector) {
        uint256 s; address r; uint16 ref; assets = mint(e, s, r, ref); shares = s;
    } else if (f.selector == sig:withdraw(uint256,address,address).selector) {
        uint256 a; address r; address o; shares = withdraw(e, a, r, o); assets = a;
    } else if (f.selector == sig:redeem(uint256,address,address).selector) {
        uint256 s; address r; address o; assets = redeem(e, s, r, o); shares = s;
    } else {
        f(e, args);
        assets = 0; shares = 0;
    }
    // chi used by the operation: the Pot's chi after the call (drip, if any, ran first and stored it).
    mathint chi = potChi;
    if (isDepositOrMint(f)) {
        assert vatDai[currentContract] == vd0 + assets * RAY() - shares * chi;
    } else if (isWithdrawOrRedeem(f)) {
        assert vatDai[currentContract] == vd0 + shares * chi - assets * RAY();
    } else {
        assert vatDai[currentContract] == vd0;
    }
    assert vatDai[currentContract] >= vd0;
}

/* ---------------- no privileged role ---------------- */

// Calls state-changing function number k (0..12) with the given arguments, with revert allowed.
// Returns the function's return value (bool as 0/1, nothing as 0) and whether it reverted.
function callStateChanging(env e, uint8 k, address a1, address a2, uint256 u1, uint256 u2, uint16 ref,
                           uint8 v, bytes32 r, bytes32 s, bytes sg) returns (uint256, bool) {
    uint256 ret = 0;
    bool rev;
    if (k == 0) { bool b0 = transfer@withrevert(e, a1, u1); rev = lastReverted; ret = b0 ? 1 : 0; }
    else if (k == 1) { bool b1 = transferFrom@withrevert(e, a1, a2, u1); rev = lastReverted; ret = b1 ? 1 : 0; }
    else if (k == 2) { bool b2 = approve@withrevert(e, a1, u1); rev = lastReverted; ret = b2 ? 1 : 0; }
    else if (k == 3) { bool b3 = increaseAllowance@withrevert(e, a1, u1); rev = lastReverted; ret = b3 ? 1 : 0; }
    else if (k == 4) { bool b4 = decreaseAllowance@withrevert(e, a1, u1); rev = lastReverted; ret = b4 ? 1 : 0; }
    else if (k == 5) { ret = deposit@withrevert(e, u1, a1); rev = lastReverted; }
    else if (k == 6) { ret = deposit@withrevert(e, u1, a1, ref); rev = lastReverted; }
    else if (k == 7) { ret = mint@withrevert(e, u1, a1); rev = lastReverted; }
    else if (k == 8) { ret = mint@withrevert(e, u1, a1, ref); rev = lastReverted; }
    else if (k == 9) { ret = withdraw@withrevert(e, u1, a1, a2); rev = lastReverted; }
    else if (k == 10) { ret = redeem@withrevert(e, u1, a1, a2); rev = lastReverted; }
    else if (k == 11) { permit@withrevert(e, a1, a2, u1, u2, sg); rev = lastReverted; }
    else { permit@withrevert(e, a1, a2, u1, u2, v, r, s); rev = lastReverted; }
    return (ret, rev);
}

/// @property no_privileged_role_exists
rule noPrivilegedCaller(env e1, env e2, uint8 k, address a1, address a2, uint256 u1, uint256 u2, uint16 ref,
                        uint8 v, bytes32 r, bytes32 s, bytes sg) {
    address s1 = e1.msg.sender;
    address s2 = e2.msg.sender;
    require k <= 12, "13 state-changing entry points";
    require e1.block.timestamp == e2.block.timestamp && e1.tx.origin == e2.tx.origin
        && e1.msg.value == e2.msg.value && e1.block.number == e2.block.number, "same transaction context, only msg.sender differs";
    // Exception named by the property: effects tied to msg.sender as owner or spender. The two callers are
    // neither an argument (owner / spender / receiver) nor SavingsDai itself (SavingsDai never calls itself).
    require s1 != a1 && s1 != a2 && s2 != a1 && s2 != a2 && s1 != currentContract && s2 != currentContract,
        "callers are not themselves the owner/spender/receiver argument";
    // Identical relevant state of the two callers.
    require balanceOf(s1) == balanceOf(s2) && allowance(a1, s1) == allowance(a1, s2) && allowance(a2, s1) == allowance(a2, s2)
        && allowance(s1, a1) == allowance(s2, a1) && allowance(s1, a2) == allowance(s2, a2)
        && daiBal[s1] == daiBal[s2] && daiAllow[s1][currentContract] == daiAllow[s2][currentContract],
        "premise: the two callers have identical relevant state";

    storage init = lastStorage;
    uint256 ret1; bool rev1;
    ret1, rev1 = callStateChanging(e1, k, a1, a2, u1, u2, ref, v, r, s, sg);
    mathint ts1 = totalSupply(); mathint b1a = balanceOf(a1); mathint b2a = balanceOf(a2);
    mathint pie1 = potPie[currentContract]; mathint dai1 = daiBal[a1]; mathint al1 = allowance(a1, a2);
    mathint n1a = nonces(a1); mathint n2a = nonces(a2);
    mathint vd1 = vatDai[currentContract]; mathint chi1 = potChi; mathint rho1 = potRho;
    mathint pieT1 = potPieTotal; mathint vdPot1 = vatDai[currentContract.pot]; mathint vdJoin1 = vatDai[currentContract.daiJoin];
    mathint daiV1 = daiBal[currentContract]; mathint daiS1 = daiSupply; mathint dai2 = daiBal[a2];

    uint256 tsReset = totalSupply() at init;   // restores the initial state for the second caller
    uint256 ret2; bool rev2;
    ret2, rev2 = callStateChanging(e2, k, a1, a2, u1, u2, ref, v, r, s, sg);

    assert rev1 <=> rev2, "the same call succeeds for one caller and fails for another";
    assert !rev1 => (ret1 == ret2 && ts1 == totalSupply() && b1a == balanceOf(a1) && b2a == balanceOf(a2)
        && pie1 == potPie[currentContract] && dai1 == daiBal[a1] && al1 == allowance(a1, a2));
    // Non-caller state the entry points write: permit's nonce, and the Maker state of deposit/mint/withdraw/redeem
    // (the vault's Vat DAI and Pot pie, the Pot's chi/rho/Pie and Vat DAI, DaiJoin's Vat DAI, DAI balances, supply).
    assert !rev1 => (n1a == nonces(a1) && n2a == nonces(a2)
        && vd1 == vatDai[currentContract] && chi1 == potChi && rho1 == potRho
        && pieT1 == potPieTotal && vdPot1 == vatDai[currentContract.pot] && vdJoin1 == vatDai[currentContract.daiJoin]
        && daiV1 == daiBal[currentContract] && daiS1 == daiSupply && dai2 == daiBal[a2]);
}

// Calls view f with revert allowed. The views that take an env (not envfree in the methods block) are called with the
// explicit arguments (a, u) and their return value is returned (uint256 in ret, bytes32 in h); any other view (all
// envfree: their independence of env, msg.sender included, is checked by the Prover's envfree static check) is
// called with calldataarg and only its revert status is returned.
function callViewWithRevert(env e, method f, calldataarg args, address a, uint256 u) returns (uint256, bytes32, bool) {
    uint256 ret = 0; bytes32 h = to_bytes32(0); bool rev;
    if (f.selector == sig:DOMAIN_SEPARATOR().selector) { h = DOMAIN_SEPARATOR@withrevert(e); rev = lastReverted; }
    else if (f.selector == sig:PERMIT_TYPEHASH().selector) { h = PERMIT_TYPEHASH@withrevert(e); rev = lastReverted; }
    else if (f.selector == sig:totalAssets().selector) { ret = totalAssets@withrevert(e); rev = lastReverted; }
    else if (f.selector == sig:convertToShares(uint256).selector) { ret = convertToShares@withrevert(e, u); rev = lastReverted; }
    else if (f.selector == sig:convertToAssets(uint256).selector) { ret = convertToAssets@withrevert(e, u); rev = lastReverted; }
    else if (f.selector == sig:maxDeposit(address).selector) { ret = maxDeposit@withrevert(e, a); rev = lastReverted; }
    else if (f.selector == sig:previewDeposit(uint256).selector) { ret = previewDeposit@withrevert(e, u); rev = lastReverted; }
    else if (f.selector == sig:maxMint(address).selector) { ret = maxMint@withrevert(e, a); rev = lastReverted; }
    else if (f.selector == sig:previewMint(uint256).selector) { ret = previewMint@withrevert(e, u); rev = lastReverted; }
    else if (f.selector == sig:maxWithdraw(address).selector) { ret = maxWithdraw@withrevert(e, a); rev = lastReverted; }
    else if (f.selector == sig:previewWithdraw(uint256).selector) { ret = previewWithdraw@withrevert(e, u); rev = lastReverted; }
    else if (f.selector == sig:maxRedeem(address).selector) { ret = maxRedeem@withrevert(e, a); rev = lastReverted; }
    else if (f.selector == sig:previewRedeem(uint256).selector) { ret = previewRedeem@withrevert(e, u); rev = lastReverted; }
    else { f@withrevert(e, args); rev = lastReverted; }
    return (ret, h, rev);
}

/// @property no_privileged_role_exists
rule viewsDoNotDependOnCaller(method f, env e1, env e2, calldataarg args, address a, uint256 u) filtered { f -> f.isView } {
    require e1.block.timestamp == e2.block.timestamp
        && e1.msg.value == e2.msg.value && e1.tx.origin == e2.tx.origin && e1.block.number == e2.block.number,
        "same context, only msg.sender differs";
    storage init = lastStorage;
    uint256 ret1; bytes32 h1; bool rev1;
    ret1, h1, rev1 = callViewWithRevert(e1, f, args, a, u);
    uint256 tsReset = totalSupply() at init;   // restores the initial state for the second caller
    uint256 ret2; bytes32 h2; bool rev2;
    ret2, h2, rev2 = callViewWithRevert(e2, f, args, a, u);
    assert rev1 <=> rev2, "a view reverts for one caller and not for another";
    assert !rev1 => (ret1 == ret2 && h1 == h2), "a view returns different values to different callers";
}

/// @property no_privileged_role_exists, pie_supply_and_maker_state_change_only_via_vault_operations
rule sharesMintedOnlyWithMatchingPotJoin(method f, env e, calldataarg args) {
    requireInvariant totalSupplyIsSumOfBalances();
    requireInvariant totalSupplyEqualsVaultPie();
    require e.msg.sender != currentContract, "SavingsDai never calls itself";
    mathint ts0 = totalSupply();
    mathint pie0 = potPie[currentContract];
    f(e, args);
    assert totalSupply() - ts0 == potPie[currentContract] - pie0;
}

/// @property no_privileged_role_exists
rule sharesLeaveOnlyWithOwnerConsent(method f, env e, calldataarg args, address u) {
    requireInvariant totalSupplyIsSumOfBalances();
    requireInvariant totalSupplyEqualsVaultPie();
    mathint bal0 = balanceOf(u);
    mathint allowed0 = allowance(u, e.msg.sender);
    f(e, args);
    mathint dec = bal0 - balanceOf(u);
    assert dec > 0 => (e.msg.sender == u || allowed0 >= dec);
}

/* ---------------- fresh deployment lifecycle ---------------- */

// State right after a successful construction with canonical dependencies (premises of the property).
// Each conjunct is a post-constructor fact proven above: initialStateIsEmpty, constructorHopesDaiJoinAndPot,
// and daiJoinApprovalStaysMax.
function freshDeploymentState(address user) {
    require depsDistinct(), "premise: canonical dependencies (Deploy.s.sol chainlog addresses: four distinct contracts, none SavingsDai)";
    require totalSupply() == 0 && balanceOf(user) == 0 && potPie[currentContract] == 0,
        "premise: state right after construction (initialStateIsEmpty)";
    require vatCan[currentContract][currentContract.daiJoin] && vatCan[currentContract][currentContract.pot],
        "premise: state right after construction (constructorHopesDaiJoinAndPot)";
    require daiAllow[currentContract][currentContract.daiJoin] == max_uint256,
        "premise: state right after construction (daiJoinApprovalStaysMax)";
}

// Maker-side facts of the real, live MCD system (dss @ fa4f663), required because the model's ghosts start arbitrary.
function makerFacts(address user) {
    require daiJoinLive, "dss join.sol: DaiJoin.live == 1 unless cage() was called (emergency shutdown)";
    require potPieTotal * potChi <= to_mathint(vatDai[currentContract.pot]),
        "dss pot.sol: join moves chi*wad into vat.dai[pot], drip sucks Pie*(chi'-chi) into it, exit moves chi*wad out: the Pot is solvent";
    require to_mathint(daiSupply) * RAY() <= to_mathint(vatDai[currentContract.daiJoin]),
        "dss join.sol: every DAI is minted by DaiJoin.exit after moving wad*ONE into vat.dai[daiJoin], and DaiJoin.join burns before moving it out (A3: DaiJoin is Dai's only minter)";
    require daiBal[user] + daiBal[currentContract] <= to_mathint(daiSupply),
        "dss dai.sol: balances of distinct accounts are summands of totalSupply (user != SavingsDai required by the caller)";
    require vatDai[currentContract] + vatDai[currentContract.daiJoin] + vatDai[currentContract.pot] <= max_uint256,
        "dss vat.sol: all vat.dai entries are summands of Vat.debt + vice-backed balances, a uint256";
}

// Pot.drip at time t (when t > rho) succeeds and chi does not decrease: dss pot.sol drip computes
// tmp = rmul(rpow(dsr, t - rho, ONE), chi) and reverts on `sub(tmp, chi)` unless tmp >= chi, i.e. unless
// dsr >= ONE (pot.sol:147). That revert is Maker's own; the design doc puts "governance choosing an appropriate dsr"
// and "liveness when an external dependency reverts" out of scope; rpowG is uninterpreted
// (model A1), so the consequence rpow(dsr, n) * chi / RAY >= chi (and no overflow of the product) is stated here.
function dripSucceedsFrom(mathint chiFrom, uint256 rhoFrom, uint256 t) returns mathint {
    if (to_mathint(t) <= to_mathint(rhoFrom)) { return chiFrom; }
    mathint r = rpowG(potDsr, require_uint256(t - rhoFrom));
    require r * chiFrom <= max_uint256,
        "design doc 'Reverts and acceptable limits': uint256 overflow of rmul(rpow, chi) in Pot.drip is a numeric boundary";
    require (r * chiFrom) / RAY() >= chiFrom,
        "dss pot.sol:147 drip reverts in _sub(tmp, chi) unless tmp >= chi (dsr >= ONE): Maker's own failure, not SavingsDai's; design doc 'Out of scope': governance choosing an appropriate dsr, and liveness when an external dependency reverts";
    return (r * chiFrom) / RAY();
}

// Common premises of the two lifecycle rules: fresh deployment, live Maker, the user's DAI and approval, chi >= RAY,
// and the Maker-side magnitude facts for the drips at e1 (deposit) and e2 (redeem).
function lifecyclePremises(env e1, env e2, uint256 a) {
    address user = e1.msg.sender;
    freshDeploymentState(user);
    makerFacts(user);
    require user != 0 && user != currentContract && user != currentContract.daiJoin && user != currentContract.pot
        && user != currentContract.vat && user != currentContract.dai, "user is an ordinary account, not a dependency";
    require potChi >= RAY(), "premise: chi >= RAY";
    require e1.msg.value == 0 && e2.msg.value == 0, "non-payable functions are called without ETH";
    require e2.msg.sender == user && e2.block.timestamp >= e1.block.timestamp, "the same user redeems afterwards (same or later block)";
    require e1.block.timestamp >= potRho, "dss pot.sol: rho is set to `now` by drip/constructor, so rho <= now";
    require daiBal[user] >= a && daiAllow[user][currentContract] >= a, "premise: the user holds and approved a DAI";
    // Drips that deposit (at e1) and redeem (at e2) perform.
    mathint chi1 = dripSucceedsFrom(potChi, potRho, e1.block.timestamp);
    uint256 rho1 = e1.block.timestamp;
    mathint chi2 = dripSucceedsFrom(chi1, rho1, e2.block.timestamp);
    require vatDai[currentContract] + vatDai[currentContract.daiJoin] + vatDai[currentContract.pot]
            + (potPieTotal + a) * (chi2 - potChi) <= max_uint256
        && (to_mathint(daiSupply) + (a * chi2) / RAY()) * RAY() <= max_uint256,
        "dss vat.sol: Vat.debt (a uint256) bounds the sum of all internal DAI, including the interest Vat.suck credits the Pot";
}

// Step 1 of the lifecycle: from the fresh deployment, deposit(a, user) succeeds.
/// @property fresh_deployment_full_lifecycle_reachable
rule freshDeploymentDepositSucceeds(env e1, env e2, uint256 a) {
    lifecyclePremises(e1, e2, a);
    deposit@withrevert(e1, a, e1.msg.sender);
    assert !lastReverted, "deposit failed";
}

// The state from which the lifecycle's redeem is checked: everything step 1 (the deposit) leaves behind that redeem
// relies on, at redeem time t. chiNext is the chi the redeem's drip produces at t.
function redeemReadyState(address user, uint256 t) returns bool {
    mathint r = to_mathint(t) > to_mathint(potRho) ? to_mathint(rpowG(potDsr, require_uint256(t - potRho))) : RAY();
    mathint chiNext = to_mathint(t) > to_mathint(potRho) ? (r * potChi) / RAY() : to_mathint(potChi);
    return depsDistinct() && daiJoinLive
        && vatCan[currentContract][currentContract.daiJoin] && vatCan[currentContract][currentContract.pot]
        && user != 0 && user != currentContract && user != currentContract.daiJoin && user != currentContract.pot
        && user != currentContract.vat && user != currentContract.dai
        && totalSupply() == balanceOf(user) && potPie[currentContract] == totalSupply() && potPieTotal >= potPie[currentContract]
        && potChi >= RAY() && t >= potRho
        && potPieTotal * potChi <= to_mathint(vatDai[currentContract.pot])
        && (to_mathint(t) > to_mathint(potRho) => (r * potChi <= max_uint256 && chiNext >= to_mathint(potChi)))
        && vatDai[currentContract] + vatDai[currentContract.daiJoin] + vatDai[currentContract.pot]
            + potPieTotal * (chiNext - potChi) <= max_uint256
        && (to_mathint(daiSupply) + (totalSupply() * chiNext) / RAY()) * RAY() <= max_uint256
        && daiBal[user] <= daiSupply;
}

// Step 2 of the lifecycle: the deposit of step 1 (performed here, from the fresh deployment) leaves the state
// redeemReadyState(user, time of the redeem).
/// @property fresh_deployment_full_lifecycle_reachable
rule freshDeploymentDepositLeavesRedeemReadyState(env e1, env e2, uint256 a) {
    lifecyclePremises(e1, e2, a);
    address user = e1.msg.sender;
    deposit(e1, a, user);
    assert redeemReadyState(user, e2.block.timestamp);
}

// Step 3 of the lifecycle: from that state, the same user's redeem(balanceOf[user], user, user) succeeds. The
// premise is exactly the post-state that freshDeploymentDepositLeavesRedeemReadyState proves for step 1's deposit;
// steps 1-3 together are the sequence deposit-then-redeem (split only to keep each prover query small).
/// @property fresh_deployment_full_lifecycle_reachable
rule freshDeploymentRedeemSucceedsAfterDeposit(env e2) {
    address user = e2.msg.sender;
    require redeemReadyState(user, e2.block.timestamp),
        "the state step 1's deposit leaves behind (proven by freshDeploymentDepositLeavesRedeemReadyState)";
    require e2.msg.value == 0, "non-payable functions are called without ETH";
    uint256 sh = balanceOf(user);
    redeem@withrevert(e2, sh, user, user);
    assert !lastReverted, "redeem failed";
}
