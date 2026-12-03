// Upgradeability unit: UUPS upgrade path of SUsds (OZ 5.0.2 UUPSUpgradeable + Initializable).
//
// IMPORT DECISION: this spec deliberately does NOT import "summaries/SUsds_base_summaries.spec".
// That file only imports "summaries/UUPSUpgradeable.spec", which summarizes
// `_.upgradeToAndCall(address,bytes) => HAVOC_ALL DELETE`, i.e. it removes the upgrade entry point
// from the scene. Every property of this unit is about that entry point, so the real
// UUPSUpgradeable/ERC1967Utils code must run. All other setup summaries are imported verbatim.
import "summaries/SUsds_call_resolution.spec";
import "erc7201.spec";
import "summaries/SUsds_difficulty_summaries.spec";

// Own aliases (hooks/CVL functions in this file cannot rely on the aliases of the imported spec).
using VatMock as vatU;
using UsdsMock as usdsU;
using UsdsJoinMock as joinU;

// ---------------------------------------------------------------------------------------------
// Execution contexts.
// The verified contract plays BOTH roles of the UUPS pattern, distinguished by the private immutable
// `__self` of UUPSUpgradeable (UUPSUpgradeable.sol: `address private immutable __self = address(this)`),
// which the prover leaves unconstrained (it is not linked) and which CVL reads by direct immutable access:
//   * bare implementation: address(this) == __self (the contract is called directly);
//   * proxy context: address(this) != __self (SUsds code runs by delegatecall on the proxy's storage,
//     address(this) is the proxy). An *active* proxy additionally has its ERC-1967 slot == __self.
// ---------------------------------------------------------------------------------------------
definition isBare() returns bool = currentContract.__self == currentContract;

// ERC-7201 Initializable storage (slot 0xf0c57e16...6a00), exposed by "storage_extension_annotation".
definition initVersion() returns uint64 = currentContract.ext_openzeppelin_storage_Initializable._initialized;
definition initializing() returns bool = currentContract.ext_openzeppelin_storage_Initializable._initializing;

// ERC-1967 implementation slot, exposed by certora/harnesses/ERC1967ImplementationSlotExtension.sol.
definition implSlot() returns address = currentContract.erc1967Implementation;

// keccak256("eip1967.proxy.implementation") - 1 == ERC1967Utils.IMPLEMENTATION_SLOT
definition IMPLEMENTATION_SLOT() returns bytes32 =
    to_bytes32(0x360894a13ba1a3210667c828492db98dca3e2076cc3735a920a3ca505d382bbc);

definition RAY_U() returns mathint = 10^27;

methods {
    function getImplementation() external returns (address);
    function proxiableUUID() external returns (bytes32);

    // --- Model of the new implementation's proxiableUUID() (UUPSUpgradeable._upgradeToAndCallUUPS
    // staticcalls IERC1822Proxiable(newImplementation).proxiableUUID() inside try/catch).
    // newImplementation is an arbitrary address chosen by the ward, so its code is unknown. The model
    // lets it return ANY bytes32 or revert, chosen per callee (a view function called once per
    // transaction is a function of its callee). It is a STATICCALL, so the real callee cannot change
    // any state; the model changes none. This is everything a real callee can do (a malformed return
    // also ends in a revert, which the model includes), which is the direction needed by rules that
    // check the contract withstands the new implementation. `ALL` also replaces the call when the
    // callee happens to be a scene contract (e.g. currentContract), which only widens the behaviours.
    function _.proxiableUUID() external => proxiableUUIDModel(calledContract) expect bytes32 ALL;

    // --- Model of Vat.hope (dss vat.sol / test/mocks/VatMock.sol:177: `can[msg.sender][usr] = 1`).
    // Used to let the call fail on demand (property initialize_reverts_atomically_if_hope_fails):
    // when hopeRevertsG is false it runs the REAL VatMock.hope with msg.sender = the calling contract
    // (direct CVL calls are never summarized), so the effect is exactly the real one; when it is true
    // the call reverts. The real hope never reverts for a 0-value call, so the extra failing branch
    // only adds behaviours: sound for rules of the form "if it succeeds then ..." and for rules that
    // assert a revert (the non-failing branch is still checked).
    function VatMock.hope(address usr) external => hopeModel(executingContract, usr);
}

ghost mapping(address => bytes32) uuidG;
ghost mapping(address => bool) uuidRevertsG;

function proxiableUUIDModel(address impl) returns bytes32 {
    if (uuidRevertsG[impl]) {
        revert("new implementation's proxiableUUID reverted");
    }
    return uuidG[impl];
}

ghost bool hopeRevertsG;

function hopeModel(address caller, address usr) {
    if (hopeRevertsG) {
        revert("vat.hope reverted");
    }
    env eH;
    require eH.msg.sender == caller, "Vat.hope is reached by a call from `caller`, so msg.sender is the caller";
    require eH.msg.value == 0, "SUsds.initialize calls vat.hope with no value (VatLike.hope is non-payable)";
    vatU.hope(eH, usr);
}

// EXTCODESIZE model: the code size of an account is a fixed (per rule) value codeSizeG[a]. The prover
// otherwise returns an unconstrained value per EXTCODESIZE; tying both reads of the same account to
// one value lets rules state premises such as "the proxy is deployed" (codeSizeG[currentContract] > 0)
// or "newImplementation has no code". No other constraint is imposed.
ghost mapping(address => uint256) codeSizeG;

hook EXTCODESIZE(address a) uint v {
    require v == codeSizeG[a], "one code size per account";
}

// Event tracking: a DELEGATECALL executed by the verified contract's own code (persistent on purpose:
// it records that the event happened, also on paths that revert afterwards).
persistent ghost bool delegatecalledG;

hook DELEGATECALL(uint g, address addr, uint argsOffset, uint argsLength, uint retOffset, uint retLength) uint rc {
    if (executingContract == currentContract) {
        delegatecalledG = true;
    }
}

// =============================================================================================
// Helper invariants (owned by this unit; no property tag of their own)
// =============================================================================================

// The bare implementation keeps its initializers disabled forever: the constructor runs
// _disableInitializers() (src/SUsds.sol:111, Initializable.sol: _initialized = type(uint64).max), and no
// entry point can lower it on the implementation (initialize reverts, upgradeToAndCall reverts by onlyProxy).
invariant bare_initializers_disabled()
    isBare() => (initVersion() == max_uint64 && !initializing());

// The bare implementation never gives anyone a Vat permission over its own Vat balance: the only code
// that makes the vault call vat.hope is initialize() (src/SUsds.sol:127), which reverts on the bare
// implementation. VatMock.can[a][*] is written only by hope/nope with msg.sender == a, so only the
// vault's own code can set can[vault][*]; the scope of this invariant (SUsds methods) covers all of it.
invariant bare_vat_permission_never_granted(address usr)
    isBare() => vatU.can[currentContract][usr] == 0
    {
        preserved constructor() {
            // The base case resets only SUsds's storage; the Vat already exists. Before the constructor
            // runs, the implementation's address has no code and, being a CREATE/CREATE2 address, no
            // private key, so it has never sent a transaction: VatMock.hope/nope (dss vat.sol hope/nope)
            // write can[msg.sender][*] only, hence can[implementation][*] is still 0.
            require vatU.can[currentContract][usr] == 0,
                "a not-yet-deployed contract address never called vat.hope";
        }
        preserved with (env e) {
            requireInvariant bare_initializers_disabled();
        }
    }

// While the proxy is uninitialized nobody is a ward: wards are only granted by initialize() (which sets
// _initialized = 1 first) and by rely() (auth). Upgrades with a call hand control to newImpl's code
// (not SUsds code); for an SUsds-compatible newImpl the delegated call is itself one of the SUsds entry
// points covered by this induction, so the upgrade step is checked with empty data.
invariant uninitialized_has_no_wards(address x)
    initVersion() == 0 => currentContract.wards[x] == 0
    {
        preserved with (env e) {
            // rely(usr) is auth: the caller's own entry obeys the same invariant
            requireInvariant uninitialized_has_no_wards(e.msg.sender);
        }
        preserved upgradeToAndCall(address newImpl, bytes data) with (env e) {
            requireInvariant uninitialized_has_no_wards(e.msg.sender);
            require data.length == 0, "the delegated call runs newImpl's code, not SUsds code (see comment above)";
        }
    }

// =============================================================================================
// initialize_once_proxy_only_exact_state
// =============================================================================================

/// @property initialize_once_proxy_only_exact_state, rho_never_in_future_and_monotonic
rule initialize_sets_exact_state(env e, address x, address y, address holder) {
    // Scenario: the ERC1967Proxy constructor delegatecalls initialize() on a freshly created account,
    // so the proxy's storage is all zero (checked at symbolic keys x, y, e.msg.sender).
    require !isBare(), "initialize runs in the proxy context";
    require initVersion() == 0 && !initializing(), "fresh proxy storage";
    require currentContract.wards[x] == 0 && currentContract.wards[e.msg.sender] == 0, "fresh proxy storage";
    require currentContract.totalSupply == 0, "fresh proxy storage";
    require currentContract.balanceOf[x] == 0, "fresh proxy storage";
    require currentContract.allowance[x][y] == 0, "fresh proxy storage";
    require currentContract.nonces[x] == 0, "fresh proxy storage";
    require currentContract.chi == 0 && currentContract.rho == 0 && currentContract.ssr == 0, "fresh proxy storage";
    require e.block.timestamp <= max_uint64,
        "rho is uint64 (src/SUsds.sol:61); unix time reaches 2^64 s only in ~5.8e11 years";

    mathint usdsBalBefore = usdsU.balanceOf[holder];
    mathint usdsSupplyBefore = usdsU.totalSupply;
    mathint vatDaiBefore = vatU.dai[holder];
    address implBefore = implSlot();

    initialize(e);

    // initialized flag set, initializing cleared, by the end of initialize (i.e. of proxy construction)
    assert initVersion() == 1 && !initializing();
    // accumulator
    assert currentContract.chi == RAY_U();
    assert currentContract.rho == e.block.timestamp;
    assert currentContract.ssr == RAY_U();
    // wards
    assert currentContract.wards[e.msg.sender] == 1;
    assert x != e.msg.sender => currentContract.wards[x] == 0;
    // ERC-20 state
    assert currentContract.totalSupply == 0;
    assert currentContract.balanceOf[x] == 0;
    assert currentContract.allowance[x][y] == 0;
    assert currentContract.nonces[x] == 0;
    // no USDS moved, no Vat dai moved, Vat permission for usdsJoin granted
    assert usdsU.balanceOf[holder] == usdsBalBefore;
    assert usdsU.totalSupply == usdsSupplyBefore;
    assert vatU.dai[holder] == vatDaiBefore;
    assert vatU.can[currentContract][currentContract.usdsJoin] == 1;
    assert implSlot() == implBefore;
}

/// @property initialize_once_proxy_only_exact_state
rule initialize_touches_only_its_fields(env e, address x, address y, address holder) {
    // From ANY state: initialize grants wards only to msg.sender and leaves the ERC-20 state, USDS and
    // Vat balances untouched.
    mathint wardX = currentContract.wards[x];
    mathint supply = currentContract.totalSupply;
    mathint balX = currentContract.balanceOf[x];
    mathint allowXY = currentContract.allowance[x][y];
    mathint nonceX = currentContract.nonces[x];
    mathint usdsBal = usdsU.balanceOf[holder];
    mathint vatDai = vatU.dai[holder];

    initialize(e);

    assert x != e.msg.sender => currentContract.wards[x] == wardX;
    assert currentContract.totalSupply == supply;
    assert currentContract.balanceOf[x] == balX;
    assert currentContract.allowance[x][y] == allowXY;
    assert currentContract.nonces[x] == nonceX;
    assert usdsU.balanceOf[holder] == usdsBal;
    assert vatU.dai[holder] == vatDai;
}

/// @property initialize_once_proxy_only_exact_state
rule initialize_reverts_once_initialized(env e) {
    // A later call (after proxy construction: the proxy has code) by any caller, in any state where
    // the initialized flag is set, reverts.
    require initVersion() != 0;
    require codeSizeG[currentContract] > 0, "later call: the proxy's construction has finished, so it has code";

    initialize@withrevert(e);

    assert lastReverted;
}

/// @property initialize_once_proxy_only_exact_state
rule initialize_twice_reverts(env e1, env e2) {
    // Sequence: initialize succeeds, then any later call (any caller, after construction) reverts.
    require !isBare(), "through the proxy";
    initialize(e1);

    require codeSizeG[currentContract] > 0, "later call: the proxy's construction has finished, so it has code";
    initialize@withrevert(e2);

    assert lastReverted;
}

/// @property initialize_once_proxy_only_exact_state
rule bare_initialize_always_reverts(env e) {
    require isBare();
    requireInvariant bare_initializers_disabled();

    initialize@withrevert(e);

    assert lastReverted;
}

// =============================================================================================
// initialize_reverts_atomically_if_hope_fails
// =============================================================================================

/// @property initialize_reverts_atomically_if_hope_fails
rule initialize_reverts_if_hope_reverts(env e) {
    bool hopeFails = hopeRevertsG;

    initialize@withrevert(e);
    bool reverted = lastReverted;

    // a failing hope makes initialize revert as a whole (no initialized proxy without the permission)
    assert hopeFails => reverted;
    // every successful initialize leaves the join permission in place together with the ward
    assert !reverted => (vatU.can[currentContract][currentContract.usdsJoin] == 1
                         && currentContract.wards[e.msg.sender] == 1
                         && initVersion() == 1);
}

// =============================================================================================
// upgrade_requires_ward_and_proxy_context
// =============================================================================================

/// @property upgrade_requires_ward_and_proxy_context
rule upgradeToAndCall_requires_ward(env e, address newImpl, bytes data) {
    mathint wardBefore = currentContract.wards[e.msg.sender];

    upgradeToAndCall@withrevert(e, newImpl, data);

    assert !lastReverted => wardBefore == 1;
}

/// @property upgrade_requires_ward_and_proxy_context
rule implementation_slot_changes_only_by_ward_upgrade(method f, env e, calldataarg args) {
    address implBefore = implSlot();
    mathint wardBefore = currentContract.wards[e.msg.sender];

    f(e, args);

    assert implSlot() != implBefore =>
        (f.selector == sig:upgradeToAndCall(address,bytes).selector && wardBefore == 1);
}

/// @property upgrade_requires_ward_and_proxy_context
rule bare_upgradeToAndCall_always_reverts(env e, address newImpl, bytes data) {
    require isBare();

    upgradeToAndCall@withrevert(e, newImpl, data);

    assert lastReverted;
}

/// @property upgrade_requires_ward_and_proxy_context
rule proxiableUUID_reverts_when_delegated(env e) {
    bool bare = isBare();

    bytes32 r = proxiableUUID@withrevert(e);
    bool reverted = lastReverted;

    assert reverted <=> (!bare || e.msg.value != 0);
    assert !reverted => r == IMPLEMENTATION_SLOT();
}

/// @property upgrade_requires_ward_and_proxy_context
rule bare_never_delegatecalls(method f, env e, calldataarg args) {
    require isBare();
    require !delegatecalledG, "no delegatecall recorded before the call";

    f@withrevert(e, args);

    assert !delegatecalledG;
}

// Shows the DELEGATECALL hook observes the upgrade's delegatecall in the proxy context, so
// bare_never_delegatecalls is not vacuous because of a blind hook.
rule delegatecall_hook_is_live(env e, address newImpl, bytes data) {
    require !delegatecalledG;
    upgradeToAndCall(e, newImpl, data);
    satisfy delegatecalledG;
}

// =============================================================================================
// getImplementation_matches_slot
// =============================================================================================

/// @property getImplementation_matches_slot
rule getImplementation_returns_slot(env e) {
    assert getImplementation(e) == implSlot();
}

/// @property getImplementation_matches_slot
rule getImplementation_after_plain_upgrade(env e, env e2, address newImpl, bytes data) {
    require data.length == 0;
    upgradeToAndCall(e, newImpl, data);
    assert getImplementation(e2) == newImpl;
}

// EXPECTED TO FAIL (finding, by design): the delegated newImpl code can rewrite the ERC-1967 slot.
/// @property getImplementation_matches_slot
rule getImplementation_after_upgrade_with_call(env e, env e2, address newImpl, bytes data) {
    upgradeToAndCall(e, newImpl, data);
    assert getImplementation(e2) == newImpl;
}

// =============================================================================================
// upgrade_without_drip_retroactive_accrual
// =============================================================================================

// EXPECTED TO FAIL (finding): _authorizeUpgrade does not require rho == block.timestamp.
/// @property upgrade_without_drip_retroactive_accrual
rule plain_upgrade_requires_current_accumulator(env e, address newImpl, bytes data) {
    require data.length == 0;
    require e.block.timestamp <= max_uint64,
        "rho is uint64 (src/SUsds.sol:61); unix time reaches 2^64 s only in ~5.8e11 years";
    upgradeToAndCall(e, newImpl, data);
    // the new code takes over with chi/rho brought current: nothing in [rho, now] left to reprice
    assert currentContract.rho == e.block.timestamp;
}

// EXPECTED TO FAIL (finding): _authorizeUpgrade does not require rho == block.timestamp.
/// @property upgrade_without_drip_retroactive_accrual
rule upgrade_with_call_requires_current_accumulator(env e, address newImpl, bytes data) {
    require e.block.timestamp <= max_uint64,
        "rho is uint64 (src/SUsds.sol:61); unix time reaches 2^64 s only in ~5.8e11 years";
    upgradeToAndCall(e, newImpl, data);
    assert currentContract.rho == e.block.timestamp;
}

// =============================================================================================
// plain_upgrade_preserves_state (also the upgrade step of rho_never_in_future_and_monotonic)
// =============================================================================================

/// @property plain_upgrade_preserves_state, rho_never_in_future_and_monotonic
rule plain_upgrade_preserves_state(env e, address newImpl, bytes data, address x, address y) {
    require data.length == 0;

    mathint wardX = currentContract.wards[x];
    mathint supply = currentContract.totalSupply;
    mathint balX = currentContract.balanceOf[x];
    mathint allowXY = currentContract.allowance[x][y];
    mathint nonceX = currentContract.nonces[x];
    mathint chiB = currentContract.chi;
    mathint rhoB = currentContract.rho;
    mathint ssrB = currentContract.ssr;
    uint64 initB = initVersion();
    bool initingB = initializing();
    mathint usdsBal = usdsU.balanceOf[currentContract];
    mathint vatDai = vatU.dai[currentContract];

    upgradeToAndCall(e, newImpl, data);

    assert currentContract.wards[x] == wardX;
    assert currentContract.totalSupply == supply;
    assert currentContract.balanceOf[x] == balX;
    assert currentContract.allowance[x][y] == allowXY;
    assert currentContract.nonces[x] == nonceX;
    assert currentContract.chi == chiB;
    assert currentContract.rho == rhoB;
    assert currentContract.ssr == ssrB;
    assert initVersion() == initB && initializing() == initingB;
    assert usdsU.balanceOf[currentContract] == usdsBal;
    assert vatU.dai[currentContract] == vatDai;
    assert implSlot() == newImpl;
}

// =============================================================================================
// upgrade_rejects_non_uups_implementation
// =============================================================================================

/// @property upgrade_rejects_non_uups_implementation
rule upgrade_rejects_non_uups_implementation(env e, address newImpl, bytes data) {
    bool noCode = codeSizeG[newImpl] == 0;
    bool uuidFails = uuidRevertsG[newImpl];
    bool wrongUuid = uuidG[newImpl] != IMPLEMENTATION_SLOT();

    upgradeToAndCall@withrevert(e, newImpl, data);

    assert (noCode || uuidFails || wrongUuid) => lastReverted;
}

// =============================================================================================
// upgrade_call_cannot_rerun_initialize
// =============================================================================================

/// @property upgrade_call_cannot_rerun_initialize
rule upgrade_with_initialize_call_reverts(env e, address newImpl) {
    // upgradeToAndCall(newImpl, abi.encodeCall(initialize, ())) executes, in one transaction:
    //   (1) _authorizeUpgrade, the proxiableUUID check and _setImplementation  (= the upgrade with empty
    //       data, minus the msg.value check that only the empty-data branch makes), then
    //   (2) newImpl.initialize() by DELEGATECALL: SUsds-compatible code, the proxy's storage,
    //       same msg.sender and msg.value.
    // Step (1) is run as upgradeToAndCall with empty data and zero value; step (2) as initialize() on the
    // same storage with the original env (any msg.value).
    requireInvariant uninitialized_has_no_wards(e.msg.sender);
    require codeSizeG[currentContract] > 0,
        "a successful upgrade needs a ward, which exists only after the proxy's construction (initialize), so the proxy has code";

    env eUp;
    require eUp.msg.sender == e.msg.sender && eUp.msg.value == 0
        && eUp.block.timestamp == e.block.timestamp && eUp.block.number == e.block.number,
        "step (1) of the same transaction";
    bytes empty;
    require empty.length == 0;

    upgradeToAndCall(eUp, newImpl, empty);

    initialize@withrevert(e);

    assert lastReverted;
}

// =============================================================================================
// rho_never_in_future_and_monotonic
// =============================================================================================

/// @property rho_never_in_future_and_monotonic
rule rho_never_in_future_and_monotonic(method f, env e, calldataarg args)
    // upgradeToAndCall is checked with empty data by plain_upgrade_preserves_state (rho unchanged);
    // with data it then runs newImpl's code, which for an SUsds-compatible newImpl is one of the
    // entry points covered here.
    filtered { f -> f.selector != sig:upgradeToAndCall(address,bytes).selector }
{
    // induction hypothesis: rho <= the previous transaction's timestamp <= this one's (initialize sets
    // rho = block.timestamp, see initialize_sets_exact_state)
    require currentContract.rho <= e.block.timestamp;
    require e.block.timestamp <= max_uint64,
        "rho is uint64 (src/SUsds.sol:61); unix time reaches 2^64 s only in ~5.8e11 years";
    mathint rhoBefore = currentContract.rho;

    f(e, args);

    assert rhoBefore <= currentContract.rho;
    assert currentContract.rho <= e.block.timestamp;
}

// =============================================================================================
// bare_implementation_cannot_issue_shares
// =============================================================================================

/// @property bare_implementation_cannot_issue_shares
rule bare_implementation_cannot_issue_shares(method f, env e, calldataarg args)
    filtered { f -> f.selector == sig:deposit(uint256,address).selector
                 || f.selector == sig:deposit(uint256,address,uint16).selector
                 || f.selector == sig:mint(uint256,address).selector
                 || f.selector == sig:mint(uint256,address,uint16).selector
                 || f.selector == sig:withdraw(uint256,address,address).selector
                 || f.selector == sig:redeem(uint256,address,address).selector
                 || f.selector == sig:drip().selector }
{
    require isBare();
    requireInvariant bare_initializers_disabled();
    requireInvariant bare_vat_permission_never_granted(currentContract.usdsJoin);
    // property premise: never-initialized implementation, no shares yet
    require currentContract.chi == 0 && currentContract.rho == 0;
    require currentContract.totalSupply == 0;
    require e.block.timestamp > 0, "every block after genesis has a positive timestamp";

    f@withrevert(e, args);

    assert lastReverted || currentContract.totalSupply == 0;
}

// =============================================================================================
// upgrade_without_call_rejects_eth
// =============================================================================================

/// @property upgrade_without_call_rejects_eth
rule upgrade_without_call_rejects_eth(env e, address newImpl, bytes data) {
    require data.length == 0;
    require e.msg.value > 0;

    upgradeToAndCall@withrevert(e, newImpl, data);

    assert lastReverted;
}

/// @property upgrade_without_call_rejects_eth
rule eth_balance_never_grows(method f, env e, calldataarg args)
    // upgradeToAndCall is covered by upgrade_without_call_rejects_eth (empty data) and
    // upgrade_with_call_eth_balance_never_grows (non-empty data)
    filtered { f -> f.selector != sig:upgradeToAndCall(address,bytes).selector }
{
    require e.msg.sender != currentContract, "the vault never calls its own entry points";
    mathint before = nativeBalances[currentContract];

    f@withrevert(e, args);

    assert nativeBalances[currentContract] <= before;
}

// EXPECTED TO FAIL (finding, informational): payable upgradeToAndCall with data skips _checkNonPayable.
/// @property upgrade_without_call_rejects_eth
rule upgrade_with_call_eth_balance_never_grows(env e, address newImpl, bytes data) {
    require e.msg.sender != currentContract, "the vault never calls its own entry points";
    mathint before = nativeBalances[currentContract];

    upgradeToAndCall@withrevert(e, newImpl, data);

    assert nativeBalances[currentContract] <= before;
}
