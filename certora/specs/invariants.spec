// Structural invariants for SUsds (unit `invariants`). Owned ONLY by the invariants unit; components
// `import "invariants.spec";` and `requireInvariant <name>(...)`.
//
// Base case note: the prover's base case runs the IMPLEMENTATION constructor (it only calls
// _disableInitializers(), which writes Initializable._initialized = type(uint64).max), while the real
// proxy starts from all-zero storage. Every invariant below holds in the all-zero state as well
// (chi == ssr == rho == 0, no wards, no balances, Initializable flag 0), so the induction step covers the
// proxy's lifetime starting from its all-zero state.
//
// No methods block on purpose: component specs import this file and declare their own methods entries;
// all reads below are direct storage accesses (guideline 23) so no entry can clash.

import "summaries/SUsds_base_summaries.spec";
import "summaries/SUsds_call_resolution.spec";
import "erc7201.spec";
import "summaries/SUsds_difficulty_summaries.spec";

// Own aliases (hooks cannot use the aliases declared inside imported files).
using UsdsMock as invUsds;
using UsdsJoinMock as invJoin;
using VatMock as invVat;

definition INV_RAY() returns mathint = 10^27;

// Initializable._initialized of SUsds (ERC-7201 namespace openzeppelin.storage.Initializable, exposed by
// storage_extension_annotation). initialize() (initializer modifier, Initializable.sol:123) writes 1;
// _disableInitializers() (constructor only, Initializable.sol:200) writes type(uint64).max.
definition invInitFlag() returns mathint =
    currentContract.ext_openzeppelin_storage_Initializable._initialized;

// "Initialized proxy": initialize() has run on this storage (flag == 1, the only value `initializer` writes).
definition invInitialized() returns bool = invInitFlag() == 1;

// Uninitialized vault: all rate state zero and no ward (as in the all-zero proxy storage and in the
// implementation after its constructor).
definition invUninit() returns bool =
    currentContract.chi == 0 && currentContract.ssr == 0 && invWardCount() == 0;

// ------------------------------------------------------------------------------------------------------
// Ghost mirrors. Each mirror is written by an Sstore hook on every store and therefore equals the storage
// value whenever the mirror history starts from the all-zero state (init_state axioms). The Sload hooks
// re-assert that equality on every read: sound, because the mirror is by construction the stored value;
// it only tells the solver what the hook history already implies for the arbitrary induction pre-state.
// `usum` (unsigned sum) lets the solver use that the sum of all (non-negative) mirror entries is at least
// the sum of any finite subset of entries (CVL docs, expr.html "Ghost Mapping Sums").
// ------------------------------------------------------------------------------------------------------

// SUsds share balances.
ghost mapping(address => uint256) invG_shareBal {
    init_state axiom forall address a. invG_shareBal[a] == 0;
    init_state axiom (usum address a. invG_shareBal[a]) == 0;
}
hook Sstore currentContract.balanceOf[KEY address a] uint256 newBal {
    invG_shareBal[a] = newBal;
}
hook Sload uint256 bal currentContract.balanceOf[KEY address a] {
    require invG_shareBal[a] == bal, "mirror of SUsds.balanceOf, written by the Sstore hook on every store";
}

// SUsds wards, as 0/1 "is a ward" flags (auth checks wards[msg.sender] == 1, SUsds.sol auth modifier).
ghost mapping(address => uint256) invG_isWard {
    init_state axiom forall address a. invG_isWard[a] == 0;
    init_state axiom (usum address a. invG_isWard[a]) == 0;
}
hook Sstore currentContract.wards[KEY address a] uint256 newVal {
    invG_isWard[a] = newVal == 1 ? 1 : 0;
}
hook Sload uint256 val currentContract.wards[KEY address a] {
    require invG_isWard[a] == (val == 1 ? 1 : 0), "mirror of (SUsds.wards[a] == 1), written by the Sstore hook";
}

// USDS (UsdsMock == usds/src/Usds.sol token logic) balances.
ghost mapping(address => uint256) invG_usdsBal {
    init_state axiom forall address a. invG_usdsBal[a] == 0;
    init_state axiom (usum address a. invG_usdsBal[a]) == 0;
}
hook Sstore invUsds.balanceOf[KEY address a] uint256 newBal {
    invG_usdsBal[a] = newBal;
}
hook Sload uint256 bal invUsds.balanceOf[KEY address a] {
    require invG_usdsBal[a] == bal, "mirror of Usds.balanceOf, written by the Sstore hook on every store";
}

// Number of addresses with wards[a] == 1.
definition invWardCount() returns mathint = (usum address a. invG_isWard[a]);
definition invShareSum() returns mathint = (usum address a. invG_shareBal[a]);
definition invUsdsSum() returns mathint = (usum address a. invG_usdsBal[a]);

// Shared assumption for parametric checks over scene contracts: SUsds never calls its own external
// functions and calls Usds / UsdsJoin / Vat only from inside its own functions (SUsds.sol: usds.transferFrom
// in _mint, usds.transfer in _burn, usdsJoin.exit and vat.suck in drip, vat.hope in initialize), which are
// checked as SUsds methods. So no top-level call in any reachable transaction has msg.sender == SUsds.
function invNotFromVault(env e) {
    require e.msg.sender != currentContract, "SUsds makes no self-calls and calls scene contracts only from inside its own (separately checked) functions";
}

// ======================================================================================================
// Invariants
// ======================================================================================================

/// @property inv_wards_are_zero_or_one
invariant inv_wards_are_zero_or_one(address a)
    currentContract.wards[a] == 0 || currentContract.wards[a] == 1;

/// @property inv_uninitialized_or_rates_at_least_ray
invariant inv_uninitialized_or_rates_at_least_ray()
    invUninit() || (currentContract.chi >= INV_RAY() && currentContract.ssr >= INV_RAY());

// Helper (no property): before initialize() has run on this storage (flag 0), the vault is uninitialized.
// Used to show initialize() cannot lower chi / reset ssr of an initialized vault.
invariant inv_init_flag_zero_means_uninitialized()
    invInitFlag() == 0 => invUninit();

/// @property ssr_never_below_ray
invariant ssr_never_below_ray()
    (currentContract.ssr == 0 || currentContract.ssr >= INV_RAY())
    && (invInitialized() => currentContract.ssr >= INV_RAY());

/// @property chi_at_least_ray_and_non_decreasing
invariant chi_at_least_ray_and_non_decreasing()
    invInitialized() => currentContract.chi >= INV_RAY()
    {
        preserved with (env e) {
            requireInvariant ssr_never_below_ray();
        }
    }

/// @property inv_no_shares_at_zero_or_vault
invariant inv_no_shares_at_zero_or_vault()
    currentContract.balanceOf[0] == 0 && currentContract.balanceOf[currentContract] == 0;

// Helper (no property): an uninitialized vault (chi == 0) has rho == 0, has not hoped UsdsJoin in the Vat
// and has no shares. Reason: with block.timestamp > 0 = rho every drip() reaches usdsJoin.exit ->
// vat.move(src = SUsds, ...), which reverts because wish(SUsds, usdsJoin) is false (VatMock.move ==
// dss vat.sol move); deposit/mint/withdraw/redeem all call drip() first, so nothing can mint shares or
// move rho. Only SUsds can hope on its own behalf (Vat.hope writes can[msg.sender]) and SUsds does so only
// in initialize(), which sets chi = RAY in the same call.
invariant inv_uninitialized_vault_cannot_drip()
    currentContract.chi == 0 => (
        currentContract.rho == 0
        && invVat.can[currentContract][invJoin] == 0
        && currentContract.totalSupply == 0
    )
    {
        preserved with (env e) {
            invNotFromVault(e);
            require e.block.timestamp > 0, "no transaction executes at unix time 0";
            requireInvariant inv_uninitialized_or_rates_at_least_ray();
        }
        // Base case: the prover resets only SUsds's storage before its constructor; the Vat's state is
        // arbitrary. Vat.can[SUsds][*] can only have been written by a call with msg.sender == SUsds's
        // address (VatMock.hope/nope, dss vat.sol), and before SUsds's constructor runs that address has no
        // code (fresh CREATE address) and no private key is known for it (~2^160 work).
        preserved constructor() {
            require invVat.can[currentContract][invJoin] == 0, "no call from the SUsds address before its deployment";
        }
    }

/// @property total_supply_equals_sum_of_balances
invariant total_supply_equals_sum_of_balances()
    to_mathint(currentContract.totalSupply) == invShareSum()
    {
        preserved with (env e) {
            invNotFromVault(e);
            // Every Ethereum block that carries a transaction has a positive timestamp.
            require e.block.timestamp > 0, "no transaction executes at unix time 0";
            requireInvariant inv_uninitialized_or_rates_at_least_ray();
            requireInvariant inv_uninitialized_vault_cannot_drip();
            requireInvariant vault_usds_covers_all_shares();
            requireInvariant inv_usds_supply_covers_balances();
            requireInvariant ssr_never_below_ray();
        }
    }

/// @property inv_usds_supply_covers_balances
invariant inv_usds_supply_covers_balances()
    to_mathint(invUsds.totalSupply) == invUsdsSum()
    {
        preserved with (env e) {
            invNotFromVault(e);
        }
        // Base case: the prover resets only SUsds's storage before its constructor, USDS's storage is
        // arbitrary. The USDS fact is about USDS's own lifetime, which starts at USDS's constructor
        // (usds/src/Usds.sol constructor writes only wards and immutables: totalSupply == 0, all balances 0,
        // matching the all-zero mirror). SUsds's constructor writes no USDS storage (it only calls the views
        // usdsJoin.vat()/usds()), and every USDS method is in this invariant's parametric scope, so starting
        // the induction from USDS's creation state is exact.
        preserved constructor() {
            require invUsds.totalSupply == 0, "USDS state at USDS's own creation (see comment)";
        }
    }

/// @property inv_vault_never_approves_usds
invariant inv_vault_never_approves_usds(address spender)
    invUsds.allowance[currentContract][spender] == 0
    {
        preserved with (env e) {
            invNotFromVault(e);
        }
        // Usds.permit sets allowance[owner] only if ecrecover(digest, v, r, s) == owner or owner answers
        // ERC-1271 isValidSignature (usds/src/Usds.sol _isValidSignature). For owner == SUsds: SUsds has no
        // isValidSignature and no fallback (src/SUsds.sol), so the staticcall fails; and SUsds's address is
        // CREATE-derived, so producing an ECDSA signature for it means finding a secp256k1 key whose
        // address equals a fixed 160-bit value (~2^160 work, above the 2^128 bar).
        preserved invUsds.permit(address owner, address spender2, uint256 value, uint256 deadline, bytes signature) with (env e) {
            invNotFromVault(e);
            require owner != currentContract, "no valid USDS permit signature exists for the SUsds address (see comment)";
        }
        preserved invUsds.permit(address owner, address spender2, uint256 value, uint256 deadline, uint8 v, bytes32 r, bytes32 s) with (env e) {
            invNotFromVault(e);
            require owner != currentContract, "no valid USDS permit signature exists for the SUsds address (see comment)";
        }
        // Base case: the prover resets only SUsds's storage before its constructor, USDS's storage is
        // arbitrary. Before SUsds is deployed, Usds.allowance[SUsds address][*] can only be written by
        // approve/permit with owner == that address: approve needs msg.sender == the address (no code there
        // before CREATE, no known key), permit needs an ECDSA signature for it (~2^160 work) or an ERC-1271
        // answer from code that does not exist yet.
        preserved constructor() {
            require invUsds.allowance[currentContract][spender] == 0, "no USDS approval by the SUsds address before its deployment (see comment)";
        }
    }

/// @property vault_usds_covers_all_shares
invariant vault_usds_covers_all_shares()
    to_mathint(invUsds.balanceOf[currentContract])
        >= (currentContract.totalSupply * currentContract.chi) / INV_RAY()
    {
        preserved with (env e) {
            invNotFromVault(e);
            requireInvariant inv_vault_never_approves_usds(e.msg.sender);
            requireInvariant inv_usds_supply_covers_balances();
            requireInvariant inv_uninitialized_or_rates_at_least_ray();
            requireInvariant ssr_never_below_ray();
            requireInvariant inv_no_shares_at_zero_or_vault();
            requireInvariant inv_uninitialized_vault_cannot_drip();
            requireInvariant total_supply_equals_sum_of_balances();
        }
    }

// ======================================================================================================
// Transition rules (the "never decreases" / "changes only through" parts)
// ======================================================================================================

/// @property chi_at_least_ray_and_non_decreasing
rule chi_never_decreases(method f) filtered { f -> !f.isView } {
    env e;
    calldataarg args;
    requireInvariant inv_uninitialized_or_rates_at_least_ray();
    requireInvariant inv_init_flag_zero_means_uninitialized();
    requireInvariant ssr_never_below_ray();

    mathint chiBefore = currentContract.chi;
    f(e, args);
    assert currentContract.chi >= chiBefore, "stored chi decreased";
}

/// @property ssr_never_below_ray
rule file_reverts_for_ssr_below_ray(bytes32 what, uint256 data) {
    env e;
    require to_mathint(data) < INV_RAY();
    file@withrevert(e, what, data);
    assert lastReverted, "file accepted an ssr below RAY";
}

/// @property ssr_never_below_ray
rule ssr_changes_only_via_initialize_or_ward_file(method f) filtered { f -> !f.isView } {
    env e;
    calldataarg args;
    requireInvariant inv_init_flag_zero_means_uninitialized();
    mathint ssrBefore = currentContract.ssr;
    bool senderWasWard = currentContract.wards[e.msg.sender] == 1;

    f(e, args);

    mathint ssrAfter = currentContract.ssr;
    assert ssrAfter != ssrBefore => (
        (f.selector == sig:initialize().selector && ssrAfter == INV_RAY())
        || (f.selector == sig:file(bytes32,uint256).selector && senderWasWard)
    ), "ssr changed outside initialize / a ward's file";
}

/// @property ssr_never_below_ray
rule file_sets_ssr_to_data(bytes32 what, uint256 data) {
    env e;
    bool senderWasWard = currentContract.wards[e.msg.sender] == 1;
    file(e, what, data);
    assert senderWasWard && currentContract.ssr == data, "file changed ssr to something other than data or without a ward";
}

/// @property inv_usds_supply_covers_balances
rule vault_usds_never_exceeds_usds_supply() {
    env e;
    requireInvariant inv_usds_supply_covers_balances();
    // A balanceOf() call (not a CVL storage read) so the Sload mirror hook links the balance to the sum.
    uint256 vaultBal = invUsds.balanceOf(e, currentContract);
    assert vaultBal <= invUsds.totalSupply(e), "vault USDS balance exceeds USDS totalSupply";
}

/// @property vault_usds_covers_all_shares
rule vault_usds_plus_pending_drip_covers_assets() {
    env e;
    requireInvariant vault_usds_covers_all_shares();
    requireInvariant inv_uninitialized_or_rates_at_least_ray();

    mathint ts = currentContract.totalSupply;
    mathint chi0 = currentContract.chi;
    mathint rho0 = currentContract.rho;
    // drip()'s nChi for this block, same expression as SUsds.drip / convertToAssets (_rpow summarized by
    // the deterministic rpowG, so it is the same value the contract computes).
    mathint nChi = e.block.timestamp > rho0
        ? (rpowG(currentContract.ssr, require_uint256(e.block.timestamp - rho0)) * chi0) / INV_RAY()
        : chi0;
    mathint pendingDrip = (ts * nChi) / INV_RAY() - (ts * chi0) / INV_RAY();

    uint256 assets = convertToAssets(e, currentContract.totalSupply);
    assert invUsds.balanceOf[currentContract] + pendingDrip >= to_mathint(assets),
        "vault USDS plus what drip would mint now does not cover convertToAssets(totalSupply)";
}

/// @property vault_usds_covers_all_shares
rule two_holders_claims_covered(address u1, address u2) {
    env e;
    requireInvariant vault_usds_covers_all_shares();
    requireInvariant total_supply_equals_sum_of_balances();
    require u1 != u2;
    mathint chi0 = currentContract.chi;
    // balanceOf() calls (not CVL storage reads) so the Sload mirror hook links the balances to the sum.
    mathint c1 = (balanceOf(e, u1) * chi0) / INV_RAY();
    mathint c2 = (balanceOf(e, u2) * chi0) / INV_RAY();
    assert c1 + c2 <= to_mathint(invUsds.balanceOf[currentContract]),
        "two holders' floor claims exceed the vault's USDS";
}
