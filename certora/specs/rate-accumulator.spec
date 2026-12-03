// Rate accumulator unit: chi / rho / ssr, drip() (vat.suck charged to the vow + usdsJoin.exit), and the
// views that simulate chi from storage.
//
// Scene: SUsds + VatMock + UsdsJoinMock + UsdsMock (faithful copies of dss Vat suck/move/hope, usds
// UsdsJoin and Usds; see certora/analysis/closure.json). Links come from SUsds_call_resolution.spec.
// _rpow is replaced by the deterministic ghost rpowG (SUsds_difficulty_summaries.spec, soundness rules in
// the summary-soundness unit). Rules that need relations between different _rpow values (drift across
// split drips, monotonicity in time or in ssr) live in rate-accumulator-rpow.spec, which runs on the
// real _rpow.

import "summaries/SUsds_base_summaries.spec";
import "summaries/SUsds_call_resolution.spec";
import "erc7201.spec";
import "summaries/SUsds_difficulty_summaries.spec";
import "invariants.spec";

// Own aliases for use inside hooks (the aliases of the shared spec cannot be used in a hook of this file).
using VatMock as vatH;
using UsdsJoinMock as joinH;

methods {
    function chi() external returns (uint192) envfree;
    function rho() external returns (uint64) envfree;
    function ssr() external returns (uint256) envfree;
    function totalSupply() external returns (uint256) envfree;
    function balanceOf(address) external returns (uint256) envfree;
    function allowance(address, address) external returns (uint256) envfree;
    function nonces(address) external returns (uint256) envfree;
    function wards(address) external returns (uint256) envfree;
    function vow() external returns (address) envfree;
    function getImplementation() external returns (address) envfree;

    function VatMock.sin(address) external returns (uint256) envfree;
    function VatMock.dai(address) external returns (uint256) envfree;
    function VatMock.vice() external returns (uint256) envfree;
    function VatMock.debt() external returns (uint256) envfree;
    function VatMock.wards(address) external returns (uint256) envfree;
    function VatMock.can(address, address) external returns (uint256) envfree;

    function UsdsMock.balanceOf(address) external returns (uint256) envfree;
    function UsdsMock.totalSupply() external returns (uint256) envfree;
    function UsdsMock.wards(address) external returns (uint256) envfree;
}

// Environment assumption used by every rule except drip_stored_rho_equals_timestamp: block.timestamp fits
// in uint64 (true until the year ~584 billion). drip() stores uint64(block.timestamp) without a check
// (SUsds.sol:224); beyond 2^64 the stored rho is truncated, which drip_stored_rho_equals_timestamp exposes
// (expected-to-fail, finding). The other rules would otherwise only re-report that truncation.
definition TS_FITS_UINT64(env e) returns bool = e.block.timestamp < 2^64;

// ---------------------------------------------------------------------------------------------------------
// Helpers
// ---------------------------------------------------------------------------------------------------------

// The chi that drip() computes at timestamp ts from the current storage (SUsds.sol:215-218, 225-227),
// and that every view recomputes (SUsds.sol:335, 340, 367, 386). Uses the same rpowG as the summary of _rpow.
function simChi(uint256 ts) returns mathint {
    mathint c = currentContract.chi;
    mathint r = currentContract.rho;
    if (ts > r) {
        return rpowG(currentContract.ssr, assert_uint256(ts - r)) * c / RAY_R();
    }
    return c;
}

// rpow(ssr, ts - rho) * chi, the product drip computes with a checked multiplication (SUsds.sol:218); 0 if
// no time elapsed.
function rpowTimesChi(uint256 ts) returns mathint {
    mathint r = currentContract.rho;
    if (ts > r) {
        return rpowG(currentContract.ssr, assert_uint256(ts - r)) * currentContract.chi;
    }
    return 0;
}

// diff of drip() (SUsds.sol:220) for supply T, old chi c0, new chi c1.
function dripDiff(mathint T, mathint c0, mathint c1) returns mathint {
    return T * c1 / RAY_R() - T * c0 / RAY_R();
}

// SUsds._divup (SUsds.sol:184-189).
function divup(mathint x, mathint y) returns mathint {
    if (x == 0) {
        return 0;
    }
    return (x - 1) / y + 1;
}

// ---------------------------------------------------------------------------------------------------------
// Call / store observation (guideline 24, 26). Persistent ghosts: they record events ("a call happened"),
// they do not mirror contract state.
// ---------------------------------------------------------------------------------------------------------

persistent ghost bool g_callbackIntoVault;       // some contract other than SUsds called / staticcalled SUsds
persistent ghost mathint g_vaultCalls;            // CALLs made by SUsds code
persistent ghost mathint g_vatSuckCalls;          // CALLs SUsds -> Vat with selector suck
persistent ghost mathint g_vatHopeCalls;          // CALLs SUsds -> Vat with selector hope
persistent ghost mathint g_vatOtherCalls;         // CALLs SUsds -> Vat with any other selector
persistent ghost mathint g_callsAtChiWrite;       // value of g_vaultCalls when chi was last written
persistent ghost mathint g_callsAtRhoWrite;       // value of g_vaultCalls when rho was last written
persistent ghost mathint g_chiWrites;

hook CALL(uint g, address addr, uint value, uint argsOffset, uint argsLength, uint retOffset, uint retLength) uint rc {
    if (addr == currentContract && executingContract != currentContract) {
        g_callbackIntoVault = true;
    }
    if (executingContract == currentContract) {
        g_vaultCalls = g_vaultCalls + 1;
        if (addr == vatH) {
            if (selector == sig:VatMock.suck(address, address, uint256).selector) {
                g_vatSuckCalls = g_vatSuckCalls + 1;
            } else if (selector == sig:VatMock.hope(address).selector) {
                g_vatHopeCalls = g_vatHopeCalls + 1;
            } else {
                g_vatOtherCalls = g_vatOtherCalls + 1;
            }
        }
    }
}

hook STATICCALL(uint g, address addr, uint argsOffset, uint argsLength, uint retOffset, uint retLength) uint rc {
    if (addr == currentContract && executingContract != currentContract) {
        g_callbackIntoVault = true;
    }
}

hook Sstore currentContract.chi uint192 newChi {
    g_callsAtChiWrite = g_vaultCalls;
    g_chiWrites = g_chiWrites + 1;
}

hook Sstore currentContract.rho uint64 newRho {
    g_callsAtRhoWrite = g_vaultCalls;
}

// ---------------------------------------------------------------------------------------------------------
// drip_idempotent_within_block
// ---------------------------------------------------------------------------------------------------------

/// @property drip_idempotent_within_block
rule drip_second_call_in_same_block_changes_nothing(env e1, env e2) {
    require e2.block.timestamp == e1.block.timestamp, "premise: the second drip runs in the same block";
    require TS_FITS_UINT64(e1), "environment: block.timestamp < 2^64 (see TS_FITS_UINT64)";

    drip(e1);
    storage afterFirst = lastStorage;
    uint192 chiAfterFirst = chi();

    uint256 ret = drip@withrevert(e2);
    bool reverted = lastReverted;

    // drip is not payable; with no value attached the second drip cannot revert (else-branch only emits).
    assert reverted <=> e2.msg.value != 0, "second drip in the same block reverts only for attached value";
    // Whole-scene storage (SUsds chi/rho/totalSupply/balances, Vat sin/dai/vice/debt, Usds balances and
    // supply) is identical: nothing minted, nothing sucked.
    assert !reverted => lastStorage == afterFirst, "second drip in the same block changed some storage";
    assert !reverted => ret == chiAfterFirst, "second drip must return the stored chi";
}

// ---------------------------------------------------------------------------------------------------------
// drip_mints_exactly_share_value_increase
// ---------------------------------------------------------------------------------------------------------

/// @property drip_mints_exactly_share_value_increase
rule drip_mints_exactly_diff_to_vault(env e, address other) {
    require other != currentContract, "other is any address except the vault";
    // Usds.mint adds to balanceOf unchecked (usds/src/Usds.sol mint); balances <= totalSupply rules out wrap.
    requireInvariant inv_usds_supply_covers_balances();

    mathint T = totalSupply();
    mathint c0 = chi();
    mathint vaultBefore = usdsMock.balanceOf(currentContract);
    mathint otherBefore = usdsMock.balanceOf(other);
    mathint supplyBefore = usdsMock.totalSupply();

    uint256 nChi = drip(e);

    mathint diff = dripDiff(T, c0, nChi);
    assert usdsMock.balanceOf(currentContract) == vaultBefore + diff, "vault USDS must grow by exactly diff";
    assert usdsMock.balanceOf(other) == otherBefore, "drip sent USDS to another address";
    assert usdsMock.totalSupply() == supplyBefore + diff, "USDS minted must be exactly diff";
    assert totalSupply() == T, "drip changed the share supply";
}

// ---------------------------------------------------------------------------------------------------------
// drip_reverts_on_external_failure
// ---------------------------------------------------------------------------------------------------------

/// @property drip_reverts_on_external_failure
rule drip_success_implies_vault_funded_and_vow_charged(env e) {
    // Usds.mint adds to balanceOf unchecked (usds/src/Usds.sol mint); balances <= totalSupply rules out wrap.
    requireInvariant inv_usds_supply_covers_balances();
    mathint T = totalSupply();
    mathint c0 = chi();
    mathint r0 = rho();
    address vowA = vow();
    mathint vaultBefore = usdsMock.balanceOf(currentContract);
    mathint sinBefore = vatMock.sin(vowA);

    drip(e);

    mathint diff = dripDiff(T, c0, chi());
    // chi / rho advance only together with the USDS reaching the vault and the debt booked to the vow.
    assert (chi() != c0 || rho() != r0) => usdsMock.balanceOf(currentContract) == vaultBefore + diff,
        "chi/rho advanced without the matching USDS reaching the vault";
    assert (chi() != c0 || rho() != r0) => vatMock.sin(vowA) == sinBefore + diff * RAY_R(),
        "chi/rho advanced without the matching suck charged to the vow";
    // and in general the vault receives exactly what the accumulator step is worth
    assert usdsMock.balanceOf(currentContract) == vaultBefore + diff, "vault USDS does not match the chi step";
}

/// @property drip_reverts_on_external_failure
rule drip_reverts_when_suck_or_exit_fails(env e) {
    address vowA = vow();
    mathint T = totalSupply();
    mathint c0 = chi();
    bool elapsed = e.block.timestamp > rho();
    mathint nChi = simChi(e.block.timestamp);
    mathint diff = dripDiff(T, c0, nChi);
    mathint rad = diff * RAY_R();

    // VatMock.suck (dss vat.sol suck): auth + checked additions on sin[u], dai[v], vice, debt.
    bool suckFails = vatMock.wards(currentContract) != 1
        || vatMock.sin(vowA) + rad > max_uint256
        || vatMock.dai(currentContract) + rad > max_uint256
        || vatMock.vice() + rad > max_uint256
        || vatMock.debt() + rad > max_uint256;
    // UsdsJoin.exit: vat.move(SUsds, join, RAY*wad) needs can[SUsds][join] == 1 and dai[join] + rad to fit;
    // then Usds.mint(SUsds, wad) needs wards[join] == 1 and totalSupply + wad to fit.
    bool exitFails = vatMock.can(currentContract, usdsJoinMock) != 1
        || vatMock.dai(usdsJoinMock) + rad > max_uint256
        || usdsMock.wards(usdsJoinMock) != 1
        || usdsMock.totalSupply() + diff > max_uint256;

    drip@withrevert(e);

    assert (elapsed && (suckFails || exitFails)) => lastReverted,
        "drip succeeded although vat.suck or usdsJoin.exit must have reverted";
}

// ---------------------------------------------------------------------------------------------------------
// drip_no_reentrant_double_mint
// ---------------------------------------------------------------------------------------------------------

/// @property drip_no_reentrant_double_mint
rule drip_no_callback_and_state_written_after_calls(env e) {
    require !g_callbackIntoVault, "ghost reset";
    require g_vaultCalls == 0, "ghost reset";
    require g_callsAtChiWrite == 0 && g_callsAtRhoWrite == 0 && g_chiWrites == 0, "ghost reset";
    bool elapsed = e.block.timestamp > rho();

    drip(e);

    assert !g_callbackIntoVault, "vat.suck / usdsJoin.exit called back into SUsds";
    // chi and rho are written once, after both external calls (vat.suck, usdsJoin.exit) of SUsds.
    assert elapsed => (g_vaultCalls == 2 && g_callsAtChiWrite == 2 && g_callsAtRhoWrite == 2 && g_chiWrites == 1),
        "chi/rho not written after both external calls";
}

/// @property drip_no_reentrant_double_mint
rule no_callback_into_vault_from_any_entry_point(method f, env e, calldataarg args) {
    require !g_callbackIntoVault, "ghost reset";

    f(e, args);

    assert !g_callbackIntoVault, "a scene contract called back into SUsds";
}

// Reachability of the observed calls: the hooks really see drip's external calls (not a vacuous pass).
rule drip_external_calls_are_observed(env e) {
    require g_vaultCalls == 0, "ghost reset";
    drip(e);
    satisfy g_vaultCalls == 2;
}

// ---------------------------------------------------------------------------------------------------------
// drip_vat_accounting_balanced
// ---------------------------------------------------------------------------------------------------------

/// @property drip_vat_accounting_balanced
rule vat_accounting_balanced(method f, env e, calldataarg args, address a) {
    address vowA = vow();
    mathint daiVault = vatMock.dai(currentContract);
    mathint daiJoin = vatMock.dai(usdsJoinMock);
    mathint daiA = vatMock.dai(a);
    mathint sinVow = vatMock.sin(vowA);
    mathint sinA = vatMock.sin(a);
    mathint vice0 = vatMock.vice();
    mathint debt0 = vatMock.debt();
    mathint supply0 = usdsMock.totalSupply();

    f(e, args);

    mathint mintedRad = (usdsMock.totalSupply() - supply0) * RAY_R();
    assert vatMock.dai(currentContract) == daiVault, "vault's Vat dai balance changed";
    assert vatMock.sin(vowA) - sinVow == mintedRad, "vow sin growth != USDS minted * RAY";
    assert vatMock.vice() - vice0 == mintedRad, "vice growth != USDS minted * RAY";
    assert vatMock.debt() - debt0 == mintedRad, "debt growth != USDS minted * RAY";
    assert vatMock.dai(usdsJoinMock) - daiJoin == mintedRad, "join's dai growth != USDS minted * RAY";
    assert a != vowA => vatMock.sin(a) == sinA, "sin of an account other than the vow changed";
    assert (a != usdsJoinMock && a != currentContract) => vatMock.dai(a) == daiA, "another Vat account's dai changed";
}

// ---------------------------------------------------------------------------------------------------------
// vat_authority_not_steerable
// ---------------------------------------------------------------------------------------------------------

/// @property vat_authority_not_steerable
rule vat_calls_fixed_and_not_steerable(method f, env e, calldataarg args, address a) {
    require g_vatSuckCalls == 0 && g_vatHopeCalls == 0 && g_vatOtherCalls == 0, "ghost reset";

    address vowA = vow();
    mathint T = totalSupply();
    mathint c0 = chi();
    // the only amount suck may be called with: diff*RAY from storage and elapsed time alone
    mathint expectedRad = dripDiff(T, c0, simChi(e.block.timestamp)) * RAY_R();
    mathint sinVow = vatMock.sin(vowA);
    mathint sinA = vatMock.sin(a);
    mathint daiA = vatMock.dai(a);
    uint256 canA = vatMock.can(currentContract, a);
    uint256 canJoin = vatMock.can(currentContract, usdsJoinMock);

    f(e, args);

    assert g_vatOtherCalls == 0, "SUsds made a Vat call other than suck / hope";
    assert g_vatSuckCalls <= 1, "more than one suck in one entry point";
    assert g_vatHopeCalls > 0 => f.selector == sig:initialize().selector, "hope outside initialize";
    // debtor is the vow, amount fixed by storage + time
    assert a != vowA => vatMock.sin(a) == sinA, "suck charged a debtor other than the vow";
    assert vatMock.sin(vowA) == sinVow || vatMock.sin(vowA) == sinVow + expectedRad, "suck amount not diff*RAY";
    // recipient: no Vat dai lands anywhere but the join (via the vault, net zero for the vault)
    assert (a != usdsJoinMock) => vatMock.dai(a) == daiA, "Vat dai credited to a steerable account";
    // join permission: only hope(usdsJoin), never revoked
    assert vatMock.can(currentContract, a) != canA => (a == usdsJoinMock && vatMock.can(currentContract, a) == 1),
        "SUsds changed a Vat permission other than hope(usdsJoin)";
    // Vat.wish grants the permission iff can == 1 (dss vat.sol wish); it is never taken away
    assert canJoin == 1 => vatMock.can(currentContract, usdsJoinMock) == 1, "join permission revoked";
}

// ---------------------------------------------------------------------------------------------------------
// only_drip_and_initialize_write_chi_rho
// ---------------------------------------------------------------------------------------------------------

definition dripsFirst(method f) returns bool =
    f.selector == sig:drip().selector
    || f.selector == sig:deposit(uint256, address).selector
    || f.selector == sig:deposit(uint256, address, uint16).selector
    || f.selector == sig:mint(uint256, address).selector
    || f.selector == sig:mint(uint256, address, uint16).selector
    || f.selector == sig:withdraw(uint256, address, address).selector
    || f.selector == sig:redeem(uint256, address, address).selector;

/// @property only_drip_and_initialize_write_chi_rho
rule chi_rho_ssr_writers(method f, env e, calldataarg args) {
    mathint c0 = chi();
    mathint r0 = rho();
    mathint s0 = ssr();
    bool senderWasWard = wards(e.msg.sender) == 1;

    f(e, args);

    assert (chi() != c0 || rho() != r0) => (dripsFirst(f) || f.selector == sig:initialize().selector),
        "chi/rho changed outside drip and initialize";
    // ssr: a ward's file("ssr", .), or the one-time initialize() named in the property as the other writer
    // of the accumulator state (it sets ssr = RAY, SUsds.sol:126).
    assert ssr() != s0 => ((f.selector == sig:file(bytes32, uint256).selector && senderWasWard)
                           || (f.selector == sig:initialize().selector && ssr() == RAY_R())),
        "ssr changed outside a ward's file";
}

// ---------------------------------------------------------------------------------------------------------
// accrual_before_share_changes
// ---------------------------------------------------------------------------------------------------------

/// @property accrual_before_share_changes
rule deposit_accrues_then_prices_at_current_chi(env e, uint256 assets, address receiver) {
    mathint T0 = totalSupply();
    mathint c0 = chi();
    mathint nChi = simChi(e.block.timestamp);
    mathint u0 = usdsMock.totalSupply();

    uint256 shares = deposit(e, assets, receiver);

    assert chi() == nChi, "chi not brought current";
    assert usdsMock.totalSupply() - u0 == dripDiff(T0, c0, nChi), "yield not minted against pre-op totalSupply";
    assert shares == assets * RAY_R() / nChi, "shares not priced at current chi";
}

/// @property accrual_before_share_changes
rule deposit_referral_accrues_then_prices_at_current_chi(env e, uint256 assets, address receiver, uint16 ref) {
    mathint T0 = totalSupply();
    mathint c0 = chi();
    mathint nChi = simChi(e.block.timestamp);
    mathint u0 = usdsMock.totalSupply();

    uint256 shares = deposit(e, assets, receiver, ref);

    assert chi() == nChi, "chi not brought current";
    assert usdsMock.totalSupply() - u0 == dripDiff(T0, c0, nChi), "yield not minted against pre-op totalSupply";
    assert shares == assets * RAY_R() / nChi, "shares not priced at current chi";
}

/// @property accrual_before_share_changes
rule mint_accrues_then_prices_at_current_chi(env e, uint256 shares, address receiver) {
    mathint T0 = totalSupply();
    mathint c0 = chi();
    mathint nChi = simChi(e.block.timestamp);
    mathint u0 = usdsMock.totalSupply();

    uint256 assets = mint(e, shares, receiver);

    assert chi() == nChi, "chi not brought current";
    assert usdsMock.totalSupply() - u0 == dripDiff(T0, c0, nChi), "yield not minted against pre-op totalSupply";
    assert assets == divup(shares * nChi, RAY_R()), "assets not priced at current chi";
}

/// @property accrual_before_share_changes
rule mint_referral_accrues_then_prices_at_current_chi(env e, uint256 shares, address receiver, uint16 ref) {
    mathint T0 = totalSupply();
    mathint c0 = chi();
    mathint nChi = simChi(e.block.timestamp);
    mathint u0 = usdsMock.totalSupply();

    uint256 assets = mint(e, shares, receiver, ref);

    assert chi() == nChi, "chi not brought current";
    assert usdsMock.totalSupply() - u0 == dripDiff(T0, c0, nChi), "yield not minted against pre-op totalSupply";
    assert assets == divup(shares * nChi, RAY_R()), "assets not priced at current chi";
}

/// @property accrual_before_share_changes
rule withdraw_accrues_then_prices_at_current_chi(env e, uint256 assets, address receiver, address owner) {
    mathint T0 = totalSupply();
    mathint c0 = chi();
    mathint nChi = simChi(e.block.timestamp);
    mathint u0 = usdsMock.totalSupply();

    uint256 shares = withdraw(e, assets, receiver, owner);

    assert chi() == nChi, "chi not brought current";
    assert usdsMock.totalSupply() - u0 == dripDiff(T0, c0, nChi), "yield not minted against pre-op totalSupply";
    assert shares == divup(assets * RAY_R(), nChi), "shares not priced at current chi";
}

/// @property accrual_before_share_changes
rule redeem_accrues_then_pays_full_accrual(env e, uint256 shares, address receiver, address owner) {
    mathint T0 = totalSupply();
    mathint c0 = chi();
    mathint nChi = simChi(e.block.timestamp);
    mathint u0 = usdsMock.totalSupply();

    uint256 assets = redeem(e, shares, receiver, owner);

    assert chi() == nChi, "chi not brought current";
    assert usdsMock.totalSupply() - u0 == dripDiff(T0, c0, nChi), "yield not minted against pre-op totalSupply";
    assert assets == shares * nChi / RAY_R(), "burned shares not paid their accrual up to now";
}

// ---------------------------------------------------------------------------------------------------------
// chi_cast_lossless
// ---------------------------------------------------------------------------------------------------------

/// @property chi_cast_lossless
rule drip_stored_chi_equals_computed_nchi(env e) {
    require e.block.timestamp > rho(), "premise: the casting branch of drip (SUsds.sol:217-224)";
    mathint expected = simChi(e.block.timestamp);

    uint256 ret = drip(e);

    assert chi() == expected, "uint192 cast of nChi lost bits";
    assert ret == expected, "returned nChi differs from the computed value";
}

/// @property chi_cast_lossless
rule drip_stored_rho_equals_timestamp(env e) {
    require e.block.timestamp > rho(), "premise: the casting branch of drip (SUsds.sol:217-224)";
    // reachable start states only (judge round 1): an uninitialized vault has not hoped the join, so its drip reverts
    requireInvariant inv_uninitialized_or_rates_at_least_ray();
    requireInvariant inv_uninitialized_vault_cannot_drip();

    drip(e);

    assert rho() == e.block.timestamp, "uint64 cast of block.timestamp lost bits";
}

// ---------------------------------------------------------------------------------------------------------
// drip_sets_chi_to_compounded_value
// ---------------------------------------------------------------------------------------------------------

/// @property drip_sets_chi_to_compounded_value
rule drip_compounds_chi_over_elapsed_time(env e) {
    require e.block.timestamp > rho(), "premise: block.timestamp > rho case of the property";
    mathint c0 = chi();
    mathint dt = e.block.timestamp - rho();
    uint256 s = ssr();

    uint256 ret = drip(e);

    assert chi() == rpowG(s, assert_uint256(dt)) * c0 / RAY_R(), "chi not compounded at ssr over block.timestamp - rho";
    assert ret == chi(), "drip must return the stored chi";
}

/// @property drip_sets_chi_to_compounded_value
rule drip_noop_when_rho_is_current(env e) {
    require e.block.timestamp == rho(), "premise: block.timestamp == rho case of the property";
    uint192 c0 = chi();
    storage before = lastStorage;

    uint256 ret = drip(e);

    assert lastStorage == before, "drip with rho current changed storage or balances";
    assert ret == c0, "drip must return the stored chi";
}

// ---------------------------------------------------------------------------------------------------------
// views_match_post_drip_state_without_side_effects
// ---------------------------------------------------------------------------------------------------------

/// @property views_match_post_drip_state_without_side_effects
rule views_never_write_storage(method f, env e, calldataarg args) filtered { f -> f.isView } {
    storage before = lastStorage;
    f(e, args);
    assert lastStorage == before, "a view changed scene storage";
}

/// @property views_match_post_drip_state_without_side_effects
rule convertToAssets_same_before_and_after_drip(env e, env eD, uint256 x) {
    require eD.block.timestamp == e.block.timestamp, "premise: same block";
    require TS_FITS_UINT64(e), "environment: block.timestamp < 2^64 (see TS_FITS_UINT64)";
    uint256 before = convertToAssets(e, x);
    drip(eD);
    assert convertToAssets(e, x) == before;
}

/// @property views_match_post_drip_state_without_side_effects
rule convertToShares_same_before_and_after_drip(env e, env eD, uint256 x) {
    require eD.block.timestamp == e.block.timestamp, "premise: same block";
    require TS_FITS_UINT64(e), "environment: block.timestamp < 2^64 (see TS_FITS_UINT64)";
    uint256 before = convertToShares(e, x);
    drip(eD);
    assert convertToShares(e, x) == before;
}

/// @property views_match_post_drip_state_without_side_effects
rule totalAssets_same_before_and_after_drip(env e, env eD) {
    require eD.block.timestamp == e.block.timestamp, "premise: same block";
    require TS_FITS_UINT64(e), "environment: block.timestamp < 2^64 (see TS_FITS_UINT64)";
    uint256 before = totalAssets(e);
    drip(eD);
    assert totalAssets(e) == before;
}

/// @property views_match_post_drip_state_without_side_effects
rule previewDeposit_same_before_and_after_drip(env e, env eD, uint256 x) {
    require eD.block.timestamp == e.block.timestamp, "premise: same block";
    require TS_FITS_UINT64(e), "environment: block.timestamp < 2^64 (see TS_FITS_UINT64)";
    uint256 before = previewDeposit(e, x);
    drip(eD);
    assert previewDeposit(e, x) == before;
}

/// @property views_match_post_drip_state_without_side_effects
rule previewMint_same_before_and_after_drip(env e, env eD, uint256 x) {
    require eD.block.timestamp == e.block.timestamp, "premise: same block";
    require TS_FITS_UINT64(e), "environment: block.timestamp < 2^64 (see TS_FITS_UINT64)";
    uint256 before = previewMint(e, x);
    drip(eD);
    assert previewMint(e, x) == before;
}

/// @property views_match_post_drip_state_without_side_effects
rule previewWithdraw_same_before_and_after_drip(env e, env eD, uint256 x) {
    require eD.block.timestamp == e.block.timestamp, "premise: same block";
    require TS_FITS_UINT64(e), "environment: block.timestamp < 2^64 (see TS_FITS_UINT64)";
    uint256 before = previewWithdraw(e, x);
    drip(eD);
    assert previewWithdraw(e, x) == before;
}

/// @property views_match_post_drip_state_without_side_effects
rule previewRedeem_same_before_and_after_drip(env e, env eD, uint256 x) {
    require eD.block.timestamp == e.block.timestamp, "premise: same block";
    require TS_FITS_UINT64(e), "environment: block.timestamp < 2^64 (see TS_FITS_UINT64)";
    uint256 before = previewRedeem(e, x);
    drip(eD);
    assert previewRedeem(e, x) == before;
}

/// @property views_match_post_drip_state_without_side_effects
rule maxWithdraw_same_before_and_after_drip(env e, env eD, address o) {
    require eD.block.timestamp == e.block.timestamp, "premise: same block";
    require TS_FITS_UINT64(e), "environment: block.timestamp < 2^64 (see TS_FITS_UINT64)";
    uint256 before = maxWithdraw(e, o);
    drip(eD);
    assert maxWithdraw(e, o) == before;
}

/// @property views_match_post_drip_state_without_side_effects
rule maxRedeem_same_before_and_after_drip(env e, env eD, address o) {
    require eD.block.timestamp == e.block.timestamp, "premise: same block";
    require TS_FITS_UINT64(e), "environment: block.timestamp < 2^64 (see TS_FITS_UINT64)";
    uint256 before = maxRedeem(e, o);
    drip(eD);
    assert maxRedeem(e, o) == before;
}

// ---------------------------------------------------------------------------------------------------------
// drip_locality
// ---------------------------------------------------------------------------------------------------------

/// @property drip_locality
rule drip_changes_only_chi_and_rho(env e, address a, address b) {
    mathint bal = balanceOf(a);
    mathint alw = allowance(a, b);
    mathint non = nonces(a);
    mathint wrd = wards(a);
    mathint ts0 = totalSupply();
    mathint ssr0 = ssr();
    address impl = getImplementation();

    drip(e);

    assert balanceOf(a) == bal, "drip changed a balance";
    assert allowance(a, b) == alw, "drip changed an allowance";
    assert nonces(a) == non, "drip changed a nonce";
    assert wards(a) == wrd, "drip changed a ward";
    assert totalSupply() == ts0, "drip changed totalSupply";
    assert ssr() == ssr0, "drip changed ssr";
    assert getImplementation() == impl, "drip changed the implementation slot";
}

// ---------------------------------------------------------------------------------------------------------
// drip_permissionless_and_caller_independent
// ---------------------------------------------------------------------------------------------------------

/// @property drip_permissionless_and_caller_independent
rule drip_succeeds_for_any_caller_when_setup_and_no_overflow(env e) {
    address vowA = vow();
    mathint T = totalSupply();
    mathint c0 = chi();
    bool elapsed = e.block.timestamp > rho();
    mathint nChi = simChi(e.block.timestamp);
    mathint diff = dripDiff(T, c0, nChi);
    mathint rad = diff * RAY_R();

    require e.msg.value == 0, "premise: drip is not payable; a call carrying value is not a drip call";
    // rates >= RAY (or all zero before initialize) gives nChi >= chi, so diff does not underflow
    requireInvariant inv_uninitialized_or_rates_at_least_ray();
    // premise: "the Vat ward and hope setup is in place" (deployment: vat.rely(sUsds), initialize's
    // vat.hope(usdsJoin), usds.rely(usdsJoin))
    require vatMock.wards(currentContract) == 1, "premise: SUsds is a Vat ward";
    require vatMock.can(currentContract, usdsJoinMock) == 1, "premise: SUsds hoped the join";
    require usdsMock.wards(usdsJoinMock) == 1, "premise: the join is a Usds ward";
    // premise: "nothing overflows" (every checked operation of drip, Vat.suck, UsdsJoin.exit, Vat.move,
    // Usds.mint). Implicit premise: _rpow's internal multiplications do not overflow (the real _rpow reverts
    // on overflow, SUsds.sol:168-176; the rpowG summary never reverts, so here that premise holds by
    // construction and the bounds below are stated over the rpowG value, which equals the real value).
    require elapsed => rpowTimesChi(e.block.timestamp) <= max_uint256, "premise: no overflow";
    require elapsed => T * nChi <= max_uint256, "premise: no overflow";
    require elapsed => rad <= max_uint256, "premise: no overflow";
    require elapsed => vatMock.sin(vowA) + rad <= max_uint256, "premise: no overflow";
    require elapsed => vatMock.dai(currentContract) + rad <= max_uint256, "premise: no overflow";
    require elapsed => vatMock.vice() + rad <= max_uint256, "premise: no overflow";
    require elapsed => vatMock.debt() + rad <= max_uint256, "premise: no overflow";
    require elapsed => vatMock.dai(usdsJoinMock) + rad <= max_uint256, "premise: no overflow";
    require elapsed => usdsMock.totalSupply() + diff <= max_uint256, "premise: no overflow";

    drip@withrevert(e);

    assert !lastReverted, "drip reverted for some caller although setup is in place and nothing overflows";
}

/// @property drip_permissionless_and_caller_independent
rule drip_effects_independent_of_caller(env e1, env e2) {
    require e2.block.timestamp == e1.block.timestamp, "same block, only the caller differs";
    require e2.msg.value == e1.msg.value, "same call value, only the caller differs";
    storage init = lastStorage;

    uint256 r1 = drip@withrevert(e1) at init;
    bool rev1 = lastReverted;
    storage s1 = lastStorage;

    uint256 r2 = drip@withrevert(e2) at init;
    bool rev2 = lastReverted;

    assert rev1 == rev2, "drip success depends on msg.sender";
    assert !rev1 => r1 == r2, "drip return value depends on msg.sender";
    assert !rev1 => lastStorage == s1, "drip effects depend on msg.sender";
}

// ---------------------------------------------------------------------------------------------------------
// holder_receives_accrued_yield_bounded
// ---------------------------------------------------------------------------------------------------------

/// @property holder_receives_accrued_yield_bounded
rule holder_gain_tracks_accumulator_and_redeem_pays(env e1, env eMid, env e2, address holder, address receiver, bool otherDrips) {
    require e1.block.timestamp <= eMid.block.timestamp && eMid.block.timestamp <= e2.block.timestamp, "premise: t1 <= tMid <= t2";
    require receiver != currentContract, "redeem delivers to a receiver other than the vault itself";
    require TS_FITS_UINT64(e2), "environment: block.timestamp < 2^64 (see TS_FITS_UINT64)";
    // ssr >= RAY and chi >= RAY (or uninitialized): the accumulator is a real compounding factor
    requireInvariant inv_uninitialized_or_rates_at_least_ray();
    // Usds balances <= Usds totalSupply: no unchecked wrap in Usds.mint / Usds.transfer
    requireInvariant inv_usds_supply_covers_balances();

    uint256 s = balanceOf(holder);
    mathint c1 = simChi(e1.block.timestamp);   // the accumulator at t1, as drip() would compute it
    uint256 v1 = convertToAssets(e1, s);

    if (otherDrips) {
        drip(eMid);                            // a drip by anyone between t1 and t2
    }

    mathint c2 = simChi(e2.block.timestamp);   // the accumulator at t2 (after the intermediate drip, if any)
    uint256 v2 = convertToAssets(e2, s);

    // gain within the floor rounding of the two conversions (SUsds.sol:341 floors each)
    mathint gainRay = (v2 - v1) * RAY_R();
    mathint exactRay = s * (c2 - c1);
    assert gainRay > exactRay - RAY_R() && gainRay < exactRay + RAY_R(), "gain not within rounding of s*(chi2-chi1)/RAY";

    mathint recBefore = usdsMock.balanceOf(receiver);
    redeem(e2, s, receiver, holder);
    assert usdsMock.balanceOf(receiver) - recBefore >= s * c2 / RAY_R(), "redeem paid less than floor(s*chi(t2)/RAY)";
}

// ---------------------------------------------------------------------------------------------------------
// frequent_drip_compounding_drift_bounded: the minted-USDS clause (judge round 1, change 2)
// ---------------------------------------------------------------------------------------------------------
// The clause relates minted USDS to the chi values the two paths end at; it does not depend on how _rpow
// computes them, so it is checked here under the (deterministic, soundness-checked) rpowG summary, for every
// elapsed time. The chi drift itself (which needs real _rpow values) is in rate-accumulator-rpow.spec.

// drip(t1); drip(t2) versus drip(t2) from the same start. Returns (T, chiSplit, chiSingle, mintedSplit, mintedSingle).
function splitVsSingleMinted(env e1, env e2) returns (mathint, mathint, mathint, mathint, mathint) {
    require e1.block.timestamp > rho(), "premise: t0 = rho < t1";
    require e2.block.timestamp > e1.block.timestamp, "premise: t1 < t2";
    mathint T = totalSupply();
    mathint u0 = usdsMock.totalSupply();
    storage init = lastStorage;

    drip(e1);
    drip(e2);
    mathint chiSplit = chi();
    mathint mintedSplit = usdsMock.totalSupply() - u0;

    drip(e2) at init;
    mathint chiSingle = chi();
    mathint mintedSingle = usdsMock.totalSupply() - u0;
    return (T, chiSplit, chiSingle, mintedSplit, mintedSingle);
}

/// @property frequent_drip_compounding_drift_bounded
rule split_vs_single_drip_minted_telescopes(env e1, env e2) {
    mathint T; mathint chiSplit; mathint chiSingle; mathint mintedSplit; mathint mintedSingle;
    T, chiSplit, chiSingle, mintedSplit, mintedSingle = splitVsSingleMinted(e1, e2);
    // both paths mint floor(T*chiEnd/RAY) - floor(T*chi0/RAY) (SUsds.sol:220 with totalSupply constant)
    assert mintedSplit - mintedSingle == T * chiSplit / RAY_R() - T * chiSingle / RAY_R(),
        "minted totals do not telescope to the end chi values";
}

/// @property frequent_drip_compounding_drift_bounded
rule split_vs_single_drip_minted_bounded_by_chi_drift(env e1, env e2) {
    mathint T; mathint chiSplit; mathint chiSingle; mathint mintedSplit; mathint mintedSingle;
    T, chiSplit, chiSingle, mintedSplit, mintedSingle = splitVsSingleMinted(e1, e2);
    mathint dChi = chiSplit >= chiSingle ? chiSplit - chiSingle : chiSingle - chiSplit;
    mathint dMinted = mintedSplit >= mintedSingle ? mintedSplit - mintedSingle : mintedSingle - mintedSplit;
    // |floor(a) - floor(b)| < |a - b| + 1 with a = T*chiSplit/RAY, b = T*chiSingle/RAY
    assert dMinted * RAY_R() < T * dChi + RAY_R(), "minted USDS differs by more than the rounding of the chi drift";
}
