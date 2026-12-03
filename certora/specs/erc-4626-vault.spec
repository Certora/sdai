import "summaries/SUsds_base_summaries.spec";
import "summaries/SUsds_call_resolution.spec";
import "erc7201.spec";
import "summaries/SUsds_difficulty_summaries.spec";
import "invariants.spec";

// ERC-4626 vault unit of SUsds (src/SUsds.sol).
// Scene: SUsds with sUsds.vat => VatMock, sUsds.usdsJoin => UsdsJoinMock, sUsds.usds => UsdsMock (links in
// summaries/SUsds_call_resolution.spec). The mocks are copies of the real dss Vat (suck/move/hope),
// usds/src/UsdsJoin.sol and usds/src/Usds.sol for every function SUsds reaches (certora/analysis/closure.json),
// so every external call the vault makes runs real code. _rpow is the deterministic ghost rpowG
// (summaries/SUsds_difficulty_summaries.spec): a preview and the drip inside an action in the same block
// read the same rpowG value, exactly as the real pure _rpow does.

// Aliases for hooks (aliases declared in imported files cannot be used inside hooks of this file).
using SUsds as sUsdsH;
using UsdsMock as usdsH;

methods {
    // SUsds storage getters (no env dependence)
    function totalSupply() external returns (uint256) envfree;
    function balanceOf(address) external returns (uint256) envfree;
    function allowance(address, address) external returns (uint256) envfree;
    function nonces(address) external returns (uint256) envfree;
    function wards(address) external returns (uint256) envfree;
    function chi() external returns (uint192) envfree;
    function rho() external returns (uint64) envfree;
    function ssr() external returns (uint256) envfree;
    function vow() external returns (address) envfree;
    function maxDeposit(address) external returns (uint256) envfree;
    function maxMint(address) external returns (uint256) envfree;
    function maxRedeem(address) external returns (uint256) envfree;

    // ERC-1271 signer model (same model as certora/specs/share-token-erc-20-and-permit.spec). The only call site is
    // the low-level `signer.staticcall(abi.encodeCall(IERC1271.isValidSignature, (digest, signature)))` in
    // SUsds._isValidSignature (SUsds.sol:430), whose target is the permit owner (any address), so it is unresolved.
    // The model may revert or return an arbitrary 32-byte word for any input, changes no state (STATICCALL,
    // EIP-214), and is deterministic per (signer, digest, signature) -- as any contract's view function in a fixed
    // state, which a USDS donation to the vault does not change. Return data of length != 32 is not modelled.
    function _.isValidSignature(bytes32 h, bytes signature) external => erc1271Model(calledContract, h, signature) expect bytes32;

    // USDS token (real Usds logic in UsdsMock)
    function UsdsMock.balanceOf(address) external returns (uint256) envfree;
    function UsdsMock.allowance(address, address) external returns (uint256) envfree;
    function UsdsMock.totalSupply() external returns (uint256) envfree;
    function UsdsMock.wards(address) external returns (uint256) envfree;

    // Vat (real dss vat.sol semantics in VatMock)
    function VatMock.wards(address) external returns (uint256) envfree;
    function VatMock.can(address, address) external returns (uint256) envfree;
    function VatMock.dai(address) external returns (uint256) envfree;
    function VatMock.sin(address) external returns (uint256) envfree;
    function VatMock.vice() external returns (uint256) envfree;
    function VatMock.debt() external returns (uint256) envfree;
}

// ---------------------------------------------------------------------------------------------------
// Helpers: the accumulator exactly as SUsds computes it (SUsds.sol:214-229, 335, 340, 367, 386)
// ---------------------------------------------------------------------------------------------------

definition MAXU() returns mathint = max_uint256;

// elapsed time since rho, 0 when the block is not after rho
function dtOf(env e) returns uint256 {
    mathint d = e.block.timestamp > rho() ? e.block.timestamp - rho() : 0;
    return assert_uint256(d);
}

// chi as of now: what drip() returns and what every preview uses (SUsds.sol:218, 226, 335)
function effChi(env e) returns mathint {
    mathint c = chi();
    if (e.block.timestamp > rho()) {
        c = (rpowG(ssr(), dtOf(e)) * chi()) / RAY_R();
    }
    return c;
}

// the USDS amount drip() mints to the vault now (SUsds.sol:220)
function diffOf(env e) returns mathint {
    mathint d = 0;
    if (e.block.timestamp > rho()) {
        d = totalSupply() * effChi(e) / RAY_R() - totalSupply() * chi() / RAY_R();
    }
    return d;
}

// drip's and the conversions' uint256 products do not overflow (SUsds.sol:218, 220, 341, 404): rpowG*chi and
// totalSupply*chi (every holder's shares*chi is at most that). The rpowG summary never reverts, so a rule
// that claims a call does NOT revert states this explicitly (see commentary: arithmetic premise).
// The third clause covers _rpow's own checked intermediates (SUsds.sol:166-179). Let R be the exact result
// and x = ssr >= RAY (ssr_never_below_ray). Every multiply step keeps z non-decreasing and the top bit
// multiplies by the largest square x_top, so x_k <= x_top <= R. Hence every `xx + half` is at most
// x_{k+1}*RAY + RAY - 1 <= R*RAY + RAY - 1, and every `zx + half` is at most R*RAY + RAY - 1. With
// R*RAY + RAY - 1 <= 2^256-1 none of _rpow's overflow checks fires, so the non-reverting summary is exact here.
function dripFits(env e) returns bool {
    return totalSupply() * effChi(e) <= MAXU() &&
        (e.block.timestamp <= rho() ||
            (rpowG(ssr(), dtOf(e)) * chi() <= MAXU() && rpowG(ssr(), dtOf(e)) * RAY_R() + RAY_R() - 1 <= MAXU()));
}

// _rpow's own overflow checks (see dripFits) do not fire. The rpowG summary never reverts, so the strict
// liveness companions keep only this fact about _rpow (the real code reverts otherwise, which the summary
// cannot show); every other overflow of SUsds's checked arithmetic is left to the code.
function rpowFits(env e) returns bool {
    return e.block.timestamp <= rho() || rpowG(ssr(), dtOf(e)) * RAY_R() + RAY_R() - 1 <= MAXU();
}

// Every success condition of the calls drip() makes when block.timestamp > rho, read from the real code:
//  vat.suck(vow, vault, diff*RAY)   (dss vat.sol suck): auth (wards[vault] == 1); sin[vow], dai[vault], vice,
//                                    debt + rad must not overflow; diff*RAY itself is a checked product in SUsds.
//  usdsJoin.exit(vault, diff)      (usds/src/UsdsJoin.sol exit): vat.move(vault, join, RAY*diff) needs
//                                    wish(vault, join) i.e. can[vault][join] == 1 (vault != join) and
//                                    dai[join] + rad must not overflow (dai[vault] covers rad right after suck);
//                                    usds.mint(vault, diff) (usds/src/Usds.sol mint) needs wards[join] == 1,
//                                    vault != 0 and vault != usds (distinct scene contracts), totalSupply + diff no overflow.
// Used only as the premise "the Vat and UsdsJoin do not revert" of the properties that state it.
function vatJoinWontRevert(env e) returns bool {
    mathint d = diffOf(e);
    mathint rad = d * RAY_R();
    return e.block.timestamp <= rho() || (
        rad <= MAXU() &&
        vatMock.wards(sUsds) == 1 &&
        vatMock.sin(vow()) + rad <= MAXU() &&
        vatMock.dai(sUsds) + rad <= MAXU() &&
        vatMock.vice() + rad <= MAXU() &&
        vatMock.debt() + rad <= MAXU() &&
        vatMock.can(sUsds, usdsJoinMock) == 1 &&
        vatMock.dai(usdsJoinMock) + rad <= MAXU() &&
        usdsMock.wards(usdsJoinMock) == 1 &&
        usdsMock.totalSupply() + d <= MAXU()
    );
}

ghost erc1271Reverts(address, bytes32, bytes32) returns bool;
ghost erc1271Word(address, bytes32, bytes32) returns bytes32;

function erc1271Model(address signer, bytes32 h, bytes signature) returns bytes32 {
    bytes32 k = keccak256(signature);
    if (erc1271Reverts(signer, h, k)) {
        revert("ERC-1271 signer reverted");
    }
    return erc1271Word(signer, h, k);
}

// The ecrecover precompile is at address 0x01; Vat/UsdsJoin/USDS are deployed contracts, never there.
definition depsNotAtPrecompile() returns bool =
    vatMock != 0x0000000000000000000000000000000000000001 && usdsJoinMock != 0x0000000000000000000000000000000000000001
    && usdsMock != 0x0000000000000000000000000000000000000001;

// the accumulator has not been dripped in this block
definition e_noDrip(env e) returns bool = e.block.timestamp > rho();

// Usds.transfer/transferFrom/mint reject address(0) and the token itself (usds/src/Usds.sol).
definition validUsdsRecipient(address r) returns bool = r != 0 && r != usdsMock;

// Environment facts used by many rules.
//  - rho is only ever written as block.timestamp (SUsds.sol:125, 224) and block timestamps never decrease,
//    so every later call runs at a timestamp >= rho.
//  - SUsds never calls its own external functions (no `this.` call, no callback path from Usds/UsdsJoin/Vat),
//    so the vault itself is never msg.sender of a vault entry point.
function envFacts(env e) {
    require e.block.timestamp >= rho(), "time is monotonic and rho is only set to block.timestamp (SUsds.sol:125,224)";
    require e.msg.sender != sUsds, "SUsds never calls its own external functions";
    require e.msg.value == 0, "every SUsds entry point is non-payable";
    require e.block.timestamp > 0, "no transaction executes at unix time 0";
    require e.block.timestamp <= max_uint64, "SUsds stores rho as uint64(block.timestamp) (SUsds.sol:125,224); timestamps fit until year 5.8e11";
    return;
}


// ---------------------------------------------------------------------------------------------------
// Structural facts: invariants of certora/specs/invariants.spec (invariants unit).
// ---------------------------------------------------------------------------------------------------

// Vault solvency in its stored-chi form, the statement of invariants.spec:vault_usds_covers_all_shares:
// usds.balanceOf(vault) >= floor(totalSupply * chi / RAY).
definition solvent() returns bool = usdsMock.balanceOf(sUsds) >= totalSupply() * chi() / RAY_R();

function structural() {
    requireInvariant inv_uninitialized_or_rates_at_least_ray();
    requireInvariant ssr_never_below_ray();
    requireInvariant inv_no_shares_at_zero_or_vault();
    requireInvariant inv_uninitialized_vault_cannot_drip();
    requireInvariant inv_usds_supply_covers_balances();
    return;
}

function solvency(address a, address b) {
    requireInvariant vault_usds_covers_all_shares();
    requireInvariant total_supply_equals_sum_of_balances();
    // Consequence of total_supply_equals_sum_of_balances (totalSupply == usum of all balances, and a usum is
    // at least the sum of any finite subset of its entries); stated explicitly for the solver.
    require a == b ? balanceOf(a) <= totalSupply() : balanceOf(a) + balanceOf(b) <= totalSupply(), "implied by total_supply_equals_sum_of_balances";
    return;
}

// Premise of the liveness rules ("the owner can successfully exit"): the vault is initialized. On an
// uninitialized proxy (chi == 0) drip() always reverts (invariants.spec:inv_uninitialized_vault_cannot_drip:
// rho == 0 and the vault never hoped UsdsJoin, so usdsJoin.exit's vat.move fails), so no liveness is claimed there.
function initialized() {
    require chi() >= RAY_R(), "premise: initialized vault";
    return;
}

// ---------------------------------------------------------------------------------------------------
// Dispatch helpers for overloads
// ---------------------------------------------------------------------------------------------------

function depositAny(env e, bool withRef, uint256 assets, address receiver, uint16 ref) returns uint256 {
    uint256 shares;
    if (withRef) {
        shares = deposit(e, assets, receiver, ref);
    } else {
        shares = deposit(e, assets, receiver);
    }
    return shares;
}

function mintAny(env e, bool withRef, uint256 shares, address receiver, uint16 ref) returns uint256 {
    uint256 assets;
    if (withRef) {
        assets = mint(e, shares, receiver, ref);
    } else {
        assets = mint(e, shares, receiver);
    }
    return assets;
}

// isWithdraw ? withdraw(amount, receiver, owner) returning shares burned : redeem(amount, receiver, owner) returning assets sent
function exitAny(env e, bool isWithdraw, uint256 amount, address receiver, address owner) returns uint256 {
    uint256 out;
    if (isWithdraw) {
        out = withdraw(e, amount, receiver, owner);
    } else {
        out = redeem(e, amount, receiver, owner);
    }
    return out;
}

// ---------------------------------------------------------------------------------------------------
// Hooks: external calls made while a vault entry point runs (guideline 24/26)
// ---------------------------------------------------------------------------------------------------

ghost bool callbackIntoVault;          // a contract other than the vault called (CALL or STATICCALL) into the vault
ghost mathint vaultUsdsCalls;          // number of calls the vault made to the USDS token
ghost mathint chiAtUsdsCall;           // vault state seen at the (last) vault -> USDS call
ghost mathint rhoAtUsdsCall;
ghost mathint supplyAtUsdsCall;
ghost address watched;
ghost mathint watchedSharesAtUsdsCall;

hook CALL(uint g, address addr, uint value, uint argsOffset, uint argsLength, uint retOffset, uint retLength) uint rc {
    if (addr == sUsdsH && executingContract != sUsdsH) {
        callbackIntoVault = true;
    }
    if (executingContract == sUsdsH && addr == usdsH) {
        vaultUsdsCalls = vaultUsdsCalls + 1;
        chiAtUsdsCall = sUsdsH.chi;
        rhoAtUsdsCall = sUsdsH.rho;
        supplyAtUsdsCall = sUsdsH.totalSupply;
        watchedSharesAtUsdsCall = sUsdsH.balanceOf[watched];
    }
}

hook STATICCALL(uint g, address addr, uint argsOffset, uint argsLength, uint retOffset, uint retLength) uint rc {
    if (addr == sUsdsH && executingContract != sUsdsH) {
        callbackIntoVault = true;
    }
}

// ===================================================================================================
// zero_yield_exit_not_blocked_by_vat_auth
// ===================================================================================================

// A holder exits its whole balance in a block after rho while drip would mint diff == 0. The vault's
// Vat ward status is left free (the property: "must succeed even if the vault is not a Vat ward").
// Every other success condition of the exit is a premise kept from the real code.
function zeroYieldExitPremises(env e, address receiver, address owner) {
    envFacts(e);
    structural();
    initialized();
    solvency(owner, owner);
    require e.msg.sender == owner, "the holder exits its own balance";
    require e.block.timestamp > rho(), "premise: a block after rho";
    require diffOf(e) == 0, "premise: drip would mint diff == 0";
    require dripFits(e), "premise: drip's own products fit in uint256 (rpowG summary does not model _rpow overflow)";
    require validUsdsRecipient(receiver), "premise: valid receiver (Usds.transfer rejects 0 and the token)";
    // Kept success conditions of usdsJoin.exit(vault, 0): the vault hoped the join in initialize (SUsds.sol:127)
    // and only the vault itself could nope it (vat.nope acts on can[msg.sender]); UsdsJoin is a Usds ward by
    // deployment (it mints for every exit). The zero-amount arithmetic of suck/move/mint cannot overflow.
    require vatMock.can(sUsds, usdsJoinMock) == 1, "hope granted in initialize, never revoked by the vault";
    require usdsMock.wards(usdsJoinMock) == 1, "UsdsJoin is a ward of Usds (deployment fact, required for every exit)";
    return;
}

/// @property zero_yield_exit_not_blocked_by_vat_auth
rule zeroYieldRedeemNotBlockedByVatAuth(env e, address receiver, address owner) {
    zeroYieldExitPremises(e, receiver, owner);
    uint256 shares = balanceOf(owner);
    redeem@withrevert(e, shares, receiver, owner);
    assert !lastReverted, "a full redeem with diff == 0 must not revert, whether or not the vault is a Vat ward";
}

/// @property zero_yield_exit_not_blocked_by_vat_auth
rule zeroYieldWithdrawNotBlockedByVatAuth(env e, address receiver, address owner) {
    zeroYieldExitPremises(e, receiver, owner);
    uint256 assets = maxWithdraw(e, owner);
    withdraw@withrevert(e, assets, receiver, owner);
    assert !lastReverted, "a full withdraw with diff == 0 must not revert, whether or not the vault is a Vat ward";
}

// ===================================================================================================
// initial_exchange_rate_one_to_one
// ===================================================================================================

/// @property initial_exchange_rate_one_to_one
rule initialRateOneToOne(env e, uint256 a, uint256 s, address receiver) {
    envFacts(e);
    require effChi(e) == RAY_R(), "premise: chi == RAY (the accumulator as of this block)";
    uint256 toShares = convertToShares(e, a);
    uint256 toAssets = convertToAssets(e, s);
    uint256 minted = deposit(e, a, receiver);
    assert toShares == a, "convertToShares(a) == a at chi == RAY";
    assert toAssets == s, "convertToAssets(s) == s at chi == RAY";
    assert minted == a, "deposit(a) mints exactly a shares at chi == RAY";
}

// First depositor: with totalSupply == 0 and chi == RAY, an attacker who enters first and donates USDS to the
// vault does not change what the next depositor gets, and the victim gets back exactly what it paid.
/// @property initial_exchange_rate_one_to_one
rule firstDepositorCannotInflate(env eA, env eV, uint256 x, uint256 d, uint256 a, address victimReceiver) {
    envFacts(eA);
    envFacts(eV);
    require eA.block.timestamp == eV.block.timestamp, "same block";
    require totalSupply() == 0, "premise: empty vault";
    require effChi(eA) == RAY_R(), "premise: chi == RAY";
    address attacker = eA.msg.sender;
    require eV.msg.sender != attacker, "distinct victim";
    deposit(eA, x, attacker);
    usdsMock.transfer(eA, sUsds, d);                 // donation
    uint256 shares = deposit(eV, a, victimReceiver);
    assert shares == a, "the victim's shares are not diluted by the first deposit or the donation";
    env eR;
    require eR.block.timestamp == eV.block.timestamp && eR.msg.sender == victimReceiver;
    uint256 back = redeem(eR, shares, eV.msg.sender, victimReceiver);
    assert back == a, "no rounding gain or loss at chi == RAY";
}

// ===================================================================================================
// donation_does_not_move_price
// ===================================================================================================

/// @property donation_does_not_move_price
rule donationDoesNotChangeViews(env e, env eD, uint256 a, uint256 s, address u, uint256 d) {
    structural();
    require eD.msg.sender != sUsds, "donor is an outside account";
    uint256 cts = convertToShares(e, a);
    uint256 cta = convertToAssets(e, s);
    uint256 ta  = totalAssets(e);
    uint256 pd  = previewDeposit(e, a);
    uint256 pm  = previewMint(e, s);
    uint256 pw  = previewWithdraw(e, a);
    uint256 pr  = previewRedeem(e, s);
    uint256 mw  = maxWithdraw(e, u);
    uint256 mr  = maxRedeem(u);
    usdsMock.transfer(eD, sUsds, d);
    assert convertToShares(e, a) == cts && convertToAssets(e, s) == cta && totalAssets(e) == ta, "conversions unchanged by a donation";
    assert previewDeposit(e, a) == pd && previewMint(e, s) == pm && previewWithdraw(e, a) == pw && previewRedeem(e, s) == pr, "previews unchanged by a donation";
    assert maxWithdraw(e, u) == mw && maxRedeem(u) == mr, "max views unchanged by a donation";
}

// Any vault entry point run after a donation: if it succeeded without the donation it still succeeds, and it
// leaves the vault's storage (shares minted/burned, chi, rho, allowances) exactly as without the donation.
// permit is included: its ERC-1271 staticcall is the deterministic signer model erc1271Model (methods block).
/// @property donation_does_not_move_price
rule donationDoesNotChangeEntryPoints(env e, env eD, method f, calldataarg args, uint256 d) {
    envFacts(e);
    structural();
    solvency(e.msg.sender, e.msg.sender);
    require depsNotAtPrecompile(), "Vat/UsdsJoin/USDS are deployed contracts, not the ecrecover precompile (0x01)";
    address donor = eD.msg.sender;
    require donor != sUsds, "donor is an outside account";
    require donor != e.msg.sender, "the donor's own later calls may fail for lack of the USDS it gave away; that is not the vault's price";
    storage init = lastStorage;
    f@withrevert(e, args);
    bool revertedWithout = lastReverted;
    storage postWithout = lastStorage;
    usdsMock.transfer(eD, sUsds, d) at init;
    f@withrevert(e, args);
    bool revertedWith = lastReverted;
    assert !revertedWithout => !revertedWith, "a donation never makes a vault entry point revert";
    assert (!revertedWithout && !revertedWith) => lastStorage[sUsds] == postWithout[sUsds], "a donation never changes what a vault entry point does to the vault's state";
}

// The other direction of "does not change branch", split from donationDoesNotChangeEntryPoints (scope reduction after
// TIMEOUTs of the combined rule on withdraw in runs 7 and 8): on a solvent vault a donation never turns a reverting
// entry point into a succeeding one.
/// @property donation_does_not_move_price
rule donationDoesNotUnblockEntryPoints(env e, env eD, method f, calldataarg args, uint256 d) {
    envFacts(e);
    structural();
    solvency(e.msg.sender, e.msg.sender);
    require depsNotAtPrecompile(), "Vat/UsdsJoin/USDS are deployed contracts, not the ecrecover precompile (0x01)";
    address donor = eD.msg.sender;
    require donor != sUsds, "donor is an outside account";
    require donor != e.msg.sender, "the donor's own later calls may fail for lack of the USDS it gave away; that is not the vault's price";
    storage init = lastStorage;
    f@withrevert(e, args);
    bool revertedWithout = lastReverted;
    usdsMock.transfer(eD, sUsds, d) at init;
    f@withrevert(e, args);
    bool revertedWith = lastReverted;
    assert revertedWithout => revertedWith, "a donation never makes a reverting vault entry point succeed";
}

// ===================================================================================================
// exits_not_blocked_by_vat_failure
// ===================================================================================================

function vatFailureExitPremises(env e, address receiver, address owner) {
    envFacts(e);
    structural();
    initialized();
    solvency(owner, owner);
    require e.msg.sender == owner, "the owner exits";
    require usdsMock.balanceOf(sUsds) >= balanceOf(owner) * chi() / RAY_R(), "premise: the vault's USDS covers convertToAssets(balanceOf[owner]) at the stored chi";
    require dripFits(e), "drip's own products fit in uint256 (rpowG summary does not model _rpow overflow)";
    require validUsdsRecipient(receiver), "valid receiver (Usds.transfer rejects 0 and the token)";
    return;
}

/// @property exits_not_blocked_by_vat_failure
rule redeemNotBlockedByVatFailure(env e, address receiver, address owner) {
    vatFailureExitPremises(e, receiver, owner);
    redeem@withrevert(e, balanceOf(owner), receiver, owner);
    assert !lastReverted, "the owner's full redeem must not be blocked by a Vat/UsdsJoin revert";
}

/// @property exits_not_blocked_by_vat_failure
rule withdrawNotBlockedByVatFailure(env e, address receiver, address owner) {
    vatFailureExitPremises(e, receiver, owner);
    mathint covered = balanceOf(owner) * chi() / RAY_R();
    withdraw@withrevert(e, assert_uint256(covered), receiver, owner);
    assert !lastReverted, "the owner's withdraw of its covered assets must not be blocked by a Vat/UsdsJoin revert";
}

// ===================================================================================================
// all_holders_exit_in_any_order
// ===================================================================================================

// Induction step: from any state (with the structural invariants), any holder's full redeem at any later
// timestamp succeeds while the Vat and UsdsJoin do not revert, and the vault stays solvent afterwards
// (so the next holder's step applies again, in any order).
/// @property all_holders_exit_in_any_order
rule holderFullRedeemSucceeds(env e, address h, address receiver) {
    envFacts(e);
    structural();
    initialized();
    solvency(h, h);
    require e.msg.sender == h;
    require vatJoinWontRevert(e), "premise: the Vat and UsdsJoin do not revert";
    require dripFits(e), "drip's own products fit in uint256 (rpowG summary does not model _rpow overflow)";
    require validUsdsRecipient(receiver), "valid receiver (Usds.transfer rejects 0 and the token)";
    redeem@withrevert(e, balanceOf(h), receiver, h);
    assert !lastReverted, "every holder's full redeem succeeds";
    assert solvent(), "the vault stays solvent for the remaining holders";
}

// Strict companion of holderFullRedeemSucceeds: no premise on drip's/conversion's uint256 products. Expected to
// fail if SUsds's own checked products (totalSupply*nChi, rpow*chi, shares*chi) can overflow in a reachable state:
// every exit then reverts, permanently.
/// @property all_holders_exit_in_any_order
rule holderFullRedeemSucceedsStrict(env e, address h, address receiver) {
    envFacts(e);
    structural();
    initialized();
    solvency(h, h);
    require e.msg.sender == h;
    require vatJoinWontRevert(e), "premise: the Vat and UsdsJoin do not revert";
    require rpowFits(e), "the rpowG summary cannot revert; keep _rpow's own overflow checks out (see rpowFits)";
    require validUsdsRecipient(receiver), "valid receiver (Usds.transfer rejects 0 and the token)";
    redeem@withrevert(e, balanceOf(h), receiver, h);
    assert !lastReverted, "every holder's full redeem succeeds";
    assert solvent(), "the vault stays solvent for the remaining holders";
}

// Concrete two-holder sequence: h1 then h2 (h1, h2 arbitrary, so both orders), at later timestamps.
/// @property all_holders_exit_in_any_order
rule twoHoldersExitInAnyOrder(env e1, env e2, address h1, address h2, address r1, address r2) {
    envFacts(e1);
    envFacts(e2);
    structural();
    initialized();
    solvency(h1, h2);
    require h1 != h2;
    require e1.msg.sender == h1 && e2.msg.sender == h2;
    require e2.block.timestamp >= e1.block.timestamp, "h2 exits at a later time";
    require totalSupply() == balanceOf(h1) + balanceOf(h2), "premise: h1 and h2 are all the holders";
    require validUsdsRecipient(r1) && validUsdsRecipient(r2), "valid receivers (Usds.transfer rejects 0 and the token)";
    require vatJoinWontRevert(e1) && dripFits(e1), "premise: the Vat and UsdsJoin do not revert; drip's products fit";
    redeem@withrevert(e1, balanceOf(h1), r1, h1);
    assert !lastReverted, "first holder's exit succeeds";
    require vatJoinWontRevert(e2) && dripFits(e2), "premise: the Vat and UsdsJoin do not revert; drip's products fit";
    redeem@withrevert(e2, balanceOf(h2), r2, h2);
    assert !lastReverted, "second holder's exit succeeds";
    assert totalSupply() == 0, "every share is redeemed";
}

// ===================================================================================================
// split_operations_no_gain
// ===================================================================================================

/// @property split_operations_no_gain
rule splitDepositNoGain(env e, uint256 a1, uint256 a2, address r) {
    envFacts(e);
    structural();
    storage init = lastStorage;
    uint256 s1 = deposit(e, a1, r);
    uint256 s2 = deposit(e, a2, r);
    uint256 s = deposit(e, assert_uint256(a1 + a2), r) at init;
    assert s1 + s2 <= s, "two deposits never yield more shares than one";
}

/// @property split_operations_no_gain
rule splitRedeemNoGain(env e, uint256 s1, uint256 s2, address r, address o) {
    envFacts(e);
    structural();
    storage init = lastStorage;
    uint256 a1 = redeem(e, s1, r, o);
    uint256 a2 = redeem(e, s2, r, o);
    uint256 a = redeem(e, assert_uint256(s1 + s2), r, o) at init;
    assert a1 + a2 <= a, "two redeems never yield more assets than one";
}

/// @property split_operations_no_gain
rule splitMintNoCheaper(env e, uint256 s1, uint256 s2, address r) {
    envFacts(e);
    structural();
    storage init = lastStorage;
    uint256 a1 = mint(e, s1, r);
    uint256 a2 = mint(e, s2, r);
    uint256 a = mint(e, assert_uint256(s1 + s2), r) at init;
    assert a1 + a2 >= a, "two mints never cost less than one";
}

/// @property split_operations_no_gain
rule splitWithdrawNoCheaper(env e, uint256 a1, uint256 a2, address r, address o) {
    envFacts(e);
    structural();
    storage init = lastStorage;
    uint256 s1 = withdraw(e, a1, r, o);
    uint256 s2 = withdraw(e, a2, r, o);
    uint256 s = withdraw(e, assert_uint256(a1 + a2), r, o) at init;
    assert s1 + s2 >= s, "two withdrawals never burn fewer shares than one";
}

// ===================================================================================================
// exit_not_blockable_by_third_party
// ===================================================================================================

// Induction step over one untrusted action in the same block; any sequence follows by repeating it.
// Excluded from the parametric step:
//  - rely/deny/file: `auth` (SUsds.sol:103-106) makes them revert for the untrusted (non-ward) caller, and governance
//    actions are excluded by the property; initialize: `initializer` reverts on an initialized vault (premise
//    chi >= RAY implies the Initializable flag != 0 by invariants.spec:inv_init_flag_zero_means_uninitialized).
//  - withdraw and redeem: checked separately in exitNotBlockableByThirdPartyWithdraw / ...Redeem (same statement,
//    explicit arguments; the parametric instances timed out and the dedicated rules run with -splitParallel).
definition isGovernanceOrInit(method f) returns bool =
    f.selector == sig:rely(address).selector || f.selector == sig:deny(address).selector ||
    f.selector == sig:file(bytes32, uint256).selector || f.selector == sig:initialize().selector;

/// @property exit_not_blockable_by_third_party
rule exitNotBlockableByThirdParty(env eO, env eA, method f, calldataarg args, uint256 s, address r)
    filtered { f -> !isGovernanceOrInit(f) && f.selector != sig:withdraw(uint256, address, address).selector
                 && f.selector != sig:redeem(uint256, address, address).selector }
{
    address O = eO.msg.sender;
    address A = eA.msg.sender;
    envFacts(eO);
    envFacts(eA);
    structural();
    initialized();
    solvency(O, A);
    require eA.block.timestamp == eO.block.timestamp, "same block";
    require A != O, "a third party";
    require wards(A) == 0, "untrusted: not a governance ward";
    require allowance(O, A) == 0, "untrusted: acts on its own shares only (holds no allowance from O)";
    require A != usdsJoinMock && A != vatMock && A != usdsMock, "a user account, not a system contract";
    storage init = lastStorage;
    mathint chiNowS = effChi(eO);
    mathint supplyS = totalSupply();
    redeem@withrevert(eO, s, r, O);
    require !lastReverted, "premise: O can redeem(s, r, O) in S";
    f(eA, args) at init;
    require vatJoinWontRevert(eO), "only a Vat/UsdsJoin failure may block O";
    // Lemmas (checked here, then available to the solver for the final assert): in the same block the step does
    // not change the accumulator as of now, and a step that did not drip did not change totalSupply.
    assert effChi(eO) == chiNowS, "lemma: same-block accumulator unchanged by the step";
    assert e_noDrip(eO) => totalSupply() == supplyS, "lemma: without a drip the step does not change totalSupply";
    redeem@withrevert(eO, s, r, O);
    assert !lastReverted, "an untrusted user's action cannot block O's redeem";
}

/// @property exit_not_blockable_by_third_party
rule exitNotBlockableByThirdPartyWithdraw(env eO, env eA, uint256 s, address r, uint256 aA, address rA, address oA) {
    address O = eO.msg.sender;
    address A = eA.msg.sender;
    envFacts(eO);
    envFacts(eA);
    structural();
    initialized();
    solvency(O, oA);
    require eA.block.timestamp == eO.block.timestamp, "same block";
    require A != O && oA != O, "a third party exiting shares that are not O's";
    require allowance(O, A) == 0, "untrusted: holds no allowance from O";
    require A != usdsJoinMock && A != vatMock && A != usdsMock, "a user account, not a system contract";
    storage init = lastStorage;
    mathint chiNowS = effChi(eO);
    mathint supplyS = totalSupply();
    redeem@withrevert(eO, s, r, O);
    require !lastReverted, "premise: O can redeem(s, r, O) in S";
    withdraw(eA, aA, rA, oA) at init;
    require vatJoinWontRevert(eO), "only a Vat/UsdsJoin failure may block O";
    // Lemmas (checked here, then available to the solver for the final assert): in the same block the step does
    // not change the accumulator as of now, and a step that did not drip did not change totalSupply.
    assert effChi(eO) == chiNowS, "lemma: same-block accumulator unchanged by the step";
    assert e_noDrip(eO) => totalSupply() == supplyS, "lemma: without a drip the step does not change totalSupply";
    redeem@withrevert(eO, s, r, O);
    assert !lastReverted, "an untrusted user's withdraw cannot block O's redeem";
}

/// @property exit_not_blockable_by_third_party
rule exitNotBlockableByThirdPartyRedeem(env eO, env eA, uint256 s, address r, uint256 sA, address rA, address oA) {
    address O = eO.msg.sender;
    address A = eA.msg.sender;
    envFacts(eO);
    envFacts(eA);
    structural();
    initialized();
    solvency(O, oA);
    require eA.block.timestamp == eO.block.timestamp, "same block";
    require A != O && oA != O, "a third party exiting shares that are not O's";
    require allowance(O, A) == 0, "untrusted: holds no allowance from O";
    require A != usdsJoinMock && A != vatMock && A != usdsMock, "a user account, not a system contract";
    storage init = lastStorage;
    mathint chiNowS = effChi(eO);
    mathint supplyS = totalSupply();
    redeem@withrevert(eO, s, r, O);
    require !lastReverted, "premise: O can redeem(s, r, O) in S";
    redeem(eA, sA, rA, oA) at init;
    require vatJoinWontRevert(eO), "only a Vat/UsdsJoin failure may block O";
    // Lemmas (checked here, then available to the solver for the final assert): in the same block the step does
    // not change the accumulator as of now, and a step that did not drip did not change totalSupply.
    assert effChi(eO) == chiNowS, "lemma: same-block accumulator unchanged by the step";
    assert e_noDrip(eO) => totalSupply() == supplyS, "lemma: without a drip the step does not change totalSupply";
    redeem@withrevert(eO, s, r, O);
    assert !lastReverted, "an untrusted user's redeem cannot block O's redeem";
}

// Narrower companion of exitNotBlockableByThirdPartyWithdraw, which TIMEOUTs (prover limitation, runs 2, 5, 6):
// the same statement plus the arithmetic premise dripFits after the step. VERIFIED in rounds 1 (runs 3, 4).
/// @property exit_not_blockable_by_third_party
rule exitNotBlockableByThirdPartyWithdrawBounded(env eO, env eA, uint256 s, address r, uint256 aA, address rA, address oA) {
    address O = eO.msg.sender;
    address A = eA.msg.sender;
    envFacts(eO);
    envFacts(eA);
    structural();
    initialized();
    solvency(O, oA);
    require eA.block.timestamp == eO.block.timestamp, "same block";
    require A != O && oA != O, "a third party exiting shares that are not O's";
    require allowance(O, A) == 0, "untrusted: holds no allowance from O";
    require A != usdsJoinMock && A != vatMock && A != usdsMock, "a user account, not a system contract";
    storage init = lastStorage;
    redeem@withrevert(eO, s, r, O);
    require !lastReverted, "premise: O can redeem(s, r, O) in S";
    withdraw(eA, aA, rA, oA) at init;
    require vatJoinWontRevert(eO), "only a Vat/UsdsJoin failure may block O";
    require dripFits(eO), "NARROWER: drip/conversion products fit in uint256 after the step (see commentary)";
    redeem@withrevert(eO, s, r, O);
    assert !lastReverted, "an untrusted user's withdraw cannot block O's redeem";
}

// Narrower companion of exitNotBlockableByThirdPartyRedeem, which TIMEOUTs (prover limitation, runs 5, 7, 8 as a parametric instance, 9):
// the same statement plus the arithmetic premise dripFits after the step. Same formulation as exitNotBlockableByThirdPartyWithdrawBounded.
/// @property exit_not_blockable_by_third_party
rule exitNotBlockableByThirdPartyRedeemBounded(env eO, env eA, uint256 s, address r, uint256 sA, address rA, address oA) {
    address O = eO.msg.sender;
    address A = eA.msg.sender;
    envFacts(eO);
    envFacts(eA);
    structural();
    initialized();
    solvency(O, oA);
    require eA.block.timestamp == eO.block.timestamp, "same block";
    require A != O && oA != O, "a third party exiting shares that are not O's";
    require allowance(O, A) == 0, "untrusted: holds no allowance from O";
    require A != usdsJoinMock && A != vatMock && A != usdsMock, "a user account, not a system contract";
    storage init = lastStorage;
    redeem@withrevert(eO, s, r, O);
    require !lastReverted, "premise: O can redeem(s, r, O) in S";
    redeem(eA, sA, rA, oA) at init;
    require vatJoinWontRevert(eO), "only a Vat/UsdsJoin failure may block O";
    require dripFits(eO), "NARROWER: drip/conversion products fit in uint256 after the step (see commentary)";
    redeem@withrevert(eO, s, r, O);
    assert !lastReverted, "an untrusted user's redeem cannot block O's redeem";
}

/// @property exit_not_blockable_by_third_party
rule exitNotBlockableByDonation(env eO, env eA, uint256 d, uint256 s, address r) {
    structural();
    address O = eO.msg.sender;
    envFacts(eO);
    require eA.msg.sender != sUsds;
    storage init = lastStorage;
    redeem@withrevert(eO, s, r, O);
    require !lastReverted, "premise: O can redeem(s, r, O) in S";
    usdsMock.transfer(eA, sUsds, d) at init;
    redeem@withrevert(eO, s, r, O);
    assert !lastReverted, "a USDS donation cannot block O's redeem";
}

// ===================================================================================================
// cross_path_equivalence
// ===================================================================================================

/// @property cross_path_equivalence
rule mintOfPreviewDepositPullsAtMostAssets(env e, uint256 a, address r) {
    envFacts(e);
    structural();
    uint256 s = previewDeposit(e, a);
    uint256 pulled = mint(e, s, r);
    mathint c = chi();   // chi after the call's drip
    assert pulled <= a, "mint(previewDeposit(a)) pulls at most a";
    assert (a - pulled) * RAY_R() < c, "the asset path and the share path differ by less than one share's worth";
}

/// @property cross_path_equivalence
rule depositOfPreviewMintMintsAtLeastShares(env e, uint256 s, address r) {
    envFacts(e);
    structural();
    uint256 a = previewMint(e, s);
    uint256 minted = deposit(e, a, r);
    assert minted >= s, "deposit(previewMint(s)) mints at least s";
    assert minted - s <= 1, "the two paths differ by at most one share";
}

/// @property cross_path_equivalence
rule redeemOfPreviewWithdrawSendsAtLeastAssets(env e, uint256 a, address r, address o) {
    envFacts(e);
    structural();
    uint256 s = previewWithdraw(e, a);
    uint256 sent = redeem(e, s, r, o);
    mathint c = chi();
    assert sent >= a, "redeem(previewWithdraw(a)) sends at least a";
    assert (sent - a) * RAY_R() < c, "the two paths differ by less than one share's worth";
    assert sent * RAY_R() <= s * c, "never more than the burned shares are worth (vault-favouring)";
}

/// @property cross_path_equivalence
rule withdrawOfPreviewRedeemBurnsAtMostShares(env e, uint256 s, address r, address o) {
    envFacts(e);
    structural();
    uint256 a = previewRedeem(e, s);
    uint256 burned = withdraw(e, a, r, o);
    mathint c = chi();
    assert burned <= s, "withdraw(previewRedeem(s)) burns at most s";
    assert s - burned <= 1, "the two paths differ by at most one share";
    assert burned * c >= a * RAY_R(), "the burned shares are worth at least the assets sent (vault-favouring)";
}

// ===================================================================================================
// same_block_entries_commute
// ===================================================================================================

/// @property same_block_entries_commute
rule depositsCommute(env e1, env e2, uint256 a1, uint256 a2, address r1, address r2) {
    envFacts(e1);
    envFacts(e2);
    structural();
    require e1.block.timestamp == e2.block.timestamp, "same block";
    storage init = lastStorage;
    uint256 x1 = deposit(e1, a1, r1);
    uint256 x2 = deposit(e2, a2, r2);
    uint256 y2 = deposit(e2, a2, r2) at init;
    uint256 y1 = deposit(e1, a1, r1);
    assert x1 == y1 && x2 == y2, "each depositor's shares do not depend on the order";
}

/// @property same_block_entries_commute
rule redeemsCommute(env e1, env e2, uint256 s1, uint256 s2, address r1, address r2, address o1, address o2) {
    envFacts(e1);
    envFacts(e2);
    structural();
    require e1.block.timestamp == e2.block.timestamp, "same block";
    storage init = lastStorage;
    uint256 x1 = redeem(e1, s1, r1, o1);
    uint256 x2 = redeem(e2, s2, r2, o2);
    uint256 y2 = redeem(e2, s2, r2, o2) at init;
    uint256 y1 = redeem(e1, s1, r1, o1);
    assert x1 == y1 && x2 == y2, "each redeemer's USDS does not depend on the order";
}

/// @property same_block_entries_commute
rule depositAndRedeemCommute(env e1, env e2, uint256 a1, uint256 s2, address r1, address r2, address o2) {
    envFacts(e1);
    envFacts(e2);
    structural();
    require e1.block.timestamp == e2.block.timestamp, "same block";
    storage init = lastStorage;
    uint256 x1 = deposit(e1, a1, r1);
    uint256 x2 = redeem(e2, s2, r2, o2);
    uint256 y2 = redeem(e2, s2, r2, o2) at init;
    uint256 y1 = deposit(e1, a1, r1);
    assert x1 == y1 && x2 == y2, "a deposit and a redeem in one block do not affect each other's amounts";
}

/// @property same_block_entries_commute
rule dripFirstDoesNotChangeDeposit(env e, env eD, uint256 a, address r) {
    envFacts(e);
    envFacts(eD);
    structural();
    require eD.block.timestamp == e.block.timestamp, "same block";
    storage init = lastStorage;
    uint256 x = deposit(e, a, r);
    drip(eD) at init;
    uint256 y = deposit(e, a, r);
    assert x == y, "who called drip first does not change a deposit's shares";
}

/// @property same_block_entries_commute
rule dripFirstDoesNotChangeRedeem(env e, env eD, uint256 s, address r, address o) {
    envFacts(e);
    envFacts(eD);
    structural();
    require eD.block.timestamp == e.block.timestamp, "same block";
    storage init = lastStorage;
    uint256 x = redeem(e, s, r, o);
    drip(eD) at init;
    uint256 y = redeem(e, s, r, o);
    assert x == y, "who called drip first does not change a redeem's assets";
}

// ===================================================================================================
// max_functions_reflect_reverts
// ===================================================================================================

// The caller is given every resource ERC-4626 lets max* ignore (USDS balance and allowance to the vault), the
// Vat and UsdsJoin succeed; deposit(maxDeposit) must then succeed, or maxDeposit must be 0.
/// @property max_functions_reflect_reverts
rule maxDepositIsAchievable(env e, address receiver) {
    envFacts(e);
    structural();
    initialized();
    uint256 m = maxDeposit(receiver);
    require usdsMock.balanceOf(e.msg.sender) >= m && usdsMock.allowance(e.msg.sender, sUsds) >= m, "the caller holds and approved the amount";
    require receiver != 0 && receiver != sUsds, "a valid share receiver";
    require vatJoinWontRevert(e) && dripFits(e), "the Vat and UsdsJoin do not revert; drip's products fit";
    deposit@withrevert(e, m, receiver);
    assert !lastReverted || m == 0, "maxDeposit must be an amount deposit accepts";
}

/// @property max_functions_reflect_reverts
rule maxMintIsAchievable(env e, address receiver) {
    envFacts(e);
    structural();
    initialized();
    uint256 m = maxMint(receiver);
    require usdsMock.balanceOf(e.msg.sender) == max_uint256 - usdsMock.balanceOf(sUsds), "the caller holds every USDS not in the vault";
    require usdsMock.allowance(e.msg.sender, sUsds) == max_uint256, "unlimited approval";
    require receiver != 0 && receiver != sUsds, "a valid share receiver";
    require vatJoinWontRevert(e) && dripFits(e), "the Vat and UsdsJoin do not revert; drip's products fit";
    mint@withrevert(e, m, receiver);
    assert !lastReverted || m == 0, "maxMint must be an amount mint accepts";
}

// The Vat/UsdsJoin are left free: when drip would revert (Vat caged, vault not a ward...), maxWithdraw and
// maxRedeem must be 0.
/// @property max_functions_reflect_reverts
rule maxWithdrawZeroWhenWithdrawReverts(env e, address receiver) {
    address owner = e.msg.sender;
    envFacts(e);
    structural();
    initialized();
    solvency(owner, owner);
    require validUsdsRecipient(receiver), "valid receiver";
    require dripFits(e), "drip's products fit in uint256";
    uint256 m = maxWithdraw(e, owner);
    withdraw@withrevert(e, m, receiver, owner);
    assert !lastReverted || m == 0, "maxWithdraw must be 0 whenever the withdraw would revert";
}

/// @property max_functions_reflect_reverts
rule maxRedeemZeroWhenRedeemReverts(env e, address receiver) {
    address owner = e.msg.sender;
    envFacts(e);
    structural();
    initialized();
    solvency(owner, owner);
    require validUsdsRecipient(receiver), "valid receiver";
    require dripFits(e), "drip's products fit in uint256";
    uint256 m = maxRedeem(owner);
    redeem@withrevert(e, m, receiver, owner);
    assert !lastReverted || m == 0, "maxRedeem must be 0 whenever the redeem would revert";
}

// ===================================================================================================
// no_reentrancy_inconsistent_state
// ===================================================================================================

// No entry point lets any other contract call (CALL or STATICCALL) back into the vault while it runs.
/// @property no_reentrancy_inconsistent_state
rule noCallbackIntoVault(env e, method f, calldataarg args) {
    require !callbackIntoVault;
    f(e, args);
    assert !callbackIntoVault, "no external call made by a vault entry point re-enters the vault";
}

// At the vault's single USDS call (transferFrom in an entry, transfer in an exit), the accumulator is already
// final and the shares are in their consistent state: entries have not credited the receiver yet (shares are
// only credited after payment), exits have already burned the owner's shares. A callee observing the vault
// there sees the post-operation price and cannot redeem unpaid or already-burned shares.
/// @property no_reentrancy_inconsistent_state
rule vaultStateConsistentAtUsdsCall(env e, uint8 kind, uint256 amt, address r, address o, uint16 ref) {
    envFacts(e);
    require vaultUsdsCalls == 0;
    mathint supplyBefore = totalSupply();
    bool isEntry = kind < 4;
    require watched == (isEntry ? r : o);
    mathint watchedBefore = balanceOf(watched);
    if (kind == 0) { deposit(e, amt, r); }
    else if (kind == 1) { deposit(e, amt, r, ref); }
    else if (kind == 2) { mint(e, amt, r); }
    else if (kind == 3) { mint(e, amt, r, ref); }
    else if (kind == 4) { withdraw(e, amt, r, o); }
    else { redeem(e, amt, r, o); }
    assert vaultUsdsCalls == 1, "exactly one call to USDS by the vault";
    assert chiAtUsdsCall == chi() && rhoAtUsdsCall == rho(), "the accumulator is final at the USDS call";
    assert isEntry => (supplyAtUsdsCall == supplyBefore && watchedSharesAtUsdsCall == watchedBefore), "entries credit shares only after the USDS is pulled";
    assert !isEntry => (supplyAtUsdsCall == totalSupply() && watchedSharesAtUsdsCall == balanceOf(o)), "exits burn the shares before sending USDS";
}

// The solvency invariant holds on the post-operation state of every entry and exit.
/// @property no_reentrancy_inconsistent_state
rule solvencyAfterEntryExit(env e, uint8 kind, uint256 amt, address r, address o, uint16 ref) {
    envFacts(e);
    structural();
    solvency(o, o);
    if (kind == 0) { deposit(e, amt, r); }
    else if (kind == 1) { deposit(e, amt, r, ref); }
    else if (kind == 2) { mint(e, amt, r); }
    else if (kind == 3) { mint(e, amt, r, ref); }
    else if (kind == 4) { withdraw(e, amt, r, o); }
    else { redeem(e, amt, r, o); }
    assert solvent(), "the vault is solvent after the operation";
}

// ===================================================================================================
// vault_usds_balance_exact_deltas
// ===================================================================================================

/// @property vault_usds_balance_exact_deltas
rule vaultUsdsDeltaOnEntry(env e, bool isMint, bool withRef, uint256 amt, address r, uint16 ref) {
    structural();
    solvency(r, r);
    envFacts(e);
    mathint diff = diffOf(e);
    mathint before = usdsMock.balanceOf(sUsds);
    mathint assets;
    if (isMint) {
        assets = mintAny(e, withRef, amt, r, ref);
    } else {
        uint256 ignored = depositAny(e, withRef, amt, r, ref);
        assets = amt;
    }
    assert usdsMock.balanceOf(sUsds) == before + diff + assets, "an entry raises the vault's USDS by exactly the assets (plus the drip it runs first)";
}

/// @property vault_usds_balance_exact_deltas
rule vaultUsdsDeltaOnExit(env e, bool isWithdraw, uint256 amt, address r, address o) {
    structural();
    solvency(o, o);
    envFacts(e);
    require r != sUsds, "receiver == vault is exit_to_vault_receiver_safe";
    mathint diff = diffOf(e);
    mathint before = usdsMock.balanceOf(sUsds);
    mathint rBefore = usdsMock.balanceOf(r);
    uint256 out = exitAny(e, isWithdraw, amt, r, o);
    mathint assets = isWithdraw ? amt : out;
    assert usdsMock.balanceOf(sUsds) == before + diff - assets, "an exit lowers the vault's USDS by exactly the assets (after the drip it runs first)";
    assert usdsMock.balanceOf(r) == rBefore + assets, "the receiver gains exactly the assets";
}

/// @property vault_usds_balance_exact_deltas
rule vaultUsdsDeltaOnDrip(env e) {
    structural();
    solvency(0, 0);
    envFacts(e);
    mathint diff = diffOf(e);
    mathint before = usdsMock.balanceOf(sUsds);
    drip(e);
    assert usdsMock.balanceOf(sUsds) == before + diff, "drip raises the vault's USDS by exactly diff";
}

definition isEntryExitOrDrip(method f) returns bool =
    f.selector == sig:deposit(uint256, address).selector ||
    f.selector == sig:deposit(uint256, address, uint16).selector ||
    f.selector == sig:mint(uint256, address).selector ||
    f.selector == sig:mint(uint256, address, uint16).selector ||
    f.selector == sig:withdraw(uint256, address, address).selector ||
    f.selector == sig:redeem(uint256, address, address).selector ||
    f.selector == sig:drip().selector;

/// @property vault_usds_balance_exact_deltas
rule vaultUsdsUnchangedByOtherEntryPoints(env e, method f, calldataarg args) filtered { f -> !isEntryExitOrDrip(f) } {
    mathint before = usdsMock.balanceOf(sUsds);
    f(e, args);
    assert usdsMock.balanceOf(sUsds) == before, "no other entry point moves the vault's USDS";
}

/// @property vault_usds_balance_exact_deltas
rule vaultNeverApprovesUsds(env e, method f, calldataarg args, address spender) {
    mathint before = usdsMock.allowance(sUsds, spender);
    f(e, args);
    assert usdsMock.allowance(sUsds, spender) == before, "the vault never changes a USDS allowance it gives";
}

// ===================================================================================================
// supply_changes_only_via_vault_entry_exit
// ===================================================================================================

/// @property supply_changes_only_via_vault_entry_exit
rule totalSupplyChangesOnlyViaEntryExit(env e, method f, calldataarg args) {
    envFacts(e);
    structural();
    requireInvariant vault_usds_covers_all_shares();
    requireInvariant total_supply_equals_sum_of_balances();
    mathint before = totalSupply();
    f(e, args);
    mathint supplyAfter = totalSupply();
    bool isEntry = f.selector == sig:deposit(uint256, address).selector ||
                   f.selector == sig:deposit(uint256, address, uint16).selector ||
                   f.selector == sig:mint(uint256, address).selector ||
                   f.selector == sig:mint(uint256, address, uint16).selector;
    bool isExit = f.selector == sig:withdraw(uint256, address, address).selector ||
                  f.selector == sig:redeem(uint256, address, address).selector;
    assert supplyAfter > before => isEntry, "totalSupply increases only through deposit or mint";
    assert supplyAfter < before => isExit, "totalSupply decreases only through withdraw or redeem";
}

// ===================================================================================================
// non_owner_exit_consumes_allowance
// ===================================================================================================

/// @property non_owner_exit_consumes_allowance
rule withdrawConsumesAllowance(env e, uint256 assets, address r, address o, address x, address y) {
    structural();
    solvency(o, o);
    envFacts(e);
    address sender = e.msg.sender;
    mathint c = effChi(e);
    mathint expShares = 0;   // _divup(assets*RAY, chi)
    if (assets != 0 && c != 0) {
        expShares = (assets * RAY_R() - 1) / c + 1;
    }
    mathint allowed = allowance(o, sender);
    mathint otherBefore = allowance(x, y);
    uint256 burned = withdraw@withrevert(e, assets, r, o);
    bool reverted = lastReverted;
    assert (o != sender && allowed != max_uint256 && allowed < expShares) => reverted, "reverts when the allowance is below the shares burned";
    assert (!reverted && o != sender) => allowance(o, sender) == (allowed == max_uint256 ? allowed : allowed - burned), "allowance decreases by exactly the shares burned";
    assert (!reverted && o == sender) => allowance(x, y) == otherBefore, "no allowance changes when the owner exits";
}

/// @property non_owner_exit_consumes_allowance
rule redeemConsumesAllowance(env e, uint256 shares, address r, address o, address x, address y) {
    structural();
    solvency(o, o);
    envFacts(e);
    address sender = e.msg.sender;
    mathint allowed = allowance(o, sender);
    mathint otherBefore = allowance(x, y);
    redeem@withrevert(e, shares, r, o);
    bool reverted = lastReverted;
    assert (o != sender && allowed != max_uint256 && allowed < shares) => reverted, "reverts when the allowance is below the shares burned";
    assert (!reverted && o != sender) => allowance(o, sender) == (allowed == max_uint256 ? allowed : allowed - shares), "allowance decreases by exactly the shares burned";
    assert (!reverted && o == sender) => allowance(x, y) == otherBefore, "no allowance changes when the owner exits";
}

// ===================================================================================================
// exit_burns_only_owner_shares
// ===================================================================================================

/// @property exit_burns_only_owner_shares
rule exitChangesOnlyOwnerState(env e, bool isWithdraw, uint256 amt, address r, address o, address x, address y, address u) {
    structural();
    solvency(o, o);
    envFacts(e);
    address sender = e.msg.sender;
    mathint chiNow = effChi(e);
    mathint rhoBefore = rho();
    mathint balX = balanceOf(x);
    mathint allowXY = allowance(x, y);
    mathint nonceX = nonces(x);
    mathint wardX = wards(x);
    mathint ssrBefore = ssr();
    mathint usdsU = usdsMock.balanceOf(u);
    mathint usdsR = usdsMock.balanceOf(r);
    uint256 out = exitAny(e, isWithdraw, amt, r, o);
    mathint assets = isWithdraw ? amt : out;
    assert x != o => balanceOf(x) == balX, "only the owner's shares change";
    assert (x != o || y != sender) => allowance(x, y) == allowXY, "only allowance[owner][msg.sender] changes";
    assert nonces(x) == nonceX && wards(x) == wardX && ssr() == ssrBefore, "no other vault state changes";
    assert chi() == chiNow && rho() == (e.block.timestamp > rhoBefore ? e.block.timestamp : rhoBefore), "chi and rho change only as drip does";
    assert (u != r && u != sUsds) => usdsMock.balanceOf(u) == usdsU, "USDS goes only to the receiver";
    assert r != sUsds => usdsMock.balanceOf(r) == usdsR + assets, "the receiver gets the assets";
}

// ===================================================================================================
// entry_credits_only_receiver
// ===================================================================================================

/// @property entry_credits_only_receiver
rule entryCreditsOnlyReceiver(env e, bool isMint, bool withRef, uint256 amt, address r, uint16 ref, address x, address y, address u) {
    structural();
    solvency(r, r);
    envFacts(e);
    address sender = e.msg.sender;
    mathint balX = balanceOf(x);
    mathint allowXY = allowance(x, y);
    mathint usdsU = usdsMock.balanceOf(u);
    mathint usdsAllowXY = usdsMock.allowance(x, y);
    if (isMint) {
        uint256 a = mintAny(e, withRef, amt, r, ref);
    } else {
        uint256 s = depositAny(e, withRef, amt, r, ref);
    }
    assert x != r => balanceOf(x) == balX, "only the receiver's shares change";
    assert allowance(x, y) == allowXY, "no share allowance changes";
    assert (u != sender && u != sUsds) => usdsMock.balanceOf(u) == usdsU, "USDS is pulled only from msg.sender";
    assert (x != sender || y != sUsds) => usdsMock.allowance(x, y) == usdsAllowXY, "only msg.sender's USDS allowance to the vault is consumed";
}

// ===================================================================================================
// entry_exit_rounding_favours_vault
// ===================================================================================================

/// @property entry_exit_rounding_favours_vault
rule depositRoundingFavoursVault(env e, bool withRef, uint256 assets, address r, uint16 ref) {
    structural();
    solvency(r, r);
    envFacts(e);
    mathint senderBefore = usdsMock.balanceOf(e.msg.sender);
    uint256 shares = depositAny(e, withRef, assets, r, ref);
    mathint c = chi();
    assert usdsMock.balanceOf(e.msg.sender) == senderBefore - assets, "deposit pulls exactly assets";
    assert shares * c <= assets * RAY_R(), "shares*chi <= assets*RAY";
}

/// @property entry_exit_rounding_favours_vault
rule mintRoundingFavoursVault(env e, bool withRef, uint256 shares, address r, uint16 ref) {
    structural();
    solvency(r, r);
    envFacts(e);
    mathint supplyBefore = totalSupply();
    mathint rBefore = balanceOf(r);
    uint256 assets = mintAny(e, withRef, shares, r, ref);
    mathint c = chi();
    assert totalSupply() == supplyBefore + shares && balanceOf(r) == rBefore + shares, "mint mints exactly shares";
    assert assets * RAY_R() >= shares * c, "assets*RAY >= shares*chi";
    assert shares > 0 => assets > 0, "a positive mint always costs something";
}

/// @property entry_exit_rounding_favours_vault
rule withdrawRoundingFavoursVault(env e, uint256 assets, address r, address o) {
    structural();
    solvency(o, o);
    envFacts(e);
    require r != sUsds, "receiver == vault is exit_to_vault_receiver_safe";
    mathint rBefore = usdsMock.balanceOf(r);
    uint256 shares = withdraw(e, assets, r, o);
    mathint c = chi();
    assert usdsMock.balanceOf(r) == rBefore + assets, "withdraw sends exactly assets";
    assert shares * c >= assets * RAY_R(), "shares*chi >= assets*RAY";
    assert assets > 0 => shares >= 1, "a positive withdraw always burns a share";
}

/// @property entry_exit_rounding_favours_vault
rule redeemRoundingFavoursVault(env e, uint256 shares, address r, address o) {
    structural();
    solvency(o, o);
    envFacts(e);
    mathint supplyBefore = totalSupply();
    mathint oBefore = balanceOf(o);
    uint256 assets = redeem(e, shares, r, o);
    mathint c = chi();
    assert totalSupply() == supplyBefore - shares && balanceOf(o) == oBefore - shares, "redeem burns exactly shares";
    assert assets * RAY_R() <= shares * c, "assets*RAY <= shares*chi";
}

// ===================================================================================================
// zero_and_dust_ops_harmless
// ===================================================================================================

/// @property zero_and_dust_ops_harmless
rule noSharesForZeroAssets(env e, bool isMint, bool withRef, uint256 amt, address r, uint16 ref) {
    structural();
    solvency(r, r);
    envFacts(e);
    mathint senderBefore = usdsMock.balanceOf(e.msg.sender);
    mathint shares;
    if (isMint) {
        uint256 a = mintAny(e, withRef, amt, r, ref);
        shares = amt;
    } else {
        shares = depositAny(e, withRef, amt, r, ref);
    }
    mathint paid = senderBefore - usdsMock.balanceOf(e.msg.sender);
    assert shares > 0 => paid > 0, "no entry mints shares for 0 assets";
}

/// @property zero_and_dust_ops_harmless
rule noAssetsForZeroShares(env e, bool isWithdraw, uint256 amt, address r, address o) {
    structural();
    solvency(o, o);
    envFacts(e);
    require r != sUsds, "receiver == vault keeps the USDS in the vault (exit_to_vault_receiver_safe)";
    mathint supplyBefore = totalSupply();
    mathint rBefore = usdsMock.balanceOf(r);
    uint256 out = exitAny(e, isWithdraw, amt, r, o);
    mathint sent = usdsMock.balanceOf(r) - rBefore;
    mathint burned = supplyBefore - totalSupply();
    assert sent > 0 => burned > 0, "no exit sends assets for 0 shares burned";
}

// mint(0), withdraw(0), redeem(0): no USDS moves between users, no share balance or supply changes.
/// @property zero_and_dust_ops_harmless
rule zeroOpsMoveNoValue(env e, uint8 kind, address r, address o, address x, address u) {
    solvency(o, x);
    envFacts(e);
    structural();
    require u != sUsds, "the vault's own USDS may grow by drip's diff";
    mathint balX = balanceOf(x);
    mathint supplyBefore = totalSupply();
    mathint usdsU = usdsMock.balanceOf(u);
    if (kind == 0) { mint(e, 0, r); }
    else if (kind == 1) { withdraw(e, 0, r, o); }
    else { redeem(e, 0, r, o); }
    assert balanceOf(x) == balX && totalSupply() == supplyBefore, "no share moves";
    assert usdsMock.balanceOf(u) == usdsU, "no USDS moves";
}

/// @property zero_and_dust_ops_harmless
rule dustDepositOnlyCallerLoses(env e, uint256 a, address r, address x, address u) {
    structural();
    solvency(r, r);
    envFacts(e);
    require a * RAY_R() < effChi(e), "premise: a*RAY < chi";
    require u != e.msg.sender && u != sUsds;
    mathint balX = balanceOf(x);
    mathint usdsU = usdsMock.balanceOf(u);
    mathint senderBefore = usdsMock.balanceOf(e.msg.sender);
    uint256 shares = deposit(e, a, r);
    assert shares == 0, "a dust deposit mints 0 shares";
    assert balanceOf(x) == balX, "no share balance changes";
    assert usdsMock.balanceOf(u) == usdsU && usdsMock.balanceOf(e.msg.sender) == senderBefore - a, "only the caller loses its USDS";
}

// ===================================================================================================
// previews_match_actions
// ===================================================================================================

/// @property previews_match_actions
rule previewDepositMatchesDeposit(env e, uint256 a, address r) {
    uint256 p = previewDeposit(e, a);
    uint256 s = deposit(e, a, r);
    assert p == s, "previewDeposit(a) equals the shares deposit(a) mints";
}

/// @property previews_match_actions
rule previewMintMatchesMint(env e, uint256 s, address r) {
    uint256 p = previewMint(e, s);
    uint256 a = mint(e, s, r);
    assert p == a, "previewMint(s) equals the assets mint(s) pulls";
}

/// @property previews_match_actions
rule previewWithdrawMatchesWithdraw(env e, uint256 a, address r, address o) {
    uint256 p = previewWithdraw(e, a);
    uint256 s = withdraw(e, a, r, o);
    assert p == s, "previewWithdraw(a) equals the shares withdraw(a) burns";
}

/// @property previews_match_actions
rule previewRedeemMatchesRedeem(env e, uint256 s, address r, address o) {
    uint256 p = previewRedeem(e, s);
    uint256 a = redeem(e, s, r, o);
    assert p == a, "previewRedeem(s) equals the assets redeem(s) sends";
}

// "whether or not drip already ran": previews are the same before and after a drip in the same block.
/// @property previews_match_actions
rule previewsUnchangedByDrip(env e, env eD, uint256 a, uint256 s) {
    envFacts(e);
    envFacts(eD);
    structural();
    require eD.block.timestamp == e.block.timestamp, "same block";
    uint256 pd = previewDeposit(e, a);
    uint256 pm = previewMint(e, s);
    uint256 pw = previewWithdraw(e, a);
    uint256 pr = previewRedeem(e, s);
    drip(eD);
    assert previewDeposit(e, a) == pd && previewMint(e, s) == pm && previewWithdraw(e, a) == pw && previewRedeem(e, s) == pr, "a drip in the same block does not change any preview";
}

/// @property previews_match_actions
rule conversionsEqualPreviews(env e, uint256 a, uint256 s) {
    assert convertToShares(e, a) == previewDeposit(e, a), "convertToShares == previewDeposit";
    assert convertToAssets(e, s) == previewRedeem(e, s), "convertToAssets == previewRedeem";
}

// ===================================================================================================
// max_withdraw_redeem_achievable
// ===================================================================================================

function maxExitPremises(env e, address receiver, address owner) {
    envFacts(e);
    structural();
    initialized();
    solvency(owner, owner);
    require e.msg.sender == owner;
    require vatJoinWontRevert(e), "premise: the Vat and UsdsJoin do not revert";
    require dripFits(e), "drip's own products fit in uint256 (rpowG summary does not model _rpow overflow)";
    require validUsdsRecipient(receiver), "premise: a valid receiver (Usds.transfer rejects 0 and the token)";
    return;
}

function maxExitPremisesStrict(env e, address receiver, address owner) {
    envFacts(e);
    structural();
    initialized();
    solvency(owner, owner);
    require e.msg.sender == owner;
    require vatJoinWontRevert(e), "premise: the Vat and UsdsJoin do not revert";
    require rpowFits(e), "the rpowG summary cannot revert; keep _rpow's own overflow checks out (see rpowFits)";
    require validUsdsRecipient(receiver), "premise: a valid receiver (Usds.transfer rejects 0 and the token)";
    return;
}

/// @property max_withdraw_redeem_achievable
rule maxWithdrawAchievable(env e, address receiver, address owner) {
    maxExitPremises(e, receiver, owner);
    mathint bal = balanceOf(owner);
    uint256 m = maxWithdraw(e, owner);
    uint256 burned = withdraw@withrevert(e, m, receiver, owner);
    assert !lastReverted, "withdraw(maxWithdraw(owner)) succeeds";
    assert burned <= bal, "it never burns more than the owner's balance";
}

// Strict companion without the dripFits arithmetic premise (see holderFullRedeemSucceedsStrict).
/// @property max_withdraw_redeem_achievable
rule maxWithdrawAchievableStrict(env e, address receiver, address owner) {
    maxExitPremisesStrict(e, receiver, owner);
    mathint bal = balanceOf(owner);
    uint256 m = maxWithdraw(e, owner);
    uint256 burned = withdraw@withrevert(e, m, receiver, owner);
    assert !lastReverted, "withdraw(maxWithdraw(owner)) succeeds";
    assert burned <= bal, "it never burns more than the owner's balance";
}

/// @property max_withdraw_redeem_achievable
rule maxRedeemAchievable(env e, address receiver, address owner) {
    maxExitPremises(e, receiver, owner);
    uint256 m = maxRedeem(owner);
    redeem@withrevert(e, m, receiver, owner);
    assert !lastReverted, "redeem(maxRedeem(owner)) succeeds";
}

// Strict companion without the dripFits arithmetic premise (see holderFullRedeemSucceedsStrict).
/// @property max_withdraw_redeem_achievable
rule maxRedeemAchievableStrict(env e, address receiver, address owner) {
    maxExitPremisesStrict(e, receiver, owner);
    uint256 m = maxRedeem(owner);
    redeem@withrevert(e, m, receiver, owner);
    assert !lastReverted, "redeem(maxRedeem(owner)) succeeds";
}

// ===================================================================================================
// return_values_equal_effects
// ===================================================================================================

/// @property return_values_equal_effects
rule depositReturnEqualsEffect(env e, bool withRef, uint256 a, address r, uint16 ref) {
    envFacts(e);
    structural();
    solvency(r, r);
    mathint balBefore = balanceOf(r);
    mathint supplyBefore = totalSupply();
    uint256 shares = depositAny(e, withRef, a, r, ref);
    assert balanceOf(r) == balBefore + shares, "deposit returns the increase of balanceOf[receiver]";
    assert totalSupply() == supplyBefore + shares, "deposit returns the increase of totalSupply";
}

/// @property return_values_equal_effects
rule mintReturnEqualsEffect(env e, bool withRef, uint256 s, address r, uint16 ref) {
    structural();
    solvency(r, r);
    envFacts(e);
    mathint diff = diffOf(e);
    mathint senderBefore = usdsMock.balanceOf(e.msg.sender);
    mathint vaultBefore = usdsMock.balanceOf(sUsds);
    uint256 assets = mintAny(e, withRef, s, r, ref);
    assert usdsMock.balanceOf(e.msg.sender) == senderBefore - assets, "mint returns the USDS taken from msg.sender";
    assert usdsMock.balanceOf(sUsds) == vaultBefore + diff + assets, "mint returns the USDS moved into the vault (besides drip's diff)";
}

/// @property return_values_equal_effects
rule withdrawReturnEqualsEffect(env e, uint256 a, address r, address o) {
    structural();
    solvency(o, o);
    mathint balBefore = balanceOf(o);
    uint256 shares = withdraw(e, a, r, o);
    assert balanceOf(o) == balBefore - shares, "withdraw returns the decrease of balanceOf[owner]";
}

/// @property return_values_equal_effects
rule redeemReturnEqualsEffect(env e, uint256 s, address r, address o) {
    structural();
    solvency(o, o);
    require r != sUsds, "premise: the receiver is not the vault";
    mathint rBefore = usdsMock.balanceOf(r);
    uint256 assets = redeem(e, s, r, o);
    assert usdsMock.balanceOf(r) == rBefore + assets, "redeem returns the receiver's USDS gain";
}

// ===================================================================================================
// pricing_monotonic_in_amount
// ===================================================================================================

/// @property pricing_monotonic_in_amount
rule redeemMonotonic(env e, uint256 s1, uint256 s2, address r, address o) {
    require s1 <= s2;
    assert previewRedeem(e, s1) <= previewRedeem(e, s2), "previewRedeem is monotonic";
    storage init = lastStorage;
    uint256 a1 = redeem(e, s1, r, o);
    uint256 a2 = redeem(e, s2, r, o) at init;
    assert a1 <= a2, "a larger redeem never yields fewer assets";
}

/// @property pricing_monotonic_in_amount
rule depositMonotonic(env e, uint256 a1, uint256 a2, address r) {
    require a1 <= a2;
    assert previewDeposit(e, a1) <= previewDeposit(e, a2), "previewDeposit is monotonic";
    storage init = lastStorage;
    uint256 s1 = deposit(e, a1, r);
    uint256 s2 = deposit(e, a2, r) at init;
    assert s1 <= s2, "a larger deposit never yields fewer shares";
}

/// @property pricing_monotonic_in_amount
rule mintMonotonic(env e, uint256 s1, uint256 s2, address r) {
    require s1 <= s2;
    assert previewMint(e, s1) <= previewMint(e, s2), "previewMint is monotonic";
    storage init = lastStorage;
    uint256 a1 = mint(e, s1, r);
    uint256 a2 = mint(e, s2, r) at init;
    assert a1 <= a2, "minting more shares never costs fewer assets";
}

/// @property pricing_monotonic_in_amount
rule withdrawMonotonic(env e, uint256 a1, uint256 a2, address r, address o) {
    require a1 <= a2;
    assert previewWithdraw(e, a1) <= previewWithdraw(e, a2), "previewWithdraw is monotonic";
    storage init = lastStorage;
    uint256 s1 = withdraw(e, a1, r, o);
    uint256 s2 = withdraw(e, a2, r, o) at init;
    assert s1 <= s2, "withdrawing more assets never burns fewer shares";
}

// ===================================================================================================
// share_recipient_validation_consistent
// ===================================================================================================

// kind: 0 transfer, 1 transferFrom, 2 deposit, 3 deposit+ref, 4 mint, 5 mint+ref
function creditShares(env e, uint8 kind, address from, address to, uint256 amt, uint16 ref) returns bool {
    if (kind == 0) { transfer@withrevert(e, to, amt); }
    else if (kind == 1) { transferFrom@withrevert(e, from, to, amt); }
    else if (kind == 2) { deposit@withrevert(e, amt, to); }
    else if (kind == 3) { deposit@withrevert(e, amt, to, ref); }
    else if (kind == 4) { mint@withrevert(e, amt, to); }
    else { mint@withrevert(e, amt, to, ref); }
        return lastReverted;
}

/// @property share_recipient_validation_consistent
rule invalidShareRecipientReverts(env e, uint8 kind, address from, address to, uint256 amt, uint16 ref) {
    require to == 0 || to == sUsds;
    bool reverted = creditShares(e, kind, from, to, amt, ref);
    assert reverted, "crediting shares to address(0) or the vault reverts";
}

// For any valid recipient the outcome does not depend on who the recipient is.
/// @property share_recipient_validation_consistent
rule validShareRecipientIrrelevant(env e, uint8 kind, address from, address to1, address to2, uint256 amt, uint16 ref) {
    require to1 != 0 && to1 != sUsds && to2 != 0 && to2 != sUsds;
    storage init = lastStorage;
    bool r1 = creditShares(e, kind, from, to1, amt, ref);
    uint256 resetToInit = totalSupply() at init;   // restore the initial state before the second call
    bool r2 = creditShares(e, kind, from, to2, amt, ref);
    assert r1 == r2, "no share-crediting entry point reverts for recipient reasons on a valid recipient";
}

/// @property share_recipient_validation_consistent
rule noSharesAtZeroOrVault(env e, method f, calldataarg args) {
    require balanceOf(0) == 0 && balanceOf(sUsds) == 0;
    f(e, args);
    assert balanceOf(0) == 0 && balanceOf(sUsds) == 0, "address(0) and the vault never hold shares";
}

// ===================================================================================================
// referral_overloads_equivalent
// ===================================================================================================

/// @property referral_overloads_equivalent
rule depositReferralEquivalent(env e, uint256 a, address r, uint16 ref) {
    storage init = lastStorage;
    uint256 x = deposit@withrevert(e, a, r, ref);
    bool rev1 = lastReverted;
    storage s1 = lastStorage;
    uint256 y = deposit@withrevert(e, a, r) at init;
    bool rev2 = lastReverted;
    assert rev1 == rev2, "same revert behaviour";
    assert !rev1 => (x == y && lastStorage == s1), "same return value and state";
}

/// @property referral_overloads_equivalent
rule mintReferralEquivalent(env e, uint256 s, address r, uint16 ref) {
    storage init = lastStorage;
    uint256 x = mint@withrevert(e, s, r, ref);
    bool rev1 = lastReverted;
    storage s1 = lastStorage;
    uint256 y = mint@withrevert(e, s, r) at init;
    bool rev2 = lastReverted;
    assert rev1 == rev2, "same revert behaviour";
    assert !rev1 => (x == y && lastStorage == s1), "same return value and state";
}

// ===================================================================================================
// exit_to_vault_receiver_safe
// ===================================================================================================

/// @property exit_to_vault_receiver_safe
rule exitToVaultReceiverSafe(env e, bool isWithdraw, uint256 amt, address o, address x) {
    envFacts(e);
    structural();
    solvency(o, o);
    mathint diff = diffOf(e);
    mathint vaultBefore = usdsMock.balanceOf(sUsds);
    mathint oBefore = balanceOf(o);
    mathint balX = balanceOf(x);
    uint256 out = exitAny(e, isWithdraw, amt, sUsds, o);
    mathint shares = isWithdraw ? out : amt;
    assert balanceOf(o) == oBefore - shares, "the owner's shares are burned";
    assert usdsMock.balanceOf(sUsds) == vaultBefore + diff, "the USDS stays in the vault";
    assert balanceOf(x) <= balX, "no account is credited with shares";
    assert solvent(), "solvency holds";
}

// ===================================================================================================
// total_assets_definition
// ===================================================================================================

/// @property total_assets_definition
rule totalAssetsEqualsConvertedSupply(env e) {
    assert totalAssets(e) == convertToAssets(e, totalSupply()), "totalAssets == convertToAssets(totalSupply)";
}

/// @property total_assets_definition
rule totalAssetsCoveredAfterDrip(env e, env eV) {
    envFacts(e);
    structural();
    solvency(0, 0);
    require eV.block.timestamp == e.block.timestamp, "same block";
    drip(e);
    assert totalAssets(eV) <= usdsMock.balanceOf(sUsds), "after drip, totalAssets <= usds.balanceOf(vault)";
}
