/*
 * Unit: rate-projection-and-conversions
 * Contract: src/SavingsDai.sol:SavingsDai -- the projection of the Pot rate to block.timestamp
 * (effectiveChi), the conversion / preview / max views and totalAssets, and how the four operations
 * (deposit, mint, withdraw, redeem) price against them.
 *
 * Maker's Pot, Vat, DaiJoin and Dai are the CVL model in maker_model.spec (dss @ fa4f6630). The rpow
 * used by SavingsDai._rpow and by Pot.drip is the SAME uninterpreted function rpowG (abstraction A1):
 * the two are byte-for-byte the same assembly, so any agreement between the views and Pot.drip comes
 * from identical code. Facts about rpow's VALUE that a rule needs are required explicitly, only in that
 * rule, by the rpow-fact functions below; each names the real assembly as its source and is listed in
 * the commentary (certora/properties/rate-projection-and-conversions.commentary.md) with the rules
 * that use it.
 *
 * Observable effectiveChi: convertToAssets(RAY) == floor(RAY * effectiveChi / RAY) == effectiveChi
 * exactly (when RAY * effectiveChi fits in uint256), so rules read the vault's own projected rate
 * through it instead of through the model.
 */
import "summaries/SavingsDai_base_summaries.spec";
import "summaries/SavingsDai_call_resolution.spec";
import "maker_model.spec";
import "invariants.spec";

methods {
    function balanceOf(address) external returns (uint256) envfree;
    function totalSupply() external returns (uint256) envfree;
    function allowance(address, address) external returns (uint256) envfree;
}

definition RAYU() returns uint256 = 1000000000000000000000000000;

/* ------------------------------------------------------------------------------------------------
 * Observing external calls made by SavingsDai (views_do_not_modify_state: "none of these views calls
 * pot.drip()"). The hook fires on every CALL opcode executed by SavingsDai, whether the call is then
 * summarized or not. Event tracking only, hence persistent (it must count calls even on paths that
 * later revert; it mirrors no contract state).
 * ------------------------------------------------------------------------------------------------ */
persistent ghost mathint callsFromVault;
persistent ghost mathint dripCallsFromVault;
definition DRIP_SELECTOR() returns uint32 = 0x9f678cca; // cast sig "drip()"

hook CALL(uint g, address addr, uint value, uint argsOffset, uint argsLength, uint retOffset, uint retLength) uint rc {
    if (executingContract == currentContract) {
        callsFromVault = callsFromVault + 1;
        if (selector == DRIP_SELECTOR()) {
            dripCallsFromVault = dripCallsFromVault + 1;
        }
    }
}

/* ------------------------------------------------------------------------------------------------
 * Call helpers
 * ------------------------------------------------------------------------------------------------ */

// Views. kind: 0 totalAssets, 1 convertToShares(x), 2 convertToAssets(x), 3 previewDeposit(x),
// 4 previewMint(x), 5 previewWithdraw(x), 6 previewRedeem(x), otherwise maxWithdraw(o).
// Reverts propagate (call it with @withrevert to observe them).
function viewAt(env e, uint8 kind, uint256 x, address o) returns uint256 {
    uint256 v;
    if (kind == 0) {
        v = totalAssets(e);
    } else if (kind == 1) {
        v = convertToShares(e, x);
    } else if (kind == 2) {
        v = convertToAssets(e, x);
    } else if (kind == 3) {
        v = previewDeposit(e, x);
    } else if (kind == 4) {
        v = previewMint(e, x);
    } else if (kind == 5) {
        v = previewWithdraw(e, x);
    } else if (kind == 6) {
        v = previewRedeem(e, x);
    } else {
        v = maxWithdraw(e, o);
    }
    return v;
}

// The four pricing functions of pricing_monotonic_in_input. kind: 0 convertToShares, 1 convertToAssets,
// 2 previewMint, otherwise previewWithdraw.
function priceView(env e, uint8 kind, uint256 x) returns uint256 {
    uint256 v;
    if (kind == 0) {
        v = convertToShares(e, x);
    } else if (kind == 1) {
        v = convertToAssets(e, x);
    } else if (kind == 2) {
        v = previewMint(e, x);
    } else {
        v = previewWithdraw(e, x);
    }
    return v;
}

function depositCall(env e, bool ref, uint256 assets, address receiver, uint16 code) returns uint256 {
    uint256 s;
    if (ref) {
        s = deposit(e, assets, receiver, code);
    } else {
        s = deposit(e, assets, receiver);
    }
    return s;
}

function mintCall(env e, bool ref, uint256 shares, address receiver, uint16 code) returns uint256 {
    uint256 a;
    if (ref) {
        a = mint(e, shares, receiver, code);
    } else {
        a = mint(e, shares, receiver);
    }
    return a;
}

// Entry kinds: 0 deposit, 1 deposit with referral, 2 mint, otherwise mint with referral.
// Returns the shares minted (deposit) or the assets charged (mint).
function isDepositKind(uint8 kind) returns bool {
    return kind == 0 || kind == 1;
}
function entryCall(env e, uint8 kind, uint256 amt, address receiver, uint16 code) returns uint256 {
    uint256 out;
    if (kind == 0) {
        out = deposit(e, amt, receiver);
    } else if (kind == 1) {
        out = deposit(e, amt, receiver, code);
    } else if (kind == 2) {
        out = mint(e, amt, receiver);
    } else {
        out = mint(e, amt, receiver, code);
    }
    return out;
}

// Exit: isRedeem ? redeem (returns assets paid) : withdraw (returns shares burned).
function exitCall(env e, bool isRedeem, uint256 amt, address receiver, address owner) returns uint256 {
    uint256 out;
    if (isRedeem) {
        out = redeem(e, amt, receiver, owner);
    } else {
        out = withdraw(e, amt, receiver, owner);
    }
    return out;
}

// Operation kinds: 0 deposit, 1 deposit with referral, 2 mint, 3 mint with referral, 4 withdraw,
// otherwise redeem. Returns the computed amount (shares minted / assets charged / shares burned / assets paid).
function opCall(env e, uint8 kind, uint256 amt, address receiver, address owner, uint16 code) returns uint256 {
    uint256 out;
    if (kind < 4) {
        out = entryCall(e, kind, amt, receiver, code);
    } else if (kind == 4) {
        out = withdraw(e, amt, receiver, owner);
    } else {
        out = redeem(e, amt, receiver, owner);
    }
    return out;
}

/* ------------------------------------------------------------------------------------------------
 * Maker-side facts and explicit Maker-side steps
 * ------------------------------------------------------------------------------------------------ */

function requireRhoNotInFuture(env e) {
    require to_mathint(potRho) <= to_mathint(e.block.timestamp),
        "dss pot.sol: rho is set to `now` in the constructor and in drip only, and block time never decreases, so rho <= now";
}

// Pot.file("dsr", data) by governance (dss pot.sol): require(live == 1); require(now == rho); dsr = data.
// `auth` and `live` are not modelled (Pot.live is not a ghost): the model lets the change happen in at
// least every situation the real Pot allows, which is the direction rules that check SavingsDai
// against a dsr change need.
function potFileDsrCVL(env e, uint256 data) {
    if (to_mathint(e.block.timestamp) != to_mathint(potRho)) { revert("Pot/rho-not-updated"); }
    potDsr = data;
}

/*
 * rpow facts. Source: the rpow assembly, identical in SavingsDai._rpow (src/SavingsDai.sol:119-141) and
 * in dss pot.sol _rpow(x, n, base) with base = ONE = RAY. Write a (*) b = floor((a*b + RAY/2) / RAY)
 * (the rounded RAY product the loop computes), p_0 = x, p_{k+1} = p_k (*) p_k. rpow(x, n) folds (*) over
 * the p_k of the set bits of n, starting from z = x (bit 0 set) or z = RAY (bit 0 clear). Two facts
 * about (*): it is monotone in each argument, and a (*) b >= a whenever b >= RAY
 * (floor((a*b + RAY/2)/RAY) >= floor((a*RAY + RAY/2)/RAY) = a).
 *  (R0) rpow(x, 0) == RAY: for x == 0 the inner switch gives RAY; for x != 0, n is even so z = RAY and
 *       the loop body never runs (n/2 == 0).
 *  (R1) x >= RAY => rpow(x, n) >= RAY: every p_k >= RAY (p_0 = x, p_{k+1} = p_k (*) p_k >= p_k), z starts
 *       at x or RAY (>= RAY) and each step z := z (*) p_k does not decrease z.
 *  (R2) x >= RAY and n1 <= n2 => rpow(x, n1) <= rpow(x, n2): it suffices to show rpow(x, n) <= rpow(x, n+1).
 *       Let j be the number of trailing 1 bits of n. n has partial product L_j = p_0 (*) ... (*) p_{j-1}
 *       after bits 0..j-1, n+1 has p_j (RAY (*) p_j = p_j), and both then fold the same higher bits.
 *       L_j <= p_j by induction (L_1 = x <= x (*) x = p_1; L_{j+1} = L_j (*) p_j <= p_j (*) p_j = p_{j+1}),
 *       and (*) is monotone in its left argument, so rpow(x, n) <= rpow(x, n+1).
 *       (Also checked numerically on 90,000 random (x, n) pairs against a Python transcription.)
 *  (R3) rpow(RAY, n) == RAY: with x = RAY every squaring gives (RAY*RAY + RAY/2)/RAY = RAY and z stays RAY
 *       (RAY*RAY = 1e54 < 2^256, so no overflow revert).
 *  (R4) rpow(x, 1) == x: for x == 0, n == 1 != 0 so the inner switch gives z = 0 = x; for x != 0, n is odd
 *       so z = x, and the loop starts with n := 1/2 = 0, so its body never runs (no multiplication, no
 *       overflow check, no revert).
 * The real assembly reverts on overflow; rpowG drops those reverts on both sides (A1). These facts are
 * only stated for the argument pairs a rule uses; where the real rpow would revert, the real
 * operation reverts as well, so constraining rpowG's value there removes no real behaviour.
 */
function requireRpowZeroIsRay(uint256 x) {
    require to_mathint(rpowG(x, 0)) == RAY(),
        "rpow assembly (SavingsDai._rpow == dss Pot._rpow): rpow(x, 0) == RAY (R0, see comment)";
}
function requireRpowAtLeastRay(uint256 x, uint256 n) {
    require to_mathint(x) >= RAY() => to_mathint(rpowG(x, n)) >= RAY(),
        "rpow assembly (SavingsDai._rpow == dss Pot._rpow): x >= RAY => rpow(x, n) >= RAY (R1, see comment)";
}
function requireRpowMonotone(uint256 x, uint256 n1, uint256 n2) {
    require (to_mathint(x) >= RAY() && n1 <= n2) => rpowG(x, n1) <= rpowG(x, n2),
        "rpow assembly (SavingsDai._rpow == dss Pot._rpow): x >= RAY => rpow(x, n) non-decreasing in n (R2, see comment)";
}
function requireRpowOfOneIsSelf(uint256 x) {
    require rpowG(x, 1) == x,
        "rpow assembly (SavingsDai._rpow == dss Pot._rpow): rpow(x, 1) == x, loop not entered (R4, see comment)";
}
function requireRpowOfRayIsRay(uint256 n) {
    require to_mathint(rpowG(RAYU(), n)) == RAY(),
        "rpow assembly (SavingsDai._rpow == dss Pot._rpow): rpow(RAY, n) == RAY (R3, see comment)";
}

// The rpow facts for a timeline rho0 <= t1 <= td <= t2 (first observation at t1, possibly a drip at td,
// second observation at t2), with dsr d. Every gap used by the views / drip on that timeline.
function requireAccrualFacts(uint256 d, uint256 rho0, uint256 t1, uint256 td, uint256 t2) {
    requireRpowZeroIsRay(d);
    if (t1 > rho0) {
        uint256 n1 = require_uint256(t1 - rho0);
        requireRpowAtLeastRay(d, n1);
        if (td > rho0) {
            requireRpowMonotone(d, n1, require_uint256(td - rho0));
        }
        if (t2 > rho0) {
            requireRpowMonotone(d, n1, require_uint256(t2 - rho0));
        }
    }
    if (td > rho0) {
        requireRpowAtLeastRay(d, require_uint256(td - rho0));
    }
    if (t2 > rho0) {
        requireRpowAtLeastRay(d, require_uint256(t2 - rho0));
    }
    if (t2 > td) {
        requireRpowAtLeastRay(d, require_uint256(t2 - td));
    }
    if (t2 > t1) {
        requireRpowAtLeastRay(d, require_uint256(t2 - t1));
    }
}

/* ------------------------------------------------------------------------------------------------
 * Donations (donations_do_not_affect_pricing_or_liveness). Three ways a third party `donor` can add to
 * SavingsDai's DAI holdings, each the real dss operation as the model writes it:
 *   (1) Dai.transfer(SavingsDai, w): dss dai.sol transfer(dst, wad) is transferFrom(msg.sender, dst, wad);
 *   (2) Vat.move(donor, SavingsDai, rad) by donor (vat.sol, own Vat DAI);
 *   (3) DaiJoin.join(SavingsDai, wj) by donor (join.sol: moves wj*ONE Vat DAI from DaiJoin to SavingsDai
 *       and burns the donor's wj ERC-20 DAI).
 * Each amount may be 0, so every donation alone and every combination is covered.
 * ------------------------------------------------------------------------------------------------ */
function donate(address donor, uint256 w, uint256 rad, uint256 wj) {
    daiTransferFromCVL(donor, donor, currentContract, w);
    vatMoveCVL(donor, donor, currentContract, rad);
    daiJoinJoinCVL(donor, currentContract.daiJoin, currentContract, wj);
}

// Who can donate: not SavingsDai itself, not the Pot, not DaiJoin.
function requireThirdPartyDonor(address donor) {
    require depsDistinct(),
        "deployment fact (Deploy.s.sol, Maker chainlog): pot, daiJoin, dai, vat are four distinct deployed contracts, none SavingsDai or 0; NOT checked by the constructor";
    require donor != currentContract,
        "SavingsDai moves its own DAI / Vat DAI only inside its operations, never as a donation to itself";
    require donor != currentContract.pot && donor != currentContract.daiJoin,
        "dss pot.sol / join.sol: the Pot moves its Vat DAI only in join/exit for msg.sender and DaiJoin only in join/exit (modelled as donation (3) / SavingsDai's own exits) and neither holds ERC-20 DAI to transfer";
}

/* ================================================================================================
 * donations_do_not_affect_pricing_or_liveness
 * ================================================================================================ */

/// @property donations_do_not_affect_pricing_or_liveness
rule donationDoesNotAffectViews(env e, uint8 kind, uint256 x, address o,
                                address donor, uint256 w, uint256 rad, uint256 wj) {
    requireThirdPartyDonor(donor);
    storage init = lastStorage;

    uint256 v1 = viewAt@withrevert(e, kind, x, o);
    bool r1 = lastReverted;

    uint256 back = totalSupply() at init; // return to the pre-state
    donate(donor, w, rad, wj);

    uint256 v2 = viewAt@withrevert(e, kind, x, o);
    bool r2 = lastReverted;

    assert r1 == r2, "a donation changed whether a view reverts";
    assert !r1 => v1 == v2, "a donation changed a view value";
}

/// @property donations_do_not_affect_pricing_or_liveness
rule donationDoesNotAffectEntries(env e, uint8 kind, uint256 amt, address receiver, uint16 code,
                                  address donor, uint256 w, uint256 rad, uint256 wj) {
    address vault = currentContract;
    requireThirdPartyDonor(donor);
    require donor != e.msg.sender,
        "the donor is a third party: a caller that gives away its own DAI changes its own funds, not the vault";
    require e.msg.sender != vault,
        "SavingsDai has no code path that calls its own deposit/mint";
    require to_mathint(daiSupply) >= daiBal[vault] + daiBal[donor] + daiBal[e.msg.sender],
        "dss dai.sol: totalSupply == sum of balanceOf over all holders (mint/burn change both, transfer keeps the sum); the three holders are distinct";
    require vatDai[currentContract.pot] + vatDai[vault] + vatDai[currentContract.daiJoin] + vatDai[donor] <= max_uint256,
        "dss vat.sol: debt (uint256, checked add in suck/frob) == sum of dai[u] over all u; the four holders are distinct";
    require daiSupply * RAY() <= to_mathint(vatDai[currentContract.daiJoin]),
        "dss join.sol/dai.sol: DaiJoin is the only DAI minter (A3) and holds ONE*wad Vat DAI for every wad of ERC-20 DAI it minted; burns only lower supply";

    storage init = lastStorage;
    uint256 out1 = entryCall(e, kind, amt, receiver, code);
    mathint vaultDai1 = daiBal[vault];
    mathint vaultVat1 = vatDai[vault];

    uint256 back = totalSupply() at init; // return to the pre-state
    mathint daiPre = daiBal[vault];
    mathint vatPre = vatDai[vault];
    donate(donor, w, rad, wj);
    mathint daiGift = daiBal[vault] - daiPre;
    mathint vatGift = vatDai[vault] - vatPre;

    uint256 out2 = entryCall@withrevert(e, kind, amt, receiver, code);
    bool reverted = lastReverted;

    assert !reverted, "a donation made a deposit/mint revert that succeeds without it";
    assert out2 == out1, "a donation changed the shares minted by deposit / the assets charged by mint";
    assert to_mathint(daiBal[vault]) == vaultDai1 + daiGift, "the donated ERC-20 DAI was paid out";
    assert to_mathint(vatDai[vault]) == vaultVat1 + vatGift, "the donated Vat DAI was paid out";
}

/// @property donations_do_not_affect_pricing_or_liveness
rule donationDoesNotAffectExits(env e, bool isRedeem, uint256 amt, address receiver, address owner,
                                address donor, uint256 w, uint256 rad, uint256 wj) {
    address vault = currentContract;
    requireThirdPartyDonor(donor);
    require to_mathint(daiSupply) >= daiBal[vault] + daiBal[donor],
        "dss dai.sol: totalSupply == sum of balanceOf over all holders; SavingsDai and donor are distinct";
    require (receiver != vault && receiver != donor) => to_mathint(daiSupply) >= daiBal[vault] + daiBal[donor] + daiBal[receiver],
        "dss dai.sol: totalSupply == sum of balanceOf over all holders; the three holders are distinct";
    // The exit's own drip (Pot.drip -> Vat.suck) adds Pie*(chi'-chi) to dai[pot] and to debt with a checked add,
    // so the real Vat keeps the sum within uint256 after the drip as well.
    mathint t = e.block.timestamp;
    mathint sucked = t > to_mathint(potRho) ? potPieTotal * (effectiveChiCVL(e.block.timestamp) - potChi) : 0;
    require vatDai[currentContract.pot] + sucked + vatDai[vault] + vatDai[currentContract.daiJoin] + vatDai[donor] <= max_uint256,
        "dss vat.sol: debt (uint256, checked add in suck/frob) == sum of dai[u] over all u, including what the exit's drip sucks; the four holders are distinct";
    require daiSupply * RAY() <= to_mathint(vatDai[currentContract.daiJoin]),
        "dss join.sol/dai.sol: DaiJoin is the only DAI minter (A3) and holds ONE*wad Vat DAI for every wad of ERC-20 DAI it minted; burns only lower supply";

    storage init = lastStorage;
    uint256 out1 = exitCall(e, isRedeem, amt, receiver, owner);
    mathint vaultDai1 = daiBal[vault];
    mathint vaultVat1 = vatDai[vault];

    uint256 back = totalSupply() at init; // return to the pre-state
    mathint daiPre = daiBal[vault];
    mathint vatPre = vatDai[vault];
    donate(donor, w, rad, wj);
    mathint daiGift = daiBal[vault] - daiPre;
    mathint vatGift = vatDai[vault] - vatPre;

    uint256 out2 = exitCall@withrevert(e, isRedeem, amt, receiver, owner);
    bool reverted = lastReverted;

    assert !reverted, "a donation made a withdraw/redeem revert that succeeds without it";
    assert out2 == out1, "a donation changed the amount computed by withdraw/redeem";
    assert to_mathint(daiBal[vault]) == vaultDai1 + daiGift, "the donated ERC-20 DAI was paid out";
    assert to_mathint(vatDai[vault]) == vaultVat1 + vatGift, "the donated Vat DAI was paid out";
}

/* ================================================================================================
 * splitting_never_benefits_user
 * ================================================================================================ */

/// @property splitting_never_benefits_user, sum_of_holder_values_bounded_by_total_assets
rule splitConvertToAssets(env e, uint256 s1, uint256 s2) {
    uint256 s12 = require_uint256(s1 + s2); // the combined call takes s1+s2 as its uint256 input
    uint256 a1 = convertToAssets(e, s1);
    uint256 a2 = convertToAssets(e, s2);
    uint256 a12 = convertToAssets(e, s12);
    assert a1 + a2 <= to_mathint(a12), "convertToAssets(s1)+convertToAssets(s2) > convertToAssets(s1+s2)";
}

/// @property splitting_never_benefits_user
rule splitConvertToShares(env e, uint256 a1, uint256 a2) {
    uint256 a12 = require_uint256(a1 + a2);
    uint256 s1 = convertToShares(e, a1);
    uint256 s2 = convertToShares(e, a2);
    uint256 s12 = convertToShares(e, a12);
    assert s1 + s2 <= to_mathint(s12), "convertToShares(a1)+convertToShares(a2) > convertToShares(a1+a2)";
}

/// @property splitting_never_benefits_user
rule splitPreviewMint(env e, uint256 s1, uint256 s2) {
    uint256 s12 = require_uint256(s1 + s2);
    uint256 a1 = previewMint(e, s1);
    uint256 a2 = previewMint(e, s2);
    uint256 a12 = previewMint(e, s12);
    assert a1 + a2 >= to_mathint(a12), "previewMint(s1)+previewMint(s2) < previewMint(s1+s2)";
}

/// @property splitting_never_benefits_user
rule splitPreviewWithdraw(env e, uint256 a1, uint256 a2) {
    uint256 a12 = require_uint256(a1 + a2);
    uint256 s1 = previewWithdraw(e, a1);
    uint256 s2 = previewWithdraw(e, a2);
    uint256 s12 = previewWithdraw(e, a12);
    assert s1 + s2 >= to_mathint(s12), "previewWithdraw(a1)+previewWithdraw(a2) < previewWithdraw(a1+a2)";
}

/// @property splitting_never_benefits_user
rule splitDeposit(env e, uint256 a1, uint256 a2, address receiver) {
    uint256 a12 = require_uint256(a1 + a2);
    storage init = lastStorage;
    uint256 s1 = deposit(e, a1, receiver);
    uint256 s2 = deposit(e, a2, receiver);
    uint256 s12 = deposit(e, a12, receiver) at init;
    assert s1 + s2 <= to_mathint(s12), "deposit(a1)+deposit(a2) minted more than deposit(a1+a2)";
}

/// @property splitting_never_benefits_user
rule splitMint(env e, uint256 s1, uint256 s2, address receiver) {
    uint256 s12 = require_uint256(s1 + s2);
    storage init = lastStorage;
    uint256 a1 = mint(e, s1, receiver);
    uint256 a2 = mint(e, s2, receiver);
    uint256 a12 = mint(e, s12, receiver) at init;
    assert a1 + a2 >= to_mathint(a12), "mint(s1)+mint(s2) charged less than mint(s1+s2)";
}

/// @property splitting_never_benefits_user
rule splitWithdraw(env e, uint256 a1, uint256 a2, address receiver, address owner) {
    uint256 a12 = require_uint256(a1 + a2);
    storage init = lastStorage;
    uint256 s1 = withdraw(e, a1, receiver, owner);
    uint256 s2 = withdraw(e, a2, receiver, owner);
    uint256 s12 = withdraw(e, a12, receiver, owner) at init;
    assert s1 + s2 >= to_mathint(s12), "withdraw(a1)+withdraw(a2) burned fewer shares than withdraw(a1+a2)";
}

/// @property splitting_never_benefits_user
rule splitRedeem(env e, uint256 s1, uint256 s2, address receiver, address owner) {
    uint256 s12 = require_uint256(s1 + s2);
    storage init = lastStorage;
    uint256 a1 = redeem(e, s1, receiver, owner);
    uint256 a2 = redeem(e, s2, receiver, owner);
    uint256 a12 = redeem(e, s12, receiver, owner) at init;
    assert a1 + a2 <= to_mathint(a12), "redeem(s1)+redeem(s2) paid more than redeem(s1+s2)";
}

/* ================================================================================================
 * round_trip_not_profitable
 * (the premises "no overflow" and "effectiveChi > 0" are the success of the calls: every call below
 *  is a non-reverting call, and a division by a zero chi reverts)
 * ================================================================================================ */

/// @property round_trip_not_profitable
rule roundTripConvertAssetsSharesAssets(env e, uint256 a) {
    uint256 s = convertToShares(e, a);
    uint256 back = convertToAssets(e, s);
    assert back <= a, "convertToAssets(convertToShares(a)) > a";
}

/// @property round_trip_not_profitable
rule roundTripConvertSharesAssetsShares(env e, uint256 s) {
    uint256 a = convertToAssets(e, s);
    uint256 back = convertToShares(e, a);
    assert back <= s, "convertToShares(convertToAssets(s)) > s";
}

/// @property round_trip_not_profitable
rule roundTripPreviewDepositRedeem(env e, uint256 a) {
    uint256 s = previewDeposit(e, a);
    uint256 back = previewRedeem(e, s);
    assert back <= a, "previewRedeem(previewDeposit(a)) > a";
}

/// @property round_trip_not_profitable
rule roundTripPreviewRedeemAtMostPreviewMint(env e, uint256 s) {
    uint256 r = previewRedeem(e, s);
    uint256 m = previewMint(e, s);
    assert r <= m, "previewRedeem(s) > previewMint(s)";
}

/// @property round_trip_not_profitable, equivalent_entry_exit_paths_agree_within_one_rounding_step
rule roundTripPreviewWithdrawOfRedeem(env e, uint256 s) {
    uint256 a = previewRedeem(e, s);
    uint256 back = previewWithdraw(e, a);
    assert back <= s, "previewWithdraw(previewRedeem(s)) > s";
}

/// @property round_trip_not_profitable
rule roundTripPreviewDepositAtMostPreviewWithdraw(env e, uint256 a) {
    uint256 d = previewDeposit(e, a);
    uint256 w = previewWithdraw(e, a);
    assert d <= w, "previewDeposit(a) > previewWithdraw(a)";
}

/// @property round_trip_not_profitable
rule roundTripDepositThenRedeem(env e, env e2, uint256 assets, address receiver, address receiver2) {
    require e2.block.timestamp == e.block.timestamp, "property premise: same block";
    uint256 shares = deposit(e, assets, receiver);
    uint256 back = redeem(e2, shares, receiver2, receiver);
    assert back <= assets, "deposit(a) then redeeming the received shares returned more than a";
}

/// @property round_trip_not_profitable
rule roundTripMintThenRedeem(env e, env e2, uint256 shares, address receiver, address receiver2) {
    require e2.block.timestamp == e.block.timestamp, "property premise: same block";
    uint256 paid = mint(e, shares, receiver);
    uint256 back = redeem(e2, shares, receiver2, receiver);
    assert back <= paid, "mint(s) then redeem(s) returned more than the assets paid";
}

/// @property round_trip_not_profitable
rule roundTripDepositThenWithdraw(env e, env e2, uint256 assets, address receiver, address receiver2) {
    require e2.block.timestamp == e.block.timestamp, "property premise: same block";
    uint256 minted = deposit(e, assets, receiver);
    uint256 burned = withdraw@withrevert(e2, assets, receiver2, receiver);
    bool reverted = lastReverted;
    assert reverted || burned >= minted, "deposit(a) then withdraw(a) burned fewer shares than were minted";
}

/* ================================================================================================
 * equivalent_entry_exit_paths_agree_within_one_rounding_step
 * (roundTripPreviewWithdrawOfRedeem above also carries the view form of the last clause)
 * ================================================================================================ */

/// @property equivalent_entry_exit_paths_agree_within_one_rounding_step
rule pathsPreviewMintOfPreviewDeposit(env e, uint256 a) {
    uint256 s = previewDeposit(e, a);
    uint256 cost = previewMint(e, s);
    assert cost <= a, "minting the shares a deposit gives costs more than the deposit";
}

/// @property equivalent_entry_exit_paths_agree_within_one_rounding_step
rule pathsPreviewDepositOfPreviewMint(env e, uint256 s) {
    uint256 a = previewMint(e, s);
    uint256 got = previewDeposit(e, a);
    assert got >= s, "depositing previewMint(s) gives fewer than s shares";
}

/// @property equivalent_entry_exit_paths_agree_within_one_rounding_step
rule pathsPreviewRedeemOfPreviewWithdraw(env e, uint256 a) {
    uint256 s = previewWithdraw(e, a);
    uint256 paid = previewRedeem(e, s);
    assert paid >= a, "redeeming the shares withdraw(a) burns pays less than a";
}

/// @property equivalent_entry_exit_paths_agree_within_one_rounding_step
rule pathsRedeemThenWithdrawSameAmount(env e, uint256 s, address receiver, address owner) {
    storage init = lastStorage;
    uint256 a = redeem(e, s, receiver, owner);
    uint256 burned = withdraw(e, a, receiver, owner) at init;
    assert burned <= s, "redeem(s) pays a, but withdraw(a) from the same state burns more than s";
}

/* ================================================================================================
 * share_price_monotone_in_time
 * Timeline: first observation at t1, optionally a drip (by anyone, the only Pot change allowed by the
 * premise) at td with t1 <= td <= t2, second observation at t2 >= t1.
 * ================================================================================================ */

/// @property share_price_monotone_in_time, no_operation_decreases_share_value
rule convertToAssetsNonDecreasingOverTime(env e1, env e2, env ed, bool dripBetween, uint256 x) {
    require to_mathint(potDsr) >= RAY(), "property premise: pot.dsr() >= RAY";
    requireRhoNotInFuture(e1);
    require e1.block.timestamp <= e2.block.timestamp, "property premise: the second observation is later";
    require e1.block.timestamp <= ed.block.timestamp && ed.block.timestamp <= e2.block.timestamp,
        "the optional drip happens between the two observations";
    requireAccrualFacts(potDsr, potRho, e1.block.timestamp, ed.block.timestamp, e2.block.timestamp);

    uint256 v1 = convertToAssets(e1, x);
    if (dripBetween) {
        potDripCVL(ed);
    }
    uint256 v2 = convertToAssets(e2, x);
    assert v2 >= v1, "convertToAssets(x) decreased over time";
}

/// @property share_price_monotone_in_time
rule convertToSharesNonIncreasingOverTime(env e1, env e2, env ed, bool dripBetween, uint256 a) {
    require to_mathint(potDsr) >= RAY(), "property premise: pot.dsr() >= RAY";
    requireRhoNotInFuture(e1);
    require e1.block.timestamp <= e2.block.timestamp, "property premise: the second observation is later";
    require e1.block.timestamp <= ed.block.timestamp && ed.block.timestamp <= e2.block.timestamp,
        "the optional drip happens between the two observations";
    requireAccrualFacts(potDsr, potRho, e1.block.timestamp, ed.block.timestamp, e2.block.timestamp);

    uint256 v1 = convertToShares(e1, a);
    if (dripBetween) {
        potDripCVL(ed);
    }
    uint256 v2 = convertToShares(e2, a);
    assert v2 <= v1, "convertToShares(a) increased over time";
}

/// @property share_price_monotone_in_time
rule effectiveChiAtLeastPotChi(env e) {
    require to_mathint(potDsr) >= RAY(), "property premise: pot.dsr() >= RAY";
    if (e.block.timestamp > potRho) {
        requireRpowAtLeastRay(potDsr, require_uint256(e.block.timestamp - potRho));
    }
    uint256 chiNow = convertToAssets(e, RAYU()); // == effectiveChi(now)
    assert chiNow >= potChi, "effectiveChi(now) < pot.chi()";
}

/// @property share_price_monotone_in_time
rule depositMintsNoMoreLater(env e1, env e2, env ed, bool dripBetween, uint256 assets, address receiver) {
    require to_mathint(potDsr) >= RAY(), "property premise: pot.dsr() >= RAY";
    requireRhoNotInFuture(e1);
    require e1.block.timestamp <= e2.block.timestamp, "property premise: executed at a later timestamp";
    require e1.block.timestamp <= ed.block.timestamp && ed.block.timestamp <= e2.block.timestamp,
        "the optional drip happens between the two times";
    requireAccrualFacts(potDsr, potRho, e1.block.timestamp, ed.block.timestamp, e2.block.timestamp);

    storage init = lastStorage;
    uint256 s1 = deposit(e1, assets, receiver);
    uint256 back = totalSupply() at init; // the later execution starts from the same state
    if (dripBetween) {
        potDripCVL(ed);
    }
    uint256 s2 = deposit(e2, assets, receiver);
    assert s2 <= s1, "the same deposit executed later minted more shares";
}

/// @property share_price_monotone_in_time
rule mintChargesNoLessLater(env e1, env e2, env ed, bool dripBetween, uint256 shares, address receiver) {
    require to_mathint(potDsr) >= RAY(), "property premise: pot.dsr() >= RAY";
    requireRhoNotInFuture(e1);
    require e1.block.timestamp <= e2.block.timestamp, "property premise: executed at a later timestamp";
    require e1.block.timestamp <= ed.block.timestamp && ed.block.timestamp <= e2.block.timestamp,
        "the optional drip happens between the two times";
    requireAccrualFacts(potDsr, potRho, e1.block.timestamp, ed.block.timestamp, e2.block.timestamp);

    storage init = lastStorage;
    uint256 a1 = mint(e1, shares, receiver);
    uint256 back = totalSupply() at init; // the later execution starts from the same state
    if (dripBetween) {
        potDripCVL(ed);
    }
    uint256 a2 = mint(e2, shares, receiver);
    assert a2 >= a1, "the same mint executed later charged fewer assets";
}

/* ================================================================================================
 * max_deposit_mint_reflect_reverting_deposits
 * ================================================================================================ */

// Every deposit/mint to address(0) or to SavingsDai reverts (the receiver check in _mint).
/// @property max_deposit_mint_reflect_reverting_deposits
rule entryToUnusableReceiverAlwaysReverts(env e, uint8 kind, uint256 amt, address receiver, uint16 code) {
    require receiver == 0 || receiver == currentContract, "the receivers the property names";
    entryCall@withrevert(e, kind, amt, receiver, code);
    assert lastReverted, "a deposit/mint to address(0) or SavingsDai succeeded";
}

/// @property max_deposit_mint_reflect_reverting_deposits
rule maxDepositZeroForUnusableReceiver(env e, address receiver) {
    require receiver == 0 || receiver == currentContract, "the receivers the property names";
    assert maxDeposit(e, receiver) == 0, "maxDeposit(r) > 0 although every deposit to r reverts";
}

/// @property max_deposit_mint_reflect_reverting_deposits
rule maxMintZeroForUnusableReceiver(env e, address receiver) {
    require receiver == 0 || receiver == currentContract, "the receivers the property names";
    assert maxMint(e, receiver) == 0, "maxMint(r) > 0 although every mint to r reverts";
}

/// @property max_deposit_mint_reflect_reverting_deposits
rule maxDepositAndMintZeroWhileDaiJoinCaged(env e, address receiver) {
    require !daiJoinLive, "property premise: DaiJoin caged (live == 0)";
    assert maxDeposit(e, receiver) == 0, "maxDeposit(r) > 0 while DaiJoin is caged";
    assert maxMint(e, receiver) == 0, "maxMint(r) > 0 while DaiJoin is caged";
}

// Witness (no property tag): with DaiJoin caged a positive deposit can still succeed (dss join.sol
// DaiJoin.join has no live check), which is evidence about the premise of the caged clause above.
rule witnessDepositSucceedsWhileDaiJoinCaged(env e, uint256 assets, address receiver) {
    require !daiJoinLive, "DaiJoin caged";
    uint256 s = deposit(e, assets, receiver);
    satisfy assets > 0 && s > 0;
}

// Caged clause, the reason maxDeposit/maxMint should be 0 while caged: every withdraw and redeem (of any
// amount, by anyone, to any receiver) reverts, because _burn always calls daiJoin.exit(receiver, assets)
// (SavingsDai.sol:262) and dss join.sol DaiJoin.exit starts with require(live == 1). DaiJoin.cage() sets
// live = 0 and live is set to 1 only in DaiJoin's constructor, so caging is permanent: DAI deposited while
// caged can never be taken out through SavingsDai.
/// @property max_deposit_mint_reflect_reverting_deposits
rule everyExitRevertsWhileDaiJoinCaged(env e, bool isRedeem, uint256 amt, address receiver, address owner) {
    require !daiJoinLive, "clause premise: DaiJoin caged (join.sol cage() sets live = 0, irreversible)";
    exitCall@withrevert(e, isRedeem, amt, receiver, owner);
    assert lastReverted, "a withdraw/redeem succeeded while DaiJoin is caged";
}

// General clause, receiver side: for any two receivers other than address(0) and SavingsDai, the same
// deposit/mint (every overload, same caller, amount and state) reverts for one iff it reverts for the
// other, and computes the same amount. So the receiver restricts entries only through the
// address(0)/SavingsDai check covered above.
/// @property max_deposit_mint_reflect_reverting_deposits
rule entryRevertIndependentOfValidReceiver(env e, uint8 kind, uint256 amt, address r1, address r2, uint16 code) {
    require r1 != 0 && r1 != currentContract && r2 != 0 && r2 != currentContract,
        "general clause: receivers other than the two the 'in particular' clause names";
    storage init = lastStorage;
    uint256 out1 = entryCall@withrevert(e, kind, amt, r1, code);
    bool rev1 = lastReverted;
    uint256 back = totalSupply() at init; // return to the pre-state
    uint256 out2 = entryCall@withrevert(e, kind, amt, r2, code);
    bool rev2 = lastReverted;
    assert rev1 <=> rev2, "whether a deposit/mint reverts depends on which valid receiver it names";
    assert !rev1 => out1 == out2, "a deposit/mint computes a different amount for a different valid receiver";
}

// General clause, vault side: for EVERY valid receiver r (maxDeposit(r) = maxMint(r) = 2^256-1 > 0), a
// deposit/mint of any amount succeeds whenever the caller has the DAI and allowance it needs, Maker
// operates normally and no number overflows - i.e. SavingsDai adds no vault-side restriction. In
// particular a positive deposit with a <= maxDeposit(r) exists that does not revert. The Maker facts are
// the dss invariants / "Maker operates normally" facts, each with its source; real Maker checks that the
// model drops (Vat.suck auth/sin/vice/debt (A2), rpow's internal overflow (A1)) are outside SavingsDai.
/// @property max_deposit_mint_reflect_reverting_deposits
rule entryToValidReceiverSucceedsWithoutVaultRestriction(env e, uint8 kind, uint256 amt, address receiver, uint16 code) {
    address vault = currentContract;
    address pot = currentContract.pot;
    address join = currentContract.daiJoin;
    address sender = e.msg.sender;
    mathint t = e.block.timestamp;

    requireInvariant vaultDaiAllowanceToDaiJoinIsMax();
    requireInvariant vaultVatAuthorisationsPersist();

    require receiver != 0 && receiver != vault, "general clause: any receiver other than address(0) and SavingsDai";
    require e.msg.value == 0, "deposit/mint are non-payable Solidity functions: a call carrying ETH is not a deposit";

    mathint chi = effectiveChiCVL(e.block.timestamp);
    require depsDistinct(),
        "deployment fact (Deploy.s.sol, Maker chainlog): pot, daiJoin, dai, vat are four distinct deployed contracts, none SavingsDai or 0; NOT checked by the constructor";
    requireRhoNotInFuture(e);
    require to_mathint(potChi) >= RAY(),
        "dss pot.sol: chi = ONE in the constructor and drip computes chi_ = _sub(tmp, chi), so chi never decreases";
    require t > to_mathint(potRho) => chi >= to_mathint(potChi),
        "Maker operates normally: Pot.drip's _sub(tmp, chi) succeeds (governance keeps dsr >= ONE; pot.sol cage sets dsr = ONE)";
    require to_mathint(vatDai[join]) >= daiSupply * RAY(),
        "dss join.sol/dai.sol: DaiJoin is the only DAI minter (A3) and holds ONE*wad Vat DAI for every wad of ERC-20 DAI it minted";
    require sender != vault => to_mathint(daiSupply) >= daiBal[sender] + daiBal[vault],
        "dss dai.sol: totalSupply == sum of balanceOf";
    require to_mathint(daiSupply) >= to_mathint(daiBal[sender]), "dss dai.sol: totalSupply == sum of balanceOf";

    mathint shares = isDepositKind(kind) ? (amt * RAY()) / chi : to_mathint(amt);
    mathint assets = isDepositKind(kind) ? to_mathint(amt) : (amt * chi + RAY() - 1) / RAY();

    // caller side (not a vault-side or receiver restriction): the caller holds and has approved the DAI
    require to_mathint(daiBal[sender]) >= assets, "caller-side condition: the caller holds the DAI the entry pulls";
    require sender == vault || to_mathint(daiAllow[sender][vault]) >= assets, "caller-side condition: the caller approved the DAI the entry pulls";

    // no overflow (numeric boundary, SavingsDai's and dss's checked arithmetic)
    require t > to_mathint(potRho) => rpowG(potDsr, require_uint256(t - potRho)) * potChi <= max_uint256, "no overflow: Pot.drip _mul(rpow, chi)";
    require t > to_mathint(potRho) => potPieTotal * (chi - potChi) + vatDai[pot] <= max_uint256, "no overflow: Pot.drip _mul(Pie, chi_) and Vat.suck dai[pot] add (vat.sol debt bound)";
    require amt * RAY() <= max_uint256 && amt * chi <= max_uint256, "no overflow: SavingsDai assets*RAY / shares*chi";
    require assets * RAY() <= max_uint256, "no overflow: DaiJoin.join mul(ONE, wad)";
    require vatDai[vault] + assets * RAY() <= max_uint256, "no overflow: Vat.move dai[vault] add (vat.sol debt bound)";
    require potPie[vault] + shares <= max_uint256 && potPieTotal + shares <= max_uint256, "no overflow: Pot.join pie/Pie adds";
    require shares * chi <= max_uint256 && vatDai[pot] + shares * chi + (t > to_mathint(potRho) ? potPieTotal * (chi - potChi) : 0) <= max_uint256,
        "no overflow: Pot.join mul(chi, wad) and Vat.move dai[pot] add (vat.sol debt bound)";

    uint256 maxIn = isDepositKind(kind) ? maxDeposit(e, receiver) : maxMint(e, receiver);
    entryCall@withrevert(e, kind, amt, receiver, code);
    bool reverted = lastReverted;
    assert amt <= maxIn, "the amount exceeds maxDeposit/maxMint";
    assert !reverted, "a deposit/mint to a valid receiver reverted for a reason other than the caller's DAI, Maker or overflow";
}

/* ================================================================================================
 * operations_use_rate_equal_to_drip_regardless_of_third_party_drip
 * ================================================================================================ */

/// @property operations_use_rate_equal_to_drip_regardless_of_third_party_drip
rule viewChiEqualsDripChi(env e) {
    requireRhoNotInFuture(e);
    requireRpowZeroIsRay(potDsr); // drip at now == rho computes rmul(rpow(dsr, 0), chi)
    uint256 viewChi = convertToAssets(e, RAYU()); // == effectiveChi(now)
    uint256 dripChi = potDripCVL(e);
    assert viewChi == dripChi, "the views' effectiveChi differs from the chi pot.drip() returns at the same timestamp";
}

/// @property operations_use_rate_equal_to_drip_regardless_of_third_party_drip
rule thirdPartyDripKeepsViews(env e, env ed, uint8 kind, uint256 x, address o) {
    require ed.block.timestamp == e.block.timestamp, "property premise: the third-party drip is in the same block";
    requireRhoNotInFuture(e);
    requireRpowZeroIsRay(potDsr); // drip at now == rho computes rmul(rpow(dsr, 0), chi)
    storage init = lastStorage;

    uint256 v1 = viewAt@withrevert(e, kind, x, o);
    bool r1 = lastReverted;

    uint256 back = totalSupply() at init; // return to the pre-state
    potDripCVL(ed);                       // a third party drips earlier in the block

    uint256 v2 = viewAt@withrevert(e, kind, x, o);
    bool r2 = lastReverted;

    assert r1 == r2, "a third-party drip changed whether a view reverts";
    assert !r1 => v1 == v2, "a third-party drip changed a view value";
}

/// @property operations_use_rate_equal_to_drip_regardless_of_third_party_drip
rule thirdPartyDripKeepsOperations(env e, env ed, uint8 kind, uint256 amt, address receiver, address owner, uint16 code) {
    require ed.block.timestamp == e.block.timestamp, "property premise: the third-party drip is in the same block";
    requireRhoNotInFuture(e);
    requireRpowZeroIsRay(potDsr); // drip at now == rho computes rmul(rpow(dsr, 0), chi)
    storage init = lastStorage;

    uint256 out1 = opCall(e, kind, amt, receiver, owner, code);

    uint256 back = totalSupply() at init; // return to the pre-state
    potDripCVL(ed);                       // a third party drips earlier in the block
    uint256 out2 = opCall(e, kind, amt, receiver, owner, code);

    assert out1 == out2, "a third-party drip changed the shares/assets an operation computes";
}

/* ================================================================================================
 * effective_chi_definition
 * ================================================================================================ */

/// @property effective_chi_definition
rule viewsUseEffectiveChi(env e, uint8 kind, uint256 x, address o) {
    mathint c = effectiveChiCVL(e.block.timestamp); // chi if now <= rho, else floor(rpow(dsr, now-rho)*chi/RAY)
    mathint S = totalSupply();
    mathint b = balanceOf(o);
    uint256 v = viewAt(e, kind, x, o);

    mathint expected;
    if (kind == 0) {
        expected = S * c / RAY();
    } else if (kind == 1 || kind == 3) {
        expected = x * RAY() / c;
    } else if (kind == 2 || kind == 6) {
        expected = x * c / RAY();
    } else if (kind == 4) {
        expected = x * c == 0 ? 0 : (x * c - 1) / RAY() + 1;   // ceil(x*c/RAY)
    } else if (kind == 5) {
        expected = x == 0 ? 0 : (x * RAY() - 1) / c + 1;      // ceil(x*RAY/c)
    } else {
        expected = b * c / RAY();
    }
    assert to_mathint(v) == expected, "a view does not compute with effectiveChi";
}

/// @property effective_chi_definition
rule effectiveChiIsChiWithoutAccrual(env e) {
    require to_mathint(e.block.timestamp) <= to_mathint(potRho) || to_mathint(potDsr) == RAY(),
        "property clauses: now <= rho, or dsr == RAY";
    if (e.block.timestamp > potRho) {
        requireRpowOfRayIsRay(require_uint256(e.block.timestamp - potRho));
    }
    uint256 chiNow = convertToAssets(e, RAYU()); // == effectiveChi(now)
    assert chiNow == potChi, "effectiveChi != pot.chi() although now <= rho or dsr == RAY";
}

/* ================================================================================================
 * view_and_operation_revert_consistency
 * The rate projection of the views is isolated by convertToAssets(0) (0 * chi / RAY cannot fail), the
 * rate refresh of the operations by redeem(0, r, o) (every other step of a zero redeem succeeds given
 * the three facts required below), and the chi each yields is read as convertToAssets(RAY) / pot.chi()
 * after the operation.
 * ================================================================================================ */

function requireZeroRedeemIsolatesRefresh(env e) {
    require daiJoinLive,
        "isolates the rate refresh: DaiJoin.exit(r, 0) requires live == 1 (join.sol); a caged DaiJoin is a different revert cause";
    requireInvariant vaultVatAuthorisationsPersist(); // Vat.move(SavingsDai, daiJoin, 0) inside DaiJoin.exit needs can[SavingsDai][daiJoin]
    require e.msg.value == 0, "views and redeem are both non-payable: a value-carrying call reverts in both";
}

/// @property view_and_operation_revert_consistency
rule viewProjectionAndRefreshRevertTogether(env e, address receiver, address owner) {
    requireZeroRedeemIsolatesRefresh(e);
    storage init = lastStorage;

    convertToAssets@withrevert(e, 0);
    bool viewReverted = lastReverted;

    redeem@withrevert(e, 0, receiver, owner) at init;
    bool refreshReverted = lastReverted;
    mathint opChi = potChi; // the chi the operation used: dripped (chi := tmp) or read

    uint256 viewChi = convertToAssets@withrevert(e, RAYU()) at init;
    bool viewChiReverted = lastReverted;

    assert viewReverted <=> refreshReverted, "the view projection and the operations' rate refresh disagree on reverting";
    assert (!refreshReverted && !viewChiReverted) => to_mathint(viewChi) == opChi, "view and operation use different chi";
}

// The same statement for the Pot states where Pot.drip itself cannot fail for Maker-internal reasons:
// dsr >= RAY (so drip's _sub(tmp, chi) succeeds) and Vat.suck's additions fit. What remains is the
// claim that no rho gap or dsr makes one path overflow in rpow or divide by a zero chi while the other
// does not.
/// @property view_and_operation_revert_consistency
rule viewProjectionAndRefreshRevertTogetherWhenDripCannotFail(env e, address receiver, address owner) {
    requireZeroRedeemIsolatesRefresh(e);
    require to_mathint(potDsr) >= RAY(), "scope of this rule: dsr >= RAY (see the strict rule above for dsr < RAY)";
    mathint t = e.block.timestamp;
    if (t > potRho) {
        requireRpowAtLeastRay(potDsr, require_uint256(t - potRho));
        mathint c = effectiveChiCVL(e.block.timestamp);
        require vatDai[currentContract.pot] + potPieTotal * (c - potChi) <= max_uint256,
            "scope of this rule: Vat.suck in drip fits (dss vat.sol: debt == sum of dai, uint256 with checked add)";
    }
    storage init = lastStorage;

    convertToAssets@withrevert(e, 0);
    bool viewReverted = lastReverted;

    redeem@withrevert(e, 0, receiver, owner) at init;
    bool refreshReverted = lastReverted;
    mathint opChi = potChi;

    uint256 viewChi = convertToAssets@withrevert(e, RAYU()) at init;
    bool viewChiReverted = lastReverted;

    assert viewReverted <=> refreshReverted, "the view projection and the operations' rate refresh disagree on reverting";
    assert (!refreshReverted && !viewChiReverted) => to_mathint(viewChi) == opChi, "view and operation use different chi";
}

// The strict statement restricted to reachable Pot states with a one-second gap, where rpow's value is
// known exactly (R4: rpow(dsr, 1) == dsr), so a counterexample here uses the real rpow value. Expected to
// fail with dsr < RAY (finding): this shows the mismatch of the strict rule is not an artefact of an
// unreachable chi or of an arbitrary rpowG value.
/// @property view_and_operation_revert_consistency
rule viewProjectionAndRefreshRevertTogetherReachable(env e, address receiver, address owner) {
    requireZeroRedeemIsolatesRefresh(e);
    require to_mathint(potChi) >= RAY(),
        "dss pot.sol: chi = ONE in the constructor and drip computes chi_ = _sub(tmp, chi), so chi never decreases";
    require to_mathint(e.block.timestamp) == potRho + 1,
        "scope of this rule: a one-second rho gap (rho <= now holds: pot.sol sets rho = now in constructor/drip), where rpow's value is known by R4";
    requireRpowOfOneIsSelf(potDsr);
    mathint c = effectiveChiCVL(e.block.timestamp);
    require vatDai[currentContract.pot] + potPieTotal * (c - potChi) <= max_uint256,
        "dss vat.sol: debt (uint256, checked add in suck) == sum of dai[u], including what drip's suck adds, so Vat.suck in drip fits";
    storage init = lastStorage;

    convertToAssets@withrevert(e, 0);
    bool viewReverted = lastReverted;

    redeem@withrevert(e, 0, receiver, owner) at init;
    bool refreshReverted = lastReverted;
    mathint opChi = potChi;

    uint256 viewChi = convertToAssets@withrevert(e, RAYU()) at init;
    bool viewChiReverted = lastReverted;

    assert viewReverted <=> refreshReverted, "the view projection and the operations' rate refresh disagree on reverting";
    assert (!refreshReverted && !viewChiReverted) => to_mathint(viewChi) == opChi, "view and operation use different chi";
}

/* ================================================================================================
 * share_value_continuous_across_dsr_change
 * Governance's dsr change in block `now`: Pot.file requires rho == now, so a drip runs first when
 * rho < now. The "before" values are taken before that drip.
 * ================================================================================================ */

function govDripThenFile(env e, uint256 newDsr) {
    if (e.block.timestamp > potRho) {
        potDripCVL(e);
    }
    potFileDsrCVL(e, newDsr);
}

/// @property share_value_continuous_across_dsr_change
rule dsrChangeKeepsViews(env e, env eg, uint256 newDsr, uint8 kind, uint256 x, address o) {
    require eg.block.timestamp == e.block.timestamp, "property premise: the dsr change is in the same block";
    requireRhoNotInFuture(e);
    storage init = lastStorage;

    uint256 v1 = viewAt@withrevert(e, kind, x, o);
    bool r1 = lastReverted;

    uint256 back = totalSupply() at init; // return to the pre-state
    govDripThenFile(eg, newDsr);

    uint256 v2 = viewAt@withrevert(e, kind, x, o);
    bool r2 = lastReverted;

    assert r1 == r2, "a dsr change changed whether a view reverts";
    assert !r1 => v1 == v2, "a dsr change changed a view value in the same block";
}

/// @property share_value_continuous_across_dsr_change
rule dsrChangeKeepsOperations(env e, env eg, uint256 newDsr, uint8 kind, uint256 amt, address receiver, address owner, uint16 code) {
    require eg.block.timestamp == e.block.timestamp, "property premise: the dsr change is in the same block";
    requireRhoNotInFuture(e);
    storage init = lastStorage;

    uint256 out1 = opCall(e, kind, amt, receiver, owner, code);

    uint256 back = totalSupply() at init; // return to the pre-state
    govDripThenFile(eg, newDsr);
    uint256 out2 = opCall(e, kind, amt, receiver, owner, code);

    assert out1 == out2, "an operation just before and just after a dsr change was priced differently";
}

/// @property share_value_continuous_across_dsr_change
rule accrualUsesDsrInForce(env eg, env e2, uint256 newDsr) {
    requireRhoNotInFuture(eg);
    require eg.block.timestamp <= e2.block.timestamp, "the later observation";
    uint256 oldDsr = potDsr;
    uint256 rho0 = potRho;
    uint256 chi0 = potChi;
    mathint t1 = eg.block.timestamp;
    mathint t2 = e2.block.timestamp;

    govDripThenFile(eg, newDsr);
    uint256 chiLater = convertToAssets(e2, RAYU()); // == effectiveChi(t2)

    // (rho0, t1] accrues at the old dsr, (t1, t2] at the new one.
    mathint chi1 = t1 > to_mathint(rho0) ? rpowG(oldDsr, require_uint256(t1 - rho0)) * chi0 / RAY() : to_mathint(chi0);
    mathint expected = t2 > t1 ? rpowG(newDsr, require_uint256(t2 - t1)) * chi1 / RAY() : chi1;
    assert to_mathint(chiLater) == expected, "accrual across a dsr change does not use the dsr in force in each interval";
}

/* ================================================================================================
 * no_operation_decreases_share_value
 * (convertToAssetsNonDecreasingOverTime above covers a third-party pot.drip and time passing)
 * ================================================================================================ */

/// @property no_operation_decreases_share_value
rule noOperationDecreasesShareValueSameBlock(env e, env ev, method f, calldataarg args, uint256 x) {
    require to_mathint(potDsr) >= RAY(), "property premise: pot.dsr >= RAY";
    require ev.block.timestamp == e.block.timestamp, "within one block";
    uint256 v1 = convertToAssets(ev, x);
    f(e, args);
    uint256 v2 = convertToAssets(ev, x);
    assert v2 >= v1, "a SavingsDai entry point decreased convertToAssets(x) within the block";
}

/// @property no_operation_decreases_share_value
rule noOperationDecreasesShareValueOverTime(env e1, env e, env e3, method f, calldataarg args, uint256 x) {
    require to_mathint(potDsr) >= RAY(), "property premise: pot.dsr >= RAY";
    requireRhoNotInFuture(e1);
    require e1.block.timestamp <= e.block.timestamp && e.block.timestamp <= e3.block.timestamp,
        "the call happens between the two observations, time advancing";
    requireAccrualFacts(potDsr, potRho, e1.block.timestamp, e.block.timestamp, e3.block.timestamp);

    uint256 v1 = convertToAssets(e1, x);
    f(e, args);
    uint256 v2 = convertToAssets(e3, x);
    assert v2 >= v1, "convertToAssets(x) decreased across a SavingsDai call and the passage of time";
}

/* ================================================================================================
 * deposit_shares_never_exceed_asset_value
 * ================================================================================================ */

/// @property deposit_shares_never_exceed_asset_value, operations_use_rate_equal_to_drip_regardless_of_third_party_drip
rule depositSharesAreFloorOfValue(env e, bool ref, uint256 assets, address receiver, uint16 code) {
    mathint c = effectiveChiCVL(e.block.timestamp);
    uint256 s = depositCall(e, ref, assets, receiver, code);
    assert s * c <= assets * RAY(), "deposit minted shares worth more than the assets";
    assert (s + 1) * c > assets * RAY(), "deposit did not mint the largest such number of shares";
}

/// @property deposit_shares_never_exceed_asset_value
rule convertToSharesIsFloorOfValue(env e, uint256 assets) {
    mathint c = effectiveChiCVL(e.block.timestamp);
    uint256 s = convertToShares(e, assets);
    assert s * c <= assets * RAY(), "convertToShares gives shares worth more than the assets";
    assert (s + 1) * c > assets * RAY(), "convertToShares is not the largest such number of shares";
}

/* ================================================================================================
 * redeem_assets_never_exceed_share_value
 * ================================================================================================ */

/// @property redeem_assets_never_exceed_share_value, operations_use_rate_equal_to_drip_regardless_of_third_party_drip
rule redeemAssetsAreFloorOfValue(env e, uint256 shares, address receiver, address owner) {
    mathint c = effectiveChiCVL(e.block.timestamp);
    uint256 a = redeem(e, shares, receiver, owner);
    assert a * RAY() <= shares * c, "redeem paid more than the shares are worth";
    assert (a + 1) * RAY() > shares * c, "redeem did not pay the largest such amount";
}

/// @property redeem_assets_never_exceed_share_value
rule convertToAssetsIsFloorOfValue(env e, uint256 shares) {
    mathint c = effectiveChiCVL(e.block.timestamp);
    uint256 a = convertToAssets(e, shares);
    assert a * RAY() <= shares * c, "convertToAssets gives more than the shares are worth";
    assert (a + 1) * RAY() > shares * c, "convertToAssets is not the largest such amount";
}

/* ================================================================================================
 * mint_charges_at_least_share_value
 * ================================================================================================ */

/// @property mint_charges_at_least_share_value, operations_use_rate_equal_to_drip_regardless_of_third_party_drip
rule mintChargesCeilOfValue(env e, bool ref, uint256 shares, address receiver, uint16 code) {
    mathint c = effectiveChiCVL(e.block.timestamp);
    uint256 a = mintCall(e, ref, shares, receiver, code);
    assert a * RAY() >= shares * c, "mint charged less than the shares are worth";
    assert (a - 1) * RAY() < shares * c, "mint did not charge the smallest such amount";
}

/// @property mint_charges_at_least_share_value
rule previewMintIsCeilOfValue(env e, uint256 shares) {
    mathint c = effectiveChiCVL(e.block.timestamp);
    uint256 a = previewMint(e, shares);
    assert a * RAY() >= shares * c, "previewMint is less than the shares are worth";
    assert (a - 1) * RAY() < shares * c, "previewMint is not the smallest such amount";
}

/// @property mint_charges_at_least_share_value
rule previewMintWithinOneOfConvertToAssets(env e, uint256 shares) {
    uint256 m = previewMint(e, shares);
    uint256 c = convertToAssets(e, shares);
    assert m >= c, "previewMint(s) < convertToAssets(s)";
    assert m - c <= 1, "previewMint(s) - convertToAssets(s) > 1";
}

/// @property mint_charges_at_least_share_value
rule mintOfPositiveSharesChargesPositive(env e, bool ref, uint256 shares, address receiver, uint16 code) {
    require shares > 0, "property clause: mint(s > 0)";
    require effectiveChiCVL(e.block.timestamp) > 0, "property clause: chi > 0";
    uint256 a = mintCall(e, ref, shares, receiver, code);
    assert a > 0, "mint of a positive number of shares charged zero assets";
}

/* ================================================================================================
 * withdraw_burns_at_least_asset_value
 * ================================================================================================ */

/// @property withdraw_burns_at_least_asset_value, operations_use_rate_equal_to_drip_regardless_of_third_party_drip
rule withdrawBurnsCeilOfValue(env e, uint256 assets, address receiver, address owner) {
    mathint c = effectiveChiCVL(e.block.timestamp);
    uint256 s = withdraw(e, assets, receiver, owner);
    assert s * c >= assets * RAY(), "withdraw burned shares worth less than the assets";
    assert s == 0 || (s - 1) * c < assets * RAY(), "withdraw did not burn the smallest such number of shares";
}

/// @property withdraw_burns_at_least_asset_value
rule previewWithdrawIsCeilOfValue(env e, uint256 assets) {
    mathint c = effectiveChiCVL(e.block.timestamp);
    uint256 s = previewWithdraw(e, assets);
    assert s * c >= assets * RAY(), "previewWithdraw is worth less than the assets";
    assert s == 0 || (s - 1) * c < assets * RAY(), "previewWithdraw is not the smallest such number of shares";
}

/// @property withdraw_burns_at_least_asset_value
rule previewWithdrawWithinOneOfConvertToShares(env e, uint256 assets) {
    uint256 w = previewWithdraw(e, assets);
    uint256 c = convertToShares(e, assets);
    assert w >= c, "previewWithdraw(a) < convertToShares(a)";
    assert w - c <= 1, "previewWithdraw(a) - convertToShares(a) > 1";
}

/// @property withdraw_burns_at_least_asset_value
rule withdrawOfPositiveAssetsBurnsOrReverts(env e, uint256 assets, address receiver, address owner) {
    require assets > 0, "property clause: withdraw(assets > 0)";
    require effectiveChiCVL(e.block.timestamp) > 0, "property clause: chi > 0";
    uint256 s = withdraw@withrevert(e, assets, receiver, owner);
    bool reverted = lastReverted;
    assert reverted || s >= 1, "positive DAI left the vault without burning a share";
}

/* ================================================================================================
 * operations_never_move_value_from_remaining_holders
 * The DAI moved is measured on the Dai ledger: pulled from msg.sender by an entry, received by the
 * receiver on an exit.
 * ================================================================================================ */

/// @property operations_never_move_value_from_remaining_holders
rule depositRaisesTotalAssetsByAtMostPulled(env e, bool ref, uint256 assets, address receiver, uint16 code) {
    uint256 taBefore = totalAssets(e);
    mathint payerBefore = daiBal[e.msg.sender];
    depositCall(e, ref, assets, receiver, code);
    mathint pulled = payerBefore - daiBal[e.msg.sender];
    uint256 taAfter = totalAssets(e);
    assert taAfter <= taBefore + pulled, "deposit raised totalAssets by more than the DAI it pulled";
}

/// @property operations_never_move_value_from_remaining_holders
rule mintRaisesTotalAssetsByAtMostPulled(env e, bool ref, uint256 shares, address receiver, uint16 code) {
    uint256 taBefore = totalAssets(e);
    mathint payerBefore = daiBal[e.msg.sender];
    mintCall(e, ref, shares, receiver, code);
    mathint pulled = payerBefore - daiBal[e.msg.sender];
    uint256 taAfter = totalAssets(e);
    assert taAfter <= taBefore + pulled, "mint raised totalAssets by more than the DAI it pulled";
}

/// @property operations_never_move_value_from_remaining_holders
rule withdrawLowersTotalAssetsByAtLeastSent(env e, uint256 assets, address receiver, address owner) {
    requireInvariant totalSupplyIsSumOfBalances(); // _burn's unchecked totalSupply - shares needs balance <= totalSupply
    uint256 taBefore = totalAssets(e);
    mathint recvBefore = daiBal[receiver];
    withdraw(e, assets, receiver, owner);
    mathint sent = daiBal[receiver] - recvBefore;
    uint256 taAfter = totalAssets(e);
    assert taBefore - taAfter >= sent, "withdraw lowered totalAssets by less than the DAI it sent";
}

/// @property operations_never_move_value_from_remaining_holders
rule redeemLowersTotalAssetsByAtLeastSent(env e, uint256 shares, address receiver, address owner) {
    requireInvariant totalSupplyIsSumOfBalances(); // _burn's unchecked totalSupply - shares needs balance <= totalSupply
    uint256 taBefore = totalAssets(e);
    mathint recvBefore = daiBal[receiver];
    redeem(e, shares, receiver, owner);
    mathint sent = daiBal[receiver] - recvBefore;
    uint256 taAfter = totalAssets(e);
    assert taBefore - taAfter >= sent, "redeem lowered totalAssets by less than the DAI it sent";
}

/* ================================================================================================
 * max_exit_feasible_and_live
 * ================================================================================================ */

/// @property max_exit_feasible_and_live
rule previewWithdrawOfMaxWithdrawWithinBalance(env e, address owner) {
    require e.msg.value == 0, "views are non-payable; a read carries no ETH";
    uint256 m = maxWithdraw(e, owner);
    uint256 p = previewWithdraw@withrevert(e, m);
    bool reverted = lastReverted;
    assert !reverted, "previewWithdraw(maxWithdraw(o)) reverted";
    assert p <= balanceOf(owner), "previewWithdraw(maxWithdraw(o)) > balanceOf[o]";
}

// "Maker dependencies operate normally and nothing changes in the block": the facts each Maker call on
// the exit path needs to succeed, each an invariant of dss @ fa4f6630 or the premise as named.
function requireMakerNormalForOwnerExit(env e, address owner, address receiver) {
    address pot = currentContract.pot;
    address join = currentContract.daiJoin;
    require depsDistinct(),
        "deployment fact (Deploy.s.sol, Maker chainlog): pot, daiJoin, dai, vat are four distinct deployed contracts, none SavingsDai or 0; NOT checked by the constructor";
    requireInvariant totalSupplyIsSumOfBalances();
    requireInvariant totalSupplyEqualsVaultPie();
    requireInvariant vaultVatAuthorisationsPersist();
    require e.msg.value == 0, "withdraw/redeem are non-payable: a call carrying ETH is not an exit attempt";
    require e.msg.sender == owner, "property premise: the owner's own call";
    requireRhoNotInFuture(e);
    require to_mathint(potChi) >= RAY(),
        "dss pot.sol: chi = ONE in the constructor and drip computes chi_ = _sub(tmp, chi), so chi never decreases";
    require daiJoinLive,
        "property premise 'Maker dependencies operate normally': DaiJoin.exit requires live == 1 (join.sol); only a governance DaiJoin.cage clears it";
    require to_mathint(potPieTotal) >= to_mathint(potPie[currentContract]),
        "dss pot.sol: Pie is the sum of pie[a]; join/exit change pie[msg.sender] and Pie by the same wad with checked math";
    mathint t = e.block.timestamp;
    mathint c = effectiveChiCVL(e.block.timestamp);
    if (t > to_mathint(potRho)) {
        require rpowG(potDsr, require_uint256(t - potRho)) * potChi <= max_uint256,
            "property premise 'Maker operates normally': Pot.drip's _mul(rpow, chi) does not overflow (design doc 'Reverts and acceptable limits': numeric boundary)";
        require c >= to_mathint(potChi),
            "property premise 'Maker operates normally': Pot.drip's _sub(tmp, chi) succeeds (governance keeps dsr >= ONE; pot.sol cage sets dsr = ONE)";
    }
    require to_mathint(vatDai[pot]) >= potPieTotal * potChi,
        "dss pot.sol: Pot solvency - join moves chi*wad in, drip sucks Pie*(tmp-chi) in, exit moves chi*wad out, so vat.dai(pot) >= Pie*chi";
    require vatDai[pot] + potPieTotal * (c - potChi) + vatDai[currentContract] + vatDai[join] <= max_uint256,
        "dss vat.sol: debt (uint256, checked add in suck) == sum of dai[u] over all u, including the Pie*(tmp-chi) that drip's suck adds; pot, SavingsDai, daiJoin are distinct";
    require daiSupply * RAY() <= to_mathint(vatDai[join]),
        "dss join.sol/dai.sol: DaiJoin is the only DAI minter (A3) and holds ONE*wad Vat DAI for every wad of ERC-20 DAI it minted; burns only lower supply";
    require daiBal[receiver] <= daiSupply,
        "dss dai.sol: totalSupply == sum of balanceOf (mint/burn change both by wad, transfer preserves the sum)";
}

/// @property max_exit_feasible_and_live
rule redeemOfMaxRedeemSucceeds(env e, address owner, address receiver) {
    requireMakerNormalForOwnerExit(e, owner, receiver);
    uint256 m = maxRedeem@withrevert(e, owner);
    assert !lastReverted, "maxRedeem(o) reverted";
    redeem@withrevert(e, m, receiver, owner);
    assert !lastReverted, "the owner's redeem(maxRedeem(o)) reverted";
}

/// @property max_exit_feasible_and_live
rule withdrawOfMaxWithdrawSucceeds(env e, address owner, address receiver) {
    requireMakerNormalForOwnerExit(e, owner, receiver);
    uint256 m = maxWithdraw@withrevert(e, owner);
    assert !lastReverted, "maxWithdraw(o) reverted";
    withdraw@withrevert(e, m, receiver, owner);
    assert !lastReverted, "the owner's withdraw(maxWithdraw(o)) reverted";
}

/* ================================================================================================
 * total_assets_definition
 * ================================================================================================ */

/// @property total_assets_definition, sum_of_holder_values_bounded_by_total_assets
rule totalAssetsDefinition(env e) {
    uint256 supply = totalSupply();
    mathint c = effectiveChiCVL(e.block.timestamp);

    uint256 ta = totalAssets@withrevert(e);
    bool taReverted = lastReverted;
    uint256 ca = convertToAssets@withrevert(e, supply);
    bool caReverted = lastReverted;

    assert taReverted == caReverted, "totalAssets and convertToAssets(totalSupply) disagree on reverting";
    assert !taReverted => ta == ca, "totalAssets != convertToAssets(totalSupply)";
    assert !taReverted => to_mathint(ta) == supply * c / RAY(), "totalAssets != floor(totalSupply*effectiveChi/RAY)";
}

/* ================================================================================================
 * sum_of_holder_values_bounded_by_total_assets
 * Three distinct owners. Any larger set follows by induction from this argument's two ingredients,
 * superadditivity of convertToAssets (splitConvertToAssets) and its monotonicity
 * (convertToAssetsMonotone via viewsMonotoneInInput), with the set's balances summing to <= totalSupply.
 * ================================================================================================ */

/// @property sum_of_holder_values_bounded_by_total_assets
rule sumOfMaxWithdrawAtMostTotalAssets(env e, address o1, address o2, address o3) {
    require o1 != o2 && o1 != o3 && o2 != o3, "property premise: distinct owners";
    requireInvariant totalSupplyIsSumOfBalances();
    require balanceOf(o1) + balanceOf(o2) + balanceOf(o3) <= to_mathint(totalSupply()),
        "invariants.spec totalSupplyIsSumOfBalances: totalSupply is the sum of balanceOf over ALL addresses, each >= 0, so the balances of three distinct addresses sum to at most totalSupply";
    uint256 w1 = maxWithdraw(e, o1);
    uint256 w2 = maxWithdraw(e, o2);
    uint256 w3 = maxWithdraw(e, o3);
    uint256 ta = totalAssets(e);
    assert w1 + w2 + w3 <= to_mathint(ta), "the sum of maxWithdraw over distinct owners exceeds totalAssets";
}

/* ================================================================================================
 * pricing_monotonic_in_input
 * ================================================================================================ */

/// @property pricing_monotonic_in_input, sum_of_holder_values_bounded_by_total_assets
rule viewsMonotoneInInput(env e, uint8 kind, uint256 x1, uint256 x2) {
    require x1 <= x2, "two inputs, the second at least the first";
    uint256 v1 = priceView(e, kind, x1);
    uint256 v2 = priceView(e, kind, x2);
    assert v1 <= v2, "a pricing view decreased when its input increased";
}

/// @property pricing_monotonic_in_input
rule entriesMonotoneInInput(env e, uint8 kind, uint256 x1, uint256 x2, address receiver, uint16 code) {
    require x1 <= x2, "two inputs, the second at least the first";
    storage init = lastStorage;
    uint256 o1 = entryCall(e, kind, x1, receiver, code);
    uint256 back = totalSupply() at init; // return to the pre-state
    uint256 o2 = entryCall(e, kind, x2, receiver, code);
    assert o1 <= o2, "deposit shares / mint charge decreased when the input increased";
}

/// @property pricing_monotonic_in_input
rule exitsMonotoneInInput(env e, bool isRedeem, uint256 x1, uint256 x2, address receiver, address owner) {
    require x1 <= x2, "two inputs, the second at least the first";
    storage init = lastStorage;
    uint256 o1 = exitCall(e, isRedeem, x1, receiver, owner);
    uint256 back = totalSupply() at init; // return to the pre-state
    uint256 o2 = exitCall(e, isRedeem, x2, receiver, owner);
    assert o1 <= o2, "redeem output / withdraw burn decreased when the input increased";
}

/// @property pricing_monotonic_in_input
rule zeroInputGivesZeroInViews(env e, uint8 kind) {
    uint256 v = priceView(e, kind, 0);
    assert v == 0, "a pricing view returned non-zero for input 0";
}

/// @property pricing_monotonic_in_input
rule zeroInputGivesZeroInOperations(env e, uint8 kind, address receiver, address owner, uint16 code) {
    uint256 out = opCall(e, kind, 0, receiver, owner, code);
    assert out == 0, "an operation returned non-zero for input 0";
}

/* ================================================================================================
 * preview_equals_operation_result
 * ================================================================================================ */

/// @property preview_equals_operation_result
rule depositReturnsPreviewDeposit(env e, bool ref, uint256 assets, address receiver, uint16 code) {
    uint256 p = previewDeposit(e, assets);
    uint256 s = depositCall(e, ref, assets, receiver, code);
    assert s == p, "deposit(a) != previewDeposit(a)";
}

/// @property preview_equals_operation_result
rule mintPullsPreviewMint(env e, bool ref, uint256 shares, address receiver, uint16 code) {
    uint256 p = previewMint(e, shares);
    mathint payerBefore = daiBal[e.msg.sender];
    uint256 a = mintCall(e, ref, shares, receiver, code);
    assert a == p, "mint(s) returned an amount != previewMint(s)";
    assert payerBefore - daiBal[e.msg.sender] == to_mathint(p), "mint(s) pulled an amount != previewMint(s)";
}

/// @property preview_equals_operation_result
rule withdrawBurnsPreviewWithdraw(env e, uint256 assets, address receiver, address owner) {
    uint256 p = previewWithdraw(e, assets);
    mathint balBefore = balanceOf(owner);
    uint256 s = withdraw(e, assets, receiver, owner);
    assert s == p, "withdraw(a) returned an amount != previewWithdraw(a)";
    assert balBefore - balanceOf(owner) == to_mathint(p), "withdraw(a) burned an amount != previewWithdraw(a)";
}

/// @property preview_equals_operation_result
rule redeemReturnsPreviewRedeem(env e, uint256 shares, address receiver, address owner) {
    uint256 p = previewRedeem(e, shares);
    uint256 a = redeem(e, shares, receiver, owner);
    assert a == p, "redeem(s) != previewRedeem(s)";
}

/* ================================================================================================
 * unit_rate_identity
 * ================================================================================================ */

/// @property unit_rate_identity
rule unitRateIdentity(env e, uint256 x) {
    require effectiveChiCVL(e.block.timestamp) == RAY(), "property premise: effectiveChi == RAY";
    uint256 cs = convertToShares@withrevert(e, x);
    bool csReverted = lastReverted;
    uint256 ca = convertToAssets@withrevert(e, x);
    bool caReverted = lastReverted;
    uint256 pm = previewMint@withrevert(e, x);
    bool pmReverted = lastReverted;
    uint256 pw = previewWithdraw@withrevert(e, x);
    bool pwReverted = lastReverted;
    uint256 ta = totalAssets@withrevert(e);
    bool taReverted = lastReverted;
    assert !csReverted => cs == x, "convertToShares(x) != x at unit rate";
    assert !caReverted => ca == x, "convertToAssets(x) != x at unit rate";
    assert !pmReverted => pm == x, "previewMint(x) != x at unit rate";
    assert !pwReverted => pw == x, "previewWithdraw(x) != x at unit rate";
    assert !taReverted => ta == totalSupply(), "totalAssets != totalSupply at unit rate";
}

/* ================================================================================================
 * views_do_not_modify_state
 * ================================================================================================ */

/// @property views_do_not_modify_state
rule viewsDoNotModifyState(env e, method f, calldataarg args) filtered { f -> f.isView } {
    storage before = lastStorage;
    mathint callsBefore = callsFromVault;
    mathint dripsBefore = dripCallsFromVault;
    f(e, args);
    assert lastStorage[savingsDai] == before[savingsDai], "a view changed SavingsDai storage";
    assert lastStorage[potChi] == before[potChi] && lastStorage[potRho] == before[potRho]
        && lastStorage[potDsr] == before[potDsr] && lastStorage[potPie] == before[potPie]
        && lastStorage[potPieTotal] == before[potPieTotal], "a view changed Pot state";
    assert dripCallsFromVault == dripsBefore, "a view called pot.drip()";
    assert callsFromVault == callsBefore, "a view made a state-changing external call";
}

/* ================================================================================================
 * preview_deposit_redeem_equal_conversions
 * ================================================================================================ */

/// @property preview_deposit_redeem_equal_conversions
rule previewDepositRedeemEqualConversions(env e, uint256 a, uint256 s) {
    uint256 pd = previewDeposit@withrevert(e, a);
    bool pdReverted = lastReverted;
    uint256 cs = convertToShares@withrevert(e, a);
    bool csReverted = lastReverted;
    uint256 pr = previewRedeem@withrevert(e, s);
    bool prReverted = lastReverted;
    uint256 ca = convertToAssets@withrevert(e, s);
    bool caReverted = lastReverted;
    assert pdReverted == csReverted && (!pdReverted => pd == cs), "previewDeposit(a) != convertToShares(a)";
    assert prReverted == caReverted && (!prReverted => pr == ca), "previewRedeem(s) != convertToAssets(s)";
}

/* ================================================================================================
 * max_limits_values
 * ================================================================================================ */

/// @property max_limits_values, sum_of_holder_values_bounded_by_total_assets
rule maxLimitsValues(env e, address r, address o) {
    uint256 bal = balanceOf(o);
    uint256 md = maxDeposit@withrevert(e, r);
    bool mdReverted = lastReverted;
    uint256 mm = maxMint@withrevert(e, r);
    bool mmReverted = lastReverted;
    uint256 mr = maxRedeem@withrevert(e, o);
    bool mrReverted = lastReverted;
    uint256 mw = maxWithdraw@withrevert(e, o);
    bool mwReverted = lastReverted;
    uint256 cw = convertToAssets@withrevert(e, bal);
    bool cwReverted = lastReverted;
    assert !mdReverted => md == max_uint256, "maxDeposit != type(uint256).max";
    assert !mmReverted => mm == max_uint256, "maxMint != type(uint256).max";
    assert !mrReverted => mr == bal, "maxRedeem(o) != balanceOf[o]";
    assert mwReverted == cwReverted && (!mwReverted => mw == cw), "maxWithdraw(o) != convertToAssets(balanceOf[o])";
}

/* ================================================================================================
 * views_do_not_revert_where_actions_work
 * ================================================================================================ */

/// @property views_do_not_revert_where_actions_work
rule maxDepositMintRedeemNeverRevert(env e, address a) {
    require e.msg.value == 0, "these are non-payable view/pure functions: a read carries no ETH (a value-carrying call is rejected by Solidity's non-payable check)";
    maxDeposit@withrevert(e, a);
    assert !lastReverted, "maxDeposit reverted";
    maxMint@withrevert(e, a);
    assert !lastReverted, "maxMint reverted";
    maxRedeem@withrevert(e, a);
    assert !lastReverted, "maxRedeem reverted";
}

// NARROWER (recorded in property_rules.json / commentary): (1) _rpow is the uninterpreted rpowG (A1),
// which drops rpow's internal overflow reverts (SavingsDai.sol:127 mul(x,x), 129 add(xx,half),
// 133 mul(z,x), 135 add(zx,half)); the property's premises do not exclude them, so this VERIFIED result
// does not cover those reverts. For chi >= ONE the uncovered case is confined to the last-step
// zx + half overflow with rpow = floor(2^256/RAY) and chi == ONE (any other internal overflow makes
// rpow*chi overflow, which the premise excludes). (2) chi >= ONE restricts the rule to reachable Pot states.
/// @property views_do_not_revert_where_actions_work
rule viewsDoNotRevertUnderPremises(env e, uint8 kind, uint256 x, address o) {
    require e.msg.value == 0, "these are non-payable view functions: a read carries no ETH (a value-carrying call is rejected by Solidity's non-payable check)";
    require to_mathint(potChi) >= RAY(),
        "dss pot.sol: chi = ONE in the constructor and drip computes chi_ = _sub(tmp, chi), so chi never decreases (restricts to reachable chi: recorded as narrower)";
    mathint t = e.block.timestamp;
    mathint c = effectiveChiCVL(e.block.timestamp);
    require c > 0, "property premise: effectiveChi > 0";
    if (t > to_mathint(potRho)) {
        require rpowG(potDsr, require_uint256(t - potRho)) * potChi <= max_uint256,
            "property premise: rpow(dsr, t-rho)*chi does not overflow";
    }
    require x * RAY() <= max_uint256, "property premise: assets*RAY does not overflow";
    require x * c <= max_uint256, "property premise: shares*effectiveChi does not overflow";
    require totalSupply() * c <= max_uint256, "property premise: shares*effectiveChi does not overflow (totalAssets: shares = totalSupply)";
    require balanceOf(o) * c <= max_uint256, "property premise: shares*effectiveChi does not overflow (maxWithdraw: shares = balanceOf[o])";
    viewAt@withrevert(e, kind, x, o);
    assert !lastReverted, "a view reverted although the premises hold";
}

/// @property views_do_not_revert_where_actions_work
rule operationSuccessImpliesViewsSucceed(env e, uint8 kind, uint256 amt, address receiver, address owner, uint16 code) {
    require potChi > 0,
        "dss pot.sol: chi = ONE in the constructor and drip only replaces chi by tmp after _sub(tmp, chi) succeeds, so chi >= ONE > 0";
    storage init = lastStorage;
    opCall(e, kind, amt, receiver, owner, code);

    bool previewReverted;
    bool convertReverted;
    if (kind < 2) {
        previewDeposit@withrevert(e, amt) at init;
        previewReverted = lastReverted;
        convertToShares@withrevert(e, amt) at init;
        convertReverted = lastReverted;
    } else if (kind < 4) {
        previewMint@withrevert(e, amt) at init;
        previewReverted = lastReverted;
        convertToAssets@withrevert(e, amt) at init;
        convertReverted = lastReverted;
    } else if (kind == 4) {
        previewWithdraw@withrevert(e, amt) at init;
        previewReverted = lastReverted;
        convertToShares@withrevert(e, amt) at init;
        convertReverted = lastReverted;
    } else {
        previewRedeem@withrevert(e, amt) at init;
        previewReverted = lastReverted;
        convertToAssets@withrevert(e, amt) at init;
        convertReverted = lastReverted;
    }
    assert !previewReverted, "the operation succeeded but its preview reverts in the pre-state";
    assert !convertReverted, "the operation succeeded but its convert view reverts in the pre-state";
}

/* ================================================================================================
 * max_exit_limits_tight
 * ================================================================================================ */

/// @property max_exit_limits_tight
rule previewWithdrawAboveMaxWithdrawExceedsBalance(env e, address owner) {
    uint256 m = maxWithdraw(e, owner);
    uint256 p = previewWithdraw(e, require_uint256(m + 1)); // premise: no overflow (m+1 is a uint256 and the view succeeds)
    assert p > balanceOf(owner), "previewWithdraw(maxWithdraw(o)+1) <= balanceOf[o]";
}

/// @property max_exit_limits_tight
rule withdrawAboveMaxWithdrawReverts(env e, address owner, address receiver) {
    require e.msg.sender == owner, "property premise: the owner's call";
    uint256 m = maxWithdraw(e, owner);
    withdraw@withrevert(e, require_uint256(m + 1), receiver, owner); // premise: no overflow, m+1 is a uint256
    assert lastReverted, "withdraw(maxWithdraw(o)+1) succeeded";
}

/// @property max_exit_limits_tight
rule redeemAboveMaxRedeemReverts(env e, address owner, address receiver) {
    require e.msg.sender == owner, "property premise: the owner's call";
    uint256 m = maxRedeem(e, owner);
    redeem@withrevert(e, require_uint256(m + 1), receiver, owner); // premise: no overflow, m+1 is a uint256
    assert lastReverted, "redeem(maxRedeem(o)+1) succeeded";
}
