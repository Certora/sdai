// Rate accumulator unit, rules on the REAL _rpow (no _rpow summary).
//
// Why a separate file: the _rpow summary (rpowG, SUsds_difficulty_summaries.spec) is uninterpreted beyond
// rpowG(x,0)=RAY, rpowG(RAY,n)=RAY, x>=RAY => rpowG>=RAY, rpowG(x,1)=x. The properties here need relations
// between different rpow values (rpow(x,a)*rpow(x,b) vs rpow(x,a+b); monotonicity in n and in x), which do
// not follow from those axioms. A summary is imported spec-wide, so these rules live in their own spec that
// does not import the difficulty summaries.
//
// Bound (narrower proof): after the first halving, the real _rpow loop runs floor(log2 n) times. Under the
// conf's loop_iter = 3 with optimistic_loop, only exponents n < 16 are explored, so every elapsed time in
// these rules is < 16 seconds; the commentary records this.

import "summaries/SUsds_base_summaries.spec";
import "summaries/SUsds_call_resolution.spec";
import "erc7201.spec";

methods {
    function chi() external returns (uint192) envfree;
    function rho() external returns (uint64) envfree;
    function ssr() external returns (uint256) envfree;
    function totalSupply() external returns (uint256) envfree;
    function UsdsMock.totalSupply() external returns (uint256) envfree;
}

definition RAY_R() returns mathint = 10^27;

// "A few wei of ray per extra drip" (property text), read literally as an absolute bound and fixed at 10 wei.
// The value of the constant does not matter for the verdict: the drift grows with the size of chi and of the
// rpow factors, so no constant bound holds (see commentary).
definition DRIFT_WEI_PER_EXTRA_DRIP() returns mathint = 10;

function absDiff(mathint a, mathint b) returns mathint {
    return a >= b ? a - b : b - a;
}

// ---------------------------------------------------------------------------------------------------------
// frequent_drip_compounding_drift_bounded
// ---------------------------------------------------------------------------------------------------------

// Rates state of every reachable vault: invariant inv_uninitialized_or_rates_at_least_ray (invariants.spec,
// owned by the invariants unit). invariants.spec cannot be imported here because it imports the _rpow
// summary this file must not use, so the invariant is restated as a require with this justification.
function requireRatesInvariant() {
    require (currentContract.chi == 0 && currentContract.ssr == 0)
         || (currentContract.chi >= RAY_R() && currentContract.ssr >= RAY_R()),
        "invariant inv_uninitialized_or_rates_at_least_ray (invariants.spec)";
    return;
}

// Shared scenario: drip at t1 then at t2, versus a single drip at t2, from the same start state at rho = t0.
// Returns (chiSplit, chiSingle, mintedSplit, mintedSingle).
function splitVsSingle(env e1, env e2) returns (mathint, mathint, mathint, mathint) {
    require e1.block.timestamp > rho(), "premise: t0 = rho < t1";
    require e2.block.timestamp > e1.block.timestamp, "premise: t1 < t2";
    requireRatesInvariant();

    mathint u0 = usdsMock.totalSupply();
    storage init = lastStorage;

    // drip at t1 then at t2 (ssr constant: nothing between them changes it)
    drip(e1);
    drip(e2);
    mathint chiSplit = chi();
    mathint mintedSplit = usdsMock.totalSupply() - u0;

    // a single drip at t2 from the same start
    drip(e2) at init;
    mathint chiSingle = chi();
    mathint mintedSingle = usdsMock.totalSupply() - u0;
    return (chiSplit, chiSingle, mintedSplit, mintedSingle);
}

/// @property frequent_drip_compounding_drift_bounded, holder_receives_accrued_yield_bounded
rule split_drip_vs_single_drip_drift_bounded(env e1, env e2) {
    // One concrete instance of the universally quantified claim: gaps (t1 - t0, t2 - t1) = (1, 2) and the rate
    // ssr = 2^92 (~4.95*RAY per second; file("ssr", .) accepts any value >= RAY, SUsds.sol:205, so a ward can set
    // it). chi stays free. A violation of this instance refutes the property. Pinning ssr makes every _rpow value a
    // constant, which keeps the search tractable: the unrestricted rule found this violation in runs 2 and 4
    // (run 4: the same pair and ssr, chi = RAY+1) but timed out in run 6, and with only the pair fixed in run 7.
    require e1.block.timestamp - rho() == 1 && e2.block.timestamp - e1.block.timestamp == 2, "one concrete instance of t0 < t1 < t2 (see above)";
    require to_mathint(ssr()) == 2^92, "one concrete rate a ward can file (see above)";
    mathint chiSplit; mathint chiSingle; mathint mintedSplit; mathint mintedSingle;
    chiSplit, chiSingle, mintedSplit, mintedSingle = splitVsSingle(e1, e2);

    // literal reading: an absolute bound of a few wei (of ray) per extra drip
    assert absDiff(chiSplit, chiSingle) <= DRIFT_WEI_PER_EXTRA_DRIP(), "chi drift from the extra drip exceeds a few wei";
    // (the minted-USDS clause is checked on its own in rate-accumulator.spec, split_vs_single_drip_minted_*)
}

// Ray-precision reading (THE GENERATOR'S READING of "a few wei of ray per extra drip"; the property text gives
// an absolute bound, which split_drip_vs_single_drip_drift_bounded refutes):
//   |chiSplit - chiSingle| * RAY <= FEW_PER_RAY * chiSingle + FINAL_FLOORS * RAY
// - FEW_PER_RAY * chiSingle / RAY: "a few wei per RAY of chi". Each rounding step inside _rpow (half-up to
//   ray) and each "* chi_ / RAY" changes a factor by at most one ray unit, i.e. relatively by <= 1/RAY, so the
//   drift these steps cause scales with chi. FEW_PER_RAY = 10 is the "few" (Python port of _rpow: <= 3.15 for
//   gaps < 16 s, chi in [RAY, 1e36], ssr in [RAY, RAY + 1e29]).
// - FINAL_FLOORS * RAY: drip floors "rpow * chi_ / RAY" once per drip (SUsds.sol:218): two floors on the split
//   path, one on the single path; each loses < 1 wei of chi whatever chi's size, so at most 3 wei absolute.
// Timeout remedies: run 2 (unsplit) and runs 3-4 (gap buckets) timed out; this round each rule fixes the pair
// (t1 - t0, t2 - t1), so every _rpow call has a concrete exponent (straight-line code, no loop branching).
definition FEW_PER_RAY() returns mathint = 10;
definition FINAL_FLOORS() returns mathint = 3;

function chiDriftInRayPrecision(env e1, env e2, mathint a, mathint b) returns bool {
    require e1.block.timestamp - rho() == a && e2.block.timestamp - e1.block.timestamp == b,
        "case split on the pair (t1 - t0, t2 - t1); see the coverage note in the commentary";
    mathint chiSplit; mathint chiSingle; mathint mintedSplit; mathint mintedSingle;
    chiSplit, chiSingle, mintedSplit, mintedSingle = splitVsSingle(e1, e2);
    return absDiff(chiSplit, chiSingle) * RAY_R() <= FEW_PER_RAY() * chiSingle + FINAL_FLOORS() * RAY_R();
}

/// @property frequent_drip_compounding_drift_bounded, holder_receives_accrued_yield_bounded
rule chi_drift_in_ray_precision_1_1(env e1, env e2) {
    assert chiDriftInRayPrecision(e1, e2, 1, 1), "chi drift from the extra drip exceeds a few wei of ray per RAY of chi";
}

/// @property frequent_drip_compounding_drift_bounded, holder_receives_accrued_yield_bounded
rule chi_drift_in_ray_precision_1_2(env e1, env e2) {
    assert chiDriftInRayPrecision(e1, e2, 1, 2), "chi drift from the extra drip exceeds a few wei of ray per RAY of chi";
}

/// @property frequent_drip_compounding_drift_bounded, holder_receives_accrued_yield_bounded
rule chi_drift_in_ray_precision_2_1(env e1, env e2) {
    assert chiDriftInRayPrecision(e1, e2, 2, 1), "chi drift from the extra drip exceeds a few wei of ray per RAY of chi";
}

/// @property frequent_drip_compounding_drift_bounded, holder_receives_accrued_yield_bounded
rule chi_drift_in_ray_precision_1_3(env e1, env e2) {
    assert chiDriftInRayPrecision(e1, e2, 1, 3), "chi drift from the extra drip exceeds a few wei of ray per RAY of chi";
}

/// @property frequent_drip_compounding_drift_bounded, holder_receives_accrued_yield_bounded
rule chi_drift_in_ray_precision_2_2(env e1, env e2) {
    assert chiDriftInRayPrecision(e1, e2, 2, 2), "chi drift from the extra drip exceeds a few wei of ray per RAY of chi";
}

/// @property frequent_drip_compounding_drift_bounded, holder_receives_accrued_yield_bounded
rule chi_drift_in_ray_precision_3_1(env e1, env e2) {
    assert chiDriftInRayPrecision(e1, e2, 3, 1), "chi drift from the extra drip exceeds a few wei of ray per RAY of chi";
}

/// @property frequent_drip_compounding_drift_bounded, holder_receives_accrued_yield_bounded
rule chi_drift_in_ray_precision_1_4(env e1, env e2) {
    assert chiDriftInRayPrecision(e1, e2, 1, 4), "chi drift from the extra drip exceeds a few wei of ray per RAY of chi";
}

/// @property frequent_drip_compounding_drift_bounded, holder_receives_accrued_yield_bounded
rule chi_drift_in_ray_precision_2_3(env e1, env e2) {
    assert chiDriftInRayPrecision(e1, e2, 2, 3), "chi drift from the extra drip exceeds a few wei of ray per RAY of chi";
}

/// @property frequent_drip_compounding_drift_bounded, holder_receives_accrued_yield_bounded
rule chi_drift_in_ray_precision_3_2(env e1, env e2) {
    assert chiDriftInRayPrecision(e1, e2, 3, 2), "chi drift from the extra drip exceeds a few wei of ray per RAY of chi";
}

/// @property frequent_drip_compounding_drift_bounded, holder_receives_accrued_yield_bounded
rule chi_drift_in_ray_precision_4_1(env e1, env e2) {
    assert chiDriftInRayPrecision(e1, e2, 4, 1), "chi drift from the extra drip exceeds a few wei of ray per RAY of chi";
}

/// @property frequent_drip_compounding_drift_bounded, holder_receives_accrued_yield_bounded
rule chi_drift_in_ray_precision_1_5(env e1, env e2) {
    assert chiDriftInRayPrecision(e1, e2, 1, 5), "chi drift from the extra drip exceeds a few wei of ray per RAY of chi";
}

/// @property frequent_drip_compounding_drift_bounded, holder_receives_accrued_yield_bounded
rule chi_drift_in_ray_precision_2_4(env e1, env e2) {
    assert chiDriftInRayPrecision(e1, e2, 2, 4), "chi drift from the extra drip exceeds a few wei of ray per RAY of chi";
}

/// @property frequent_drip_compounding_drift_bounded, holder_receives_accrued_yield_bounded
rule chi_drift_in_ray_precision_3_3(env e1, env e2) {
    assert chiDriftInRayPrecision(e1, e2, 3, 3), "chi drift from the extra drip exceeds a few wei of ray per RAY of chi";
}

/// @property frequent_drip_compounding_drift_bounded, holder_receives_accrued_yield_bounded
rule chi_drift_in_ray_precision_4_2(env e1, env e2) {
    assert chiDriftInRayPrecision(e1, e2, 4, 2), "chi drift from the extra drip exceeds a few wei of ray per RAY of chi";
}

/// @property frequent_drip_compounding_drift_bounded, holder_receives_accrued_yield_bounded
rule chi_drift_in_ray_precision_5_1(env e1, env e2) {
    assert chiDriftInRayPrecision(e1, e2, 5, 1), "chi drift from the extra drip exceeds a few wei of ray per RAY of chi";
}

// ---------------------------------------------------------------------------------------------------------
// views_simulated_chi_monotone_in_time
// ---------------------------------------------------------------------------------------------------------

/// @property views_simulated_chi_monotone_in_time
rule simulated_chi_monotone_in_time(env e1, env e2) {
    require rho() <= e1.block.timestamp && e1.block.timestamp <= e2.block.timestamp, "premise: rho <= t1 <= t2";
    requireRatesInvariant();

    // convertToAssets(RAY) == RAY * chi_ / RAY == chi_, the chi the views simulate (SUsds.sol:340-341)
    uint256 chi1 = convertToAssets(e1, assert_uint256(RAY_R()));
    uint256 chi2 = convertToAssets(e2, assert_uint256(RAY_R()));
    assert chi2 >= chi1, "simulated chi decreased in time";
}

/// @property views_simulated_chi_monotone_in_time
rule convertToAssets_monotone_in_time(env e1, env e2, uint256 s) {
    require rho() <= e1.block.timestamp && e1.block.timestamp <= e2.block.timestamp, "premise: rho <= t1 <= t2";
    requireRatesInvariant();

    uint256 a1 = convertToAssets(e1, s);
    uint256 a2 = convertToAssets(e2, s);
    assert a2 >= a1, "convertToAssets decreased in time";
}

/// @property views_simulated_chi_monotone_in_time
rule convertToShares_antitone_in_time(env e1, env e2, uint256 a) {
    require rho() <= e1.block.timestamp && e1.block.timestamp <= e2.block.timestamp, "premise: rho <= t1 <= t2";
    requireRatesInvariant();
    // initialized vault only: with chi == 0 (uninitialized, the other case of the invariant) convertToShares
    // divides by chi_ = 0 and reverts, so the property has no instance there
    require chi() != 0, "uninitialized vault: convertToShares reverts (division by zero), nothing to compare";

    uint256 s1 = convertToShares(e1, a);
    uint256 s2 = convertToShares(e2, a);
    assert s2 <= s1, "convertToShares increased in time";
}

// ---------------------------------------------------------------------------------------------------------
// chi_monotone_in_ssr
// ---------------------------------------------------------------------------------------------------------

// Shared scenario: from the same (chi, rho), a ward files ssr at rho (file requires rho == block.timestamp),
// then anyone drips at rho + dt; once with ssrLow, once with ssrHigh. Returns (chiLow, chiHigh, diffLow, diffHigh).
// [dtLo, dtHi] is one bucket of the elapsed time (see the bucketed rules below).
function dripUnderTwoRates(env eF, env eD, uint256 ssrLow, uint256 ssrHigh, mathint dtLo, mathint dtHi) returns (mathint, mathint, mathint, mathint) {
    require ssrLow <= ssrHigh, "premise: smaller vs larger ssr";
    require eD.block.timestamp > eF.block.timestamp, "premise: dt > 0";
    require eD.block.timestamp - eF.block.timestamp >= dtLo && eD.block.timestamp - eF.block.timestamp <= dtHi,
        "case split on dt (buckets 1, 2-3, 4-7, 8-15 together cover every dt the loop bound explores)";
    requireRatesInvariant();

    mathint u0 = usdsMock.totalSupply();
    storage init = lastStorage;

    file(eF, to_bytes32(0x7373720000000000000000000000000000000000000000000000000000000000), ssrLow);
    drip(eD);
    mathint chiLow = chi();
    mathint diffLow = usdsMock.totalSupply() - u0;

    file(eF, to_bytes32(0x7373720000000000000000000000000000000000000000000000000000000000), ssrHigh) at init;
    drip(eD);
    mathint chiHigh = chi();
    mathint diffHigh = usdsMock.totalSupply() - u0;
    return (chiLow, chiHigh, diffLow, diffHigh);
}

// Timeout remedy (run 2 timed out on the unsplit rules): the property is split by the number of _rpow
// loop iterations, i.e. by dt in [1,1], [2,3], [4,7], [8,15]. Together the buckets cover exactly the
// exponents loop_iter = 3 explores (dt < 16).

/// @property chi_monotone_in_ssr
rule drip_chi_monotone_in_ssr_dt_1_1(env eF, env eD, uint256 ssrLow, uint256 ssrHigh) {
    mathint chiLow; mathint chiHigh; mathint diffLow; mathint diffHigh;
    chiLow, chiHigh, diffLow, diffHigh = dripUnderTwoRates(eF, eD, ssrLow, ssrHigh, 1, 1);
    assert chiHigh >= chiLow, "larger ssr gave a smaller chi";
}

/// @property chi_monotone_in_ssr
rule drip_diff_monotone_in_ssr_dt_1_1(env eF, env eD, uint256 ssrLow, uint256 ssrHigh) {
    mathint chiLow; mathint chiHigh; mathint diffLow; mathint diffHigh;
    chiLow, chiHigh, diffLow, diffHigh = dripUnderTwoRates(eF, eD, ssrLow, ssrHigh, 1, 1);
    assert diffHigh >= diffLow, "larger ssr gave a smaller diff";
}

/// @property chi_monotone_in_ssr
rule drip_chi_monotone_in_ssr_dt_2_3(env eF, env eD, uint256 ssrLow, uint256 ssrHigh) {
    mathint chiLow; mathint chiHigh; mathint diffLow; mathint diffHigh;
    chiLow, chiHigh, diffLow, diffHigh = dripUnderTwoRates(eF, eD, ssrLow, ssrHigh, 2, 3);
    assert chiHigh >= chiLow, "larger ssr gave a smaller chi";
}

/// @property chi_monotone_in_ssr
rule drip_diff_monotone_in_ssr_dt_2_3(env eF, env eD, uint256 ssrLow, uint256 ssrHigh) {
    mathint chiLow; mathint chiHigh; mathint diffLow; mathint diffHigh;
    chiLow, chiHigh, diffLow, diffHigh = dripUnderTwoRates(eF, eD, ssrLow, ssrHigh, 2, 3);
    assert diffHigh >= diffLow, "larger ssr gave a smaller diff";
}

/// @property chi_monotone_in_ssr
rule drip_chi_monotone_in_ssr_dt_4_7(env eF, env eD, uint256 ssrLow, uint256 ssrHigh) {
    mathint chiLow; mathint chiHigh; mathint diffLow; mathint diffHigh;
    chiLow, chiHigh, diffLow, diffHigh = dripUnderTwoRates(eF, eD, ssrLow, ssrHigh, 4, 7);
    assert chiHigh >= chiLow, "larger ssr gave a smaller chi";
}

/// @property chi_monotone_in_ssr
rule drip_diff_monotone_in_ssr_dt_4_7(env eF, env eD, uint256 ssrLow, uint256 ssrHigh) {
    mathint chiLow; mathint chiHigh; mathint diffLow; mathint diffHigh;
    chiLow, chiHigh, diffLow, diffHigh = dripUnderTwoRates(eF, eD, ssrLow, ssrHigh, 4, 7);
    assert diffHigh >= diffLow, "larger ssr gave a smaller diff";
}

/// @property chi_monotone_in_ssr
rule drip_chi_monotone_in_ssr_dt_8_15(env eF, env eD, uint256 ssrLow, uint256 ssrHigh) {
    mathint chiLow; mathint chiHigh; mathint diffLow; mathint diffHigh;
    chiLow, chiHigh, diffLow, diffHigh = dripUnderTwoRates(eF, eD, ssrLow, ssrHigh, 8, 15);
    assert chiHigh >= chiLow, "larger ssr gave a smaller chi";
}

/// @property chi_monotone_in_ssr
rule drip_diff_monotone_in_ssr_dt_8_15(env eF, env eD, uint256 ssrLow, uint256 ssrHigh) {
    mathint chiLow; mathint chiHigh; mathint diffLow; mathint diffHigh;
    chiLow, chiHigh, diffLow, diffHigh = dripUnderTwoRates(eF, eD, ssrLow, ssrHigh, 8, 15);
    assert diffHigh >= diffLow, "larger ssr gave a smaller diff";
}
