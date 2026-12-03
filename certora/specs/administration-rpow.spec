// Administration unit, overflow property accepted_ssr_keeps_drip_live.
// This spec deliberately does NOT import summaries/SUsds_difficulty_summaries.spec: the rpowG summary
// never reverts, so it cannot exhibit (or exclude) the overflow reverts of the real _rpow
// (SUsds.sol L160-L182) this property is about. The real _rpow is a loop; with the setup's
// loop_iter = 3 and optimistic loops it is explored exactly for exponents n < 16, so the rule bounds
// the elapsed time to <= 15 seconds (narrower horizon, recorded in the commentary).
import "summaries/SUsds_base_summaries.spec";
import "summaries/SUsds_call_resolution.spec";
import "erc7201.spec";

// RAY = 10**27 (SUsds.sol L72)
definition RAYU() returns uint256 = 1000000000000000000000000000;
// bytes32("ssr") (SUsds.sol L204)
definition SSR_WHAT() returns bytes32 = to_bytes32(0x7373720000000000000000000000000000000000000000000000000000000000);
// Bounds on external accumulators, only to exclude reverts that are NOT the overflow this property is
// about (checked adds inside Vat.suck/move and Usds.mint). 2^200 rad ~ 1.6e60 rad is ~1e15 USDS-units
// above the whole Vat debt; 2^128 wad ~ 3.4e38 wad is ~1e10 times the USDS supply.
definition RAD_BOUND() returns mathint = 2^200;
definition WAD_BOUND() returns mathint = 2^128;
// Longest elapsed time for which the real _rpow loop is fully explored under loop_iter 3 (n < 16).
definition MAX_ELAPSED() returns mathint = 15;

/// @property accepted_ssr_keeps_drip_live
rule accepted_ssr_keeps_drip_live(env eFile, env eDrip, uint256 x) {
    // file accepts x (succeeds); its require(rho == now) means the accumulator is fresh at eFile.
    file(eFile, SSR_WHAT(), x);

    require eDrip.block.timestamp > eFile.block.timestamp, "premise: a later drip";
    require eDrip.block.timestamp - eFile.block.timestamp <= MAX_ELAPSED(),
        "operational horizon limited by loop_iter 3: the real _rpow loop is fully explored only for n < 16";
    require eDrip.msg.value == 0, "premise: no ETH sent to non-payable drip";

    // Reachable state of an initialized proxy.
    require currentContract.chi >= RAYU(),
        "invariants.spec chi_at_least_ray_and_non_decreasing / inv_uninitialized_or_rates_at_least_ray";
    // Non-overflow revert causes of drip are excluded: the property is about overflow only.
    require vatMock.wards[currentContract] == 1, "excluded cause: vault must be a Vat ward for vat.suck (vat.sol suck auth)";
    require vatMock.can[currentContract][usdsJoinMock] == 1, "excluded cause: hope set by initialize (SUsds.sol L127) for vat.move";
    require usdsMock.wards[usdsJoinMock] == 1, "excluded cause: UsdsJoin must be a Usds ward for usds.mint (Usds.sol mint auth)";
    address vow = currentContract.vow;
    require vatMock.sin[vow] <= RAD_BOUND() && vatMock.vice <= RAD_BOUND() && vatMock.debt <= RAD_BOUND() &&
            vatMock.dai[currentContract] <= RAD_BOUND() && vatMock.dai[usdsJoinMock] <= RAD_BOUND(),
        "excluded cause: overflow of Vat accumulators (checked adds in vat.sol suck/move)";
    require usdsMock.totalSupply <= WAD_BOUND() && usdsMock.balanceOf[currentContract] <= usdsMock.totalSupply,
        "excluded cause: overflow of USDS totalSupply (checked add in Usds.mint); balance <= supply is invariants.spec inv_usds_supply_covers_balances";
    require currentContract.totalSupply <= WAD_BOUND(),
        "reachable totalSupply: shares <= USDS backing (vault_usds_covers_all_shares, chi >= RAY) <= USDS supply";

    drip@withrevert(eDrip);
    assert !lastReverted, "drip reverted from overflow for an ssr that file accepted";
}

// Variant of administration.spec ward_can_always_drip_then_file with every overflow on drip's path
// excluded as a premise, run on the REAL _rpow so that the counterexample is a real-code trace of the
// remaining (non-overflow) failure: Vat / Usds authorization (vat.sol suck auth, Usds.mint auth).
// No-overflow premises (each a bound far above realistic values; together they make every checked
// operation on drip's path fit in 256 bits, see the comment at each):
//   ssr <= 2*RAY and elapsed <= 15 => every _rpow intermediate <= 2^16 * RAY^2 < 2^256, result <= 2^15*RAY
//   chi <= 2^128 => _rpow(..) * chi <= 2^105 * 2^128; nChi <= 2^143
//   totalSupply <= 2^96 (~7.9e28 wad) => totalSupply * nChi <= 2^239; diff * RAY <= 2^239
//   Vat accumulators <= 2^200 rad and USDS supply <= 2^128 wad => the Vat/Usds checked adds fit.
/// @property drip_failure_must_not_lock_rate_changes
rule ward_can_always_drip_then_file_without_overflow(env eDrip, env eFile) {
    require eDrip.block.timestamp == eFile.block.timestamp, "premise: one block";
    require eDrip.block.timestamp > currentContract.rho, "premise: block.timestamp > rho";
    require eDrip.block.timestamp - currentContract.rho <= MAX_ELAPSED(),
        "loop bound: real _rpow fully explored only for elapsed < 16 (loop_iter 3)";
    require currentContract.wards[eFile.msg.sender] == 1, "premise: a ward files";
    require eDrip.msg.sender == eFile.msg.sender, "premise: the ward also calls drip";
    require eDrip.msg.value == 0 && eFile.msg.value == 0, "premise: no ETH sent to non-payable functions";
    require currentContract.chi >= RAYU() && currentContract.ssr >= RAYU(),
        "invariants.spec inv_uninitialized_or_rates_at_least_ray: an initialized proxy has chi, ssr >= RAY";
    require vatMock.can[currentContract][usdsJoinMock] == 1,
        "initialize() calls vat.hope(usdsJoin) (SUsds.sol L127); SUsds never calls vat.nope and Vat.can[src][..] is only written by src itself (vat.sol hope/nope)";

    require currentContract.ssr <= 2 * RAYU(), "premise (no overflow in _rpow): ssr <= 2*RAY, see header";
    require currentContract.chi <= 2^128, "premise (no overflow in _rpow(..) * chi), see header";
    require currentContract.totalSupply <= 2^96, "premise (no overflow in totalSupply * nChi, diff * RAY), see header";
    address vow = currentContract.vow;
    require vatMock.sin[vow] <= RAD_BOUND() && vatMock.vice <= RAD_BOUND() && vatMock.debt <= RAD_BOUND() &&
            vatMock.dai[currentContract] <= RAD_BOUND() && vatMock.dai[usdsJoinMock] <= RAD_BOUND(),
        "premise (no overflow in the Vat's checked adds), see header";
    require usdsMock.totalSupply <= WAD_BOUND(), "premise (no overflow in Usds.mint's checked add), see header";

    drip@withrevert(eDrip);
    bool dripReverted = lastReverted;
    file@withrevert(eFile, SSR_WHAT(), RAYU());
    bool fileReverted = lastReverted;

    assert !dripReverted, "drip() reverted: rate changes are locked";
    assert !fileReverted, "file(ssr, RAY) after drip reverted";
}
