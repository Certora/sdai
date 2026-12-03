// Soundness of the _rpow summary in summaries/SUsds_difficulty_summaries.spec, checked on the real code.
// Runs on SUsdsRpowHarness, which only exposes _rpow; no summary of _rpow is imported here.
// Bound: the real _rpow is a loop; these rules are checked under the conf's loop_iter, i.e. for every
// x and for the exponents whose loop finishes within that many iterations (recorded in the commentary).

methods {
    function rpowExternal(uint256, uint256) external returns (uint256) envfree;
}

definition RAY() returns uint256 = 10^27;

/// @property rpow_summary_is_sound
rule rpow_zero_exponent_is_ray(uint256 x) {
    assert rpowExternal(x, 0) == RAY(), "rpow(x, 0) must be RAY";
}

/// @property rpow_summary_is_sound
rule rpow_of_ray_is_ray(uint256 n) {
    assert rpowExternal(RAY(), n) == RAY(), "rpow(RAY, n) must be RAY";
}

/// @property rpow_summary_is_sound
rule rpow_at_least_ray(uint256 x, uint256 n) {
    require x >= RAY(), "premise of the summarised fact";
    uint256 z = rpowExternal(x, n);
    assert z >= RAY(), "rpow(x, n) >= RAY when x >= RAY";
}

/// @property rpow_summary_is_sound
rule rpow_one_is_identity(uint256 x) {
    assert rpowExternal(x, 1) == x, "rpow(x, 1) must be x";
}
