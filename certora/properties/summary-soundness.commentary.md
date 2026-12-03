# summary-soundness: commentary (round 1)

## What is checked
`certora/specs/summaries/SUsds_difficulty_summaries.spec` replaces `SUsds._rpow` (src/SUsds.sol:160-182) with the
ghost `rpowG` and four axioms. `certora/specs/summary-soundness.spec` checks each axiom against the REAL `_rpow`, with
no summary imported, on `certora/harnesses/SUsdsRpowHarness.sol`.

Harness: `SUsdsRpowHarness is SUsds` adds only `rpowExternal(x, n) external pure returns (_rpow(x, n))`. It adds no
state and overrides nothing. `_rpow` is `internal pure` and reads only its arguments and the constant RAY, so calling it
through the wrapper behaves exactly as in `drip()` and the previews.

## Loop bound and coverage
`_rpow` loops once for each bit of n after the first: floor(log2 n) iterations. With `optimistic_loop: true` and
`loop_iter = L`, a rule covers exactly the exponents n < 2^(L+1).

| rule | axiom | part / loop_iter | coverage | result |
|---|---|---|---|---|
| rpow_zero_exponent_is_ray | rpowG(x,0)==RAY | p1 / 3 | every x (n=0: no iteration) | VERIFIED, complete |
| rpow_one_is_identity | rpowG(x,1)==x | p1 / 3 | every x (n=1: div(1,2)=0, no iteration) | VERIFIED, complete |
| rpow_of_ray_is_ray | rpowG(RAY,n)==RAY | p2 / 255 | every uint256 n (at most 255 iterations) | VERIFIED, complete |
| rpow_at_least_ray | x>=RAY => rpowG(x,n)>=RAY | p4 / 8 | every x >= RAY, n < 512 | VERIFIED, NARROWER |

Attempts for `rpow_at_least_ray`: loop_iter 31 (n < 2^32), TIMEOUT after 550 s (job 2eeb72d7-...); loop_iter 16
with smt_timeout 1500 (n < 2^17), TIMEOUT after 1755 s (job ab482a4b-...). Two timeouts, so it is closed as a prover
limitation (nonlinear mul/div over many unrolled steps). The largest bound that verified is loop_iter 8, i.e. n < 512 s.
The timed-out conf (p3) was deleted so it is not submitted again. Its settings were the p4 conf with loop_iter 16.

Hand argument for larger n (not machine-checked): induction over the loop. Before the loop, z is RAY or x, and both are >= RAY.
Each iteration sets x' = floor((x*x + RAY/2) / RAY) >= floor((RAY*RAY + RAY/2) / RAY) = RAY, because x >= RAY and the
expression is monotone in x. When the bit is set it sets z' = floor((z*x' + RAY/2) / RAY) >= RAY for the same reason.
Any overflow reverts and gives no return value. So every successful return is >= RAY.

Vacuity: `rule_sanity: basic`. Every rule's sanity sub-check passed (each rule shows the extra VERIFIED sanity nodes in
its report), so no rule is vacuous.

What the summary still leaves out: the real `_rpow` reverts on overflow, and `rpowG` never reverts. This is sound for
"if it succeeds" rules and for invariants only. The spec header of the summary already records this.

## Model ledger
No external contracts. The scene is only the harness (the real SUsds code). No summaries, no requires except the
property premise `x >= RAY`.

## Confs and final jobs
- `certora/confs/summary-soundness-p1.conf` (loop_iter 3): https://app.certora.com/orgs/certora/jobs/322a24b4-3233-4768-b721-24dbd21b6257/report
- `certora/confs/summary-soundness-p2.conf` (loop_iter 255): https://app.certora.com/orgs/certora/jobs/86b745b1-fb0a-4e14-aeab-31799a5f5f05/report
- `certora/confs/summary-soundness-p4.conf` (loop_iter 8, smt_timeout 1500): https://app.certora.com/orgs/certora/jobs/47e74dd0-9787-4892-90b6-6cb5cd97db0a/report
- `certora/confs/summary-soundness.conf` (the orchestrator's original, all 4 rules, loop_iter 3) was left unchanged.
