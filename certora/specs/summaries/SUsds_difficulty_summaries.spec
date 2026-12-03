// Phase 5 summary for SUsds._rpow (pure, assembly exponentiation by squaring).
//
// Why: _rpow loops once per bit of the elapsed time n. Under the setup's loop_iter = 3 with optimistic
// loops, the real code is only explored for n < 16 seconds, so any rule that calls drip(), deposit(),
// mint(), withdraw(), redeem() or a preview would silently be restricted to tiny time gaps. Replacing it
// with a deterministic uninterpreted function lets every rule range over every elapsed time.
//
// Soundness: _rpow is pure, so a deterministic ghost function is a faithful abstraction of its value
// (same inputs give the same output in drip() and in every preview). The axioms below are facts of the
// real code, each checked against the real _rpow in certora/specs/summary-soundness.spec
// (rpow(x,0), rpow(x,1), rpow(RAY,n): for all inputs; x >= RAY => rpow >= RAY: proven only for n < 512,
// larger loop bounds time out; for larger n it rests on the induction argument in summary-soundness.commentary.md):
//   rpowG(x, 0) == RAY                      (the n == 0 branch of both switch arms)
//   rpowG(RAY, n) == RAY                    ((RAY*RAY + RAY/2) / RAY == RAY at every step)
//   x >= RAY  =>  rpowG(x, n) >= RAY        (each squaring and multiplication step keeps values >= RAY)
//   rpowG(x, 1) == x                        (n odd starts z = x, loop exits immediately)
// What the summary does NOT model: the real _rpow reverts on overflow. The summary never reverts, so it
// admits strictly more successful executions than the real code. That is sound for every rule of the
// form "if the call succeeds then ..." and for invariants; rules that claim a call does NOT revert
// state the no-overflow premise explicitly (see the commentaries).
methods {
    function SUsds._rpow(uint256 x, uint256 n) internal returns (uint256) => rpowG(x, n);
}

definition RAY_R() returns mathint = 10^27;

ghost rpowG(uint256, uint256) returns uint256 {
    axiom forall uint256 x. rpowG(x, 0) == 10^27;
    axiom forall uint256 n. rpowG(10^27, n) == 10^27;
    axiom forall uint256 x. forall uint256 n. x >= 10^27 => rpowG(x, n) >= 10^27;
    axiom forall uint256 x. rpowG(x, 1) == x;
}
