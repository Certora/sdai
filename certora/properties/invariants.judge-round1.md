# Judge — invariants — round 1

Verdict: ACCEPT

1. **Code smells.** No issue. The store hook is the only way to maintain a sum ghost; it
   fires on every `balanceOf` write. No tautological invariant: both compare two
   independently-updated quantities (`totalSupply` vs `gPotPie`, `totalSupply` vs the hook
   sum). The `require_uint256(... % 2^256)` is the deliberate modulo model, justified in
   the commentary, not a pointless bound.
2. **Guideline compliance.** No issue. Invariants use no `require`; the hook is a
   `Sstore` hook with the correct key/value pattern; the ghost is `uint256`, matching the
   storage type; the base case is the constructor (auto). `init_state axiom` is correct for
   the pre-deployment sum.
3. **Precondition validity.** No issue. Both are checked from the constructor and after
   every external method; no spurious prestate is assumed. `share_pot_conservation` holds
   because `_mint`/`_burn` join/exit the Pot in lockstep.
4. **Overconstrained inputs.** No issue. No bare `require` in either invariant.
5. **Models.** The Pot model's `gPotPie` moves with `join`/`exit`; the real `pot.sol`
   credits/debits `pie[msg.sender]` (pot.sol:154-165). The model is faithful on every code
   path. No NONDET on a value-moving function.
6. **Obvious errors.** No issue.
7. **Meaningful interaction.** Both invariants read contract storage (`totalSupply`,
   `balanceOf` via the hook) and the modelled Pot pie; the verdict depends on the contract's
   writes, not on free arithmetic.
8. **Coverage.** `share_pot_conservation` and `share_ledger_conservation` are proved.
   `balance_bounded_by_supply` is skipped with a reason I checked: the ghost sum does not
   expose the distribution, so the prover cannot derive a per-address bound. The property
   is true in reachable states and is used as a design-derived premise in the operations
   rules; the skip is recorded, not hidden. Accepted.
