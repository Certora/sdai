# Judge — ERC-20 share token — round 1

Verdict: ACCEPT

1. **Code smells.** No issue. Every rule asserts a contract-derived post-state or return
   value. The revert rules use `@withrevert` and `lastReverted`; the self-transfer rule
   requires success rather than asserting a revert. No tautology: the exact-movement rules
   compare against `before +/- value`, not against the code's own expression.
2. **Guideline compliance.** No issue. `mathint` is used only for ghost reads and
   allowances; call arguments are `uint256`; every rule ends in `assert`; `@withrevert`
   calls do not read the return value.
3. **Precondition validity.** No issue. The exact-movement rules' pairwise bound is the
   design's share-ledger conservation; without it the unchecked receiver addition can wrap
   in an infeasible prestate. The self branch is neutral and separately proved.
4. **Overconstrained inputs.** The two exact-movement rules require
   `to == self || balanceOf[to] + balanceOf[self] <= totalSupply`. This is the design's sum
   property (two nonnegative balances cannot exceed the total); it does not exclude any
   situation the property is about — the self case is covered by
   `transfer_to_self_is_accounting_neutral`. `approve`'s different-slot require is inherent
   to "every other allowance". The no-overflow require on `increaseAllowance` matches the
   checked arithmetic. No unsourced tolerance.
5. **Models.** No ERC-20 rule observes an external call; the model is inert here.
6. **Obvious errors.** No issue.
7. **Meaningful interaction.** Each rule calls the contract and asserts on its storage
   (`balanceOf`, `allowance`, `totalSupply`); the verdict depends on the code, not on
   free-variable arithmetic.
8. **Coverage.** All 13 properties map to rules; `transfer_rejects_invalid_receiver` has
   both the zero and vault rules, `transfer_unrelated_balances_unchanged` has both transfer
   and transferFrom, and `decrease_allowance_exact_and_below_zero_reverts` has both the
   exact and the revert rule. No property is left to another unit. Accepted.
