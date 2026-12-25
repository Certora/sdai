# ERC-20 share token unit — commentary

**Scope.** The hand-written ERC-20 surface of SavingsDai: `transfer`, `transferFrom`,
`approve`, `increaseAllowance`, `decreaseAllowance`, plus the self/vault-receiver guards.

**Properties and rules.** See `erc-20-share-token.property_rules.json`; all 13 properties
map to 16 rules, every rule VERIFIED. Highlights:
- exact balance and supply movement: `transfer_exact_and_supply_preserved`,
  `transferFrom_exact_and_supply_preserved`, `transfer_to_self_is_accounting_neutral`;
- revert atomicity: `transfer_insufficient_balance_reverts_atomically`,
  `transferFrom_insufficient_allowance_reverts_atomically`,
  `decrease_allowance_below_zero_reverts`;
- allowances: finite consumed exactly, infinite unchanged, self-transfer consumes none,
  approve replaces only its slot, increase/decrease exact.

**Narrower proofs (premises).**
- `transfer_exact_and_supply_preserved` and `transferFrom_exact_and_supply_preserved`
  require `to == self || balanceOf[to] + balanceOf[self] <= totalSupply`. This follows from
  the design's share-ledger conservation (`totalSupply == sum of balances`, and balances
  are nonnegative), and rules out an infeasible prestate in which the unchecked receiver
  addition wraps. The self-transfer branch is neutral and left unconstrained; it is proved
  by `transfer_to_self_is_accounting_neutral`.
- `approve_replaces_only_callers_allowance` requires the second allowance slot to differ
  from the written slot. The property is about *other* allowances, so this is inherent;
  the other owner/spender are symbolic, which covers every other slot.
- `increase_allowance_exact` requires no overflow; the code uses checked arithmetic, so an
  overflow reverts and the rule is about the successful branch.
- `transferFrom_finite_allowance_consumed_exactly` and the infinite/insufficient variants
  require `caller != from`, the delegated case the property names; the self case is
  `transferFrom_self_consumes_no_allowance`.

**Invariants used.** None.

**Model.** Only the DAI/DaiJoin getters and the (unused) Pot model from
`external-model.commentary.md`; no ERC-20 rule observes an external call.

**Prover status.** `certora/logs/erc-20-share-token_run2.log`, job
https://app.certora.com/orgs/certora/jobs/369b04be-4ff9-46b0-b97d-5b415e4f4b93/report
— all 16 rules VERIFIED.

**Status: ACCEPTED.**
