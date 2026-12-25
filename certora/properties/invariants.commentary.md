# Invariants unit — commentary

**Scope.** The two reachable-state invariants of the share ledger and the Pot pie, over
every external method of SavingsDai plus the constructor as base case.

**Properties and rules.**

| property | rules | verdict |
|---|---|---|
| share_pot_conservation | `share_pot_conservation` | VERIFIED (14 methods) |
| share_ledger_conservation | `share_ledger_conservation` | VERIFIED (14 methods) |
| balance_bounded_by_supply | — | SKIPPED |

**Invariants used.** None (this unit owns `certora/specs/invariants.spec`).

**Model.** Both invariants rest on the Pot/DaiJoin/DAI models in
`external-model.commentary.md`: `_mint` does `pot.join(shares)`, `_burn` does `pot.exit(shares)`,
and the model's `gPotPie` moves in lockstep with them. The real `pot.join`/`exit` credit and
debit `pie[msg.sender]` (pot.sol:154-165), so the equality is faithful on every code path.

**share_ledger_conservation and the modulo ghost.** `gSumBalances` is a `uint256` ghost
maintained by a store hook on `balanceOf`; it wraps modulo 2^256, matching the unchecked
`+=`/`-=` in `transfer`/`transferFrom`/`_mint`/`_burn`. It equals the mathematical sum
whenever no uint256 overflow occurs, which the design's arithmetic-bound assumption
(SavingsDai.sol:5-8) states. The hook fires on every write path; no method writes
`balanceOf` outside those paths.

**Skipped: balance_bounded_by_supply.** The ghost-sum invariant records only
`totalSupply == sum(balances)`; it does not expose the sum's distribution, so the prover
cannot derive `balanceOf[a] <= totalSupply` for an arbitrary address. The property is true
in reachable states (balances are `uint256` and sum to `totalSupply`), and the operations
rules use it as a design-derived premise. It is recorded as skipped, not verified.

**Prover status.** `certora/logs/invariants_run4.log`, job
https://app.certora.com/orgs/certora/jobs/029b4c09-9ef2-4eb3-9806-8dc86d9af696/report
— both invariants VERIFIED, no sanity failure.

**Status: ACCEPTED.**
