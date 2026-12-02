# erc-4626-deposit-and-mint — commentary (round 1)

Spec: `certora/specs/erc-4626-deposit-and-mint.spec`. Confs: `certora/confs/erc-4626-deposit-and-mint-p{1,2,3}.conf`.

## Scope and decisions

- All 13 properties are formalized; none skipped, none recorded as narrower. Several properties also cover
  withdraw/redeem ("Involves: ... withdraw and redeem"). Those parts are formalized here as well:
  `exitsCommuteInSameBlock`, `exitRateIsPotChiAtExit`, `exitMovesSupplyBalanceAndPieByShares`,
  `exitChangesOnlyOwnerBalanceSupplyAndAllowance`, `zeroAmountExitIsNeutral`, `redeemRoundingBounded`,
  `withdrawRoundingBounded`.
- Helpers `entryCall` (4 entry overloads selected by `kind`) and `exitCall` (withdraw/redeem) let one rule
  cover every overload. A revert inside propagates. Rules call them with `@withrevert` where they look at reverts.
- `same_block_operations_commute` is written as a sequence: order A (caller 1 then caller 2) from a saved
  `storage init`, then order B (caller 2 then caller 1) `at init`, both with the same block env. Asserted:
  order B also succeeds, same return values per caller, same SavingsDai storage, same Pot pie/Pie/chi/rho,
  same Vat DAI, same Dai balances/allowances/supply. The drip of the first call is part of both sequences.
- `deposit_liveness`: `depositSucceedsUnderPremises` calls with `@withrevert` and asserts `!lastReverted`.
  Its only requires are the property's premises (valid receiver, sufficient DAI balance/allowance for the
  computed assets, chi > 0, Maker live, no overflow), each premise spelled out. "Maker live" is spelled out
  from dss code (pot.sol rho <= now, drip's `_sub(tmp, chi)` succeeds, DaiJoin holds Vat DAI for all ERC-20 DAI,
  Dai totalSupply >= balances, distinct deployed contracts). "No overflow" is spelled out per checked
  operation of SavingsDai and dss. Non-payable: `e.msg.value == 0` (Solidity rejects ETH for these functions).
- `pot_backing_covers_all_share_claims`: `potBackingCoversAllShareClaims` (parametric, every SavingsDai method)
  asserts totalSupply == pie after the call, totalAssets() == floor(sumOfBalances*c/RAY), and the mathint
  bound RAY*floor(sumOfBalances*c/RAY) <= pie*c for an arbitrary later time. The sum of the per-holder floors
  is at most the floor of the sum, so this covers the property's per-holder sum.

## Assumptions (all justified at the require)

| Rule(s) | Assumption | Justification |
|---|---|---|
| entryRateIsPotChiAtJoin, exitRateIsPotChiAtExit, zeroShareDepositKeepsAccounting, zeroAmount*, depositSucceedsUnderPremises, *CommuteInSameBlock | `depsDistinct()` | Deployment fact (Deploy.s.sol, Maker chainlog). The constructor does NOT check it: trust assumption on the deployer. |
| exitRateIsPotChiAtExit, withdrawRoundingBounded | `potChi > 0` | pot.sol: chi = ONE in the constructor; drip only replaces chi by tmp after `_sub(tmp, chi)`, so chi >= ONE. Run 1 counterexample: chi == 0, `_divup(0,0)` == 0 (assembly), bound in chi meaningless. |
| entriesCommuteInSameBlock, exitsCommuteInSameBlock | callers != SavingsDai | SavingsDai.sol has no `this.f()` self-call, so SavingsDai is never msg.sender of its own functions. |
| entriesCommuteInSameBlock, exitsCommuteInSameBlock | vatDai[vault] + vatDai[pot] + vatDai[daiJoin] + drip's Pie*(chi'-chi) <= max_uint256 | vat.sol: debt == sum of all dai, debt is uint256 with checked add (also in suck). Needed because the intermediate Vat DAI peak of the vault differs between orders (it is bounded by these balances). |
| depositSucceedsUnderPremises | listed in the rule (Maker live / no overflow) | premises of the property, each tied to a dss line. |
| several | `requireInvariant` of the invariants below | owned by the `invariants` unit. |

## Invariants relied on (invariants.spec)

- `totalSupplyIsSumOfBalances` (entry/exit pie rules, potBackingCoversAllShareClaims, supplyAndVaultPieChangeTogether)
- `totalSupplyEqualsVaultPie` (same, plus zeroShareDepositKeepsAccounting)
- `vaultDaiAllowanceToDaiJoinIsMax` (payerIsMsgSender, depositSucceedsUnderPremises)
- `vaultVatAuthorisationsPersist` (depositSucceedsUnderPremises)

`supplyAndVaultPieChangeTogether` needed the two supply invariants after run 1: from an unreachable start
(totalSupply = max_uint256, pie small) the `unchecked` add in `_mint` wraps while Pot.join's checked add
does not. With totalSupply == pie, Pot.join's checked `pie + shares` excludes the wrap.

## Model ledger (maker_model.spec, owned by the orchestrator; dss @ fa4f663)

| External contract | What the rules see | Operations used, conditions kept |
|---|---|---|
| Pot (pot.sol) | hand-written CVL model | drip: `now >= rho`, `mul(rpow, chi)` overflow, `_sub(tmp, chi)`, `mul(Pie, chi_)`, suck add — all kept. join: `now == rho`, pie/Pie adds, `mul(chi, wad)`, Vat.move — kept. exit: pie/Pie subs, mul, Vat.move — kept. Left out (failure conditions dropped on the drip path): Vat.suck's `auth` and its checked `sin[vow]`/`vice`/`debt` adds (A2), and Pot._rpow's overflow reverts (A1); see Directions below. (`live` is not checked by drip/join/exit in pot.sol, so nothing is dropped there.) rpow uninterpreted, shared with SavingsDai._rpow (A1). |
| Vat (vat.sol) | hand-written CVL model | move: `wish(src, msg.sender)`, checked sub/add — kept. hope — exact. Not modelled: debt/vice/sin (A2/A4); the commute rules restate the resulting debt bound as a require. |
| DaiJoin (join.sol) | hand-written CVL model | join: Vat.move with `mul(ONE, wad)`, Dai.burn (balance, allowance) — kept. exit: `live == 1`, Vat.move, Dai.mint — kept; mint authorised (A3, DaiJoin is a ward of Dai). |
| Dai (dai.sol) | hand-written CVL model | transferFrom: balance, allowance (max not decremented, src == caller exempt), checked add — kept. approve — exact. |

Directions: the robustness/accounting rules (VERIFIED for all behaviours) need the model to allow at least
everything Maker does; the model keeps every revert and adds none, and the Maker ghost state starts arbitrary.
`depositSucceedsUnderPremises` and the "order B succeeds" assert of the commute rules need the model to fail
no less often than Maker on the paths used. All real revert conditions of those paths are kept as CVL reverts
except these, all on the Pot.drip path (now > rho):
- `Vat.suck` is `auth` (vat.sol l.230; called even when rad == 0; the Pot is a ward of the Vat in the deployed
  MCD) -- model assumption A2;
- `Vat.suck`'s checked adds of `sin[vow]`, `vice` and `debt` (vat.sol l.231, 233, 234) -- A2 (only the
  `dai[pot]` add is modelled, with its overflow revert);
- the overflow reverts inside `Pot._rpow` -- A1 (rpowG is total).
Pot `live` is not among them: pot.sol checks it only in `cage`/`file`, not in drip/join/exit.

For `depositSucceedsUnderPremises` each omitted condition is covered by a premise of the property, written
at the rule: suck's `auth` by "the Maker contracts are live"; the sin/vice/debt adds and rpow overflow by "the
arithmetic does not overflow". The rule therefore still formalizes the property as written.

For the commute rules the omissions are harmless because they are order-independent: both orders run in the
same block, so both execute the identical drip (same dsr, chi, rho, Pie, hence the same rpow argument and the
same suck `rad`), and `Vat.move` (the only other Vat write on these paths) does not touch `debt`, `sin` or
`vice`. So the omitted conditions hold or fail identically in both orders, and the real success of order A
(a premise) implies they hold for order B. Additionally the Vat `dai` sum bound required in those rules
(sum(dai) == debt, uint256) keeps the modelled `dai[pot]` add consistent.

## Partition (full run)

- p1 (10 rules, 2 parametric): supplyAndVaultPieChangeTogether, potBackingCoversAllShareClaims,
  entryMovesSupplyBalanceAndPieByShares, exitMovesSupplyBalanceAndPieByShares, payerIsMsgSender,
  entryChangesOnlyReceiverBalanceAndSupply, exitChangesOnlyOwnerBalanceSupplyAndAllowance,
  entryInvalidReceiverRevertsAtomically, zeroAmountEntryIsNeutral, zeroAmountExitIsNeutral
- p2 (5): entriesCommuteInSameBlock, exitsCommuteInSameBlock, depositSucceedsUnderPremises,
  referralDepositEquivalent, referralMintEquivalent
- p3 (8): entryRateIsPotChiAtJoin, exitRateIsPotChiAtExit, zeroShareDepositKeepsAccounting,
  zeroShareDepositCanSucceed, depositRoundingBounded, mintRoundingBounded, redeemRoundingBounded,
  withdrawRoundingBounded

## Run history

- Run 1 (full, iter 1): p1 32152b0b, p2 e381b93b, p3 faa8725c. Failures: supplyAndVaultPieChangeTogether
  (6 entry/exit methods, unreachable totalSupply), entries/exitsCommuteInSameBlock (pot == daiJoin, caller ==
  SavingsDai), exitRateIsPotChiAtExit (CVL division by zero, chi == 0), withdrawRoundingBounded (chi == 0).
  None is a code issue: each starts from a state Maker or the deployment cannot reach.
- Run 2 (filtered, the 5 rules after the fixes): 5f22098b — all VERIFIED.
- Run 3 (final full run, iter 3; adds a mathint backing assert to potBackingCoversAllShareClaims): dfcba292, 03dc98ac, e87fc659 — all VERIFIED.
- Round 2, run 4 (final full run): documentation-only changes to the spec (comments at depositSucceedsUnderPremises listing the unmodelled Vat.suck auth / sin/vice/debt adds / Pot._rpow overflow and the premise covering each; comment at entryInvalidReceiverRevertsAtomically that its post-revert asserts hold by revert semantics), re-run against the current invariants.spec (all five invariants VERIFIED; confs list certora/mocks/VatHopeMock.sol): 7f1071fe, 6c6f639f, 38c8120a — all VERIFIED.

## Expected failures

None.

## Per-rule final status

Final full run (round 2, run 4), every rule VERIFIED, no sanity failure:
- p1 https://prover.certora.com/output/60724/7f1071feaf4f46088643f2032bc23e6c/ : supplyAndVaultPieChangeTogether (40/40 methods), potBackingCoversAllShareClaims (40/40), entryMovesSupplyBalanceAndPieByShares, exitMovesSupplyBalanceAndPieByShares, payerIsMsgSender, entryChangesOnlyReceiverBalanceAndSupply, exitChangesOnlyOwnerBalanceSupplyAndAllowance, entryInvalidReceiverRevertsAtomically, zeroAmountEntryIsNeutral, zeroAmountExitIsNeutral — VERIFIED
- p2 https://prover.certora.com/output/60724/6c6f639f150f4b60ac04f5b159091629/ : entriesCommuteInSameBlock, exitsCommuteInSameBlock, depositSucceedsUnderPremises, referralDepositEquivalent, referralMintEquivalent — VERIFIED
- p3 https://prover.certora.com/output/60724/38c8120ac0854649899d1156fd9eb427/ : entryRateIsPotChiAtJoin, exitRateIsPotChiAtExit, zeroShareDepositKeepsAccounting, zeroShareDepositCanSucceed (satisfy), depositRoundingBounded, mintRoundingBounded, redeemRoundingBounded, withdrawRoundingBounded — VERIFIED

Invariants relied on via requireInvariant (totalSupplyIsSumOfBalances, totalSupplyEqualsVaultPie,
vaultDaiAllowanceToDaiJoinIsMax, vaultVatAuthorisationsPersist) are all VERIFIED in the current invariants.spec.
