# rate-projection-and-conversions: commentary (round 2)

Spec: `certora/specs/rate-projection-and-conversions.spec` (90 rules, of which 3 are parametric).

## Round 2 changes (judge round 1 required changes)

1. **max_deposit_mint_reflect_reverting_deposits, general clause.** Two new rules, both tagged:
   - `entryRevertIndependentOfValidReceiver`: for receivers r1, r2 both not in {0, SavingsDai}, the same
     deposit/mint (all four overloads via `entryCall`, same caller, amount and pre-state) reverts for r1 iff it
     reverts for r2, and computes the same amount. So no receiver-side restriction exists beyond 0/SavingsDai.
   - `entryToValidReceiverSucceedsWithoutVaultRestriction`: for every valid receiver r, a deposit/mint of any
     amount (<= maxDeposit(r)/maxMint(r), asserted) succeeds whenever the caller holds and approved the DAI,
     Maker operates normally (dss invariants, each cited) and nothing overflows. So SavingsDai adds no vault-side
     restriction; in particular some deposit with 0 < a <= maxDeposit(r) does not revert. The remaining revert
     causes are the caller's own funds, Maker state and the numeric boundary.
2. **Reachable companion for the dsr < RAY revert mismatch.** `viewProjectionAndRefreshRevertTogetherReachable`
   requires chi >= ONE, now == rho + 1 (gap 1), Vat.suck fits, daiJoinLive, and the new hand-proven fact R4
   `rpow(x,1) == x` (confined to this rule). Expected to fail (finding) with a reachable counterexample (below).
   The expected-to-fail detail of the strict rule no longer presents chi = 7, rpowG(9,4) = 5 as a Maker state.
3. **DaiJoin-caged clause.** The caveat is corrected (below) and backed by `everyExitRevertsWhileDaiJoinCaged`
   (VERIFIED): with `!daiJoinLive` every withdraw/redeem, of any amount (including 0), reverts.
4. **viewsDoNotRevertUnderPremises.** Recorded as narrower (A1 drops `_rpow`'s internal overflow reverts) and now
   requires `chi >= ONE` with its dss reason, also recorded as narrower.
- Suggestions taken: `splitConvertToAssets`, `viewsMonotoneInInput`, `maxLimitsValues`, `totalAssetsDefinition`
  are also tagged with sum_of_holder_values_bounded_by_total_assets (the induction uses them); the severity note
  of finding 3 cites dss `Pot.cage` (dsr = ONE); `vaultVatAuthorisationsPersist` is now VERIFIED 14/14 including
  the constructor base (invariants unit round 2, job a87580c9), so the criterion-8 concern is closed.
- The final run uses the current invariants.spec (declares `using VatHopeMock`; the confs list
  certora/mocks/VatHopeMock.sol).
Contract: `src/SavingsDai.sol:SavingsDai`. Maker is the CVL model `certora/specs/maker_model.spec` (dss @ fa4f6630).

## Decisions

- **Observing effectiveChi from the contract.** `convertToAssets(RAY) == floor(RAY*effectiveChi/RAY) == effectiveChi`
  exactly when `RAY*effectiveChi` fits in uint256. Rules that compare a rate read it this way, so the verdict
  depends on SavingsDai's own projection, not on the model. Rules that state a formula (`s*chi <= a*RAY`, the
  definition of each view) compute the expected chi with the model helper `effectiveChiCVL(t)`, which is the
  design-document definition (chi if `t <= rho`, else `floor(rpow(dsr, t-rho)*chi/RAY)`), and compare it with
  the value the contract returns.
- **Sequences are sequences.** Every property with a Maker-side event between actions performs it as an
  explicit step: a third-party `pot.drip()` (`potDripCVL`), a governance dsr change (`govDripThenFile`: drip
  when `rho < now`, then `Pot.file`, which requires `now == rho`), a donation (`donate`), time passing (a second
  `env` with a later timestamp). Comparisons "with vs without the event" run both branches from the same
  pre-state (`storage init`; a cheap `totalSupply() at init` call restores the pre-state before a CVL step,
  because `at` is only allowed on contract calls).
- **Parameterized helpers.** `viewAt` (8 views), `priceView` (4 pricing views), `entryCall` (deposit, mint and
  both referral overloads), `exitCall`, `opCall` (all six operations) let one rule cover every view / overload.
- **"Assume no overflow and effectiveChi > 0"** (round_trip, equivalent paths, max_exit_limits_tight) is taken
  as the success of the calls: every call is non-reverting (a division by a zero chi and every checked
  multiplication revert), so no extra `require` narrows those rules.
- **Minimality with s = 0.** "s is the smallest such value" is asserted as `s == 0 || (s-1)*chi < a*RAY`
  (run 1 showed `(s-1)*chi < a*RAY` is false for `s = 0, chi = 0, a = 0`, where 0 is trivially the smallest).
- **sum_of_holder_values_bounded_by_total_assets** is checked for three distinct owners. Any larger set
  follows by induction from the two ingredients the rule exercises, superadditivity of convertToAssets
  (`splitConvertToAssets`) and monotonicity (`viewsMonotoneInInput`), plus "the balances of a set of distinct
  owners sum to at most totalSupply". The last fact is a `require` whose reason cites
  `invariants.spec:totalSupplyIsSumOfBalances` (totalSupply is the sum of balanceOf over all addresses, each
  >= 0); the ghost sum cannot express a partial sum directly.
- **share_price_monotone_in_time with several drips.** The time rules allow one optional drip between the two
  observations. A chain of drips follows by induction: each (observe, drip, observe) step is itself an instance
  of the rule.
- **Donations by the caller.** In `donationDoesNotAffectEntries` the donor is not the depositor
  (`donor != e.msg.sender`): a depositor who gives away its own DAI can make its own deposit fail for lack of
  DAI, which is its own funds and not the vault's pricing or liveness. For exits the donor is unrestricted
  except that it is not SavingsDai, the Pot or DaiJoin (none of them can donate: see the `requireThirdPartyDonor`
  reasons). Donation channels: ERC-20 `Dai.transfer` (= `transferFrom(msg.sender, ...)` in dai.sol), `Vat.move`
  of the donor's own Vat DAI, and `DaiJoin.join(SavingsDai, wad)`; any subset (each amount may be 0).
- **Views and msg.value.** `maxDepositMintRedeemNeverRevert`, `viewsDoNotRevertUnderPremises` and
  `previewWithdrawOfMaxWithdrawWithinBalance` require `e.msg.value == 0`: the views are non-payable and a
  value-carrying call is rejected by Solidity's callvalue check. A read of a view carries no ETH.

## rpow facts (abstraction A1)

`SavingsDai._rpow` and dss `Pot._rpow(x, n, ONE)` are the same assembly; both are the uninterpreted `rpowG`.
Agreement between the views and Pot.drip (operations_use_rate..., view_and_operation_revert_consistency,
share_value_continuous_across_dsr_change, effective_chi_definition) therefore follows from identical code with
no fact about rpow's value. Rules that need rpow's value use these facts, each proven by hand from the
assembly in the spec comment above `requireRpowZeroIsRay`:

| fact | statement | rules that use it |
|---|---|---|
| R0 | `rpow(x, 0) == RAY` | viewChiEqualsDripChi, thirdPartyDripKeepsViews, thirdPartyDripKeepsOperations (drip at `now == rho`); all rules calling requireAccrualFacts |
| R1 | `x >= RAY => rpow(x, n) >= RAY` | effectiveChiAtLeastPotChi, viewProjectionAndRefreshRevertTogetherWhenDripCannotFail, convertToAssetsNonDecreasingOverTime, convertToSharesNonIncreasingOverTime, depositMintsNoMoreLater, mintChargesNoLessLater, noOperationDecreasesShareValueOverTime |
| R2 | `x >= RAY, n1 <= n2 => rpow(x, n1) <= rpow(x, n2)` | the five time rules above (via requireAccrualFacts) |
| R3 | `rpow(RAY, n) == RAY` | effectiveChiIsChiWithoutAccrual |
| R4 | `rpow(x, 1) == x` (x == 0: inner switch gives 0; x != 0: n odd so z = x, loop starts with n := 0 and never runs) | viewProjectionAndRefreshRevertTogetherReachable |

R2's proof: `a (*) b = floor((a*b + RAY/2)/RAY)` is monotone in each argument and `a (*) b >= a` for `b >= RAY`;
the partial product of the trailing 1-bits of n, `p_0 (*) ... (*) p_{j-1}`, is `<= p_j` by induction, so
`rpow(x, n) <= rpow(x, n+1)`. It was also checked on 90,000 random `(x, n)` pairs against a Python
transcription of the assembly. None of these facts excludes a real scenario (they hold for the real code), so
no property is recorded as narrower because of them; where the real rpow would revert on overflow, the real
operation reverts too.

## Model ledger

| external | seen as | used by |
|---|---|---|
| Pot (chi, rho, dsr, drip, join, exit) | hand-written model, maker_model.spec (owned by the orchestrator), exact for drip/join/exit revert conditions; rpow = rpowG (A1); Vat.suck only credits dai[pot] (A2) | every rule |
| Pot.file("dsr") | `potFileDsrCVL` in this spec: keeps `require(now == rho)`; omits `auth` and `require(live == 1)`, so it allows at least every change the real Pot allows (the direction needed by rules checking that SavingsDai withstands a dsr change) | dsrChangeKeepsViews, dsrChangeKeepsOperations, accrualUsesDsrInForce |
| Vat (move, hope, suck via drip) | maker_model.spec, exact for move | donation rules, liveness rules |
| DaiJoin (join, exit) | maker_model.spec: exit requires live; join has no live check (as join.sol) | donation rules, liveness rules, revert-consistency rules |
| Dai (transferFrom, approve, burn/mint inside DaiJoin) | maker_model.spec (dai.sol) | donation rules, value-move rules, preview_equals (mint pulls) |

Maker-state facts required (each with its dss source in the reason string):
- `rho <= now` (pot.sol sets rho = now in constructor/drip): time rules, drip-agreement rules, dsr-change rules, liveness.
- `chi >= ONE` / `chi > 0` (pot.sol: chi starts at ONE, drip's `_sub(tmp, chi)` forbids decreases): liveness, operationSuccessImpliesViewsSucceed.
- Pot solvency `vat.dai(pot) >= Pie*chi`, `Pie >= pie[SavingsDai]` (pot.sol join/exit/drip): liveness.
- Vat debt bound: the sum of dai over distinct holders, including what drip's suck adds, fits uint256 (vat.sol: debt == sum of dai, checked adds): donation rules, liveness.
- DaiJoin backing `vat.dai(daiJoin) >= Dai.totalSupply*ONE` (join.sol/dai.sol, A3): donation rules, liveness.
- Dai `totalSupply >= sum of balances of distinct holders` (dai.sol): donation rules, liveness.
- `depsDistinct()` (deployment fact, NOT checked by the constructor; trust assumption on the deployer): donation rules, liveness rules.
- `daiJoinLive`: liveness (premise "Maker operates normally") and the zero-redeem isolation in the revert-consistency rules; `!daiJoinLive` is the premise of the caged-clause rules.
- `chi >= ONE`: also viewsDoNotRevertUnderPremises (narrower), viewProjectionAndRefreshRevertTogetherReachable, entryToValidReceiverSucceedsWithoutVaultRestriction.
- entryToValidReceiverSucceedsWithoutVaultRestriction uses the same Maker facts as the liveness rules (rho <= now, drip's _sub succeeds, DaiJoin backing, Dai supply sums, Vat debt bound for the dai[pot]/dai[vault] adds), plus the caller-side conditions (DAI balance/allowance) which are not vault-side or receiver restrictions.
- Premise "Maker operates normally" in the liveness rules: Pot.drip's `_mul(rpow, chi)` does not overflow and its `_sub(tmp, chi)` succeeds.

## Invariants relied on (invariants.spec, owned by the `invariants` unit)

- `totalSupplyIsSumOfBalances`: withdraw/redeem value-move rules, sumOfMaxWithdrawAtMostTotalAssets, liveness rules.
- `totalSupplyEqualsVaultPie`: liveness rules.
- `vaultVatAuthorisationsPersist`: liveness rules, the three revert-consistency rules, entryToValidReceiverSucceedsWithoutVaultRestriction.
- `vaultDaiAllowanceToDaiJoinIsMax`: entryToValidReceiverSucceedsWithoutVaultRestriction.

All five are VERIFIED in the invariants unit's round-2 final run (a87580c9).

## Narrower formalizations

- **effective_chi_definition**: the clause "rpow matches Maker's rounded RAY exponentiation: rpow(x,0)=RAY,
  rpow(x,1)=x, rpow(RAY,n)=RAY" is not machine-checked: SavingsDai._rpow is the uninterpreted rpowG in this
  setup (A1, in the orchestrator-owned maker_model.spec), so no rule can execute the real assembly. That rpow
  is Maker's follows from A1 (identical code); R0 and R3 are hand-proven above; rpow(x,1)=x is not used. The
  view-side definition (both branches, every view) is verified by `viewsUseEffectiveChi`, and "dsr == RAY gives
  effectiveChi == chi" by `effectiveChiIsChiWithoutAccrual` using R3. Hand-back request: a harness exposing an
  unsummarized copy of the assembly could check R0/R1 and rpow(x,1)=x (R2/R3 need unbounded loop unrolling).
- **view_and_operation_revert_consistency**: `viewProjectionAndRefreshRevertTogetherWhenDripCannotFail` adds
  `dsr >= RAY` and "Vat.suck fits", so it is narrower; the strict statement is `viewProjectionAndRefreshRevertTogether`
  (expected to fail, below), with its reachable-state companion `viewProjectionAndRefreshRevertTogetherReachable`.
- **views_do_not_revert_where_actions_work** (`viewsDoNotRevertUnderPremises`): (1) abstraction A1 (rpowG) drops
  `_rpow`'s internal overflow reverts (SavingsDai.sol:127 `mul(x,x)`, :129 `add(xx,half)`, :133 `mul(z,x)`,
  :135 `add(zx,half)`), which the property's premises (rpow*chi, assets*RAY, shares*effectiveChi do not overflow)
  do not exclude; the VERIFIED result does not cover them. For chi >= ONE any internal overflow except one forces
  rpow*chi to overflow (excluded by the premise): the uncovered case is the last-step `zx + half >= 2^256` with
  rpow = floor(2^256/RAY) = 115792089237316195423570985008687907853269984665640 and chi == ONE exactly (then rpow*chi < 2^256 but the
  real `_rpow` reverts). (2) The rule requires chi >= ONE (pot.sol: chi starts at ONE, drip never lowers it), so
  unreachable chi < ONE states, which the property's wording includes, are not counted as coverage.
  `maxDepositMintRedeemNeverRevert` and `operationSuccessImpliesViewsSucceed` are not narrowed.

## Expected failures (from the final full run)

1. `maxDepositZeroForUnusableReceiver`, `maxMintZeroForUnusableReceiver` (max_deposit_mint_reflect_reverting_deposits)
   - **finding.** maxDeposit/maxMint return `type(uint256).max` for every receiver, including address(0) and
     SavingsDai, for which `entryToUnusableReceiverAlwaysReverts` proves that every deposit/mint reverts
     (`_mint`'s receiver check). Counterexample: any state, r = 0 (or SavingsDai), maxDeposit(r) = 2^256-1.
     Who acts: nobody; an integrator querying the view. No external contract is involved. ERC-4626 requires 0.
2. `maxDepositAndMintZeroWhileDaiJoinCaged` (same property) - **finding.** With `daiJoinLive == false`
   maxDeposit/maxMint return 2^256-1. Deposits themselves still succeed while caged (dss join.sol `DaiJoin.join` has
   no live check; `witnessDepositSucceedsWhileDaiJoinCaged`, satisfy, VERIFIED), so the property's stated rationale
   ("every deposit and mint reverts") is not why. The real reason is stronger: `DaiJoin.exit` requires `live == 1`,
   and `DaiJoin.cage()` is irreversible (join.sol sets live = 1 only in its constructor). SavingsDai's `_burn`
   always calls `daiJoin.exit(receiver, assets)` (SavingsDai.sol:262), so from the cage on every withdraw/redeem
   reverts (`everyExitRevertsWhileDaiJoinCaged`, VERIFIED). DAI deposited while caged, on the strength of
   maxDeposit > 0, can never be withdrawn through SavingsDai. Who acts: Maker governance cages DaiJoin (auth);
   then any user (no role) deposits. All Maker contracts behave as honest dss code. Counterexample: any state with
   live == 0, any receiver, maxDeposit(r) = 2^256-1.
3. `viewProjectionAndRefreshRevertTogether` and `viewProjectionAndRefreshRevertTogetherReachable`
   (view_and_operation_revert_consistency) - **finding (Maker-configuration dependent, low severity).**
   - Mechanism: with dsr < ONE, Pot.drip computes tmp = rmul(rpow(dsr, now-rho), chi) < chi and reverts in
     `_sub(tmp, chi)`, while the views' projection of the same tmp succeeds. So at now > rho every SavingsDai
     operation reverts, while the views keep reporting a decaying price and previews that no operation can realise.
   - The strict rule's own counterexample (chi = 7, rpowG(9,4) = 5) starts in an unreachable state: chi < ONE never
     occurs in dss, and the real `_rpow(9,4)` is 0, not 5. It is NOT evidence of a Maker-consistent state.
   - Reachable evidence: `viewProjectionAndRefreshRevertTogetherReachable` (chi >= ONE, gap 1, real rpow value by
     R4). Final-run counterexample (p1 70afc69b): chi = ONE = 10^27, dsr = 0, now = rho + 1 (rho =
     2^256 - 2921; the timestamp value is irrelevant to the mechanism), rpow(0,1) = 0: convertToAssets(0) succeeds
     (projected chi = 0, 0*0/RAY = 0), redeem(0) reverts in Pot.drip `_sub(tmp, chi)` (tmp = 0 < chi = ONE).
     Filtered run 90c8899c gave another: chi = 170141183466469231731687303715884105740 (>= ONE), rho = 7, now = 8,
     dsr = 12, rpow(12,1) = 12; convertToAssets(0) succeeds (projected chi 2041694201597), redeem(0) reverts in drip. Hand-checked minimal instance: chi = ONE, dsr = ONE-1, now = rho+1: rpow(ONE-1,1) = ONE-1, the
     view gives ONE-1, drip reverts.
   - Who acts: Maker governance sets dsr < ONE with `Pot.file("dsr", data)` (dss pot.sol: requires only auth,
     live == 1 and now == rho; no lower bound). The Pot behaves as the real dss code. Severity note: dsr < ONE needs
     an explicit governance action; dss `Pot.cage()` resets dsr = ONE, and the Pot constructor sets dsr = ONE.
   - Under dsr >= RAY and a Vat.suck that fits the two paths agree
     (`viewProjectionAndRefreshRevertTogetherWhenDripCannotFail` VERIFIED).

## Partition (final full run)

| part | rules |
|---|---|
| p1 | round-1 p1 rules + viewProjectionAndRefreshRevertTogetherReachable (19) |
| p2 | round-1 p2 rules + everyExitRevertsWhileDaiJoinCaged, entryRevertIndependentOfValidReceiver, entryToValidReceiverSucceedsWithoutVaultRestriction (19, 3 parametric) |
| p3, p4, p5 | unchanged from round 1 (18, 17, 17) |

Every part finished in a few minutes; no slow part.

## Run history (round 2)

- r2 run 1 (filtered, 90c8899c): the 4 new rules + viewsDoNotRevertUnderPremises: all VERIFIED except
  viewProjectionAndRefreshRevertTogetherReachable (VIOLATED, expected: reachable dsr < ONE finding).
- r2 run 2 (FINAL full run, 5 parts, current invariants.spec): p1 https://app.certora.com/orgs/certora/jobs/70afc69b-d6e2-49d4-b3b3-ea3c33da5ead/report,
  p2 https://app.certora.com/orgs/certora/jobs/cff0feb7-1585-4c03-b762-f916859284de/report,
  p3 https://app.certora.com/orgs/certora/jobs/45d59899-8c4b-427c-bc32-404c7c2a992b/report,
  p4 https://app.certora.com/orgs/certora/jobs/369373e4-17e7-4ea1-84aa-1d5d3257d177/report,
  p5 https://app.certora.com/orgs/certora/jobs/0a391663-a157-4c9c-9bf0-c841e3fddaf2/report

## Per-rule final status (round 2 final full run)

All 90 rules VERIFIED (noOperationDecreasesShareValueSameBlock 40/40, noOperationDecreasesShareValueOverTime 40/40,
viewsDoNotModifyState 27/27, envfreeFuncsStaticCheck VERIFIED in every part), except the five expected failures,
each VIOLATED as expected: maxDepositZeroForUnusableReceiver, maxMintZeroForUnusableReceiver,
maxDepositAndMintZeroWhileDaiJoinCaged, viewProjectionAndRefreshRevertTogether,
viewProjectionAndRefreshRevertTogetherReachable (all p1). New rules: everyExitRevertsWhileDaiJoinCaged,
entryRevertIndependentOfValidReceiver, entryToValidReceiverSucceedsWithoutVaultRestriction VERIFIED (p2);
viewsDoNotRevertUnderPremises VERIFIED (p3, narrower). No TIMEOUT, ERROR or SANITY_FAILED.

## Round 1 history (superseded)

Round-1 runs: run 1 full, run 2 filtered, run 3 full (cddd4a93, fd6393d8, ef75dd9a, e9b43e06, db724fa8); see
judge-round1.md.
