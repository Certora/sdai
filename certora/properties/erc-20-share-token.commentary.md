# erc-20-share-token: commentary (round 2)

Spec: `certora/specs/erc-20-share-token.spec`. It imports the base summaries, call resolution, `maker_model.spec`
and `invariants.spec`. Only SavingsDai is real code. Pot, Vat, DaiJoin and Dai are the orchestrator's CVL model.

## Decisions

- **Sequences are run as sequences.** Split transfers, commuting transfers, front-running an approve or a permit,
  cumulative spending, revoke-then-spend, received-then-redeem and third-party-then-exit each run their
  steps in order. Alternative orders start from a `storage` snapshot (`at init`).
- **Third-party actions** (`third_party_cannot_block_or_devalue_exit`) come in two forms:
  - Any SavingsDai entry point, called by a third party `e3` in the same block. This is a parametric `f`, so it
    covers deposits, mints, the third party's own exits, sDAI sent to `o` (any amount), approvals and permits.
  - A Maker-side step, run as an explicit CVL step: `pot.drip()` by anyone (`potDripCVL`), DAI sent to the vault
    (dss `transferFrom(self, vault, amt)`), or Vat DAI moved to the vault (`vatMoveCVL`).

  The baseline call succeeds without the third-party step. Each rule then asserts that `o`'s
  `redeem(balanceOf[o])`, `withdraw(maxWithdraw(o))`, `transfer` or `transferFrom` does not revert. For the exits,
  it also asserts that the DAI per share is not below the rate the baseline call used.

  Premise "third party": `e3.msg.sender != o` and `allowance[o][e3.msg.sender] == 0`. The third party acts on its
  own position. Spending `o`'s shares under `o`'s approval is `o`'s own delegation and is covered by the
  allowance properties.
- **Liveness rules** call with `@withrevert` and assert `!lastReverted`. Their only premises are the ones the
  property names, plus `msg.value == 0`, because every entry point is non-payable.
  - `share_transfer_liveness` leaves the Maker ghosts unconstrained. That covers any Pot/Vat/DaiJoin/DAI state,
    shutdown included.
  - `received_shares_fully_redeemable` requires "Maker liveness": DaiJoin is live and Pot.drip does not
    overflow or underflow. It also requires the reachable-state facts listed below.
- **Inductive formulation for arbitrary sequences.**
  - `delegated_spend_bounded_by_allowance_across_calls`: `spenderCallMovesAtMostAllowanceConsumed` is the
    induction step over any call by the spender. `allowanceChangesOnlyByOwnerOrSpending` shows that nobody but
    the owner or a permit for the owner raises the allowance. `twoSpendsBoundedByAllowance` runs an explicit
    two-step mixed sequence.
  - `owner_can_always_revoke_allowance`: `revokedSpenderCannotSpendUntilGrant` asserts two things. The
    revocation survives any non-grant call (induction step), and a positive spend then reverts.
- **Wrapped unchecked additions.** `balanceOf[to] += value` and `_mint`'s `balanceOf[receiver] + shares` are
  unchecked. Rules that need the absence of a wrap `requireInvariant totalSupplyIsSumOfBalances()` before the
  call and again after it (helper `requireSupplyIsSumAfterCall`). An invariant holds in every reachable state,
  including the state after a successful call. In the post-state it removes exactly the wrapped paths: a wrap
  changes the mathint ghost `sumOfBalances` by -2^256 while `totalSupply` does not change. Two violations in
  run 1 were these wraps (the `transfer`/`transferFrom`/`deposit`/`mint` instances of
  `balanceDecreaseRequiresOwnerOrAllowance` and `spenderCallMovesAtMostAllowanceConsumed`). Run 2 fixed them.
  The parametric third-party rules re-assume the four invariants after the third party's call for the same
  reason.
- **`decreaseAllowance` race (`allowance_overwrite_frontrun_double_spend`), round 2.** The property's third
  sentence is formalized literally by `decreaseAllowanceRevertsAfterPartialSpend`, with only the property's
  premises: a finite A, `B <= A`, `s != o`, `eO.msg.value == 0`, and one spend by s (transferFrom, withdraw or
  redeem) of `sh > 0` shares. It then calls `decreaseAllowance@withrevert(eO, s, A - B)` and asserts
  `lastReverted`. It is VIOLATED (expected-to-fail, **finding**): see "Expected failures".
  `decreaseAllowanceCannotBeRaced` (VERIFIED) stays beside it and formalizes the purpose clause ("cannot be
  raced the same way"). It shows that the decrease reverts exactly when `sh > B`, that otherwise it leaves
  `B - sh`, and that spent plus still-spendable is at most `max(A, B)`. This is the mitigating evidence for
  grading the finding's severity.
- **`self_transfer_neutral`, round 2.** `selfTransferFromNeutral` keeps `require validRecipient(from)`, so it
  is narrower. `selfTransferFromNeutralAnyFrom` has no such require. Its premises are `v <= balanceOf(from)`,
  `msg.value == 0`, and an allowance that is sufficient or infinite, or `s == from`. It also uses
  `requireInvariant noSharesAtZeroOrVault()`, which only keeps the start state reachable. It asserts that the
  call succeeds and leaves every balance and totalSupply unchanged. It is VIOLATED for `from = SavingsDai`
  (and, by the same code path, for `from = address(0)`). That is a finding: it conflicts with
  `transfer_invalid_recipient_reverts`. `selfTransferNeutral` keeps `validRecipient(u)` for `u = msg.sender`,
  which the judge accepted: address(0) sends no transactions, and SavingsDai never calls its own `transfer`.
- **`received_shares_fully_redeemable` timestamps, round 2.** The transfer is no longer pinned to the redeem's
  block.
  - `receivedSharesRedeemLikeOriginalHolder` compares the two redeems at the same time
    (`eA.block.timestamp == eB.block.timestamp`). The transfer's time is unconstrained.
  - `receivedSharesFullyRedeemable` requires only `eT.block.timestamp <= eB.block.timestamp`, because time does
    not go backwards. `requireMakerReachable(eB, r)` and `requireDripNoOverflow(eB)` are kept at the redeem
    time.
  - The duplicate `requireInvariant totalSupplyIsSumOfBalances()` is removed.
- **`permit` ERC-1271 call.** `_.isValidSignature(bytes32, bytes)` is summarised as `NONDET`. It is a
  STATICCALL, so it cannot change state. An arbitrary `bytes4` return covers every real signer: a revert or a
  wrong value both make permit fail. The summary also keeps the unresolved call from havocing the Maker ghosts.
- **Filters.** Every parametric rule ranges over all SavingsDai methods (`parametric_contracts: ["SavingsDai"]`).
  The one exception is `totalAssetsUnchangedByLedgerOps`, which is filtered to the ledger-only methods: the
  property limits that clause to transfer, approvals and permit.
- **"Reverts with no state change"** is asserted as `lastStorage == before` after the reverted call. That
  compares all contract storage and every ghost, so it covers pot.pie, Vat DAI and DAI balances too. The
  property states this clause explicitly, so it is checked even though the EVM's revert semantics imply it.

## Assumptions and their justification (model ledger)

Every rule that runs a SavingsDai call that reaches Maker sees the hand-written model in `maker_model.spec`
(dss @ fa4f663: pot.sol, vat.sol, join.sol, dai.sol). Its abstractions A1-A4 are documented there:
- A1: rpow is uninterpreted, so rpow's overflow reverts are dropped on both sides.
- A2: `Vat.suck` only credits `dai[pot]`.
- A3: DaiJoin may mint DAI.
- A4: vow and ilk state are not modelled.

The model keeps every revert condition of `Pot.drip/join/exit`, `Vat.move/hope`, `DaiJoin.join/exit` and
`Dai.transferFrom/approve`, so it is no more permissive than Maker for the liveness rules. It adds no success
condition, so it covers every Maker behaviour for the robustness rules.

Reachable-state facts about Maker, required in `requireMakerReachable`. Each reason string names the dss code:
- `depsDistinct()`: deployment fact (Deploy.s.sol takes the addresses from the chainlog). The constructor does
  NOT check it, so this is a trust assumption on the deployer.
- `potRho <= now`: pot.sol only sets rho to `now`.
- `vatDai[pot] >= Pie * chi` (Pot solvency): join/exit/drip keep `dai[pot] = Pie*chi`, and others can only add to it.
- `pie[vault] <= Pie`: Pie is the sum of pie.
- `dai[pot] + dai[vault] + dai[daiJoin] <= max_uint256`: the sum of Vat dai is `debt`, a checked uint256.
- `daiBal[r] <= daiSupply`: dai.sol `totalSupply` is the sum of balances.
- `daiSupply * RAY <= vatDai[daiJoin]`: DaiJoin is DAI's only minter and locks `ONE*wad` per mint.

Maker liveness, required only where the property says "subject to Maker liveness" or where the baseline call
already shows it. In `requireDripNoOverflow`, rmul(rpow, chi) and Vat.suck's additions fit in uint256. The design
doc names overflow as an environmental boundary. `dsr >= RAY`, so drip's `sub(tmp, chi)` does not underflow.
`daiJoinLive` is required in `receivedSharesFullyRedeemable`.

In the third-party rules, `requireMakerReachable` is re-assumed after the third party's step. The facts above
hold in every reachable dss state, so they also hold after any real third-party action.

Ledger note (judge suggestion 2): `Vat.suck` in dss (vat.sol l.230-235) also performs checked `sin[u] += rad`
and `vice += rad`. The model drops those overflow reverts, and `requireDripNoOverflow` bounds only `dai`/`debt`.
For the liveness rules (the third-party rules and `receivedSharesFullyRedeemable`), the model is therefore more
permissive than Maker on that point. The design doc's environmental-overflow boundary covers it. The
maker_model header says "every revert is kept", which is inaccurate for `suck`. That is for the model's owner to
correct (see the hand-back).

Structural invariants used (`invariants.spec`, owned by the `invariants` unit): `totalSupplyIsSumOfBalances`,
`totalSupplyEqualsVaultPie`, `vaultVatAuthorisationsPersist`, `vaultDaiAllowanceToDaiJoinIsMax`, and
`noSharesAtZeroOrVault` (new in round 2, used only by `selfTransferFromNeutralAnyFrom`). The invariants unit
reports all five VERIFIED in the current `invariants.spec`, which declares `using VatHopeMock`. The round-2
final run used that version of the file. The following rules are conditional on
`vaultVatAuthorisationsPersist` (judge suggestion 3): `thirdPartyCannotBlockOrDevalueRedeem`,
`thirdPartyMakerStepCannotBlockOrDevalueRedeem`, `thirdPartyCannotBlockOrDevalueWithdraw`,
`thirdPartyMakerStepCannotBlockOrDevalueWithdraw`, `thirdPartyCannotBlockTransfer`,
`thirdPartyCannotBlockTransferFrom` and `receivedSharesFullyRedeemable`. Their verdicts rely on the invariants
unit's accepted, clean run of it.

Judge suggestion 1 (third-party premise `allowance(o, e3.msg.sender) == 0`) is not adopted. The judge ruled
the current premise justified as written.

No invariant requests: run 1 had asked about the "two distinct balances" fact, and the post-state
`requireInvariant` replaced it. No maker_model change requests.

## Partition (full run)

- Part 1, slow (the Maker-heavy sequences): the 7 `thirdParty*` rules, `receivedSharesRedeemLikeOriginalHolder`,
  `receivedSharesFullyRedeemable` and `rateViewsUnchangedByAnyOperation`. 10 rules, 5 of them parametric.
- Part 2, the allowance and spend rules: the 5 parametric rules `spenderCallMovesAtMostAllowanceConsumed`,
  `revokedSpenderCannotSpendUntilGrant`, `allowanceChangesOnlyByOwnerOrSpending`,
  `balanceDecreaseRequiresOwnerOrAllowance` and `totalAssetsUnchangedByLedgerOps`, plus 15 others. 20 rules.
- Part 3: 13 ledger rules plus `decreaseAllowanceRevertsAfterPartialSpend`. 14 rules.
- Part 4: 13 ledger rules plus `selfTransferFromNeutralAnyFrom`. 14 rules.

## Runs

- Round 1:
  - Run 1 (full): 3 rules failed.
    - `balanceDecreaseRequiresOwnerOrAllowance` and `spenderCallMovesAtMostAllowanceConsumed`: the wraps
      described above.
    - `transferFromAndWithdrawAllowanceChecksAgree`: the returned `sh` of a reverted withdraw was used.
    - `selfTransferFromNeutral`: the post-conditions were not conditioned on success.
  - Run 2 (those 4 rules, filtered): all 4 VERIFIED.
  - Run 3 (full): all rules VERIFIED.
- Round 2:
  - Run 1 is the final full run, with 4 parts and the current `invariants.spec`. It came out as expected: two
    rules VIOLATED, both expected-to-fail as findings, and every other rule VERIFIED.

## Expected failures

1. **`decreaseAllowanceRevertsAfterPartialSpend`: finding**, likely informational.
   - Run: part 3, https://app.certora.com/orgs/certora/jobs/7cd8ae66-b3e4-415e-a693-907708985e20/report
   - Counterexample:
     1. Owner `o` (0x4300, no role) has a finite allowance `A = 146` for spender `s` (0x8200, no role).
     2. `s` calls `transferFrom(o, to, 3)`. This consumes `sh = 3`, and the allowance becomes 143.
     3. `o` calls `decreaseAllowance(s, A - B = 138)` with `B = 8`. The call succeeds, because 143 >= 138, and
        leaves 5, which is `B - sh`. It does not revert.
   - Cause: `SavingsDai.decreaseAllowance` (l.209-220) reverts only when `allowed < subtractedValue`, that is,
     only when `sh > B`.
   - External contracts: none involved. transferFrom touches no Maker state.
   - Mitigation: `decreaseAllowanceCannotBeRaced` is VERIFIED. Spent plus spendable never exceeds `max(A, B)`,
     so the spender cannot collect `A + B` through this path. The property's sentence overstates the
     behaviour, but the race it guards against is closed.
2. **`selfTransferFromNeutralAnyFrom`: finding**, informational. It conflicts with
   `transfer_invalid_recipient_reverts`.
   - Run: part 4, https://app.certora.com/orgs/certora/jobs/20c846bc-8ef0-4479-a228-bce8a11fefad/report
   - Counterexample:
     1. Any caller `s` (0x4300, no role) calls `transferFrom(SavingsDai, SavingsDai, 0)`.
     2. The premises hold: `v = 0 <= balanceOf[SavingsDai] = 0`, and the allowance covers 0.
     3. The call reverts with `SavingsDai/invalid-address` (l.167), because `to == address(this)`.
   - The same code path applies to `from = to = address(0)`.
   - External contracts: none involved.
   - For every valid `from`, the property holds: `selfTransferFromNeutral` is VERIFIED.

## Final status (round 2, run 1, full run, 4 parts)

- Part 1: https://app.certora.com/orgs/certora/jobs/88e7179b-26f1-4000-9d01-0cd3be5ed2f8/report
- Part 2: https://app.certora.com/orgs/certora/jobs/895190b4-df3b-468d-a27c-4e6a20f2f5f3/report
- Part 3: https://app.certora.com/orgs/certora/jobs/7cd8ae66-b3e4-415e-a693-907708985e20/report
- Part 4: https://app.certora.com/orgs/certora/jobs/20c846bc-8ef0-4479-a228-bce8a11fefad/report

All four jobs SUCCEEDED, and `envfreeFuncsStaticCheck` is VERIFIED in each.

| rule | status | part |
|---|---|---|
| allowanceChangesOnlyByOwnerOrSpending | VERIFIED (40 leaves) | part 2 |
| approveSetsExactValue | VERIFIED (1 leaves) | part 4 |
| balanceDecreaseRequiresOwnerOrAllowance | VERIFIED (40 leaves) | part 2 |
| decreaseAllowanceCannotBeRaced | VERIFIED (1 leaves) | part 2 |
| decreaseAllowanceExact | VERIFIED (1 leaves) | part 3 |
| decreaseAllowanceRevertsAfterPartialSpend | VIOLATED (expected-to-fail, finding) (1 leaves) | part 3 |
| decreaseThenIncreaseRestores | VERIFIED (1 leaves) | part 3 |
| decreasedInfiniteAllowanceIsFinite | VERIFIED (1 leaves) | part 2 |
| delegatedRedeemAllowance | VERIFIED (1 leaves) | part 2 |
| delegatedTransferFromAllowance | VERIFIED (1 leaves) | part 3 |
| delegatedWithdrawAllowance | VERIFIED (1 leaves) | part 2 |
| exitLimitsDependOnlyOnOwnBalance | VERIFIED (1 leaves) | part 3 |
| frontrunApproveConsumesExactlyAllowanceInForce | VERIFIED (1 leaves) | part 2 |
| frontrunPermitConsumesExactlyAllowanceInForce | VERIFIED (1 leaves) | part 2 |
| incomingTransferKeepsOwnerAllowancesAndNonces | VERIFIED (1 leaves) | part 2 |
| increaseAllowanceExact | VERIFIED (1 leaves) | part 3 |
| increaseThenDecreaseRestores | VERIFIED (1 leaves) | part 3 |
| increaseToMaxBecomesInfinite | VERIFIED (1 leaves) | part 2 |
| independentTransfersCommute | VERIFIED (1 leaves) | part 3 |
| ownerSpendIgnoresAllowance | VERIFIED (1 leaves) | part 2 |
| rateViewsUnchangedByAnyOperation | VERIFIED (40 leaves) | part 1 |
| receivedSharesFullyRedeemable | VERIFIED (1 leaves) | part 1 |
| receivedSharesRedeemLikeOriginalHolder | VERIFIED (1 leaves) | part 1 |
| redeemInsufficientBalanceReverts | VERIFIED (1 leaves) | part 2 |
| revokeNeverReverts | VERIFIED (1 leaves) | part 3 |
| revokedSpenderCannotSpendUntilGrant | VERIFIED (40 leaves) | part 2 |
| selfTransferFromNeutral | VERIFIED (1 leaves) | part 4 |
| selfTransferFromNeutralAnyFrom | VIOLATED (expected-to-fail, finding) (1 leaves) | part 4 |
| selfTransferNeutral | VERIFIED (1 leaves) | part 4 |
| spenderCallMovesAtMostAllowanceConsumed | VERIFIED (40 leaves) | part 2 |
| splitTransferAdditive | VERIFIED (1 leaves) | part 3 |
| splitTransferFromAdditive | VERIFIED (1 leaves) | part 3 |
| thirdPartyCannotBlockOrDevalueRedeem | VERIFIED (40 leaves) | part 1 |
| thirdPartyCannotBlockOrDevalueWithdraw | VERIFIED (40 leaves) | part 1 |
| thirdPartyCannotBlockTransfer | VERIFIED (40 leaves) | part 1 |
| thirdPartyCannotBlockTransferFrom | VERIFIED (40 leaves) | part 1 |
| thirdPartyMakerStepCannotBlockOrDevalueRedeem | VERIFIED (1 leaves) | part 1 |
| thirdPartyMakerStepCannotBlockOrDevalueWithdraw | VERIFIED (1 leaves) | part 1 |
| thirdPartyMakerStepCannotBlockTransfers | VERIFIED (1 leaves) | part 1 |
| totalAssetsUnchangedByLedgerOps | VERIFIED (7 leaves) | part 2 |
| transferExactEffects | VERIFIED (1 leaves) | part 3 |
| transferFromAndRedeemAllowanceChecksAgree | VERIFIED (1 leaves) | part 2 |
| transferFromAndWithdrawAllowanceChecksAgree | VERIFIED (1 leaves) | part 2 |
| transferFromByOwnerEqualsTransfer | VERIFIED (1 leaves) | part 4 |
| transferFromExactEffects | VERIFIED (1 leaves) | part 4 |
| transferFromInsufficientBalanceReverts | VERIFIED (1 leaves) | part 4 |
| transferFromInvalidRecipientReverts | VERIFIED (1 leaves) | part 4 |
| transferFromLiveness | VERIFIED (1 leaves) | part 4 |
| transferInsufficientBalanceReverts | VERIFIED (1 leaves) | part 4 |
| transferInvalidRecipientReverts | VERIFIED (1 leaves) | part 4 |
| transferLiveness | VERIFIED (1 leaves) | part 4 |
| transferUpdatesExitLimitsExactly | VERIFIED (1 leaves) | part 3 |
| twoSpendsBoundedByAllowance | VERIFIED (1 leaves) | part 2 |
| viewsIndependentOfSender | VERIFIED (1 leaves) | part 3 |
| withdrawInsufficientBalanceReverts | VERIFIED (1 leaves) | part 2 |
| withdrawNeverDebitsMoreThanBalance | VERIFIED (1 leaves) | part 2 |
| zeroValueTransferAllowed | VERIFIED (1 leaves) | part 4 |
| zeroValueTransferFromAllowed | VERIFIED (1 leaves) | part 4 |

Budget used by this unit: round 1, 9 jobs and 29 min (3 runs). Round 2, 4 jobs and 14 min (1 full run). Unit total: 13 jobs, 43 min.
