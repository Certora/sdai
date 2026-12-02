# erc-4626-withdraw-and-redeem — commentary (round 2: re-run only; spec unchanged from the round-1 accepted text)

Spec: `certora/specs/erc-4626-withdraw-and-redeem.spec`. Confs: `certora/confs/erc-4626-withdraw-and-redeem-p1.conf`, `-p2.conf`.

## Setup and imports
- The setup's `summaries/SavingsDai_base_summaries.spec` and `summaries/SavingsDai_call_resolution.spec`, the orchestrator's `maker_model.spec`, and `invariants.spec`.
- The spec adds no summaries of its own. The only extra instrumentation is a `CALL` opcode hook plus ghosts. They watch the two external calls `_burn` makes, `pot.exit(uint256)` (0x7f8661a1) and `daiJoin.exit(address,uint256)` (0xef693bed). The hook records the following as SavingsDai's storage holds them at that opcode:
  - `balanceOf[owner]`, `totalSupply` and `allowance[owner][caller]`;
  - `maxRedeem(owner)`, a call to the real view;
  - at `daiJoin.exit`, also `potPie[SavingsDai]`.

  The hook fires on the CALL instruction, so it shows exactly what an outside party reading SavingsDai would see at that moment. The rules also assert that each hook fired exactly once, so they cannot pass vacuously.

## Decisions per property
- **exit_to_vault_or_zero_receiver_destroys_value**: the rules assert that a successful withdraw or redeem has `receiver ∉ {0, SavingsDai}`. They are expected to fail as a finding.
  - The untagged `satisfy` witness `witnessSpenderRedeemsOwnerSharesIntoVault` shows the harm on a Maker state that satisfies the dss liveness facts, with DaiJoin live. An approved spender (not the owner) redeems the owner's positive shares for positive DAI into SavingsDai. The vault's DAI balance rises by that amount and `totalAssets` falls.
  - In round 1 this iteration added the liveness facts to the witness so the witness is realistic.
- **full_redeem_clears_position**: covered by two rules.
  - `fullRedeemClearsPosition` checks the success case: with the property's caller premise, a successful `redeem(balanceOf[o])` leaves 0.
  - `residualAfterMaxWithdrawIsClearedByRedeem` runs the two steps in sequence and asserts that the redeem does not revert and clears the balance.
  - The second rule requires `daiJoinLive`. This does not narrow the property: step 1 (`withdraw`) can only succeed if DaiJoin is live, because `DaiJoin.exit` requires it.
  - The Vat debt bound is re-stated between the two calls, because the model drops `debt` (A2).
- **exact_dai_to_receiver_param**: the receiver gets exactly `assets` (or the returned assets), and Dai supply rises by the same amount. Every other address `other` keeps its DAI. `other` ranges over everything else, including the sender, the owner and SavingsDai.
- **exits_survive_maker_shutdown**: formalized as written, with the premises Pot `dsr = ONE` and DaiJoin `live == 0`. The Vat's `live` flag is not modelled, because `Vat.move` does not read it (vat.sol). `Pot.drip`/`Pot.exit` do not read `Pot.live`.
  - The rules assert that each exit succeeds, pays `bal * chiNow / RAY`, and that the receiver gets the DAI.
  - Both rules are **expected to fail**, because the real dss `DaiJoin.exit` requires `live == 1` (see below).
  - Narrower companions `redeemAllSurvivesEndCage` / `withdrawMaxSurvivesEndCage` model the shutdown that `End.cage` actually performs. end.sol does not cage DaiJoin, so DaiJoin stays live. Both are VERIFIED.
  - `requireRpowOfOneIsOne`: the real rpow(ONE, n, ONE) is exactly ONE; the reasoning is in the spec comment. The constraint is needed because rpowG is uninterpreted (A1).
  - `potChi * RAY <= max_uint256`: overflow of `rmul(rpow, chi)` in drip is a numeric boundary according to the design doc's "Reverts and acceptable limits".
- **burn_settled_before_external_calls**: uses the CALL hook described above. At both calls, the balance, `maxRedeem`, `totalSupply` and allowance are already reduced. At `daiJoin.exit`, after `pot.exit` has returned, `totalSupply == pie`. The rules require the invariants `totalSupplyIsSumOfBalances` and `totalSupplyEqualsVaultPie`.
- **redeem_nonzero_shares_nonzero_assets**: under the premises `effectiveChi >= RAY` and `shares > 0`, a successful redeem returns at least `shares` and pays at least `shares` to the receiver.
- **exit_amounts_independent_of_caller**: the owner's call and the spender's call start from the same storage (`at init`) with the same environment apart from the sender. The rule checks:
  - the shares and assets returned;
  - the balance, supply, pie, PieTotal and Vat dai of an arbitrary address;
  - Dai balance and supply, chi and rho;
  - that no allowance other than `allowance[owner][spender]` differs, and that this one drops by exactly the shares unless it is infinite;
  - that the revert behaviour is the same whenever the spender's allowance covers the shares.

## Assumptions (requires that are not premises)
`requireExitLivenessFacts` is used only by the rules that assert success, plus the witness. Every require in it carries a reason string naming the dss code that makes it true:
- `depsDistinct()`: a deployment fact. **The constructor does NOT check it.**
- The invariants listed below.
- `msg.value == 0`, because the functions are non-payable.
- `now >= rho`, and `chi >= ONE` (chi never decreases).
- `Pie >= pie[SavingsDai]`.
- Pot solvency: `vat.dai(pot) >= Pie * chi`.
- The Vat debt bound on the three relevant `dai` balances.
- DaiJoin backing: `daiSupply * ONE <= vat.dai(daiJoin)`.
- `daiBal[receiver] <= daiSupply`.

## Model ledger (maker_model.spec, dss @ fa4f6630; owned by the orchestrator)
| External op | Seen as | Real preconditions/reverts kept | Left out |
|---|---|---|---|
| Pot.chi/rho/dsr | ghosts potChi/potRho/potDsr | n/a | — |
| Pot.drip (pot.sol) | CVL potDripCVL | `now >= rho`; checked mul/sub/add; Vat.suck add overflow | rpow overflow (A1, both sides equally); Vow sin/vice/debt (A2) |
| Pot.exit (pot.sol) | CVL potExitCVL | pie/Pie checked sub; Vat.move checked sub/add and `wish` | none on this path (no `live` check in real code) |
| Vat.move (vat.sol) | CVL vatMoveCVL | `wish(src, sender)`, checked sub/add | `live` is not read by real move, so nothing is left out |
| DaiJoin.exit (join.sol) | CVL daiJoinExitCVL | `require(live == 1, "DaiJoin/not-live")`; mul(ONE, wad) overflow; Vat.move; Dai.mint overflow | Dai.mint `auth` (A3: DaiJoin is a ward of Dai) |
| Dai balances/supply (dai.sol) | ghosts daiBal/daiSupply | mint checked add | no zero-address check exists in real mint (nothing left out) |

The success rules need the model to be **no more permissive** than Maker: every real revert is kept. The `exits_survive_maker_shutdown` failures come exactly from a kept real revert. The safety rules (exact DAI, independence, burn-settled) need it **no less permissive**: the model adds no success condition beyond real dss, apart from the documented A1–A4.

## Invariants relied on (invariants.spec)
- `totalSupplyIsSumOfBalances`, `totalSupplyEqualsVaultPie` and `vaultVatAuthorisationsPersist` are used by the liveness rules, the witness and the burn-settled rules.
- The invariants unit now reports all five invariants VERIFIED, so these rules are no longer conditional on its outcome.
- The round-2 final run used the current invariants.spec (19:58 UTC, declares `using VatHopeMock`; both confs list certora/mocks/VatHopeMock.sol) and the current maker_model.spec (19:57 UTC).
- No new invariant requests. No maker_model change requests.

## Parts
- p1: the receiver rules, the witness, fullRedeemClearsPosition, the exact-DAI rules, the burn-settled rules and redeemPaysAtLeast. It has 9 non-parametric rules.
- p2: the residual rule, the 4 shutdown rules and the 2 independence rules. It has 7 non-parametric rules.
- Both parts finish in about 1–2 minutes.

## Expected failures (CEX scenarios)
1. **withdrawReceiverNeverVaultOrZero / redeemReceiverNeverVaultOrZero**: a finding in SavingsDai.
   - **Cause:** `_burn` passes `receiver` to `daiJoin.exit` without checking it. deposit/mint and transfer do reject 0 and SavingsDai (design doc item 15), so the omission is asymmetric.
   - **Who acts:** any caller holding no role. It is either the owner, or a spender with an allowance (in the witness, the spender redeems the owner's shares).
   - **What the external contracts do:** they behave honestly as in dss. DaiJoin.exit mints the DAI to SavingsDai, or to address(0) (dss Dai.mint has no zero check).
   - **Result:** the owner's shares are burned. The DAI either sits in SavingsDai, where it is not counted in totalAssets and there is no sweep, or is minted to address(0). The value is permanently unreachable.
   - **Final-run CEXs (round 2):** `withdraw(0, address(0), 0x402)` and `redeem(12, SavingsDai, 0x4200)` both succeed (round 1: `withdraw(4, SavingsDai, 0x4200)`, `redeem(4, SavingsDai, 0x403)`).
   - **Severity (for the report):** low. An approved spender could already redirect the owner's DAI to itself, so the spender gains no new power. The realistic impact is that a user or integrator mistake is irreversible. The design doc's out-of-scope item on "DAI sent directly to the SavingsDai address outside a vault operation" does not cover this, because a vault operation sends this DAI.
2. **redeemAllSurvivesShutdown / withdrawMaxSurvivesShutdown**: these fail because the real Maker code fails, not because of a SavingsDai bug.
   - **Cause:** the property's premise "DaiJoin live == 0 while daiJoin.exit remains callable" contradicts dss join.sol, where `exit` starts with `require(live == 1, "DaiJoin/not-live")`. `_burn` always calls `daiJoin.exit`, even for 0.
   - **Effect:** once governance cages DaiJoin directly (`DaiJoin.cage`, which is auth-only), every withdraw and redeem reverts, and sDAI holders cannot exit through SavingsDai.
   - **Final-run CEXs (round 2):** `redeem(5, 0x401, 0x402)` and `withdraw(maxWithdraw = 0x279d346dea, 0x8200, 0x4300)` revert in daiJoinExitCVL with `DaiJoin/not-live`.
   - **Classification (for the report):** this is Maker / trusted-party (governance) behaviour, not a SavingsDai code bug. The property's premise contradicts dss join.sol. Only a governance `DaiJoin.cage` triggers it (End.cage does not cage DaiJoin). It is out of scope per the design doc ("availability of Maker's … DaiJoin", "liveness when an external dependency reverts").
   - **What still holds:** under `End.cage` alone, which leaves DaiJoin live, both exits succeed and pay full value (EndCage rules VERIFIED).

## Final status (round 2 final full run)
Round 2 re-ran both parts without changing any rule, because invariants.spec (and maker_model.spec) changed after the round-1 final run. Every verdict is the same as in round 1. Round-1 final run: 8bff609b… (p1) and d3dd2563… (p2). Round-1 run 1: a1e5fe15… and 3e5be304….

- p1 https://app.certora.com/orgs/certora/jobs/c948bbfb-ccd9-404d-b45b-70e44c34eff7/report
  - VERIFIED: fullRedeemClearsPosition, redeemBurnSettledBeforeExternalCalls, withdrawBurnSettledBeforeExternalCalls, redeemPaysAtLeastSharesWhenChiAtLeastRay, redeemSendsExactDaiToReceiver, withdrawSendsExactDaiToReceiver, witnessSpenderRedeemsOwnerSharesIntoVault (satisfy).
  - VIOLATED, expected (finding): withdrawReceiverNeverVaultOrZero, redeemReceiverNeverVaultOrZero.
- p2 https://app.certora.com/orgs/certora/jobs/4d2bb362-5f1d-484c-a356-dae32fcc8c93/report
  - VERIFIED: residualAfterMaxWithdrawIsClearedByRedeem, redeemAllSurvivesEndCage, withdrawMaxSurvivesEndCage, withdrawIndependentOfCaller, redeemIndependentOfCaller.
  - VIOLATED, expected (real dss DaiJoin.exit live check): redeemAllSurvivesShutdown, withdrawMaxSurvivesShutdown.
