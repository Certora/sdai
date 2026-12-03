# erc-4626-vault — generator commentary (rounds 1-2)

Spec: `certora/specs/erc-4626-vault.spec` (74 + 1 rules). Confs: `certora/confs/erc-4626-vault-p{1..4}.conf`
(base `SUsds.conf` + overlay; `parametric_contracts: [SUsds]`, `rule_sanity: basic`, `global_timeout: 1800`).

## Decisions

- **Imports**: the four standard imports plus `invariants.spec` (invariants unit). `SUsds_base_summaries.spec`
  is imported, so `upgradeToAndCall` is `HAVOC_ALL DELETE` and absent from every parametric rule; no rule of
  this unit needs to call it.
- **rpow**: the deterministic ghost `rpowG` (difficulty summaries). A preview and the drip inside the action in
  the same block read the same `rpowG(ssr, ts - rho)`, exactly as the pure real `_rpow`, which is what makes
  "previews match actions", "same-block commutation" and "split" rules exact. The summary never reverts; rules
  that claim a call does NOT revert state the arithmetic premise `dripFits(e)` explicitly (see below).
- **Helpers mirroring the code**: `effChi(e)` (SUsds.sol:218/226/335), `diffOf(e)` (SUsds.sol:220),
  `dripFits(e)` (rpowG*chi and totalSupply*chi_now fit in uint256 — every holder's shares*chi and the drip
  product are bounded by these), `vatJoinWontRevert(e)` (every success condition of `vat.suck`,
  `usdsJoin.exit` -> `vat.move`, `usds.mint` read from the real code; used ONLY as the property premise
  "the Vat and UsdsJoin do not revert").
- **envFacts(e)**: `block.timestamp >= rho` (rho is only written as block.timestamp; time is monotonic),
  `0 < block.timestamp <= max_uint64` (rho is stored as `uint64(block.timestamp)`; without the bound the
  prover truncates rho and a "same block" second call re-drips — seen in run 1 for the commute/split rules),
  `msg.sender != vault` (SUsds never calls its own external functions), `msg.value == 0` (non-payable).
- **Structural invariants** (requireInvariant, invariants.spec): `inv_uninitialized_or_rates_at_least_ray`,
  `ssr_never_below_ray`, `inv_no_shares_at_zero_or_vault`, `inv_uninitialized_vault_cannot_drip`,
  `inv_usds_supply_covers_balances`, `vault_usds_covers_all_shares`, `total_supply_equals_sum_of_balances`.
  Run 1 showed why they are needed: Usds/SUsds balance updates are `unchecked`, so without the supply/sum
  invariants the prover wraps balances (receiver/vault USDS at 2^256-x, owner balance > totalSupply).
  `solvency(a,b)` additionally states `balanceOf(a)(+balanceOf(b)) <= totalSupply`, a direct consequence of
  `total_supply_equals_sum_of_balances` (usum of all balances >= any finite subset).
- **initialized()** (`chi >= RAY`) is used only as a premise of liveness rules ("the owner can exit"): an
  uninitialized proxy cannot drip at all (`inv_uninitialized_vault_cannot_drip`), so no liveness is claimed
  there. "If it succeeds then ..." rules do not use it.

## Interpretations recorded

- `vault_usds_balance_exact_deltas`: deposit/mint/withdraw/redeem run drip first, so the vault's USDS changes
  by `assets` **plus drip's diff** (computed in CVL from the pre-state, exactly as SUsds.sol:220). With
  receiver == vault an exit leaves the USDS in the vault (that case is `exit_to_vault_receiver_safe`), so the
  "lowers by exactly a" clause is checked for receiver != vault, as the property's own "when it is not the vault"
  wording and `exit_to_vault_receiver_safe` indicate.
- `exit_burns_only_owner_shares`: chi and rho change too, but exactly as drip does (asserted:
  chi' == chi-as-of-now, rho' == now). All other SUsds state (other balances, other allowances, nonces, wards,
  ssr) and every USDS balance except receiver's and vault's is asserted unchanged.
- `entry_credits_only_receiver`: "never touch any allowance" = SUsds allowances (all unchanged); on USDS only
  msg.sender's allowance to the vault may change (consumed by `transferFrom`), asserted.
- `cross_path_equivalence`: "one rounding unit" = one share (share-side results differ by <= 1 share, asset-side
  by less than one share's worth, `(a - pulled)*RAY < chi`); vault-favouring direction asserted.
- `all_holders_exit_in_any_order`: an inductive step (`holderFullRedeemSucceeds`: any holder's full redeem
  succeeds from any state satisfying the invariants, and solvency holds after it) plus a concrete two-holder
  sequence at increasing timestamps ending with totalSupply == 0 (`twoHoldersExitInAnyOrder`; h1,h2 arbitrary,
  so both orders). "Non-negative USDS remainder" is a uint256, trivially true.
- `exit_not_blockable_by_third_party`: inductive one-step rule over every SUsds entry point (any sequence follows
  by repetition) + USDS donation rule + a dedicated rule for the attacker's withdraw. Untrusted = not a SUsds
  ward, holds no allowance from O, not a system contract. rely/deny/file are filtered (auth reverts for a
  non-ward; governance is excluded by the property), initialize filtered (initializer reverts on an
  initialized vault, premise). After the step, `vatJoinWontRevert` + `dripFits` are premises ("only a Vat or
  UsdsJoin failure may block it").
- `no_reentrancy_inconsistent_state`: (guideline 26, kind 1) the USDS token is the real Usds logic, linked; CALL
  and STATICCALL hooks show no call into the vault from any other contract during any entry point
  (`noCallbackIntoVault`, parametric), and at the vault's single USDS call the accumulator is final, entries have
  not yet credited shares, exits have already burned them (`vaultStateConsistentAtUsdsCall`; also proves the
  hook fires: exactly one vault->USDS call). Post-state solvency: `solvencyAfterEntryExit`.
- `donation_does_not_move_price`: views unchanged; every entry point that succeeded without the donation still
  succeeds and leaves identical vault storage. `permit` is filtered: its code reads no USDS state and the only
  difference between the two runs is the unresolved ERC-1271 staticcall, which the prover lets return
  independent values per call (run 1 counterexample).
- `share_recipient_validation_consistent`: "balanceOf[0] and balanceOf[proxy] stay 0 forever" by a parametric
  rule here (also invariants.spec:inv_no_shares_at_zero_or_vault).
- `max_withdraw_redeem_achievable`, `all_holders_exit_in_any_order`, `exit_not_blockable_by_third_party`:
  premise `dripFits` (drip/conversion products fit in uint256). Real `_rpow` and these products revert on
  overflow; these values require > 1.15e77 in totalSupply*chi, i.e. a USDS supply above ~1e50 USDS-wei*RAY.
  Recorded as an arithmetic premise of the claim.

## Summaries and soundness

- `_rpow => rpowG` (Phase 5, soundness in `summary-soundness` unit). Not further summarized here.
- No new summaries. Ghosts in this spec only record hook observations (`callbackIntoVault`, `vaultUsdsCalls`,
  values at the USDS call); not persistent.

## Model ledger

| External contract | What VERIFIED rules see | Preconditions / revert conditions | Source |
|---|---|---|---|
| Usds (`UsdsMock`) | real token logic (linked) | transfer/transferFrom: `to != 0 && to != token`, balance, allowance — all kept (`validUsdsRecipient` is a premise only where a rule claims success); mint: `auth`, `to` check, totalSupply overflow — kept, and only assumed in `vatJoinWontRevert` | usds/src/Usds.sol (mock == real for these functions, closure.json) |
| UsdsJoin (`UsdsJoinMock`) | real code (linked) | exit: vat.move wish (can[vault][join]), dai overflow, usds.mint conditions — kept; assumed only via `vatJoinWontRevert` in rules whose property says "Vat/UsdsJoin do not revert", and the hope/ward facts in the zero-yield premise | usds/src/UsdsJoin.sol |
| Vat (`VatMock`) | real code (linked) | suck: `auth`, sin/dai/vice/debt overflow — kept; assumed only via `vatJoinWontRevert`; in the zero-yield and vat-failure rules the ward status is left free (that is the property) | dss vat.sol (suck/move/hope) |
| Vow | plain address | — | — |
| ERC-1271 signer | unresolved staticcall (havoc of return data, view) | only in permit; permit filtered from donation rule (see above) | — |

Trust assumptions in the zero-yield premise: `vat.can(vault, usdsJoin) == 1` (granted in initialize,
SUsds.sol:127, only the vault could nope it and it never does) and `usds.wards(usdsJoin) == 1` (deployment fact,
needed for any exit). Neither is relaxed by the property.

## Expected failures (findings)

1. **`zeroYieldRedeemNotBlockedByVatAuth`, `zeroYieldWithdrawNotBlockedByVatAuth`** (property
   `zero_yield_exit_not_blocked_by_vat_auth`) — FINDING. CEX: initialized vault, block after rho, diff == 0
   (e.g. totalSupply == 0 or ssr == RAY), vault is NOT a Vat ward; holder (owner == msg.sender, no role)
   calls redeem/withdraw of its full balance; drip() calls `vat.suck(vow, vault, 0)` which reverts with
   `Vat/not-authorized` (dss vat.sol `suck` is `auth` regardless of rad). Real Vat code; it behaves as its
   source. Exits are blocked even when no yield is due.
2. **`redeemNotBlockedByVatFailure`, `withdrawNotBlockedByVatFailure`** (`exits_not_blocked_by_vat_failure`) —
   FINDING. Vault USDS covers the owner's assets at stored chi; owner exits; drip's `vat.suck` (removed ward /
   any Vat failure) or `usdsJoin.exit` (removed hope) reverts and the whole exit reverts: exits have no path
   that skips drip.
3. **`maxDepositIsAchievable`, `maxMintIsAchievable`** (`max_functions_reflect_reverts`) — FINDING.
   maxDeposit/maxMint return type(uint256).max (SUsds.sol:344-346, 362-364); deposit(max)/mint(max) always
   reverts on `assets * RAY` / `shares * chi` overflow (caller given enough USDS and approval, Vat/Join OK).
4. **`maxWithdrawZeroWhenWithdrawReverts`, `maxRedeemZeroWhenRedeemReverts`** (`max_functions_reflect_reverts`)
   — FINDING. Holder with balance > 0, vault solvent, vault not a Vat ward (no Vat caging needed): maxWithdraw/
   maxRedeem return > 0 but the exit reverts in `vat.suck` (auth). max* do not reflect the drip revert.

Who acts in all findings: an ordinary user (no SUsds role); the Vat/UsdsJoin act exactly as their real code
(suck is auth; move needs hope). The state "vault not a Vat ward" arises before the init spell relies the vault
or after governance denies it / during Vat shutdown arrangements.

## Part partition

- p1 (19): parametric rules (donationDoesNotChangeEntryPoints, exitNotBlockableByThirdParty, noCallbackIntoVault,
  vaultUsdsUnchangedByOtherEntryPoints, vaultNeverApprovesUsds, totalSupplyChangesOnlyViaEntryExit,
  noSharesAtZeroOrVault) + exitNotBlockableByDonation, donationDoesNotChangeViews, initialRateOneToOne,
  firstDepositorCannotInflate, invalidShareRecipientReverts, validShareRecipientIrrelevant, monotonic x4,
  referral x2.
- p2 (18, slow/nonlinear, no parametric): exitNotBlockableByThirdPartyWithdraw, conversionsEqualPreviews,
  totalAssetsEqualsConvertedSupply, holderFullRedeemSucceeds, twoHoldersExitInAnyOrder, solvencyAfterEntryExit,
  exitToVaultReceiverSafe, totalAssetsCoveredAfterDrip, split x4, cross-path x4, maxWithdrawAchievable,
  maxRedeemAchievable.
- p3 (18): zero-yield x2, vat-failure x2, max* x4, commute x3, dripFirst x2, vaultStateConsistentAtUsdsCall,
  vaultUsdsDelta x3, previewsUnchangedByDrip.
- p4 (20): allowance x2, exitChangesOnlyOwnerState, entryCreditsOnlyReceiver, rounding x4, zero/dust x4,
  previews x4, return values x4.

## Prover runs (round 1)

- run 1 (full): 4 jobs. Spurious failures from (a) uint64 truncation of rho at timestamps >= 2^64 in same-block
  rules, (b) unchecked balance wrap-around without the supply/sum invariants, (c) msg.sender == vault,
  (d) CVL division by zero in withdrawConsumesAllowance, (e) drip/conversion overflow in liveness rules,
  (f) permit's ERC-1271 havoc in the donation rule, (g) rely/deny/file always reverting for the untrusted caller
  (SANITY_FAILED) and a TIMEOUT for f = withdraw in exitNotBlockableByThirdParty. Fixed as recorded above.
- run 2 (full): all VERIFIED except the 8 expected findings, depositReturnEqualsEffect (missing envFacts), and
  exitNotBlockableByThirdPartyWithdraw TIMEOUT (1st).
- run 3 (filtered, 4 rules, `-splitParallel true`): exitNotBlockableByThirdPartyWithdraw VERIFIED.
- run 4 (FINAL full run): p2 (no parametric rule/invariant) runs with `-splitParallel true` for the nonlinear
  withdraw rule. Result: 67 rules VERIFIED, 8 VIOLATED as expected (findings above, each counterexample reverts in
  `VatMock.suck` or on the `type(uint256).max` overflow), no TIMEOUT/SANITY_FAILED/ERROR.
  - p1 https://app.certora.com/orgs/certora/jobs/26a3b926-57e5-440b-ad72-388ea5e43699/report
  - p2 https://app.certora.com/orgs/certora/jobs/0a63b966-0f0e-47f5-9205-7ed5bd668a57/report
  - p3 https://app.certora.com/orgs/certora/jobs/98ffaee9-de16-4f99-99ba-a84113e3fe5b/report
  - p4 https://app.certora.com/orgs/certora/jobs/c3e193f4-ef60-40c1-866b-c7ad5563d898/report
- invariants.spec used by run 4: sha256 e7ee3e42..., last modified 16:35 UTC (before the run). All 7 invariants this
  unit requires are VERIFIED in the invariants unit's run 4 on that same file version.

## Round 2 changes (judge round 1: required items 1-4, and an orchestrator decision on item 5)

1. **`dripFits`** has a new clause, `rpowG(ssr,dt)*RAY + RAY - 1 <= 2^256-1`. The derivation is written at the
   definition: with ssr >= RAY, every `xx+half` and `zx+half` intermediate of the real `_rpow` is at most
   R*RAY + RAY - 1. Under `dripFits`, the non-reverting rpowG summary is therefore exact.
2. **Strict companions without `dripFits`.** They keep only `rpowFits`, i.e. `_rpow`'s own overflow checks do not
   fire; that is the one thing the non-reverting summary cannot show.
   - `holderFullRedeemSucceedsStrict` (all_holders_exit_in_any_order)
   - `maxWithdrawAchievableStrict` and `maxRedeemAchievableStrict` (max_withdraw_redeem_achievable)

   They are expected to fail, a **low-severity FINDING**, and the run-5 counterexamples confirm the cause. drip's checked product
   `rpow*chi` (holder / maxRedeem CEX: chi ~ 1.16e50, rpow ~ RAY) or `totalSupply*nChi` (maxWithdraw CEX:
   totalSupply ~ 1.16e50, chi ~ RAY) overflows. drip then reverts, and so does every exit, permanently, because
   nothing lowers chi or totalSupply without an exit. It needs totalSupply*chi or rpow*chi > 2^256, i.e. vault
   liabilities above about 1.16e32 USDS (or an accumulator grown by a factor of about 1e23). The vault cannot
   get there economically, but nothing in the code prevents it. The three properties are marked
   `narrower` in property_rules.json, with the excluded range stated.
3. **Post-step `dripFits(eO)` removed** from both third-party rules. Only `vatJoinWontRevert(eO)` (the property's
   exception) remains. To keep the proof tractable, two lemmas are ASSERTED (not assumed) after the step:
   - the accumulator as of this block is unchanged by the step;
   - a step that left rho < now did not change totalSupply.

   An assert is checked; the final assert then uses them.
   exit_not_blockable_by_third_party is marked `narrower` (orchestrator): the rpowG summary never reverts, so an
   `_rpow` overflow revert of O's redeem after the step cannot be shown. O's success in S fixes the same
   rpowG(ssr, now - rho) value whenever rho is unchanged, so no real case is believed excluded.
4. **Donation entry-point rule.**
   - The permit filter is removed. The ERC-1271 staticcall is now the deterministic signer model
     `erc1271Model` (same model as share-token-erc-20-and-permit.spec: it may revert or return any word, is
     stateless, and is deterministic per signer/digest/signature; return-data length != 32 is not modelled).
     With it, permit is checked under a donation.
   - `depsNotAtPrecompile()` is required, with a reason: Vat, UsdsJoin and USDS are deployed contracts, never the
     ecrecover precompile.
   - The rule now also requires `solvency(sender)` and asserts `revertedWith == revertedWithout`.
5. **Referral event** (orchestrator decision): the event-emission clause of `referral_overloads_equivalent` is
   OUT OF SCOPE. The Phase 4 hard rules exclude event emission from formal properties. The rules prove the same
   revert behaviour, return value and complete storage for the two overloads.

Model ledger addition: the **ERC-1271 signer** is a hand model in every rule of this spec. The real operation is
an arbitrary contract's view function. Kept: it may revert, and it may return any word. Left out: return data of
length != 32 (it would be decoded as invalid), and state-dependent answers. The model is deterministic within one
rule, as a view function is in a fixed state; a USDS donation does not change the signer's state.

### Round 2: later changes (runs 7-10)
- Runs 7 and 8 timed out on two parametric instances: the withdraw instance of the donation entry-point rule once
  it carried the two-sided revert assert, and the redeem instance of exitNotBlockableByThirdParty. I reduced
  scope by splitting:
  - `donationDoesNotChangeEntryPoints` keeps the "succeeds ⇒ still succeeds, identical vault storage" part.
  - The new `donationDoesNotUnblockEntryPoints` (parametric, with solvency) holds the reverse direction,
    "reverts ⇒ still reverts". Together they give equal revert status.
  - The parametric third-party rule now filters redeem and withdraw. Each has a dedicated rule:
    `exitNotBlockableByThirdPartyRedeem` and `exitNotBlockableByThirdPartyWithdraw`, both in p5 with `-splitParallel`.
- **Closed as prover limitation (TIMEOUT):**
  - `exitNotBlockableByThirdPartyWithdraw`: runs 2, 5, 6, 9.
  - `exitNotBlockableByThirdPartyRedeem`: the redeem case timed out in runs 5, 7, 8 as a parametric instance
    and in run 9 as a dedicated rule.

  Both have narrower companions with the post-step `dripFits` premise: `exitNotBlockableByThirdPartyWithdrawBounded`
  (VERIFIED in runs 3, 4, 9) and `exitNotBlockableByThirdPartyRedeemBounded`. The attacker-redeem and
  attacker-withdraw cases of exit_not_blockable_by_third_party are therefore proven only under that arithmetic
  premise (see property_rules).
- **Part partition, final:**
  - p1: 8 parametric rules (both donation rules, exitNotBlockableByThirdParty, noCallbackIntoVault,
    vaultUsdsUnchangedByOtherEntryPoints, vaultNeverApprovesUsds, totalSupplyChangesOnlyViaEntryExit,
    noSharesAtZeroOrVault) and 12 others.
  - p2: liveness, solvency, split and cross-path rules, plus the 3 strict companions (`-splitParallel`).
  - p3: findings, commute, delta and preview-drip rules.
  - p4: accounting rules.
  - p5: the 4 third-party exit rules (`-splitParallel`).

### Final status, round 2
- **Final full run (run 10):** 5 parts, same spec. p5 ran all 4 third-party exit rules in one job and every one
  ended TIMEOUT. I then re-ran the two Bounded rules alone from the unchanged spec (run 11, one job); both are VERIFIED.
  - p1 https://app.certora.com/orgs/certora/jobs/89f7a74d-274f-4e74-9942-2fb579d8c00a/report
  - p2 https://app.certora.com/orgs/certora/jobs/aa71b856-9b1b-4d4b-bf51-5724ca95cae0/report
  - p3 https://app.certora.com/orgs/certora/jobs/c4ed3852-dcb3-49e8-b241-2ed64e0f48f5/report
  - p4 https://app.certora.com/orgs/certora/jobs/15010bf4-4129-4a7f-9386-fca8eb3540c1/report
  - p5 https://app.certora.com/orgs/certora/jobs/c262bc10-c1b2-45fb-ae16-93fc90e0bff8/report
  - p5b (run 11) https://app.certora.com/orgs/certora/jobs/33fc939e-b72a-4462-b529-c90e57bb0438/report
- **Expected failures:**
  - FINDING, 8 rules: zero-yield x2, vat-failure x2, max* x4. Each counterexample reverts in `VatMock.suck`
    (auth) or on the `type(uint256).max` overflow.
  - FINDING, low severity, 3 rules: `holderFullRedeemSucceedsStrict`, `maxRedeemAchievableStrict`,
    `maxWithdrawAchievableStrict`. Run-10 counterexamples: chi ~ 1.16e50-1.6e52 with rpow ~ RAY, or
    totalSupply ~ 1e27 with chi ~ 1.16e50. drip's checked `rpow*chi` / `totalSupply*nChi` product overflows,
    and every exit then reverts permanently.
  - PROVER LIMITATION, TIMEOUT, 2 rules: `exitNotBlockableByThirdPartyRedeem` and `exitNotBlockableByThirdPartyWithdraw`.
- **Invariants:** all 7 required invariants are VERIFIED in invariants run 4, on the same invariants.spec
  (sha256 e7ee3e42...) that runs 10 and 11 used.
