# Formal verification report: Savings USDS (`src/SUsds.sol:SUsds`)

Repository https://github.com/sky-ecosystem/sdai at commit `dfc7f41cb7599afcb0f0eb1ddaadbf9dd4015dce`. Certora Prover, CVL specs under `certora/specs/`.

## Focus

Per the request, the effort went to the logic that changed relative to SavingsDai (Certora/sdai 64bdcb2, verified separately): the in-contract rate accumulator (chi, rho, ssr) replacing the Pot; drip() with vat.suck charged to the vow and usdsJoin.exit; conversions and previews reading chi/rho/ssr from storage; wards/rely/deny/file('ssr') including the rho == block.timestamp precondition; the UUPS path (initialize, _authorizeUpgrade, _disableInitializers); EIP-1271 only for signers with code; and the uncached domain separator. ERC-20 logic unchanged from sDAI was covered only where it meets this logic; 12 generated properties about it were dropped as out of scope.

## Summary

- Properties: 74 verified, 16 violated (each tied to a finding below), 7 partially proven, 19 dropped as out of scope; none skipped.
- Rules: 233 GOOD (verified), 24 BAD (violated, all expected and explained by findings), 10 TIMEOUT (prover limitation, listed as coverage gaps), 0 ERROR, 0 sanity failures.
- No finding lets an unprivileged account take value from others. The unprivileged findings are a standard non-compliance (maxDeposit/maxMint) and informational rounding and edge cases. The findings that can freeze the vault all need a trusted party: Vat governance, or the vault's own wards.

## Findings

### Unprivileged

### F01: maxDeposit and maxMint return type(uint256).max, but deposit and mint of that amount always revert

- Severity: **low**; trust class: `unprivileged`
- What: maxDeposit (src/SUsds.sol:344) and maxMint (src/SUsds.sol:362) return type(uint256).max. deposit computes assets * RAY (src/SUsds.sol:353) and mint computes shares * chi (src/SUsds.sol:372) with checked arithmetic, so a call with the advertised maximum always overflows and reverts. ERC-4626 requires these functions not to return more than would be accepted. This behaviour is inherited unchanged from SavingsDai.
- Impact: An integrator that deposits or mints the advertised maximum gets a revert. No funds are at risk.
- Counterexample start: Any state: the counterexample needs no particular storage values.
  - Anyone calls maxDeposit(receiver) and gets type(uint256).max.
  - The same caller calls deposit(type(uint256).max, receiver); assets * RAY overflows and the call reverts. The same happens for maxMint/mint with shares * chi.
- Reachability: Holds in every state, including right after initialize.
- Not a model artefact: The revert is SUsds's own checked multiplication; no external contract is involved before it.
- Severity reasoning: Standard non-compliance that can break generic ERC-4626 integrations; it loses no funds. (impact low, likelihood medium)
- Evidence `max_functions_reflect_reverts`: Both rules are violated: depositing maxDeposit(receiver) and minting maxMint(receiver) revert. ([maxDepositIsAchievable](https://app.certora.com/orgs/certora/jobs/c4ed3852-dcb3-49e8-b241-2ed64e0f48f5/report), [maxMintIsAchievable](https://app.certora.com/orgs/certora/jobs/c4ed3852-dcb3-49e8-b241-2ed64e0f48f5/report))

### F02: A share transfer can raise the two parties' combined convertToAssets by 1 wei

- Severity: **informational**; trust class: `unprivileged`
- What: convertToAssets rounds down per account (src/SUsds.sol:341). Moving shares between two accounts changes how the remainders are rounded, so the sum of the two quotes can rise by 1 wei after transfer or transferFrom. The 1-wei bound stated by the property holds.
- Impact: Only quoted values change: consolidating shares in one account reduces the rounding loss, and no account can redeem more than its shares' exact value. No value is extracted from other holders.
- Counterexample start: Effective chi of 1.75 * RAY; account A holds 5 shares and account B holds 1 share. Their quotes are 8 + 1 = 9 wei.
  - A (no role) calls transfer(B, 5).
  - B now holds 6 shares and is quoted 10 wei; the combined quote rose from 9 to 10.
- Reachability: Any holder can do this in any initialized state; no role is needed.
- Not a model artefact: Only SUsds code runs (transfer and convertToAssets); no external contract is called. A separate check confirmed the arithmetic.
- Severity reasoning: Happens routinely but moves no value beyond the exact share value. (impact none, likelihood high)
- Evidence `transfer_preserves_aggregate_redeemable`: The never-increase clause is violated for both transfer and transferFrom; the 1-wei bound rules are verified. ([transfer_combined_assets_never_increase](https://app.certora.com/orgs/certora/jobs/751949b8-6785-4cc0-8f8c-fca244f503bc/report), [transferFrom_combined_assets_never_increase](https://app.certora.com/orgs/certora/jobs/751949b8-6785-4cc0-8f8c-fca244f503bc/report))

### F03: permit with the Vat, UsdsJoin or USDS address as owner static-calls that contract

- Severity: **informational**; trust class: `unprivileged`
- What: When ECDSA recovery fails and the owner has code, _isValidSignature static-calls isValidSignature on the owner (src/SUsds.sol:429-431). If the owner is the Vat, UsdsJoin or USDS address, permit therefore makes a call into a contract the vault depends on.
- Impact: None in practice: those contracts have no isValidSignature, so the call fails and permit reverts. Verified rules show this static call is permit's only contact with them, and that permit never drips or reads chi, rho or ssr.
- Counterexample start: Any state.
  - Anyone calls permit(owner = UsdsJoin address, spender, value, deadline, signature) with a signature that does not recover to the owner.
  - SUsds static-calls UsdsJoin.isValidSignature.
- Reachability: Any caller, any state.
- Not a model artefact: The call site is SUsds's own code; the counterexample only shows that the call is made.
- Severity reasoning: The strict wording of the property (no call to vault dependencies) is not met, but the call has no effect. (impact none, likelihood low)
- Evidence `permit_independent_of_vault_state`: Violated: permit with owner = UsdsJoin performs a static call into UsdsJoin. ([permit_makes_no_call_to_vault_dependencies](https://app.certora.com/orgs/certora/jobs/055b2c79-b6bf-44a5-a8b1-447a3a0a111e/report))

### F04: drip stores rho as uint64(block.timestamp) without a range check

- Severity: **informational**; trust class: `unprivileged`
- What: drip writes rho = uint64(block.timestamp) (src/SUsds.sol:224). For block.timestamp >= 2^64 the cast truncates silently, rho no longer equals the current time, and a second drip in the same block compounds again; the conversion views then disagree with drip.
- Impact: None before roughly the year 584 billion, when timestamps reach 2^64.
- Counterexample start: Initialized vault: chi = RAY + 1, ssr = RAY, rho = 1, block.timestamp = 2^65.
  - Any caller calls drip(); it does not revert and stores rho = 0.
- Reachability: Reachable only at timestamps of 2^64 or more.
- Not a model artefact: The truncation is in SUsds's own cast; external calls run the verification setup's Vat/UsdsJoin code, which matches the real contracts.
- Severity reasoning: Unreachable on any real timeline. (impact low, likelihood low)
- Evidence `chi_cast_lossless`: Violated: with block.timestamp = 2^65, drip stores rho = 0. ([drip_stored_rho_equals_timestamp](https://app.certora.com/orgs/certora/jobs/da67fe48-1427-4fcd-99bf-e4fd11c4218a/report))

## Findings that need a trusted party

### F05: Every drip calls vat.suck even when nothing is owed, so deposits, exits and file stop working whenever the vault is not a Vat ward

- Severity: **informational**; trust class: `trusted_party`; needs: Vat governance: the vault must not be a Vat ward (before the init spell runs vat.rely(sUsds), or after governance denies it), or UsdsJoin must lose its USDS ward status.
- What: When block.timestamp > rho, drip calls vat.suck(vow, address(this), diff * RAY) and usdsJoin.exit(address(this), diff) (src/SUsds.sol:221-222) even when diff == 0. vat.suck is auth in the real Vat. Every deposit, mint, withdraw and redeem calls drip first, so they all revert, and file('ssr') then reverts too because it requires rho == block.timestamp (src/SUsds.sol:206). maxWithdraw and maxRedeem still report positive values in that state.
- Impact: Holders cannot exit, even at ssr == RAY with nothing to mint, and the vault's wards cannot reset ssr until the Vat or USDS authorisation is restored or SUsds is upgraded. Funds stay in the vault. Without trusting Vat governance this would be medium.
- Counterexample start: Right after initialize: ssr = chi = RAY, totalSupply = 0, rho = 4, block.timestamp = 12, Vat.wards[vault] = 0 (the init spell has not run vat.rely).
  - Anyone calls drip(), or a holder calls redeem/withdraw; vat.suck(vow, vault, 0) reverts with Vat/not-authorized.
  - A ward calls file('ssr', RAY); it reverts with SUsds/chi-not-up-to-date.
- Reachability: This is the state between deployment (SUsdsDeploy) and the governance init spell, which runs vat.rely(sUsds) before drip and file (deploy/SUsdsInit.sol). It also arises if Vat governance later denies the vault.
- Not a model artefact: VatMock.suck has the same auth check as dss vat.sol suck, which also applies to a zero amount. The administration counterexample runs the real _rpow.
- Severity reasoning: Needs Vat governance to remove or not yet grant the vault's ward status; graded informational under that trust. (impact medium, likelihood low)
- Recommendation: Skip the vat.suck and usdsJoin.exit calls in drip when diff == 0, so a zero-yield drip does not depend on the Vat authorisation.
- Evidence `zero_yield_exit_not_blocked_by_vat_auth`: Violated: a full exit reverts in vat.suck(…, 0) when the vault is not a Vat ward. ([zeroYieldRedeemNotBlockedByVatAuth](https://app.certora.com/orgs/certora/jobs/c4ed3852-dcb3-49e8-b241-2ed64e0f48f5/report), [zeroYieldWithdrawNotBlockedByVatAuth](https://app.certora.com/orgs/certora/jobs/c4ed3852-dcb3-49e8-b241-2ed64e0f48f5/report))
- Evidence `exits_not_blocked_by_vat_failure`: Violated: an exit reverts whenever vat.suck reverts, because every exit drips first. ([redeemNotBlockedByVatFailure](https://app.certora.com/orgs/certora/jobs/c4ed3852-dcb3-49e8-b241-2ed64e0f48f5/report), [withdrawNotBlockedByVatFailure](https://app.certora.com/orgs/certora/jobs/c4ed3852-dcb3-49e8-b241-2ed64e0f48f5/report))
- Evidence `drip_failure_must_not_lock_rate_changes`: Violated with every arithmetic overflow excluded and the real _rpow: drip reverts in vat.suck, then file('ssr', RAY) reverts. ([ward_can_always_drip_then_file_without_overflow](https://app.certora.com/orgs/certora/jobs/7d70314c-eac5-41ad-8f2a-4e1ea77a9c59/report))
- Evidence `max_functions_reflect_reverts`: Violated: maxWithdraw/maxRedeem return a positive value while the exit reverts in vat.suck. ([maxWithdrawZeroWhenWithdrawReverts](https://app.certora.com/orgs/certora/jobs/c4ed3852-dcb3-49e8-b241-2ed64e0f48f5/report), [maxRedeemZeroWhenRedeemReverts](https://app.certora.com/orgs/certora/jobs/c4ed3852-dcb3-49e8-b241-2ed64e0f48f5/report))

### F06: file accepts any ssr >= RAY; a large ssr makes drip overflow and freezes every entry point permanently

- Severity: **informational**; trust class: `trusted_party`; needs: A ward (governance) must file a very large ssr, or let chi grow to around 1e50 through extreme rates.
- What: file('ssr', data) only checks data >= RAY (src/SUsds.sol:205). With a large ssr, _rpow overflows within seconds (src/SUsds.sol:160-182); with chi or totalSupply large enough, the checked products _rpow(...) * chi and totalSupply * nChi in drip overflow (src/SUsds.sol:218, 220). Once drip reverts, deposit, mint, withdraw and redeem revert, and file cannot lower ssr because it requires rho == block.timestamp. Only an upgrade recovers.
- Impact: All deposits and exits are frozen until an upgrade. The deployment spell bounds ssr to about 100% APY (deploy/SUsdsInit.sol), but later file calls are not bounded. Without trusting the wards this would be high.
- Counterexample start: Initialized vault; a ward files ssr = 0xc0…0 (reported by the prover as about 2.55e11 * RAY per second). Separately: chi ≈ 1.158e50 with ssr = RAY + 138050 and one second elapsed.
  - A ward calls file('ssr', 0xc0…0) after drip in the same block; it succeeds.
  - Six seconds later anyone calls drip(); the real _rpow overflows and drip reverts.
  - A ward calls file('ssr', RAY); it reverts with SUsds/chi-not-up-to-date. Every exit reverts in drip as well.
- Reachability: The ward's file call is the only step needed. The chi ≈ 1.158e50 state needs prior extreme rates (also set by a ward); the totalSupply route needs vault liabilities above about 1.16e32 USDS, which is not reachable economically. Not established by the run: how many seconds of a given rate reach the chi route from deployment.
- Not a model artefact: The ssr counterexample runs the real _rpow. In the chi counterexample the exponentiation value is pinned to the real value by the summary's checked facts (one second elapsed), and the overflow is SUsds's own checked multiplication. A separate check confirmed both.
- Severity reasoning: Requires a ward to set an extreme rate; graded informational under trust in the wards. (impact high, likelihood low)
- Recommendation: Bound ssr in file (as the init spell does), so an accepted rate always keeps drip computable over the operational horizon.
- Evidence `accepted_ssr_keeps_drip_live`: Violated on the real _rpow: an accepted ssr makes drip revert six seconds later. ([accepted_ssr_keeps_drip_live](https://app.certora.com/orgs/certora/jobs/7d70314c-eac5-41ad-8f2a-4e1ea77a9c59/report))
- Evidence `drip_failure_must_not_lock_rate_changes`: Violated: after drip overflows, file('ssr', RAY) reverts because rho is stale. ([ward_can_always_drip_then_file](https://app.certora.com/orgs/certora/jobs/f2986cb6-2f5a-4852-9578-669c45394106/report))
- Evidence `max_withdraw_redeem_achievable`: Violated without the arithmetic premise: drip's checked products overflow and the exit reverts. ([maxWithdrawAchievableStrict](https://app.certora.com/orgs/certora/jobs/aa71b856-9b1b-4d4b-bf51-5724ca95cae0/report), [maxRedeemAchievableStrict](https://app.certora.com/orgs/certora/jobs/aa71b856-9b1b-4d4b-bf51-5724ca95cae0/report))
- Evidence `all_holders_exit_in_any_order`: Violated without the arithmetic premise; this rule's own start state has chi above what drip can store, so the maxWithdraw/maxRedeem counterexamples are the reachable witnesses. ([holderFullRedeemSucceedsStrict](https://app.certora.com/orgs/certora/jobs/aa71b856-9b1b-4d4b-bf51-5724ca95cae0/report))

### F07: deny can remove the last ward

- Severity: **informational**; trust class: `trusted_party`; needs: The sole ward (governance) must call deny on itself or on the last remaining ward.
- What: deny (src/SUsds.sol:198-201) sets wards[usr] = 0 without checking that another ward remains.
- Impact: rely, file('ssr') and upgrades become impossible forever. Without trusting the wards this would be medium.
- Counterexample start: Exactly one ward.
  - The ward calls deny(itself); it succeeds and no ward is left.
- Reachability: After initialize the deployer is the only ward until it relies the owner and denies itself (SUsdsDeploy switchOwner).
- Not a model artefact: Only SUsds code runs.
- Severity reasoning: Standard Maker ward pattern; needs a governance mistake. (impact medium, likelihood low)
- Evidence `deny_cannot_remove_last_ward`: Violated: the only ward denies itself. ([deny_cannot_remove_last_ward](https://app.certora.com/orgs/certora/jobs/f2986cb6-2f5a-4852-9578-669c45394106/report))

### F08: Upgrades do not require chi to be current

- Severity: **informational**; trust class: `trusted_party`; needs: A ward must upgrade without calling drip() in the same transaction, to an implementation that changes how yield accrues.
- What: _authorizeUpgrade (src/SUsds.sol:132) only checks auth. Unlike file('ssr'), it does not require rho == block.timestamp, so an upgrade can run while rho < block.timestamp.
- Impact: If the new implementation changes the accrual formula, the period from rho to the upgrade is priced by the new logic. Whether that harms anyone depends on the new implementation.
- Counterexample start: Initialized vault with rho < block.timestamp.
  - A ward calls upgradeToAndCall(newImplementation, '') (or with data); it succeeds without bringing chi up to date.
- Reachability: Any time drip has not run in the current block.
- Not a model artefact: The success of the call is SUsds/OpenZeppelin code; the new implementation's proxiableUUID is modelled as returning any value, and the rule only needs it to return the ERC-1967 slot, as a real UUPS implementation does.
- Severity reasoning: Procedural: governance spells can drip first. (impact low, likelihood low)
- Recommendation: Call drip() in _authorizeUpgrade, or make the upgrade spell drip first.
- Evidence `upgrade_without_drip_retroactive_accrual`: Violated: a ward's upgrade succeeds while rho < block.timestamp. ([plain_upgrade_requires_current_accumulator](https://app.certora.com/orgs/certora/jobs/bca1958b-b046-44ae-a445-7830ae0f3aa1/report), [upgrade_with_call_requires_current_accumulator](https://app.certora.com/orgs/certora/jobs/bca1958b-b046-44ae-a445-7830ae0f3aa1/report))

### F09: upgradeToAndCall with call data accepts ETH and lets the delegated code rewrite the implementation slot

- Severity: **informational**; trust class: `trusted_party`; needs: A ward must call upgradeToAndCall with non-empty data, sending ETH or targeting code that changes the implementation slot.
- What: upgradeToAndCall is payable; with non-empty data, OpenZeppelin ERC1967Utils skips the non-payable check, so ETH can reach the proxy. The delegated call runs the new implementation's code on the proxy's storage, so it can change the implementation slot again, and getImplementation() then differs from the newImplementation argument.
- Impact: ETH sent with an upgrade has no use in SUsds; both effects are under ward control. OpenZeppelin behaviour.
- Counterexample start: Initialized proxy context.
  - A ward calls upgradeToAndCall(newImplementation, data) with msg.value = 1 wei; it succeeds and the proxy's ETH balance grows.
  - With data that delegates into code chaining a second upgrade, getImplementation() afterwards returns the second implementation.
- Reachability: Ward action only.
- Not a model artefact: The delegated code is unknown, so the prover treats it as arbitrary; that is exactly the behaviour of an arbitrary new implementation.
- Severity reasoning: Standard OpenZeppelin UUPS behaviour, ward-only. (impact none, likelihood low)
- Evidence `upgrade_without_call_rejects_eth`: Violated: the ETH balance grows on an upgrade with data. ([upgrade_with_call_eth_balance_never_grows](https://app.certora.com/orgs/certora/jobs/341d6cb1-6d9b-400c-a289-726022af4805/report))
- Evidence `getImplementation_matches_slot`: Violated: after an upgrade with data, getImplementation() differs from newImplementation. ([getImplementation_after_upgrade_with_call](https://app.certora.com/orgs/certora/jobs/bca1958b-b046-44ae-a445-7830ae0f3aa1/report))

### F10: Splitting one drip into two changes chi by more than a fixed number of wei at extreme rates

- Severity: **informational**; trust class: `trusted_party`; needs: A ward must file an extreme ssr (the counterexample uses 2^92, about 4.95 * RAY per second).
- What: _rpow rounds at every step and drip floors rpow * chi / RAY once per call (src/SUsds.sol:218), so chi after drips at t1 and t2 differs from chi after a single drip at t2. The difference grows with chi and ssr, so no constant number of wei bounds it. The minted USDS follows chi exactly (verified).
- Impact: Relative error around 1e-26 or less; economically negligible.
- Counterexample start: chi = RAY + 1, ssr = 2^92.
  - Anyone calls drip at t0 + 1 and again at t0 + 3, versus a single drip at t0 + 3; the two resulting chi values differ by 23 wei.
- Reachability: Needs a ward to file the extreme ssr; anyone can then call drip.
- Not a model artefact: Checked on the real _rpow (no summary).
- Severity reasoning: Negligible relative error at an extreme, governance-set rate. (impact none, likelihood low)
- Evidence `frequent_drip_compounding_drift_bounded`: Violated with the absolute reading: drift of 23 wei. ([split_drip_vs_single_drip_drift_bounded](https://app.certora.com/orgs/certora/jobs/f5aff208-23f6-459b-a601-ec425335744d/report))
- Evidence `holder_receives_accrued_yield_bounded`: The same drift is the gap between the holder's gain and exact compounding. ([split_drip_vs_single_drip_drift_bounded](https://app.certora.com/orgs/certora/jobs/f5aff208-23f6-459b-a601-ec425335744d/report))

### Self-harm

None.

## Results by section

### G01 Rate accumulator updates

drip compounds chi exactly over the elapsed time, sets rho to now, writes nothing else, and is the only writer of chi and rho besides initialize.

| Property | Sort | Status | Rules (outcome) |
|---|---|---|---|
| `drip_sets_chi_to_compounded_value` | safety_property | verified | [drip_compounds_chi_over_elapsed_time](https://app.certora.com/orgs/certora/jobs/da67fe48-1427-4fcd-99bf-e4fd11c4218a/report) GOOD<br>[drip_noop_when_rho_is_current](https://app.certora.com/orgs/certora/jobs/da67fe48-1427-4fcd-99bf-e4fd11c4218a/report) GOOD |
| `chi_cast_lossless` | safety_property | violated (findings F04) | [drip_stored_chi_equals_computed_nchi](https://app.certora.com/orgs/certora/jobs/da67fe48-1427-4fcd-99bf-e4fd11c4218a/report) GOOD<br>[drip_stored_rho_equals_timestamp](https://app.certora.com/orgs/certora/jobs/da67fe48-1427-4fcd-99bf-e4fd11c4218a/report) BAD |
| `drip_locality` | safety_property | verified | [drip_changes_only_chi_and_rho](https://app.certora.com/orgs/certora/jobs/da67fe48-1427-4fcd-99bf-e4fd11c4218a/report) GOOD |
| `drip_idempotent_within_block` | safety_property | partial — Proven assuming block.timestamp < 2^64; beyond that, the rho truncation breaks it. | [drip_second_call_in_same_block_changes_nothing](https://app.certora.com/orgs/certora/jobs/4e4af1cd-7325-494b-9346-a4a8cb289f61/report) GOOD |
| `only_drip_and_initialize_write_chi_rho` | safety_property | verified | [chi_rho_ssr_writers](https://app.certora.com/orgs/certora/jobs/4e4af1cd-7325-494b-9346-a4a8cb289f61/report) GOOD |
| `rho_never_in_future_and_monotonic` | invariant | verified | [initialize_sets_exact_state](https://app.certora.com/orgs/certora/jobs/bca1958b-b046-44ae-a445-7830ae0f3aa1/report) GOOD<br>[plain_upgrade_preserves_state](https://app.certora.com/orgs/certora/jobs/bca1958b-b046-44ae-a445-7830ae0f3aa1/report) GOOD<br>[rho_never_in_future_and_monotonic](https://app.certora.com/orgs/certora/jobs/341d6cb1-6d9b-400c-a289-726022af4805/report) GOOD |
| `chi_at_least_ray_and_non_decreasing` | invariant | verified | [chi_at_least_ray_and_non_decreasing](https://app.certora.com/orgs/certora/jobs/21f2d673-32bf-4846-8bd5-cf7349163704/report) GOOD<br>[chi_never_decreases](https://app.certora.com/orgs/certora/jobs/21f2d673-32bf-4846-8bd5-cf7349163704/report) GOOD |
| `accrual_before_share_changes` | safety_property | verified | [deposit_accrues_then_prices_at_current_chi](https://app.certora.com/orgs/certora/jobs/da67fe48-1427-4fcd-99bf-e4fd11c4218a/report) GOOD<br>[deposit_referral_accrues_then_prices_at_current_chi](https://app.certora.com/orgs/certora/jobs/da67fe48-1427-4fcd-99bf-e4fd11c4218a/report) GOOD<br>[mint_accrues_then_prices_at_current_chi](https://app.certora.com/orgs/certora/jobs/da67fe48-1427-4fcd-99bf-e4fd11c4218a/report) GOOD<br>[mint_referral_accrues_then_prices_at_current_chi](https://app.certora.com/orgs/certora/jobs/da67fe48-1427-4fcd-99bf-e4fd11c4218a/report) GOOD<br>[withdraw_accrues_then_prices_at_current_chi](https://app.certora.com/orgs/certora/jobs/da67fe48-1427-4fcd-99bf-e4fd11c4218a/report) GOOD<br>[redeem_accrues_then_pays_full_accrual](https://app.certora.com/orgs/certora/jobs/da67fe48-1427-4fcd-99bf-e4fd11c4218a/report) GOOD |
| `drip_permissionless_and_caller_independent` | safety_property | verified | [drip_succeeds_for_any_caller_when_setup_and_no_overflow](https://app.certora.com/orgs/certora/jobs/da67fe48-1427-4fcd-99bf-e4fd11c4218a/report) GOOD<br>[drip_effects_independent_of_caller](https://app.certora.com/orgs/certora/jobs/da67fe48-1427-4fcd-99bf-e4fd11c4218a/report) GOOD |

### G02 Funding the yield through the Vat and UsdsJoin

drip mints exactly the value increase of the outstanding shares, charges the same amount as sin to the vow, and cannot be steered or re-entered.

| Property | Sort | Status | Rules (outcome) |
|---|---|---|---|
| `drip_mints_exactly_share_value_increase` | safety_property | verified | [drip_mints_exactly_diff_to_vault](https://app.certora.com/orgs/certora/jobs/4e4af1cd-7325-494b-9346-a4a8cb289f61/report) GOOD |
| `drip_vat_accounting_balanced` | safety_property | verified | [vat_accounting_balanced](https://app.certora.com/orgs/certora/jobs/4e4af1cd-7325-494b-9346-a4a8cb289f61/report) GOOD |
| `drip_reverts_on_external_failure` | safety_property | verified | [drip_success_implies_vault_funded_and_vow_charged](https://app.certora.com/orgs/certora/jobs/4e4af1cd-7325-494b-9346-a4a8cb289f61/report) GOOD<br>[drip_reverts_when_suck_or_exit_fails](https://app.certora.com/orgs/certora/jobs/4e4af1cd-7325-494b-9346-a4a8cb289f61/report) GOOD |
| `vat_authority_not_steerable` | invariant | verified | [vat_calls_fixed_and_not_steerable](https://app.certora.com/orgs/certora/jobs/4e4af1cd-7325-494b-9346-a4a8cb289f61/report) GOOD |
| `drip_no_reentrant_double_mint` | safety_property | verified | [drip_no_callback_and_state_written_after_calls](https://app.certora.com/orgs/certora/jobs/4e4af1cd-7325-494b-9346-a4a8cb289f61/report) GOOD<br>[no_callback_into_vault_from_any_entry_point](https://app.certora.com/orgs/certora/jobs/4e4af1cd-7325-494b-9346-a4a8cb289f61/report) GOOD |
| `unit_rate_mints_nothing` | safety_property | verified | [unit_rate_drip_mints_nothing](https://app.certora.com/orgs/certora/jobs/f2986cb6-2f5a-4852-9578-669c45394106/report) GOOD<br>[unit_rate_no_party_creates_sin_or_usds](https://app.certora.com/orgs/certora/jobs/8c49d7c9-0144-4e5b-bf24-a4ac38ccd2aa/report) GOOD |

### G03 Compounding precision and monotonicity

How the exponentiation rounds: split drips versus one drip, growth over time and in ssr, and the facts the exponentiation summary relies on.

| Property | Sort | Status | Rules (outcome) |
|---|---|---|---|
| `frequent_drip_compounding_drift_bounded` | attack_vector | violated — Checked on the real exponentiation only for gaps up to 6 seconds (5 of 15 gap pairs timed out), with a relative bound of 10 wei per RAY of chi plus 3 wei per rounding step; the absolute reading fails (finding). (findings F10) | [split_drip_vs_single_drip_drift_bounded](https://app.certora.com/orgs/certora/jobs/f5aff208-23f6-459b-a601-ec425335744d/report) BAD<br>[chi_drift_in_ray_precision_1_1](https://app.certora.com/orgs/certora/jobs/f5aff208-23f6-459b-a601-ec425335744d/report) GOOD<br>[chi_drift_in_ray_precision_1_2](https://app.certora.com/orgs/certora/jobs/f5aff208-23f6-459b-a601-ec425335744d/report) GOOD<br>[chi_drift_in_ray_precision_2_1](https://app.certora.com/orgs/certora/jobs/f5aff208-23f6-459b-a601-ec425335744d/report) GOOD<br>[chi_drift_in_ray_precision_1_3](https://app.certora.com/orgs/certora/jobs/f5aff208-23f6-459b-a601-ec425335744d/report) GOOD<br>[chi_drift_in_ray_precision_2_2](https://app.certora.com/orgs/certora/jobs/f5aff208-23f6-459b-a601-ec425335744d/report) GOOD<br>[chi_drift_in_ray_precision_3_1](https://app.certora.com/orgs/certora/jobs/56cf7974-cc1b-4665-b68c-0ba2dd988a57/report) TIMEOUT<br>[chi_drift_in_ray_precision_1_4](https://app.certora.com/orgs/certora/jobs/f5aff208-23f6-459b-a601-ec425335744d/report) GOOD<br>[chi_drift_in_ray_precision_2_3](https://app.certora.com/orgs/certora/jobs/56cf7974-cc1b-4665-b68c-0ba2dd988a57/report) TIMEOUT<br>[chi_drift_in_ray_precision_3_2](https://app.certora.com/orgs/certora/jobs/56cf7974-cc1b-4665-b68c-0ba2dd988a57/report) TIMEOUT<br>[chi_drift_in_ray_precision_4_1](https://app.certora.com/orgs/certora/jobs/f5aff208-23f6-459b-a601-ec425335744d/report) GOOD<br>[chi_drift_in_ray_precision_1_5](https://app.certora.com/orgs/certora/jobs/56cf7974-cc1b-4665-b68c-0ba2dd988a57/report) TIMEOUT<br>[chi_drift_in_ray_precision_2_4](https://app.certora.com/orgs/certora/jobs/f5aff208-23f6-459b-a601-ec425335744d/report) GOOD<br>[chi_drift_in_ray_precision_3_3](https://app.certora.com/orgs/certora/jobs/56cf7974-cc1b-4665-b68c-0ba2dd988a57/report) TIMEOUT<br>[chi_drift_in_ray_precision_4_2](https://app.certora.com/orgs/certora/jobs/f5aff208-23f6-459b-a601-ec425335744d/report) GOOD<br>[chi_drift_in_ray_precision_5_1](https://app.certora.com/orgs/certora/jobs/f5aff208-23f6-459b-a601-ec425335744d/report) GOOD<br>[split_vs_single_drip_minted_telescopes](https://app.certora.com/orgs/certora/jobs/da67fe48-1427-4fcd-99bf-e4fd11c4218a/report) GOOD<br>[split_vs_single_drip_minted_bounded_by_chi_drift](https://app.certora.com/orgs/certora/jobs/da67fe48-1427-4fcd-99bf-e4fd11c4218a/report) GOOD |
| `holder_receives_accrued_yield_bounded` | safety_property | violated — Redeem pays at least floor(s * chi / RAY) for every elapsed time; the comparison with exact compounding is checked only for gaps up to 6 seconds, and the absolute bound fails (finding). Also assumes block.timestamp < 2^64. (findings F10) | [split_drip_vs_single_drip_drift_bounded](https://app.certora.com/orgs/certora/jobs/f5aff208-23f6-459b-a601-ec425335744d/report) BAD<br>[chi_drift_in_ray_precision_1_1](https://app.certora.com/orgs/certora/jobs/f5aff208-23f6-459b-a601-ec425335744d/report) GOOD<br>[chi_drift_in_ray_precision_1_2](https://app.certora.com/orgs/certora/jobs/f5aff208-23f6-459b-a601-ec425335744d/report) GOOD<br>[chi_drift_in_ray_precision_2_1](https://app.certora.com/orgs/certora/jobs/f5aff208-23f6-459b-a601-ec425335744d/report) GOOD<br>[chi_drift_in_ray_precision_1_3](https://app.certora.com/orgs/certora/jobs/f5aff208-23f6-459b-a601-ec425335744d/report) GOOD<br>[chi_drift_in_ray_precision_2_2](https://app.certora.com/orgs/certora/jobs/f5aff208-23f6-459b-a601-ec425335744d/report) GOOD<br>[chi_drift_in_ray_precision_3_1](https://app.certora.com/orgs/certora/jobs/56cf7974-cc1b-4665-b68c-0ba2dd988a57/report) TIMEOUT<br>[chi_drift_in_ray_precision_1_4](https://app.certora.com/orgs/certora/jobs/f5aff208-23f6-459b-a601-ec425335744d/report) GOOD<br>[chi_drift_in_ray_precision_2_3](https://app.certora.com/orgs/certora/jobs/56cf7974-cc1b-4665-b68c-0ba2dd988a57/report) TIMEOUT<br>[chi_drift_in_ray_precision_3_2](https://app.certora.com/orgs/certora/jobs/56cf7974-cc1b-4665-b68c-0ba2dd988a57/report) TIMEOUT<br>[chi_drift_in_ray_precision_4_1](https://app.certora.com/orgs/certora/jobs/f5aff208-23f6-459b-a601-ec425335744d/report) GOOD<br>[chi_drift_in_ray_precision_1_5](https://app.certora.com/orgs/certora/jobs/56cf7974-cc1b-4665-b68c-0ba2dd988a57/report) TIMEOUT<br>[chi_drift_in_ray_precision_2_4](https://app.certora.com/orgs/certora/jobs/f5aff208-23f6-459b-a601-ec425335744d/report) GOOD<br>[chi_drift_in_ray_precision_3_3](https://app.certora.com/orgs/certora/jobs/56cf7974-cc1b-4665-b68c-0ba2dd988a57/report) TIMEOUT<br>[chi_drift_in_ray_precision_4_2](https://app.certora.com/orgs/certora/jobs/f5aff208-23f6-459b-a601-ec425335744d/report) GOOD<br>[chi_drift_in_ray_precision_5_1](https://app.certora.com/orgs/certora/jobs/f5aff208-23f6-459b-a601-ec425335744d/report) GOOD<br>[holder_gain_tracks_accumulator_and_redeem_pays](https://app.certora.com/orgs/certora/jobs/da67fe48-1427-4fcd-99bf-e4fd11c4218a/report) GOOD |
| `views_simulated_chi_monotone_in_time` | safety_property | partial — Checked on the real exponentiation only for elapsed times below 16 seconds (loop bound). | [simulated_chi_monotone_in_time](https://app.certora.com/orgs/certora/jobs/f5aff208-23f6-459b-a601-ec425335744d/report) GOOD<br>[convertToAssets_monotone_in_time](https://app.certora.com/orgs/certora/jobs/f5aff208-23f6-459b-a601-ec425335744d/report) GOOD<br>[convertToShares_antitone_in_time](https://app.certora.com/orgs/certora/jobs/f5aff208-23f6-459b-a601-ec425335744d/report) GOOD |
| `chi_monotone_in_ssr` | safety_property | partial — Checked on the real exponentiation for elapsed times up to 7 seconds (chi) and 3 seconds (diff); longer ranges timed out. | [drip_chi_monotone_in_ssr_dt_1_1](https://app.certora.com/orgs/certora/jobs/f5aff208-23f6-459b-a601-ec425335744d/report) GOOD<br>[drip_diff_monotone_in_ssr_dt_1_1](https://app.certora.com/orgs/certora/jobs/f5aff208-23f6-459b-a601-ec425335744d/report) GOOD<br>[drip_chi_monotone_in_ssr_dt_2_3](https://app.certora.com/orgs/certora/jobs/f5aff208-23f6-459b-a601-ec425335744d/report) GOOD<br>[drip_diff_monotone_in_ssr_dt_2_3](https://app.certora.com/orgs/certora/jobs/f5aff208-23f6-459b-a601-ec425335744d/report) GOOD<br>[drip_chi_monotone_in_ssr_dt_4_7](https://app.certora.com/orgs/certora/jobs/f5aff208-23f6-459b-a601-ec425335744d/report) GOOD<br>[drip_diff_monotone_in_ssr_dt_4_7](https://app.certora.com/orgs/certora/jobs/56cf7974-cc1b-4665-b68c-0ba2dd988a57/report) TIMEOUT<br>[drip_chi_monotone_in_ssr_dt_8_15](https://app.certora.com/orgs/certora/jobs/56cf7974-cc1b-4665-b68c-0ba2dd988a57/report) TIMEOUT<br>[drip_diff_monotone_in_ssr_dt_8_15](https://app.certora.com/orgs/certora/jobs/56cf7974-cc1b-4665-b68c-0ba2dd988a57/report) TIMEOUT |
| `rpow_summary_is_sound` | safety_property | partial — rpow(x,0), rpow(x,1) and rpow(RAY,n) are proven for all inputs; x >= RAY => rpow(x,n) >= RAY is proven for n < 512 seconds and argued by hand induction beyond that. | [rpow_zero_exponent_is_ray](https://app.certora.com/orgs/certora/jobs/322a24b4-3233-4768-b721-24dbd21b6257/report) GOOD<br>[rpow_of_ray_is_ray](https://app.certora.com/orgs/certora/jobs/86b745b1-fb0a-4e14-aeab-31799a5f5f05/report) GOOD<br>[rpow_at_least_ray](https://app.certora.com/orgs/certora/jobs/47e74dd0-9787-4892-90b6-6cb5cd97db0a/report) GOOD<br>[rpow_one_is_identity](https://app.certora.com/orgs/certora/jobs/322a24b4-3233-4768-b721-24dbd21b6257/report) GOOD |

### G04 Solvency and supply accounting

The vault always holds at least the USDS value of all shares at the stored chi, and share supply and USDS balances change only through the intended flows.

| Property | Sort | Status | Rules (outcome) |
|---|---|---|---|
| `vault_usds_covers_all_shares` | invariant | verified | [vault_usds_covers_all_shares](https://app.certora.com/orgs/certora/jobs/34530539-e300-4613-b255-e878effc3bfa/report) GOOD<br>[vault_usds_plus_pending_drip_covers_assets](https://app.certora.com/orgs/certora/jobs/34530539-e300-4613-b255-e878effc3bfa/report) GOOD<br>[two_holders_claims_covered](https://app.certora.com/orgs/certora/jobs/34530539-e300-4613-b255-e878effc3bfa/report) GOOD |
| `total_supply_equals_sum_of_balances` | invariant | verified | [total_supply_equals_sum_of_balances](https://app.certora.com/orgs/certora/jobs/2d532024-ea57-4b1d-b562-c35668347ffd/report) GOOD |
| `inv_usds_supply_covers_balances` | invariant | verified | [inv_usds_supply_covers_balances](https://app.certora.com/orgs/certora/jobs/34530539-e300-4613-b255-e878effc3bfa/report) GOOD<br>[vault_usds_never_exceeds_usds_supply](https://app.certora.com/orgs/certora/jobs/34530539-e300-4613-b255-e878effc3bfa/report) GOOD |
| `inv_vault_never_approves_usds` | invariant | verified | [inv_vault_never_approves_usds](https://app.certora.com/orgs/certora/jobs/34530539-e300-4613-b255-e878effc3bfa/report) GOOD |
| `inv_no_shares_at_zero_or_vault` | invariant | verified | [inv_no_shares_at_zero_or_vault](https://app.certora.com/orgs/certora/jobs/21f2d673-32bf-4846-8bd5-cf7349163704/report) GOOD |
| `vault_usds_balance_exact_deltas` | safety_property | verified | [vaultUsdsDeltaOnEntry](https://app.certora.com/orgs/certora/jobs/c4ed3852-dcb3-49e8-b241-2ed64e0f48f5/report) GOOD<br>[vaultUsdsDeltaOnExit](https://app.certora.com/orgs/certora/jobs/c4ed3852-dcb3-49e8-b241-2ed64e0f48f5/report) GOOD<br>[vaultUsdsDeltaOnDrip](https://app.certora.com/orgs/certora/jobs/c4ed3852-dcb3-49e8-b241-2ed64e0f48f5/report) GOOD<br>[vaultUsdsUnchangedByOtherEntryPoints](https://app.certora.com/orgs/certora/jobs/89f7a74d-274f-4e74-9942-2fb579d8c00a/report) GOOD<br>[vaultNeverApprovesUsds](https://app.certora.com/orgs/certora/jobs/89f7a74d-274f-4e74-9942-2fb579d8c00a/report) GOOD |
| `supply_changes_only_via_vault_entry_exit` | safety_property | verified | [totalSupplyChangesOnlyViaEntryExit](https://app.certora.com/orgs/certora/jobs/89f7a74d-274f-4e74-9942-2fb579d8c00a/report) GOOD |
| `total_assets_definition` | safety_property | verified | [totalAssetsEqualsConvertedSupply](https://app.certora.com/orgs/certora/jobs/c4ed3852-dcb3-49e8-b241-2ed64e0f48f5/report) GOOD<br>[totalAssetsCoveredAfterDrip](https://app.certora.com/orgs/certora/jobs/aa71b856-9b1b-4d4b-bf51-5724ca95cae0/report) GOOD |
| `donation_does_not_move_price` | attack_vector | verified | [donationDoesNotChangeViews](https://app.certora.com/orgs/certora/jobs/89f7a74d-274f-4e74-9942-2fb579d8c00a/report) GOOD<br>[donationDoesNotChangeEntryPoints](https://app.certora.com/orgs/certora/jobs/89f7a74d-274f-4e74-9942-2fb579d8c00a/report) GOOD<br>[donationDoesNotUnblockEntryPoints](https://app.certora.com/orgs/certora/jobs/89f7a74d-274f-4e74-9942-2fb579d8c00a/report) GOOD |

### G05 Conversions and previews read chi from storage consistently

Views compute the current chi from chi, rho and ssr exactly as drip does, so previews equal actions and nothing changes when drip runs.

| Property | Sort | Status | Rules (outcome) |
|---|---|---|---|
| `views_match_post_drip_state_without_side_effects` | safety_property | partial — Proven assuming block.timestamp < 2^64; beyond that, the rho truncation breaks it. | [views_never_write_storage](https://app.certora.com/orgs/certora/jobs/4e4af1cd-7325-494b-9346-a4a8cb289f61/report) GOOD<br>[convertToAssets_same_before_and_after_drip](https://app.certora.com/orgs/certora/jobs/0de7ec29-dacb-431c-9996-0da03c930780/report) GOOD<br>[convertToShares_same_before_and_after_drip](https://app.certora.com/orgs/certora/jobs/0de7ec29-dacb-431c-9996-0da03c930780/report) GOOD<br>[totalAssets_same_before_and_after_drip](https://app.certora.com/orgs/certora/jobs/0de7ec29-dacb-431c-9996-0da03c930780/report) GOOD<br>[previewDeposit_same_before_and_after_drip](https://app.certora.com/orgs/certora/jobs/0de7ec29-dacb-431c-9996-0da03c930780/report) GOOD<br>[previewMint_same_before_and_after_drip](https://app.certora.com/orgs/certora/jobs/0de7ec29-dacb-431c-9996-0da03c930780/report) GOOD<br>[previewWithdraw_same_before_and_after_drip](https://app.certora.com/orgs/certora/jobs/0de7ec29-dacb-431c-9996-0da03c930780/report) GOOD<br>[previewRedeem_same_before_and_after_drip](https://app.certora.com/orgs/certora/jobs/0de7ec29-dacb-431c-9996-0da03c930780/report) GOOD<br>[maxWithdraw_same_before_and_after_drip](https://app.certora.com/orgs/certora/jobs/0de7ec29-dacb-431c-9996-0da03c930780/report) GOOD<br>[maxRedeem_same_before_and_after_drip](https://app.certora.com/orgs/certora/jobs/0de7ec29-dacb-431c-9996-0da03c930780/report) GOOD |
| `previews_match_actions` | safety_property | verified | [previewDepositMatchesDeposit](https://app.certora.com/orgs/certora/jobs/15010bf4-4129-4a7f-9386-fca8eb3540c1/report) GOOD<br>[previewMintMatchesMint](https://app.certora.com/orgs/certora/jobs/15010bf4-4129-4a7f-9386-fca8eb3540c1/report) GOOD<br>[previewWithdrawMatchesWithdraw](https://app.certora.com/orgs/certora/jobs/15010bf4-4129-4a7f-9386-fca8eb3540c1/report) GOOD<br>[previewRedeemMatchesRedeem](https://app.certora.com/orgs/certora/jobs/15010bf4-4129-4a7f-9386-fca8eb3540c1/report) GOOD<br>[previewsUnchangedByDrip](https://app.certora.com/orgs/certora/jobs/c4ed3852-dcb3-49e8-b241-2ed64e0f48f5/report) GOOD<br>[conversionsEqualPreviews](https://app.certora.com/orgs/certora/jobs/c4ed3852-dcb3-49e8-b241-2ed64e0f48f5/report) GOOD |
| `cross_path_equivalence` | safety_property | verified | [mintOfPreviewDepositPullsAtMostAssets](https://app.certora.com/orgs/certora/jobs/aa71b856-9b1b-4d4b-bf51-5724ca95cae0/report) GOOD<br>[depositOfPreviewMintMintsAtLeastShares](https://app.certora.com/orgs/certora/jobs/aa71b856-9b1b-4d4b-bf51-5724ca95cae0/report) GOOD<br>[redeemOfPreviewWithdrawSendsAtLeastAssets](https://app.certora.com/orgs/certora/jobs/aa71b856-9b1b-4d4b-bf51-5724ca95cae0/report) GOOD<br>[withdrawOfPreviewRedeemBurnsAtMostShares](https://app.certora.com/orgs/certora/jobs/aa71b856-9b1b-4d4b-bf51-5724ca95cae0/report) GOOD |
| `initial_exchange_rate_one_to_one` | safety_property | verified | [initialRateOneToOne](https://app.certora.com/orgs/certora/jobs/89f7a74d-274f-4e74-9942-2fb579d8c00a/report) GOOD<br>[firstDepositorCannotInflate](https://app.certora.com/orgs/certora/jobs/89f7a74d-274f-4e74-9942-2fb579d8c00a/report) GOOD |
| `pricing_monotonic_in_amount` | safety_property | verified | [redeemMonotonic](https://app.certora.com/orgs/certora/jobs/89f7a74d-274f-4e74-9942-2fb579d8c00a/report) GOOD<br>[depositMonotonic](https://app.certora.com/orgs/certora/jobs/89f7a74d-274f-4e74-9942-2fb579d8c00a/report) GOOD<br>[mintMonotonic](https://app.certora.com/orgs/certora/jobs/89f7a74d-274f-4e74-9942-2fb579d8c00a/report) GOOD<br>[withdrawMonotonic](https://app.certora.com/orgs/certora/jobs/89f7a74d-274f-4e74-9942-2fb579d8c00a/report) GOOD |

### G06 Rounding and round trips

Every conversion rounds in the vault's favour, splitting or reordering operations gains nothing, and dust operations move no value.

| Property | Sort | Status | Rules (outcome) |
|---|---|---|---|
| `entry_exit_rounding_favours_vault` | safety_property | verified | [depositRoundingFavoursVault](https://app.certora.com/orgs/certora/jobs/15010bf4-4129-4a7f-9386-fca8eb3540c1/report) GOOD<br>[mintRoundingFavoursVault](https://app.certora.com/orgs/certora/jobs/15010bf4-4129-4a7f-9386-fca8eb3540c1/report) GOOD<br>[withdrawRoundingFavoursVault](https://app.certora.com/orgs/certora/jobs/15010bf4-4129-4a7f-9386-fca8eb3540c1/report) GOOD<br>[redeemRoundingFavoursVault](https://app.certora.com/orgs/certora/jobs/15010bf4-4129-4a7f-9386-fca8eb3540c1/report) GOOD |
| `split_operations_no_gain` | safety_property | verified | [splitDepositNoGain](https://app.certora.com/orgs/certora/jobs/aa71b856-9b1b-4d4b-bf51-5724ca95cae0/report) GOOD<br>[splitRedeemNoGain](https://app.certora.com/orgs/certora/jobs/aa71b856-9b1b-4d4b-bf51-5724ca95cae0/report) GOOD<br>[splitMintNoCheaper](https://app.certora.com/orgs/certora/jobs/aa71b856-9b1b-4d4b-bf51-5724ca95cae0/report) GOOD<br>[splitWithdrawNoCheaper](https://app.certora.com/orgs/certora/jobs/aa71b856-9b1b-4d4b-bf51-5724ca95cae0/report) GOOD |
| `same_block_round_trip_not_profitable` | safety_property | verified | [same_block_step_never_increases_caller_value](https://app.certora.com/orgs/certora/jobs/8c49d7c9-0144-4e5b-bf24-a4ac38ccd2aa/report) GOOD<br>[deposit_drip_file_redeem_same_block](https://app.certora.com/orgs/certora/jobs/8c49d7c9-0144-4e5b-bf24-a4ac38ccd2aa/report) GOOD<br>[mint_drip_file_withdraw_same_block](https://app.certora.com/orgs/certora/jobs/8c49d7c9-0144-4e5b-bf24-a4ac38ccd2aa/report) GOOD |
| `zero_and_dust_ops_harmless` | safety_property | verified | [noSharesForZeroAssets](https://app.certora.com/orgs/certora/jobs/15010bf4-4129-4a7f-9386-fca8eb3540c1/report) GOOD<br>[noAssetsForZeroShares](https://app.certora.com/orgs/certora/jobs/15010bf4-4129-4a7f-9386-fca8eb3540c1/report) GOOD<br>[zeroOpsMoveNoValue](https://app.certora.com/orgs/certora/jobs/15010bf4-4129-4a7f-9386-fca8eb3540c1/report) GOOD<br>[dustDepositOnlyCallerLoses](https://app.certora.com/orgs/certora/jobs/15010bf4-4129-4a7f-9386-fca8eb3540c1/report) GOOD |
| `same_block_entries_commute` | safety_property | verified | [depositsCommute](https://app.certora.com/orgs/certora/jobs/c4ed3852-dcb3-49e8-b241-2ed64e0f48f5/report) GOOD<br>[redeemsCommute](https://app.certora.com/orgs/certora/jobs/c4ed3852-dcb3-49e8-b241-2ed64e0f48f5/report) GOOD<br>[depositAndRedeemCommute](https://app.certora.com/orgs/certora/jobs/c4ed3852-dcb3-49e8-b241-2ed64e0f48f5/report) GOOD<br>[dripFirstDoesNotChangeDeposit](https://app.certora.com/orgs/certora/jobs/c4ed3852-dcb3-49e8-b241-2ed64e0f48f5/report) GOOD<br>[dripFirstDoesNotChangeRedeem](https://app.certora.com/orgs/certora/jobs/c4ed3852-dcb3-49e8-b241-2ed64e0f48f5/report) GOOD |
| `transfer_preserves_aggregate_redeemable` | safety_property | violated (findings F02) | [transfer_moves_max_redeem_exactly](https://app.certora.com/orgs/certora/jobs/751949b8-6785-4cc0-8f8c-fca244f503bc/report) GOOD<br>[transferFrom_moves_max_redeem_exactly](https://app.certora.com/orgs/certora/jobs/751949b8-6785-4cc0-8f8c-fca244f503bc/report) GOOD<br>[transfer_keeps_third_party_max_withdraw](https://app.certora.com/orgs/certora/jobs/751949b8-6785-4cc0-8f8c-fca244f503bc/report) GOOD<br>[transferFrom_keeps_third_party_max_withdraw](https://app.certora.com/orgs/certora/jobs/751949b8-6785-4cc0-8f8c-fca244f503bc/report) GOOD<br>[transfer_combined_assets_within_one_wei](https://app.certora.com/orgs/certora/jobs/751949b8-6785-4cc0-8f8c-fca244f503bc/report) GOOD<br>[transferFrom_combined_assets_within_one_wei](https://app.certora.com/orgs/certora/jobs/751949b8-6785-4cc0-8f8c-fca244f503bc/report) GOOD<br>[transfer_combined_assets_never_increase](https://app.certora.com/orgs/certora/jobs/751949b8-6785-4cc0-8f8c-fca244f503bc/report) BAD<br>[transferFrom_combined_assets_never_increase](https://app.certora.com/orgs/certora/jobs/751949b8-6785-4cc0-8f8c-fca244f503bc/report) BAD |

### G07 Exit and drip liveness

Holders can always exit and governance can always reset the rate, as long as drip can run.

| Property | Sort | Status | Rules (outcome) |
|---|---|---|---|
| `all_holders_exit_in_any_order` | safety_property | violated — Proven when drip's arithmetic fits in 256 bits (totalSupply * chi, _rpow and its intermediates); beyond that range exits revert (finding). (findings F06) | [holderFullRedeemSucceeds](https://app.certora.com/orgs/certora/jobs/aa71b856-9b1b-4d4b-bf51-5724ca95cae0/report) GOOD<br>[holderFullRedeemSucceedsStrict](https://app.certora.com/orgs/certora/jobs/aa71b856-9b1b-4d4b-bf51-5724ca95cae0/report) BAD<br>[twoHoldersExitInAnyOrder](https://app.certora.com/orgs/certora/jobs/aa71b856-9b1b-4d4b-bf51-5724ca95cae0/report) GOOD |
| `max_withdraw_redeem_achievable` | safety_property | violated — Proven when drip's arithmetic fits in 256 bits; beyond that range exits revert (finding). (findings F06) | [maxWithdrawAchievable](https://app.certora.com/orgs/certora/jobs/aa71b856-9b1b-4d4b-bf51-5724ca95cae0/report) GOOD<br>[maxWithdrawAchievableStrict](https://app.certora.com/orgs/certora/jobs/aa71b856-9b1b-4d4b-bf51-5724ca95cae0/report) BAD<br>[maxRedeemAchievable](https://app.certora.com/orgs/certora/jobs/aa71b856-9b1b-4d4b-bf51-5724ca95cae0/report) GOOD<br>[maxRedeemAchievableStrict](https://app.certora.com/orgs/certora/jobs/aa71b856-9b1b-4d4b-bf51-5724ca95cae0/report) BAD |
| `exit_not_blockable_by_third_party` | safety_property | partial — Proven for every untrusted action except another holder's redeem or withdraw, which is proven only while drip's arithmetic fits in 256 bits; the unrestricted check of those two cases timed out. | [exitNotBlockableByThirdParty](https://app.certora.com/orgs/certora/jobs/89f7a74d-274f-4e74-9942-2fb579d8c00a/report) GOOD<br>[exitNotBlockableByThirdPartyWithdraw](https://app.certora.com/orgs/certora/jobs/c262bc10-c1b2-45fb-ae16-93fc90e0bff8/report) TIMEOUT<br>[exitNotBlockableByThirdPartyRedeem](https://app.certora.com/orgs/certora/jobs/c262bc10-c1b2-45fb-ae16-93fc90e0bff8/report) TIMEOUT<br>[exitNotBlockableByThirdPartyWithdrawBounded](https://app.certora.com/orgs/certora/jobs/33fc939e-b72a-4462-b529-c90e57bb0438/report) GOOD<br>[exitNotBlockableByThirdPartyRedeemBounded](https://app.certora.com/orgs/certora/jobs/33fc939e-b72a-4462-b529-c90e57bb0438/report) GOOD<br>[exitNotBlockableByDonation](https://app.certora.com/orgs/certora/jobs/89f7a74d-274f-4e74-9942-2fb579d8c00a/report) GOOD |
| `exits_not_blocked_by_vat_failure` | attack_vector | violated (findings F05) | [redeemNotBlockedByVatFailure](https://app.certora.com/orgs/certora/jobs/c4ed3852-dcb3-49e8-b241-2ed64e0f48f5/report) BAD<br>[withdrawNotBlockedByVatFailure](https://app.certora.com/orgs/certora/jobs/c4ed3852-dcb3-49e8-b241-2ed64e0f48f5/report) BAD |
| `zero_yield_exit_not_blocked_by_vat_auth` | safety_property | violated (findings F05) | [zeroYieldRedeemNotBlockedByVatAuth](https://app.certora.com/orgs/certora/jobs/c4ed3852-dcb3-49e8-b241-2ed64e0f48f5/report) BAD<br>[zeroYieldWithdrawNotBlockedByVatAuth](https://app.certora.com/orgs/certora/jobs/c4ed3852-dcb3-49e8-b241-2ed64e0f48f5/report) BAD |
| `max_functions_reflect_reverts` | attack_vector | violated (findings F01, F05) | [maxDepositIsAchievable](https://app.certora.com/orgs/certora/jobs/c4ed3852-dcb3-49e8-b241-2ed64e0f48f5/report) BAD<br>[maxMintIsAchievable](https://app.certora.com/orgs/certora/jobs/c4ed3852-dcb3-49e8-b241-2ed64e0f48f5/report) BAD<br>[maxWithdrawZeroWhenWithdrawReverts](https://app.certora.com/orgs/certora/jobs/c4ed3852-dcb3-49e8-b241-2ed64e0f48f5/report) BAD<br>[maxRedeemZeroWhenRedeemReverts](https://app.certora.com/orgs/certora/jobs/c4ed3852-dcb3-49e8-b241-2ed64e0f48f5/report) BAD |
| `drip_failure_must_not_lock_rate_changes` | attack_vector | violated (findings F05, F06) | [ward_can_always_drip_then_file_without_overflow](https://app.certora.com/orgs/certora/jobs/7d70314c-eac5-41ad-8f2a-4e1ea77a9c59/report) BAD<br>[ward_can_always_drip_then_file](https://app.certora.com/orgs/certora/jobs/f2986cb6-2f5a-4852-9578-669c45394106/report) BAD |
| `accepted_ssr_keeps_drip_live` | safety_property | violated (findings F06) | [accepted_ssr_keeps_drip_live](https://app.certora.com/orgs/certora/jobs/7d70314c-eac5-41ad-8f2a-4e1ea77a9c59/report) BAD |

### G08 Entry and exit effects and authorisation

deposit, mint, withdraw and redeem touch only the intended balances and allowances, return their real effect, and validate recipients.

| Property | Sort | Status | Rules (outcome) |
|---|---|---|---|
| `non_owner_exit_consumes_allowance` | safety_property | verified | [withdrawConsumesAllowance](https://app.certora.com/orgs/certora/jobs/15010bf4-4129-4a7f-9386-fca8eb3540c1/report) GOOD<br>[redeemConsumesAllowance](https://app.certora.com/orgs/certora/jobs/15010bf4-4129-4a7f-9386-fca8eb3540c1/report) GOOD |
| `exit_burns_only_owner_shares` | safety_property | verified | [exitChangesOnlyOwnerState](https://app.certora.com/orgs/certora/jobs/15010bf4-4129-4a7f-9386-fca8eb3540c1/report) GOOD |
| `entry_credits_only_receiver` | safety_property | verified | [entryCreditsOnlyReceiver](https://app.certora.com/orgs/certora/jobs/15010bf4-4129-4a7f-9386-fca8eb3540c1/report) GOOD |
| `return_values_equal_effects` | safety_property | verified | [depositReturnEqualsEffect](https://app.certora.com/orgs/certora/jobs/15010bf4-4129-4a7f-9386-fca8eb3540c1/report) GOOD<br>[mintReturnEqualsEffect](https://app.certora.com/orgs/certora/jobs/15010bf4-4129-4a7f-9386-fca8eb3540c1/report) GOOD<br>[withdrawReturnEqualsEffect](https://app.certora.com/orgs/certora/jobs/15010bf4-4129-4a7f-9386-fca8eb3540c1/report) GOOD<br>[redeemReturnEqualsEffect](https://app.certora.com/orgs/certora/jobs/15010bf4-4129-4a7f-9386-fca8eb3540c1/report) GOOD |
| `share_recipient_validation_consistent` | safety_property | verified | [invalidShareRecipientReverts](https://app.certora.com/orgs/certora/jobs/89f7a74d-274f-4e74-9942-2fb579d8c00a/report) GOOD<br>[validShareRecipientIrrelevant](https://app.certora.com/orgs/certora/jobs/89f7a74d-274f-4e74-9942-2fb579d8c00a/report) GOOD<br>[noSharesAtZeroOrVault](https://app.certora.com/orgs/certora/jobs/89f7a74d-274f-4e74-9942-2fb579d8c00a/report) GOOD |
| `referral_overloads_equivalent` | safety_property | partial — Equivalence of state changes and return values is proven; the Referral event clause is out of scope because event emission is not formally checked. | [depositReferralEquivalent](https://app.certora.com/orgs/certora/jobs/89f7a74d-274f-4e74-9942-2fb579d8c00a/report) GOOD<br>[mintReferralEquivalent](https://app.certora.com/orgs/certora/jobs/89f7a74d-274f-4e74-9942-2fb579d8c00a/report) GOOD |
| `exit_to_vault_receiver_safe` | safety_property | verified | [exitToVaultReceiverSafe](https://app.certora.com/orgs/certora/jobs/aa71b856-9b1b-4d4b-bf51-5724ca95cae0/report) GOOD |
| `no_reentrancy_inconsistent_state` | safety_property | verified | [noCallbackIntoVault](https://app.certora.com/orgs/certora/jobs/89f7a74d-274f-4e74-9942-2fb579d8c00a/report) GOOD<br>[vaultStateConsistentAtUsdsCall](https://app.certora.com/orgs/certora/jobs/c4ed3852-dcb3-49e8-b241-2ed64e0f48f5/report) GOOD<br>[solvencyAfterEntryExit](https://app.certora.com/orgs/certora/jobs/aa71b856-9b1b-4d4b-bf51-5724ca95cae0/report) GOOD |
| `balance_decrease_authorization` | invariant | verified | [balance_decrease_authorization](https://app.certora.com/orgs/certora/jobs/751949b8-6785-4cc0-8f8c-fca244f503bc/report) GOOD |
| `allowance_change_authorization` | invariant | verified | [permit_vrs_succeeds_only_with_valid_signature](https://app.certora.com/orgs/certora/jobs/055b2c79-b6bf-44a5-a8b1-447a3a0a111e/report) GOOD<br>[permit_bytes65_succeeds_only_with_valid_signature](https://app.certora.com/orgs/certora/jobs/055b2c79-b6bf-44a5-a8b1-447a3a0a111e/report) GOOD<br>[permit_bytes_non65_succeeds_only_via_erc1271](https://app.certora.com/orgs/certora/jobs/055b2c79-b6bf-44a5-a8b1-447a3a0a111e/report) GOOD<br>[permit_vrs_sets_exact_allowance_only](https://app.certora.com/orgs/certora/jobs/d988174b-2e44-4bce-9f49-e9c51085b13a/report) GOOD<br>[permit_bytes_sets_exact_allowance_only](https://app.certora.com/orgs/certora/jobs/d988174b-2e44-4bce-9f49-e9c51085b13a/report) GOOD<br>[allowance_change_authorization_non_permit](https://app.certora.com/orgs/certora/jobs/751949b8-6785-4cc0-8f8c-fca244f503bc/report) GOOD |
| `erc20_mutations_leave_vault_state_and_yield_untouched` | safety_property | verified | [erc20_mutations_leave_vault_state_untouched](https://app.certora.com/orgs/certora/jobs/751949b8-6785-4cc0-8f8c-fca244f503bc/report) GOOD<br>[erc20_mutations_leave_conversion_views_unchanged](https://app.certora.com/orgs/certora/jobs/751949b8-6785-4cc0-8f8c-fca244f503bc/report) GOOD<br>[erc20_mutation_does_not_change_next_drip](https://app.certora.com/orgs/certora/jobs/751949b8-6785-4cc0-8f8c-fca244f503bc/report) GOOD |

### G09 Rate administration (file)

file('ssr') only accepts a rate of at least RAY when chi is current, sets exactly ssr, and never reprices past time.

| Property | Sort | Status | Rules (outcome) |
|---|---|---|---|
| `file_ssr_requires_fresh_chi` | safety_property | verified | [file_ssr_reverts_when_chi_stale](https://app.certora.com/orgs/certora/jobs/f2986cb6-2f5a-4852-9578-669c45394106/report) GOOD |
| `file_sets_exactly_ssr` | safety_property | verified | [file_sets_exactly_ssr](https://app.certora.com/orgs/certora/jobs/f2986cb6-2f5a-4852-9578-669c45394106/report) GOOD<br>[file_repeat_idempotent_and_replaces](https://app.certora.com/orgs/certora/jobs/f2986cb6-2f5a-4852-9578-669c45394106/report) GOOD |
| `file_succeeds_when_preconditions_hold` | safety_property | verified | [file_succeeds_when_preconditions_hold](https://app.certora.com/orgs/certora/jobs/f2986cb6-2f5a-4852-9578-669c45394106/report) GOOD |
| `file_unknown_param_reverts` | safety_property | verified | [file_unknown_param_reverts](https://app.certora.com/orgs/certora/jobs/f2986cb6-2f5a-4852-9578-669c45394106/report) GOOD |
| `rate_change_not_retroactive` | safety_property | verified | [file_does_not_change_current_values](https://app.certora.com/orgs/certora/jobs/8c49d7c9-0144-4e5b-bf24-a4ac38ccd2aa/report) GOOD<br>[rate_applies_only_after_change](https://app.certora.com/orgs/certora/jobs/8c49d7c9-0144-4e5b-bf24-a4ac38ccd2aa/report) GOOD |
| `ssr_never_below_ray` | invariant | verified | [ssr_never_below_ray](https://app.certora.com/orgs/certora/jobs/21f2d673-32bf-4846-8bd5-cf7349163704/report) GOOD<br>[file_reverts_for_ssr_below_ray](https://app.certora.com/orgs/certora/jobs/21f2d673-32bf-4846-8bd5-cf7349163704/report) GOOD<br>[ssr_changes_only_via_initialize_or_ward_file](https://app.certora.com/orgs/certora/jobs/21f2d673-32bf-4846-8bd5-cf7349163704/report) GOOD<br>[file_sets_ssr_to_data](https://app.certora.com/orgs/certora/jobs/21f2d673-32bf-4846-8bd5-cf7349163704/report) GOOD |
| `file_reachable_after_any_dripping_entrypoint` | safety_property | verified | [dripping_entrypoints_leave_file_reachable](https://app.certora.com/orgs/certora/jobs/cf914871-6f82-420a-b2f5-dc6f00b019cb/report) GOOD<br>[chi_update_sets_rho_to_now](https://app.certora.com/orgs/certora/jobs/cf914871-6f82-420a-b2f5-dc6f00b019cb/report) GOOD |

### G10 Wards

Only wards administer the vault, rely and deny are exact, and admin calls cannot move user funds.

| Property | Sort | Status | Rules (outcome) |
|---|---|---|---|
| `admin_functions_require_ward` | safety_property | verified | [non_ward_upgrade_reverts](https://app.certora.com/orgs/certora/jobs/1f87680d-2435-4d9b-aa9a-afbb8802757c/report) GOOD<br>[denied_account_locked_out_until_rely](https://app.certora.com/orgs/certora/jobs/1f87680d-2435-4d9b-aa9a-afbb8802757c/report) GOOD<br>[initialize_reverts_once_a_ward_exists](https://app.certora.com/orgs/certora/jobs/1f87680d-2435-4d9b-aa9a-afbb8802757c/report) GOOD<br>[admin_calls_by_non_ward_revert](https://app.certora.com/orgs/certora/jobs/cf914871-6f82-420a-b2f5-dc6f00b019cb/report) GOOD |
| `wards_change_only_via_rely_deny_initialize` | invariant | verified | [wards_zero_or_one](https://app.certora.com/orgs/certora/jobs/cf914871-6f82-420a-b2f5-dc6f00b019cb/report) GOOD<br>[wards_change_only_via_rely_deny_initialize](https://app.certora.com/orgs/certora/jobs/cf914871-6f82-420a-b2f5-dc6f00b019cb/report) GOOD<br>[initialize_succeeds_at_most_once](https://app.certora.com/orgs/certora/jobs/f2986cb6-2f5a-4852-9578-669c45394106/report) GOOD |
| `rely_deny_exact_and_local` | safety_property | verified | [rely_exact_and_local](https://app.certora.com/orgs/certora/jobs/f2986cb6-2f5a-4852-9578-669c45394106/report) GOOD<br>[deny_exact_and_local](https://app.certora.com/orgs/certora/jobs/f2986cb6-2f5a-4852-9578-669c45394106/report) GOOD<br>[rely_deny_repeat_idempotent](https://app.certora.com/orgs/certora/jobs/f2986cb6-2f5a-4852-9578-669c45394106/report) GOOD<br>[rely_deny_later_call_decides](https://app.certora.com/orgs/certora/jobs/f2986cb6-2f5a-4852-9578-669c45394106/report) GOOD<br>[rely_deny_distinct_users_commute](https://app.certora.com/orgs/certora/jobs/f2986cb6-2f5a-4852-9578-669c45394106/report) GOOD |
| `rely_deny_always_succeed_for_ward` | safety_property | verified | [rely_deny_always_succeed_for_ward](https://app.certora.com/orgs/certora/jobs/f2986cb6-2f5a-4852-9578-669c45394106/report) GOOD |
| `admin_cannot_move_user_funds_without_upgrade` | safety_property | verified | [admin_calls_do_not_move_funds](https://app.certora.com/orgs/certora/jobs/cf914871-6f82-420a-b2f5-dc6f00b019cb/report) GOOD<br>[funds_move_only_through_token_and_vault_flows](https://app.certora.com/orgs/certora/jobs/cf914871-6f82-420a-b2f5-dc6f00b019cb/report) GOOD |
| `deny_cannot_remove_last_ward` | safety_property | violated (findings F07) | [deny_cannot_remove_last_ward](https://app.certora.com/orgs/certora/jobs/f2986cb6-2f5a-4852-9578-669c45394106/report) BAD |
| `inv_wards_are_zero_or_one` | invariant | verified | [inv_wards_are_zero_or_one](https://app.certora.com/orgs/certora/jobs/21f2d673-32bf-4846-8bd5-cf7349163704/report) GOOD |

### G11 Permit and EIP-1271

permit sets an allowance only for the exact signed message and nonce, consults EIP-1271 only for owners with code, and checks its answer exactly.

| Property | Sort | Status | Rules (outcome) |
|---|---|---|---|
| `permit_requires_valid_signature` | safety_property | verified | [permit_vrs_erc1271_raw_answer_must_be_exact](https://app.certora.com/orgs/certora/jobs/da84cea9-453e-47a5-b566-10f0736a84c3/report) GOOD<br>[permit_bytes65_erc1271_raw_answer_must_be_exact](https://app.certora.com/orgs/certora/jobs/da84cea9-453e-47a5-b566-10f0736a84c3/report) GOOD<br>[permit_bytes_non65_erc1271_raw_answer_must_be_exact](https://app.certora.com/orgs/certora/jobs/da84cea9-453e-47a5-b566-10f0736a84c3/report) GOOD<br>[permit_vrs_succeeds_only_with_valid_signature](https://app.certora.com/orgs/certora/jobs/055b2c79-b6bf-44a5-a8b1-447a3a0a111e/report) GOOD<br>[permit_bytes65_succeeds_only_with_valid_signature](https://app.certora.com/orgs/certora/jobs/055b2c79-b6bf-44a5-a8b1-447a3a0a111e/report) GOOD<br>[permit_bytes_non65_succeeds_only_via_erc1271](https://app.certora.com/orgs/certora/jobs/055b2c79-b6bf-44a5-a8b1-447a3a0a111e/report) GOOD |
| `permit_codeless_owner_never_consults_erc1271` | attack_vector | verified | [permit_vrs_codeless_owner_never_consults_erc1271](https://app.certora.com/orgs/certora/jobs/055b2c79-b6bf-44a5-a8b1-447a3a0a111e/report) GOOD<br>[permit_bytes_codeless_owner_never_consults_erc1271](https://app.certora.com/orgs/certora/jobs/055b2c79-b6bf-44a5-a8b1-447a3a0a111e/report) GOOD |
| `erc1271_call_cannot_mutate_state` | safety_property | verified | [permit_vrs_external_interaction_is_static_and_vault_free](https://app.certora.com/orgs/certora/jobs/055b2c79-b6bf-44a5-a8b1-447a3a0a111e/report) GOOD<br>[permit_bytes_external_interaction_is_static_and_vault_free](https://app.certora.com/orgs/certora/jobs/055b2c79-b6bf-44a5-a8b1-447a3a0a111e/report) GOOD |
| `permit_not_replayable_and_sequential` | safety_property | verified | [permit_vrs_rejects_signature_over_other_terms](https://app.certora.com/orgs/certora/jobs/055b2c79-b6bf-44a5-a8b1-447a3a0a111e/report) GOOD<br>[permit_bytes_rejects_erc1271_approval_of_other_terms](https://app.certora.com/orgs/certora/jobs/055b2c79-b6bf-44a5-a8b1-447a3a0a111e/report) GOOD<br>[permit_frontrun_yields_signed_state_then_original_reverts](https://app.certora.com/orgs/certora/jobs/055b2c79-b6bf-44a5-a8b1-447a3a0a111e/report) GOOD<br>[permit_bytes_resubmission_reverts_for_seen_digest_signer](https://app.certora.com/orgs/certora/jobs/055b2c79-b6bf-44a5-a8b1-447a3a0a111e/report) GOOD<br>[permit_two_permits_same_nonce_second_reverts](https://app.certora.com/orgs/certora/jobs/055b2c79-b6bf-44a5-a8b1-447a3a0a111e/report) GOOD |
| `permit_frontrun_grief_harmless` | attack_vector | verified | [permit_vrs_rejects_signature_over_other_terms](https://app.certora.com/orgs/certora/jobs/055b2c79-b6bf-44a5-a8b1-447a3a0a111e/report) GOOD<br>[permit_bytes_rejects_erc1271_approval_of_other_terms](https://app.certora.com/orgs/certora/jobs/055b2c79-b6bf-44a5-a8b1-447a3a0a111e/report) GOOD<br>[permit_frontrun_yields_signed_state_then_original_reverts](https://app.certora.com/orgs/certora/jobs/055b2c79-b6bf-44a5-a8b1-447a3a0a111e/report) GOOD<br>[permit_bytes_resubmission_reverts_for_seen_digest_signer](https://app.certora.com/orgs/certora/jobs/055b2c79-b6bf-44a5-a8b1-447a3a0a111e/report) GOOD |
| `permit_independent_of_vault_state` | safety_property | violated (findings F03) | [permit_vrs_external_interaction_is_static_and_vault_free](https://app.certora.com/orgs/certora/jobs/055b2c79-b6bf-44a5-a8b1-447a3a0a111e/report) GOOD<br>[permit_bytes_external_interaction_is_static_and_vault_free](https://app.certora.com/orgs/certora/jobs/055b2c79-b6bf-44a5-a8b1-447a3a0a111e/report) GOOD<br>[permit_makes_no_call_to_vault_dependencies](https://app.certora.com/orgs/certora/jobs/055b2c79-b6bf-44a5-a8b1-447a3a0a111e/report) BAD<br>[permit_vrs_live_with_valid_ecdsa_signature](https://app.certora.com/orgs/certora/jobs/055b2c79-b6bf-44a5-a8b1-447a3a0a111e/report) GOOD<br>[permit_bytes65_live_with_valid_ecdsa_signature](https://app.certora.com/orgs/certora/jobs/d988174b-2e44-4bce-9f49-e9c51085b13a/report) GOOD<br>[permit_bytes_live_with_valid_erc1271_approval](https://app.certora.com/orgs/certora/jobs/d988174b-2e44-4bce-9f49-e9c51085b13a/report) GOOD |
| `nonces_change_only_by_one_via_permit` | invariant | verified | [nonces_unchanged_by_non_permit_methods](https://app.certora.com/orgs/certora/jobs/d988174b-2e44-4bce-9f49-e9c51085b13a/report) GOOD<br>[permit_vrs_raises_only_owner_nonce_by_one](https://app.certora.com/orgs/certora/jobs/751949b8-6785-4cc0-8f8c-fca244f503bc/report) GOOD<br>[permit_bytes_raises_only_owner_nonce_by_one](https://app.certora.com/orgs/certora/jobs/751949b8-6785-4cc0-8f8c-fca244f503bc/report) GOOD |
| `permit_caller_independent` | safety_property | verified | [permit_vrs_caller_independent](https://app.certora.com/orgs/certora/jobs/d988174b-2e44-4bce-9f49-e9c51085b13a/report) GOOD<br>[permit_bytes_caller_independent](https://app.certora.com/orgs/certora/jobs/d988174b-2e44-4bce-9f49-e9c51085b13a/report) GOOD |
| `permit_sets_exact_allowance_only` | safety_property | verified | [permit_vrs_sets_exact_allowance_only](https://app.certora.com/orgs/certora/jobs/d988174b-2e44-4bce-9f49-e9c51085b13a/report) GOOD<br>[permit_bytes_sets_exact_allowance_only](https://app.certora.com/orgs/certora/jobs/d988174b-2e44-4bce-9f49-e9c51085b13a/report) GOOD |
| `vrs_and_bytes_permit_equivalent` | safety_property | verified | [permit_vrs_equivalent_to_packed_bytes](https://app.certora.com/orgs/certora/jobs/d988174b-2e44-4bce-9f49-e9c51085b13a/report) GOOD |
| `permit_deadline_inclusive` | safety_property | verified | [permit_vrs_live_with_valid_ecdsa_signature](https://app.certora.com/orgs/certora/jobs/055b2c79-b6bf-44a5-a8b1-447a3a0a111e/report) GOOD<br>[permit_bytes65_live_with_valid_ecdsa_signature](https://app.certora.com/orgs/certora/jobs/d988174b-2e44-4bce-9f49-e9c51085b13a/report) GOOD<br>[permit_bytes_live_with_valid_erc1271_approval](https://app.certora.com/orgs/certora/jobs/d988174b-2e44-4bce-9f49-e9c51085b13a/report) GOOD<br>[permit_vrs_reverts_after_deadline](https://app.certora.com/orgs/certora/jobs/d988174b-2e44-4bce-9f49-e9c51085b13a/report) GOOD<br>[permit_bytes_reverts_after_deadline](https://app.certora.com/orgs/certora/jobs/d988174b-2e44-4bce-9f49-e9c51085b13a/report) GOOD |
| `permit_reverts_for_zero_owner` | safety_property | verified | [permit_vrs_reverts_for_zero_owner](https://app.certora.com/orgs/certora/jobs/d988174b-2e44-4bce-9f49-e9c51085b13a/report) GOOD<br>[permit_bytes_reverts_for_zero_owner](https://app.certora.com/orgs/certora/jobs/d988174b-2e44-4bce-9f49-e9c51085b13a/report) GOOD |

### G12 Domain separator

The EIP-712 domain separator is computed on every call from the current chain id and the vault's address.

| Property | Sort | Status | Rules (outcome) |
|---|---|---|---|
| `domain_separator_current_chain_and_proxy` | safety_property | verified | [permit_vrs_rejects_signature_over_other_terms](https://app.certora.com/orgs/certora/jobs/055b2c79-b6bf-44a5-a8b1-447a3a0a111e/report) GOOD<br>[permit_bytes_rejects_erc1271_approval_of_other_terms](https://app.certora.com/orgs/certora/jobs/055b2c79-b6bf-44a5-a8b1-447a3a0a111e/report) GOOD<br>[domain_separator_matches_eip712_current_chain_and_address](https://app.certora.com/orgs/certora/jobs/055b2c79-b6bf-44a5-a8b1-447a3a0a111e/report) GOOD<br>[permit_digest_uses_same_block_domain_separator](https://app.certora.com/orgs/certora/jobs/055b2c79-b6bf-44a5-a8b1-447a3a0a111e/report) GOOD |

### G13 Initialization

initialize runs once per proxy and never on the implementation, sets the exact initial state, and an uninitialized vault cannot issue shares.

| Property | Sort | Status | Rules (outcome) |
|---|---|---|---|
| `initialize_once_proxy_only_exact_state` | safety_property | verified | [initialize_sets_exact_state](https://app.certora.com/orgs/certora/jobs/bca1958b-b046-44ae-a445-7830ae0f3aa1/report) GOOD<br>[initialize_touches_only_its_fields](https://app.certora.com/orgs/certora/jobs/bca1958b-b046-44ae-a445-7830ae0f3aa1/report) GOOD<br>[initialize_reverts_once_initialized](https://app.certora.com/orgs/certora/jobs/bca1958b-b046-44ae-a445-7830ae0f3aa1/report) GOOD<br>[initialize_twice_reverts](https://app.certora.com/orgs/certora/jobs/bca1958b-b046-44ae-a445-7830ae0f3aa1/report) GOOD<br>[bare_initialize_always_reverts](https://app.certora.com/orgs/certora/jobs/bca1958b-b046-44ae-a445-7830ae0f3aa1/report) GOOD |
| `initialize_reverts_atomically_if_hope_fails` | safety_property | verified | [initialize_reverts_if_hope_reverts](https://app.certora.com/orgs/certora/jobs/bca1958b-b046-44ae-a445-7830ae0f3aa1/report) GOOD |
| `bare_implementation_cannot_issue_shares` | safety_property | verified | [bare_implementation_cannot_issue_shares](https://app.certora.com/orgs/certora/jobs/341d6cb1-6d9b-400c-a289-726022af4805/report) GOOD |
| `upgrade_call_cannot_rerun_initialize` | safety_property | verified | [upgrade_with_initialize_call_reverts](https://app.certora.com/orgs/certora/jobs/bca1958b-b046-44ae-a445-7830ae0f3aa1/report) GOOD |
| `inv_uninitialized_or_rates_at_least_ray` | invariant | verified | [inv_uninitialized_or_rates_at_least_ray](https://app.certora.com/orgs/certora/jobs/21f2d673-32bf-4846-8bd5-cf7349163704/report) GOOD |

### G14 Upgrades

Only wards can upgrade, only to UUPS implementations, and a plain upgrade changes nothing but the implementation slot.

| Property | Sort | Status | Rules (outcome) |
|---|---|---|---|
| `upgrade_requires_ward_and_proxy_context` | safety_property | verified | [upgradeToAndCall_requires_ward](https://app.certora.com/orgs/certora/jobs/bca1958b-b046-44ae-a445-7830ae0f3aa1/report) GOOD<br>[implementation_slot_changes_only_by_ward_upgrade](https://app.certora.com/orgs/certora/jobs/341d6cb1-6d9b-400c-a289-726022af4805/report) GOOD<br>[bare_upgradeToAndCall_always_reverts](https://app.certora.com/orgs/certora/jobs/bca1958b-b046-44ae-a445-7830ae0f3aa1/report) GOOD<br>[proxiableUUID_reverts_when_delegated](https://app.certora.com/orgs/certora/jobs/bca1958b-b046-44ae-a445-7830ae0f3aa1/report) GOOD<br>[bare_never_delegatecalls](https://app.certora.com/orgs/certora/jobs/341d6cb1-6d9b-400c-a289-726022af4805/report) GOOD |
| `getImplementation_matches_slot` | safety_property | violated (findings F09) | [getImplementation_returns_slot](https://app.certora.com/orgs/certora/jobs/341d6cb1-6d9b-400c-a289-726022af4805/report) GOOD<br>[getImplementation_after_plain_upgrade](https://app.certora.com/orgs/certora/jobs/bca1958b-b046-44ae-a445-7830ae0f3aa1/report) GOOD<br>[getImplementation_after_upgrade_with_call](https://app.certora.com/orgs/certora/jobs/bca1958b-b046-44ae-a445-7830ae0f3aa1/report) BAD |
| `upgrade_without_drip_retroactive_accrual` | attack_vector | violated — The comparison of share values across an upgrade depends on the unknown new implementation; only the part SUsds controls (chi must be current at upgrade time) is checked, and it fails (finding). (findings F08) | [plain_upgrade_requires_current_accumulator](https://app.certora.com/orgs/certora/jobs/bca1958b-b046-44ae-a445-7830ae0f3aa1/report) BAD<br>[upgrade_with_call_requires_current_accumulator](https://app.certora.com/orgs/certora/jobs/bca1958b-b046-44ae-a445-7830ae0f3aa1/report) BAD |
| `plain_upgrade_preserves_state` | safety_property | verified | [plain_upgrade_preserves_state](https://app.certora.com/orgs/certora/jobs/bca1958b-b046-44ae-a445-7830ae0f3aa1/report) GOOD |
| `upgrade_rejects_non_uups_implementation` | safety_property | verified | [upgrade_rejects_non_uups_implementation](https://app.certora.com/orgs/certora/jobs/bca1958b-b046-44ae-a445-7830ae0f3aa1/report) GOOD |
| `upgrade_without_call_rejects_eth` | safety_property | violated (findings F09) | [upgrade_without_call_rejects_eth](https://app.certora.com/orgs/certora/jobs/341d6cb1-6d9b-400c-a289-726022af4805/report) GOOD<br>[eth_balance_never_grows](https://app.certora.com/orgs/certora/jobs/341d6cb1-6d9b-400c-a289-726022af4805/report) GOOD<br>[upgrade_with_call_eth_balance_never_grows](https://app.certora.com/orgs/certora/jobs/341d6cb1-6d9b-400c-a289-726022af4805/report) BAD |

## Coverage gaps (prover limitations, not bugs)

- The real _rpow is a loop over the bits of the elapsed time. Rules that need its exact arithmetic run it only for elapsed times below 16 seconds; all other rules use a summary whose facts are proven for all inputs, except x >= RAY => rpow >= RAY, which is proven for n < 512 seconds and argued by hand beyond. Properties: `views_simulated_chi_monotone_in_time`, `chi_monotone_in_ssr`, `frequent_drip_compounding_drift_bounded`, `holder_receives_accrued_yield_bounded`, `accepted_ssr_keeps_drip_live`, `rpow_summary_is_sound`.
- Timeouts after two reformulations: monotonicity of chi in ssr for 8-15 s and of diff for 4-15 s; five of fifteen drift gap pairs; a third party's redeem or withdraw blocking an owner's exit without an arithmetic bound. Properties: `chi_monotone_in_ssr`, `frequent_drip_compounding_drift_bounded`, `exit_not_blockable_by_third_party`.
- Exit liveness is proven only while drip's arithmetic fits in 256 bits (totalSupply * chi, _rpow and its intermediates). Properties: `all_holders_exit_in_any_order`, `max_withdraw_redeem_achievable`, `exit_not_blockable_by_third_party`.
- upgradeToAndCall is removed by the setup's base summary in most specs, so parametric rules outside the upgrade specs do not range over it; the upgrade specs cover it, and calls with data are treated as running arbitrary new code. Properties: `rho_never_in_future_and_monotonic`, `only_drip_and_initialize_write_chi_rho`, `nonces_change_only_by_one_via_permit`, `balance_decrease_authorization`.
- Several rules assume block.timestamp < 2^64 and block.timestamp > 0, and that SUsds never calls itself. Properties: `drip_idempotent_within_block`, `views_match_post_drip_state_without_side_effects`, `holder_receives_accrued_yield_bounded`, `bare_implementation_cannot_issue_shares`.

Rules that timed out after two reformulations (expected-to-fail, prover limitation):

- `chi_drift_in_ray_precision_1_5` (certora/specs/rate-accumulator-rpow.spec)
- `chi_drift_in_ray_precision_2_3` (certora/specs/rate-accumulator-rpow.spec)
- `chi_drift_in_ray_precision_3_1` (certora/specs/rate-accumulator-rpow.spec)
- `chi_drift_in_ray_precision_3_2` (certora/specs/rate-accumulator-rpow.spec)
- `chi_drift_in_ray_precision_3_3` (certora/specs/rate-accumulator-rpow.spec)
- `drip_chi_monotone_in_ssr_dt_8_15` (certora/specs/rate-accumulator-rpow.spec)
- `drip_diff_monotone_in_ssr_dt_4_7` (certora/specs/rate-accumulator-rpow.spec)
- `drip_diff_monotone_in_ssr_dt_8_15` (certora/specs/rate-accumulator-rpow.spec)
- `exitNotBlockableByThirdPartyRedeem` (certora/specs/erc-4626-vault.spec)
- `exitNotBlockableByThirdPartyWithdraw` (certora/specs/erc-4626-vault.spec)

## Properties proven only in a narrower form

- `all_holders_exit_in_any_order`: Proven when drip's arithmetic fits in 256 bits (totalSupply * chi, _rpow and its intermediates); beyond that range exits revert (finding).
- `exit_not_blockable_by_third_party`: Proven for every untrusted action except another holder's redeem or withdraw, which is proven only while drip's arithmetic fits in 256 bits; the unrestricted check of those two cases timed out.
- `max_withdraw_redeem_achievable`: Proven when drip's arithmetic fits in 256 bits; beyond that range exits revert (finding).
- `referral_overloads_equivalent`: Equivalence of state changes and return values is proven; the Referral event clause is out of scope because event emission is not formally checked.
- `frequent_drip_compounding_drift_bounded`: Checked on the real exponentiation only for gaps up to 6 seconds (5 of 15 gap pairs timed out), with a relative bound of 10 wei per RAY of chi plus 3 wei per rounding step; the absolute reading fails (finding).
- `drip_idempotent_within_block`: Proven assuming block.timestamp < 2^64; beyond that, the rho truncation breaks it.
- `holder_receives_accrued_yield_bounded`: Redeem pays at least floor(s * chi / RAY) for every elapsed time; the comparison with exact compounding is checked only for gaps up to 6 seconds, and the absolute bound fails (finding). Also assumes block.timestamp < 2^64.
- `views_match_post_drip_state_without_side_effects`: Proven assuming block.timestamp < 2^64; beyond that, the rho truncation breaks it.
- `views_simulated_chi_monotone_in_time`: Checked on the real exponentiation only for elapsed times below 16 seconds (loop bound).
- `chi_monotone_in_ssr`: Checked on the real exponentiation for elapsed times up to 7 seconds (chi) and 3 seconds (diff); longer ranges timed out.
- `rpow_summary_is_sound`: rpow(x,0), rpow(x,1) and rpow(RAY,n) are proven for all inputs; x >= RAY => rpow(x,n) >= RAY is proven for n < 512 seconds and argued by hand induction beyond that.
- `upgrade_without_drip_retroactive_accrual`: The comparison of share values across an upgrade depends on the unknown new implementation; only the part SUsds controls (chi must be current at upgrade time) is checked, and it fails (finding).

## Dropped properties

- `deploy_leaves_owner_sole_ward`: About the SUsdsDeploy script library and ScriptTools (deploy/), not about SUsds code; outside the contract under verification.
- `init_spell_checks_and_succeeds`: About the SUsdsInit governance spell library (deploy/), not about SUsds code; outside the contract under verification.
- `admin_events_emitted`: Event emission is excluded from formal properties (Phase 4 hard rules).
- `allowance_budget_bounded_across_paths`: Unchanged from SavingsDai (sDAI at Certora/sdai 64bdcb2, verified separately) and not touched by the changed logic; out of scope by the user's focus on the logic that changed relative to sDAI. The per-path allowance consumption of the changed exit paths is covered by non_owner_exit_consumes_allowance.
- `split_transfer_equivalence`: Unchanged from SavingsDai (sDAI at Certora/sdai 64bdcb2, verified separately) and not touched by the changed logic; out of scope by the user's focus on the logic that changed relative to sDAI.
- `transfer_exact_balance_deltas`: Unchanged from SavingsDai (sDAI at Certora/sdai 64bdcb2, verified separately) and not touched by the changed logic; out of scope by the user's focus on the logic that changed relative to sDAI.
- `transferFrom_allowance_accounting`: Unchanged from SavingsDai (sDAI at Certora/sdai 64bdcb2, verified separately) and not touched by the changed logic; out of scope by the user's focus on the logic that changed relative to sDAI.
- `transfer_reverts_insufficient_balance_or_allowance`: Unchanged from SavingsDai (sDAI at Certora/sdai 64bdcb2, verified separately) and not touched by the changed logic; out of scope by the user's focus on the logic that changed relative to sDAI.
- `self_transfer_is_noop`: Unchanged from SavingsDai (sDAI at Certora/sdai 64bdcb2, verified separately) and not touched by the changed logic; out of scope by the user's focus on the logic that changed relative to sDAI.
- `transfer_liveness_including_zero_value`: Unchanged from SavingsDai (sDAI at Certora/sdai 64bdcb2, verified separately) and not touched by the changed logic; out of scope by the user's focus on the logic that changed relative to sDAI.
- `approve_sets_exact_allowance`: Unchanged from SavingsDai (sDAI at Certora/sdai 64bdcb2, verified separately) and not touched by the changed logic; out of scope by the user's focus on the logic that changed relative to sDAI.
- `owner_transferFrom_needs_no_allowance`: Unchanged from SavingsDai (sDAI at Certora/sdai 64bdcb2, verified separately) and not touched by the changed logic; out of scope by the user's focus on the logic that changed relative to sDAI.
- `erc20_mutations_make_no_external_calls`: Unchanged from SavingsDai (sDAI at Certora/sdai 64bdcb2, verified separately) and not touched by the changed logic; out of scope by the user's focus on the logic that changed relative to sDAI.
- `approve_liveness_nonpayable`: Unchanged from SavingsDai (sDAI at Certora/sdai 64bdcb2, verified separately) and not touched by the changed logic; out of scope by the user's focus on the logic that changed relative to sDAI.
- `metadata_constant`: Unchanged from SavingsDai (sDAI at Certora/sdai 64bdcb2, verified separately) and not touched by the changed logic; out of scope by the user's focus on the logic that changed relative to sDAI. (name and symbol are compile-time constants.)
- `initializable_storage_disjoint_from_layout`: Overlap between the ERC-7201/ERC-1967 slots (keccak-derived constants) and the sequential layout or keccak-derived mapping slots requires a full keccak256 collision (>= 2^128 work); excluded by the hash-collision rule.
- `immutable_wiring_consistent`: vat and usds are immutables read directly from usdsJoin in the constructor (src/SUsds.sol:113-115) and cannot change. The verification setup links sUsds.vat/usds and usdsJoin.vat/usds to the same contracts, so a rule would check the setup rather than the code.
- `packed_chi_rho_slot_integrity`: Packing of chi (uint192) and rho (uint64) into one slot is done by the compiler; a write to one field preserving the other is a compiler guarantee, not contract logic. The cast-correctness part is covered by chi_cast_lossless and drip_sets_chi_to_compounded_value.
- `upgrade_with_call_is_atomic`: All-or-nothing behaviour of a reverting delegatecall is an EVM guarantee (ERC1967Utils reverts on a failed delegatecall), and the delegatecall target is an arbitrary future implementation the setup cannot model.

## Models of external contracts

- **Vat (VatMock)**, from test/mocks/VatMock.sol in the project; compared with dss src/vat.sol at makerdao/dss fa4f6630 (suck, move, hope).
  - Justified: suck, move and hope behave as in dss vat.sol, including the auth check on suck (also for amount 0) and the wish check on move. The mock's code for these functions has the same checks; dss vat.sol uses checked adds where the mock uses 0.8 checked arithmetic.
  - Justified: The Vat is live; cage is not modelled as blocking suck or move. In dss vat.sol, suck and move have no live check.
  - Verdicts resting on it (reported as verified against this model): `drip_mints_exactly_share_value_increase`, `drip_vat_accounting_balanced`, `drip_reverts_on_external_failure`, `drip_permissionless_and_caller_independent`, `vault_usds_covers_all_shares`, `exits_not_blocked_by_vat_failure`, `zero_yield_exit_not_blocked_by_vat_auth`, `drip_failure_must_not_lock_rate_changes`, `max_withdraw_redeem_achievable`, `all_holders_exit_in_any_order`, `exit_not_blockable_by_third_party`.
- **UsdsJoin (UsdsJoinMock)**, from test/mocks/UsdsJoinMock.sol; identical to sky-ecosystem/usds src/UsdsJoin.sol at d65551db except event fields.
  - Justified: exit(usr, wad) moves wad * RAY internal balance from the caller to the join and mints wad USDS to usr. Same code as the real UsdsJoin.
  - Verdicts resting on it (reported as verified against this model): `drip_mints_exactly_share_value_increase`, `drip_vat_accounting_balanced`, `vault_usds_covers_all_shares`.
- **USDS token (UsdsMock)**, from test/mocks/UsdsMock.sol; token logic identical to sky-ecosystem/usds src/Usds.sol at d65551db, without the upgradeable wrapper.
  - Justified: USDS transfer, transferFrom, mint and burn behave as in Usds.sol (address checks, balance and allowance checks, auth on mint). Same code as the real token.
  - NOT justified: The USDS token is not upgraded during the verified behaviour. The real Usds is upgradeable by its own governance; an upgrade could change these rules.
  - Justified: No USDS permit is ever valid with the vault as owner. SUsds has no isValidSignature and no fallback, and an ECDSA signature for the vault's address would need about 2^160 work.
  - Verdicts resting on it (reported as verified against this model): `vault_usds_covers_all_shares`, `inv_vault_never_approves_usds`, `inv_usds_supply_covers_balances`, `vault_usds_balance_exact_deltas`, `donation_does_not_move_price`.
- **SUsds._rpow (CVL summary)**, from src/SUsds.sol:160-182; replaced by a deterministic function with four facts checked on the real code (certora/specs/summary-soundness.spec).
  - Justified: rpow(x,0) = RAY, rpow(x,1) = x and rpow(RAY,n) = RAY. Proven on the real _rpow for all inputs.
  - Justified: x >= RAY implies rpow(x,n) >= RAY. Proven on the real _rpow for n < 512 seconds; for larger n by a hand induction (each squaring and multiplication step keeps values >= RAY; overflow reverts).
  - Justified: The summary never reverts, while the real _rpow reverts on overflow. This only adds successful executions; rules that claim a call does not revert state a no-overflow premise or run the real _rpow.
  - Verdicts resting on it (reported as verified against this model): `drip_sets_chi_to_compounded_value`, `previews_match_actions`, `views_match_post_drip_state_without_side_effects`, `rate_change_not_retroactive`, `chi_at_least_ray_and_non_decreasing`, `vault_usds_covers_all_shares`, `entry_exit_rounding_favours_vault`.
- **ERC-1271 signer**, from interface and EIP-1271 only (arbitrary contract).
  - Justified: isValidSignature may revert or return any 32-byte word, deterministically per (signer, digest, signature), without changing state. A static call cannot change state (EIP-214); a separate signer contract returning data of any length and content checks the length and padding checks.
  - Verdicts resting on it (reported as verified against this model): `permit_requires_valid_signature`, `permit_codeless_owner_never_consults_erc1271`, `erc1271_call_cannot_mutate_state`, `permit_not_replayable_and_sequential`, `donation_does_not_move_price`.
- **New UUPS implementation**, from interface only (arbitrary contract chosen by a ward).
  - Justified: proxiableUUID may return any value or revert; its code size is any value; the delegated call runs arbitrary code. The implementation is unknown, so every behaviour is allowed.
  - Verdicts resting on it (reported as verified against this model): `upgrade_requires_ward_and_proxy_context`, `upgrade_rejects_non_uups_implementation`, `plain_upgrade_preserves_state`, `getImplementation_matches_slot`.

## Confidence notes

- Setup built with --skip-llm: generated summaries are static only (none were needed beyond the UUPS delete).
- Unresolved call: the ERC-1271 isValidSignature static call, modelled explicitly where permit is checked.
- Trust assumptions stated as requires: block.timestamp in (0, 2^64); SUsds never calls itself; ECDSA unforgeability and digest injectivity (>= 2^128 work); USDS is not upgraded during the checked behaviour; time never goes backwards.
- x >= RAY => rpow(x,n) >= RAY is machine-checked only for n < 512 seconds; beyond that it rests on a hand induction (checked by a separate review).
- No sanity failures in any final run.
- Property classes that produced no property: Two inputs share a key: no truncated or masked hashes in SUsds; the permit digest and storage slots use full keccak256 (>= 2^128 work). Fees, splits and intermediaries: SUsds takes no fees; the vow/vault split of drip is covered by drip_vat_accounting_balanced.

## Decisions taken without asking

- Hosted property generator run on the Certora dev deployment (run b4fe8ccd-ceb0-45cd-aec2-5ab94808ff3b); its 108 properties were the first round; 3 were added locally; 19 were dropped with reasons.
- No design document: the README is a usage note and the two audit PDFs are third-party reviews, so intent was derived from the code.
- Verification setup uses the project's test mocks (VatMock, UsdsJoinMock, UsdsMock) as stand-ins for Vat, UsdsJoin and USDS: they match the real code (dss vat.sol fa4f6630, sky-ecosystem/usds d65551db) for every function SUsds reaches; the real Vat needs solc 0.6, outside the build plan.
- The generated link sUsds.usds => [DummyERC20Impl, SUsds, UsdsMock] was narrowed to UsdsMock, because the constructor reads usds from usdsJoin.usds().
- Compiler: solc 0.8.21 from the resolved Foundry plan; the solc-select binary is x86-64 and does not run on this aarch64 host, so Foundry's own svm build of 0.8.21 was used.
- SUsds._rpow was replaced by a summary with four facts proven on the real code, for coverage of realistic time gaps rather than speed (the setup's loop bound would otherwise limit every drip rule to elapsed times below 16 seconds).
- Specs that call upgradeToAndCall do not import the generated base summaries, which delete that function.
- Event emission (the Referral event) was not formally checked, per the Phase 4 rules.
- Rules that still timed out after two reformulations were closed as prover limitations; they are listed as coverage gaps, not as proofs.
- The ERC-4626 rules' final verdicts come from run 10 plus a separate job (same spec text) for two bounded rules that timed out only when sharing a job.

## Method difficulty and summaries

No method is hard by time (every sanity instance <= 5 s). The _rpow summary was added for COVERAGE, not speed: under loop_iter = 3 the real _rpow loop is only explored for elapsed times below 16 seconds, which would silently restrict every rule that calls drip or a conversion. Selected = methods that reach _rpow. Deviation from the speed criterion recorded in the report.
- `SUsds._rpow(uint256,uint256)` → ghost rpowG with axioms (rpow(x,0)=RAY, rpow(RAY,n)=RAY, x>=RAY => rpow>=RAY, rpow(x,1)=x). Soundness: rpow(x,0), rpow(x,1), rpow(RAY,n) proven for all inputs; x >= RAY ⇒ rpow >= RAY proven for n < 512 s (larger bounds timed out). Sanity with the summary: 49/49 methods (https://app.certora.com/orgs/certora/jobs/248cfdd4-69aa-43ee-a0e1-34dc8a28b3eb/report (49/49)). All sanity instances took at most 5 s before and after.

## Property sources

- Hosted property generator (dev deployment, run `b4fe8ccd-ceb0-45cd-aec2-5ab94808ff3b`, charged $21.9759): 108 properties; 19 of them dropped (listed above).
- Added in the local round: `deny_cannot_remove_last_ward`, `inv_uninitialized_or_rates_at_least_ray`, `inv_wards_are_zero_or_one`, `inv_no_shares_at_zero_or_vault`, `inv_vault_never_approves_usds`, `inv_usds_supply_covers_balances`, `permit_codeless_owner_never_consults_erc1271`, `rpow_summary_is_sound` (summary-soundness and structural invariants included).

## Changes to the repository outside `certora/`

- No line of the project's Solidity sources was changed (no ERC-7201 annotation was needed).
- .gitignore: autosetup appended '**/.certora_internal' and '**/.CertoraProverLiteReports'
- .gitattributes: created by autosetup with linguist lines for *.spec and *.conf
- Harnesses added under `certora/harnesses/` only (rpow wrapper, ERC-1967 slot extension, EIP-712 digest helper, raw ERC-1271 signer).

## Timeout Resolver

Not used; no resolver hooks.

## Prover budget

```
# Prover budget log (500 jobs / 5000 min, group e0ff99c7-79fc-41eb-9dff-f371aeddd90b)

## After Phase 3
used 9 jobs, 11 min; left 491 jobs, 4989 min. Setup cost well under a quarter of the budget.
    used    11 jobs, 13 min (0 running, counted at 30 min or their time so far)
    left    489 jobs, 4987 min
## After Phase 5 (above)

## Before round 1 Generate
left 489 jobs / 4987 min. Round 1 may spend at most half (~2490 min), barrier reserve 10%.
Weights by open properties (97 total). Allowances (jobs / min):
invariants 30/300 (weighted up: load-bearing for all), rate-accumulator 40/430, erc-4626-vault 60/640,
share-token-erc-20-and-permit 40/420, administration 40/400, upgradeability 30/280, summary-soundness 6/60. Sum 246 jobs / 2530 min.

## Barrier, round 1 (and after)
used ~100 jobs / ~400 min of 500/5000. Every unit stayed far under its round-1 allowance
(largest: erc-4626-vault 23 jobs/148 min of 60/640; rate-accumulator 13/102 of 40/430). No overrun.
Round 1 session interruption: generators were resumed; their in-flight jobs finished on the server and were read.
Round 2 allowances: administration 15/150, share-token 20/200, erc-4626-vault 30/300, rate-accumulator 25/250. Plenty of budget left; all rejected units regenerated.

## Before Phase 7 (final)
    group   e0ff99c7-79fc-41eb-9dff-f371aeddd90b
    budget  500 jobs, 5000 min
    used    133 jobs, 594 min (0 running, counted at 30 min or their time so far)
    left    367 jobs, 4406 min
      erc-4626-vault                                 39 jobs    243 min   0 running
      rate-accumulator                               30 jobs    206 min   0 running
      summary-soundness                               6 jobs     47 min   0 running
      administration                                 19 jobs     31 min   0 running
      invariants                                     12 jobs     24 min   0 running
      share-token-erc-20-and-permit                  12 jobs     22 min   0 running
      SUsds:                                          9 jobs     11 min   0 running
      upgradeability                                  5 jobs      9 min   0 running
      difficulty:                                     1 jobs      1 min   0 running
Timeout Resolver calls: 0.

```
