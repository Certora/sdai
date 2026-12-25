# Certora Prover verification report — SavingsDai

**Contract:** `src/SavingsDai.sol:SavingsDai`  
**Repository:** https://github.com/Certora/sdai.git @ `64bdcb24009fb4c858e8058c452ffa1bfba57027`  
**Design document:** `docs/savings-dai-design.md`  
**Skill:** certora-autoprover `0.16.0` (Certora autosetup, static summaries)  
**Generated:** 2026-12-25T13:25:31Z  
**Prover:** Certora cloud prover, solc 0.8.17, EVM london, `loop_iter=3`, `hashing_length_bound=1024`, `rule_sanity=basic`  
**Budget:** 28 of 500 prover jobs, 33 of 5000 prover-minutes.

---

## 1. Summary

- **Rules:** 66 unique rules across 8 prover jobs — **65 VERIFIED**, **1 VIOLATED**, 0 TIMEOUT, 0 ERROR. The single violation is a prover limitation (Section 3.2), not a contract bug.
- **Properties:** 50 — 46 verified, 1 partial (permit replay), 3 skipped. No property was dropped.
- **Rule sanity:** every conf ran with `rule_sanity=basic`; every `rule_not_vacuous` check that ran is VERIFIED (the one violated rule is itself a counterexample, so its vacuity check is moot).
- **Suspected bugs:** **none.** No rule produced a counterexample against the documented design.
- **Findings:** none in any trust class. The violated rule is a coverage gap (Section 3.2).

### Property groups

| Group | Properties | Rules | Verified | Partial | Skipped |
|---|---|---|---|---|---|
| Share-ledger conservation | 3 | 2 | 2 | 0 | 1 |
| ERC-20 transfers | 5 | 7 | 5 | 0 | 0 |
| ERC-20 allowances | 8 | 9 | 8 | 0 | 0 |
| ERC-4626 deposit and mint | 4 | 2 | 4 | 0 | 0 |
| ERC-4626 withdraw and redeem | 4 | 2 | 4 | 0 | 0 |
| ERC-4626 guards and delegation | 4 | 16 | 4 | 0 | 0 |
| Conversion rate math | 6 | 6 | 6 | 0 | 0 |
| Previews, limits and views | 6 | 14 | 6 | 0 | 0 |
| Referral overloads | 2 | 2 | 2 | 0 | 0 |
| Permit (EIP-2612 / EIP-1271) | 5 | 5 | 4 | 1 | 0 |
| Deployment and immutables | 3 | 1 | 1 | 0 | 2 |

---

## 2. Per-property results

### Share-ledger conservation

The two reachable-state invariants tie the share ledger to the Pot pie and to the sum of balances.

| Property | Sort | Rules (outcome) | Prover job | Status |
|---|---|---|---|---|
| **Supply equals the Pot pie** (`share_pot_conservation`) | invariant | `share_pot_conservation` (GOOD) | [job](https://app.certora.com/orgs/certora/jobs/029b4c09-9ef2-4eb3-9806-8dc86d9af696/report) | VERIFIED |
| **Supply equals the sum of balances** (`share_ledger_conservation`) | invariant | `share_ledger_conservation` (GOOD) | [job](https://app.certora.com/orgs/certora/jobs/029b4c09-9ef2-4eb3-9806-8dc86d9af696/report) | VERIFIED |
| **A balance never exceeds totalSupply** (`balance_bounded_by_supply`) | invariant | — | — | SKIPPED |

<details><summary>Property statements</summary>

- **Supply equals the Pot pie** (`share_pot_conservation`, invariants): At all times the total sDAI supply equals the vault's normalized Pot balance: totalSupply == pot.pie(address(SavingsDai)). Both are zero at construction; every share mint is paired with Pot.join(shares) and every share burn with Pot.exit(shares).
- **Supply equals the sum of balances** (`share_ledger_conservation`, invariants): At all times totalSupply equals the sum of all sDAI balances across all addresses. Transfers redistribute balances without changing the sum; mints and burns change the sum by exactly the shares created or destroyed.
- **A balance never exceeds totalSupply** (`balance_bounded_by_supply`, invariants): Every account's sDAI balance is at most totalSupply. This rules out infeasible states in which unchecked balance arithmetic or a burn of more shares than exist could be reached.

</details>

### ERC-20 transfers

Exact balance and supply movement, atomic reverts, and the zero/self receiver guards.

| Property | Sort | Rules (outcome) | Prover job | Status |
|---|---|---|---|---|
| **Transfer moves exactly value and preserves supply** (`transfer_exact_and_supply_preserved`) | safety_property | `transfer_exact_and_supply_preserved` (GOOD) | [job](https://app.certora.com/orgs/certora/jobs/369b04be-4ff9-46b0-b97d-5b415e4f4b93/report) | VERIFIED |
| **Transfer rejects the zero and self addresses** (`transfer_rejects_invalid_receiver`) | safety_property | `transfer_rejects_zero_receiver` (GOOD); `transfer_rejects_self_receiver` (GOOD) | [job](https://app.certora.com/orgs/certora/jobs/369b04be-4ff9-46b0-b97d-5b415e4f4b93/report) | VERIFIED |
| **Transfer reverts atomically on insufficient balance** (`transfer_insufficient_balance_reverts_atomically`) | safety_property | `transfer_insufficient_balance_reverts_atomically` (GOOD) | [job](https://app.certora.com/orgs/certora/jobs/369b04be-4ff9-46b0-b97d-5b415e4f4b93/report) | VERIFIED |
| **Self-transfer is accounting-neutral** (`transfer_to_self_is_accounting_neutral`) | safety_property | `transfer_to_self_is_accounting_neutral` (GOOD) | [job](https://app.certora.com/orgs/certora/jobs/369b04be-4ff9-46b0-b97d-5b415e4f4b93/report) | VERIFIED |
| **Transfer leaves bystander balances unchanged** (`transfer_unrelated_balances_unchanged`) | safety_property | `transfer_unrelated_balances_unchanged` (GOOD); `transferFrom_unrelated_balances_unchanged` (GOOD) | [job](https://app.certora.com/orgs/certora/jobs/369b04be-4ff9-46b0-b97d-5b415e4f4b93/report) | VERIFIED |

<details><summary>Property statements</summary>

- **Transfer moves exactly value and preserves supply** (`transfer_exact_and_supply_preserved`, erc-20-share-token): A successful transfer(to, value) decreases the caller's balance and increases the receiver's balance by exactly value, leaves every other balance unchanged, and leaves totalSupply unchanged.
- **Transfer rejects the zero and self addresses** (`transfer_rejects_invalid_receiver`, erc-20-share-token): A transfer to the zero address or to the SavingsDai contract itself reverts and changes no state.
- **Transfer reverts atomically on insufficient balance** (`transfer_insufficient_balance_reverts_atomically`, erc-20-share-token): A transfer of more shares than the caller holds reverts and changes no balance or totalSupply.
- **Self-transfer is accounting-neutral** (`transfer_to_self_is_accounting_neutral`, erc-20-share-token): A successful transfer from an account to itself leaves that account's balance and totalSupply unchanged.
- **Transfer leaves bystander balances unchanged** (`transfer_unrelated_balances_unchanged`, erc-20-share-token): A transfer or transferFrom changes only the balances of the sender/from and the receiver; the balance of every other account is unchanged.

</details>

### ERC-20 allowances

transferFrom allowance consumption and the approve/increase/decrease surface.

| Property | Sort | Rules (outcome) | Prover job | Status |
|---|---|---|---|---|
| **transferFrom moves exactly value and preserves supply** (`transferFrom_exact_and_supply_preserved`) | safety_property | `transferFrom_exact_and_supply_preserved` (GOOD) | [job](https://app.certora.com/orgs/certora/jobs/369b04be-4ff9-46b0-b97d-5b415e4f4b93/report) | VERIFIED |
| **transferFrom consumes a finite allowance exactly** (`transferFrom_finite_allowance_consumed_exactly`) | safety_property | `transferFrom_finite_allowance_consumed_exactly` (GOOD) | [job](https://app.certora.com/orgs/certora/jobs/369b04be-4ff9-46b0-b97d-5b415e4f4b93/report) | VERIFIED |
| **transferFrom leaves an infinite allowance unchanged** (`transferFrom_infinite_allowance_unchanged`) | safety_property | `transferFrom_infinite_allowance_unchanged` (GOOD) | [job](https://app.certora.com/orgs/certora/jobs/369b04be-4ff9-46b0-b97d-5b415e4f4b93/report) | VERIFIED |
| **Self-transferFrom consumes no allowance** (`transferFrom_self_consumes_no_allowance`) | safety_property | `transferFrom_self_consumes_no_allowance` (GOOD) | [job](https://app.certora.com/orgs/certora/jobs/369b04be-4ff9-46b0-b97d-5b415e4f4b93/report) | VERIFIED |
| **transferFrom reverts atomically on insufficient allowance** (`transferFrom_insufficient_allowance_reverts_atomically`) | safety_property | `transferFrom_insufficient_allowance_reverts_atomically` (GOOD) | [job](https://app.certora.com/orgs/certora/jobs/369b04be-4ff9-46b0-b97d-5b415e4f4b93/report) | VERIFIED |
| **approve replaces only its own allowance slot** (`approve_replaces_only_callers_allowance`) | safety_property | `approve_replaces_only_callers_allowance` (GOOD) | [job](https://app.certora.com/orgs/certora/jobs/369b04be-4ff9-46b0-b97d-5b415e4f4b93/report) | VERIFIED |
| **increaseAllowance adds exactly** (`increase_allowance_exact`) | safety_property | `increase_allowance_exact` (GOOD) | [job](https://app.certora.com/orgs/certora/jobs/369b04be-4ff9-46b0-b97d-5b415e4f4b93/report) | VERIFIED |
| **decreaseAllowance subtracts exactly and reverts below zero** (`decrease_allowance_exact_and_below_zero_reverts`) | safety_property | `decrease_allowance_exact` (GOOD); `decrease_allowance_below_zero_reverts` (GOOD) | [job](https://app.certora.com/orgs/certora/jobs/369b04be-4ff9-46b0-b97d-5b415e4f4b93/report) | VERIFIED |

<details><summary>Property statements</summary>

- **transferFrom moves exactly value and preserves supply** (`transferFrom_exact_and_supply_preserved`, erc-20-share-token): A successful transferFrom(from, to, value) decreases from's balance and increases to's balance by exactly value, leaves every other balance unchanged, and leaves totalSupply unchanged.
- **transferFrom consumes a finite allowance exactly** (`transferFrom_finite_allowance_consumed_exactly`, erc-20-share-token): When the caller is not from and from's allowance for the caller is finite, a successful transferFrom reduces that allowance by exactly value.
- **transferFrom leaves an infinite allowance unchanged** (`transferFrom_infinite_allowance_unchanged`, erc-20-share-token): When from's allowance for the caller is type(uint256).max, a successful transferFrom leaves it at type(uint256).max.
- **Self-transferFrom consumes no allowance** (`transferFrom_self_consumes_no_allowance`, erc-20-share-token): When the caller is from, transferFrom succeeds without consulting or changing any allowance, even when the allowance is zero.
- **transferFrom reverts atomically on insufficient allowance** (`transferFrom_insufficient_allowance_reverts_atomically`, erc-20-share-token): When the caller is not from and from's finite allowance for the caller is below value, transferFrom reverts and changes no balance, totalSupply or allowance.
- **approve replaces only its own allowance slot** (`approve_replaces_only_callers_allowance`, erc-20-share-token): approve(spender, value) sets the caller's allowance for spender to exactly value, leaves every other allowance unchanged, and changes no balance or totalSupply.
- **increaseAllowance adds exactly** (`increase_allowance_exact`, erc-20-share-token): increaseAllowance(spender, addedValue) increases only the caller's allowance for spender by exactly addedValue and changes no balance or totalSupply.
- **decreaseAllowance subtracts exactly and reverts below zero** (`decrease_allowance_exact_and_below_zero_reverts`, erc-20-share-token): decreaseAllowance(spender, subtractedValue) reduces only the caller's allowance for spender by exactly subtractedValue, and reverts without changing state when the allowance is below subtractedValue.

</details>

### ERC-4626 deposit and mint

The two supply-side operations: exact shares/assets, exact DAI movement, no stranded DAI.

| Property | Sort | Rules (outcome) | Prover job | Status |
|---|---|---|---|---|
| **deposit mints the exact shares and effects** (`deposit_shares_and_effects`) | safety_property | `deposit_effects` (GOOD) | [job](https://app.certora.com/orgs/certora/jobs/36e97eaa-2ec6-4621-b50d-086586096fec/report) | VERIFIED |
| **deposit strands no DAI** (`deposit_moves_all_supplied_dai`) | safety_property | `deposit_effects` (GOOD) | [job](https://app.certora.com/orgs/certora/jobs/36e97eaa-2ec6-4621-b50d-086586096fec/report) | VERIFIED |
| **mint pulls the exact assets and effects** (`mint_assets_and_effects`) | safety_property | `mint_effects` (GOOD) | [job](https://app.certora.com/orgs/certora/jobs/36e97eaa-2ec6-4621-b50d-086586096fec/report) | VERIFIED |
| **mint strands no DAI** (`mint_moves_all_supplied_dai`) | safety_property | `mint_effects` (GOOD) | [job](https://app.certora.com/orgs/certora/jobs/36e97eaa-2ec6-4621-b50d-086586096fec/report) | VERIFIED |

<details><summary>Property statements</summary>

- **deposit mints the exact shares and effects** (`deposit_shares_and_effects`, erc-4626-operations): A successful deposit(assets, receiver) returns shares = floor(assets * RAY / chi), increases totalSupply and balanceOf[receiver] by exactly shares, increases the vault's Pot pie by exactly shares, and leaves every other share balance unchanged.
- **deposit strands no DAI** (`deposit_moves_all_supplied_dai`, erc-4626-operations): A successful deposit(assets, receiver) pulls exactly assets DAI from the caller and leaves SavingsDai holding no ERC-20 DAI from the operation: the DAI transfer in and the DaiJoin burn out cancel exactly.
- **mint pulls the exact assets and effects** (`mint_assets_and_effects`, erc-4626-operations): A successful mint(shares, receiver) returns assets = ceil(shares * chi / RAY), increases totalSupply and balanceOf[receiver] by exactly shares, increases the vault's Pot pie by exactly shares, and leaves every other share balance unchanged.
- **mint strands no DAI** (`mint_moves_all_supplied_dai`, erc-4626-operations): A successful mint(shares, receiver) pulls exactly assets DAI from the caller and leaves SavingsDai holding no ERC-20 DAI from the operation.

</details>

### ERC-4626 withdraw and redeem

The two exit-side operations: exact burns, exact DAI delivery.

| Property | Sort | Rules (outcome) | Prover job | Status |
|---|---|---|---|---|
| **withdraw burns the exact shares and effects** (`withdraw_shares_and_effects`) | safety_property | `withdraw_effects` (GOOD) | [job](https://app.certora.com/orgs/certora/jobs/36e97eaa-2ec6-4621-b50d-086586096fec/report) | VERIFIED |
| **withdraw sends exactly assets to the receiver** (`withdraw_sends_assets_to_receiver`) | safety_property | `withdraw_effects` (GOOD) | [job](https://app.certora.com/orgs/certora/jobs/36e97eaa-2ec6-4621-b50d-086586096fec/report) | VERIFIED |
| **redeem returns the exact assets and effects** (`redeem_shares_and_effects`) | safety_property | `redeem_effects` (GOOD) | [job](https://app.certora.com/orgs/certora/jobs/36e97eaa-2ec6-4621-b50d-086586096fec/report) | VERIFIED |
| **redeem sends exactly assets to the receiver** (`redeem_sends_assets_to_receiver`) | safety_property | `redeem_effects` (GOOD) | [job](https://app.certora.com/orgs/certora/jobs/36e97eaa-2ec6-4621-b50d-086586096fec/report) | VERIFIED |

<details><summary>Property statements</summary>

- **withdraw burns the exact shares and effects** (`withdraw_shares_and_effects`, erc-4626-operations): A successful withdraw(assets, receiver, owner) burns shares = ceil(assets * RAY / chi), decreases totalSupply, balanceOf[owner] and the vault's Pot pie by exactly shares, and leaves every other share balance unchanged.
- **withdraw sends exactly assets to the receiver** (`withdraw_sends_assets_to_receiver`, erc-4626-operations): A successful withdraw(assets, receiver, owner) sends exactly assets ERC-20 DAI to receiver.
- **redeem returns the exact assets and effects** (`redeem_shares_and_effects`, erc-4626-operations): A successful redeem(shares, receiver, owner) burns exactly shares, decreases totalSupply, balanceOf[owner] and the vault's Pot pie by exactly shares, and leaves every other share balance unchanged.
- **redeem sends exactly assets to the receiver** (`redeem_sends_assets_to_receiver`, erc-4626-operations): A successful redeem(shares, receiver, owner) returns assets = floor(shares * chi / RAY) and sends exactly assets ERC-20 DAI to receiver.

</details>

### ERC-4626 guards and delegation

Invalid receivers, insufficient balance, delegated allowances, and bystander balances.

| Property | Sort | Rules (outcome) | Prover job | Status |
|---|---|---|---|---|
| **deposit and mint reject the invalid receiver atomically** (`deposit_mint_invalid_receiver_reverts_atomically`) | safety_property | `deposit_zero_receiver_reverts` (GOOD); `deposit_self_receiver_reverts` (GOOD); `mint_zero_receiver_reverts` (GOOD); `mint_self_receiver_reverts` (GOOD) | [job](https://app.certora.com/orgs/certora/jobs/36e97eaa-2ec6-4621-b50d-086586096fec/report) | VERIFIED |
| **withdraw and redeem revert atomically on insufficient balance** (`withdraw_redeem_insufficient_balance_reverts_atomically`) | safety_property | `withdraw_insufficient_balance_reverts` (GOOD); `redeem_insufficient_balance_reverts` (GOOD) | [job](https://app.certora.com/orgs/certora/jobs/d9f90ec0-bf50-40de-889b-2cba76d3c48d/report) | VERIFIED |
| **delegated withdraw/redeem consume the allowance exactly** (`delegated_withdraw_redeem_allowance`) | safety_property | `withdraw_delegated_allowance_consumed` (GOOD); `withdraw_infinite_allowance_unchanged` (GOOD); `withdraw_insufficient_allowance_reverts` (GOOD); `redeem_delegated_allowance_consumed` (GOOD); `redeem_infinite_allowance_unchanged` (GOOD); `redeem_insufficient_allowance_reverts` (GOOD) | [job](https://app.certora.com/orgs/certora/jobs/d9f90ec0-bf50-40de-889b-2cba76d3c48d/report) | VERIFIED |
| **Operations leave bystander balances unchanged** (`operations_change_only_named_balances`) | safety_property | `deposit_unrelated_balance_unchanged` (GOOD); `mint_unrelated_balance_unchanged` (GOOD); `withdraw_unrelated_balance_unchanged` (GOOD); `redeem_unrelated_balance_unchanged` (GOOD) | [job](https://app.certora.com/orgs/certora/jobs/d9f90ec0-bf50-40de-889b-2cba76d3c48d/report) | VERIFIED |

<details><summary>Property statements</summary>

- **deposit and mint reject the invalid receiver atomically** (`deposit_mint_invalid_receiver_reverts_atomically`, erc-4626-operations): deposit or mint to the zero address or to the SavingsDai contract itself reverts and changes no balance, totalSupply, allowance or Pot pie.
- **withdraw and redeem revert atomically on insufficient balance** (`withdraw_redeem_insufficient_balance_reverts_atomically`, erc-4626-operations): withdraw or redeem whose owner holds fewer shares than the operation would burn reverts and changes no balance, totalSupply, allowance or Pot pie.
- **delegated withdraw/redeem consume the allowance exactly** (`delegated_withdraw_redeem_allowance`, erc-4626-operations): When the caller is not the owner, a successful withdraw or redeem consumes exactly the burned shares from the owner's finite allowance and leaves a type(uint256).max allowance unchanged; when the finite allowance is insufficient the call reverts and changes no state.
- **Operations leave bystander balances unchanged** (`operations_change_only_named_balances`, erc-4626-operations): Each vault operation changes only the named receiver's or owner's share balance; no other account's balance changes.

</details>

### Conversion rate math

Floor/ceil rounding and round-trip no-gain for the six conversion views.

| Property | Sort | Rules (outcome) | Prover job | Status |
|---|---|---|---|---|
| **Asset round trip cannot gain** (`convert_roundtrip_assets_no_gain`) | safety_property | `convert_roundtrip_assets_no_gain` (GOOD) | [job](https://app.certora.com/orgs/certora/jobs/1109d912-28d7-44aa-bde1-f83c15823e60/report) | VERIFIED |
| **Share round trip cannot gain** (`convert_roundtrip_shares_no_gain`) | safety_property | `convert_roundtrip_shares_no_gain` (GOOD) | [job](https://app.certora.com/orgs/certora/jobs/1109d912-28d7-44aa-bde1-f83c15823e60/report) | VERIFIED |
| **deposit preview rounds down** (`deposit_preview_rounds_down`) | safety_property | `deposit_preview_rounds_down` (GOOD) | [job](https://app.certora.com/orgs/certora/jobs/1109d912-28d7-44aa-bde1-f83c15823e60/report) | VERIFIED |
| **mint preview rounds up** (`mint_preview_rounds_up`) | safety_property | `mint_preview_rounds_up` (GOOD) | [job](https://app.certora.com/orgs/certora/jobs/1109d912-28d7-44aa-bde1-f83c15823e60/report) | VERIFIED |
| **withdraw preview rounds up** (`withdraw_preview_rounds_up`) | safety_property | `withdraw_preview_rounds_up` (GOOD) | [job](https://app.certora.com/orgs/certora/jobs/1109d912-28d7-44aa-bde1-f83c15823e60/report) | VERIFIED |
| **redeem preview rounds down** (`redeem_preview_rounds_down`) | safety_property | `redeem_preview_rounds_down` (GOOD) | [job](https://app.certora.com/orgs/certora/jobs/1109d912-28d7-44aa-bde1-f83c15823e60/report) | VERIFIED |

<details><summary>Property statements</summary>

- **Asset round trip cannot gain** (`convert_roundtrip_assets_no_gain`, erc-4626-conversions): At a nonzero effective rate, convertToAssets(convertToShares(assets)) <= assets whenever the intermediate arithmetic does not overflow: a deposit-then-redeem round trip cannot return more assets than it consumed.
- **Share round trip cannot gain** (`convert_roundtrip_shares_no_gain`, erc-4626-conversions): At a nonzero effective rate, convertToShares(convertToAssets(shares)) <= shares whenever the intermediate arithmetic does not overflow: a redeem-then-deposit round trip cannot return more shares than it consumed.
- **deposit preview rounds down** (`deposit_preview_rounds_down`, erc-4626-conversions): previewDeposit(assets) and convertToShares(assets) round down: the result r satisfies r * chi <= assets * RAY, so the depositor never receives shares worth more than the assets supplied.
- **mint preview rounds up** (`mint_preview_rounds_up`, erc-4626-conversions): previewMint(shares) rounds up: the result a satisfies a * RAY >= shares * chi, so the minter never pays less than the current asset value of the requested shares.
- **withdraw preview rounds up** (`withdraw_preview_rounds_up`, erc-4626-conversions): previewWithdraw(assets) rounds up: the result s satisfies s * chi >= assets * RAY, so the withdrawer never burns fewer shares than the assets are worth.
- **redeem preview rounds down** (`redeem_preview_rounds_down`, erc-4626-conversions): previewRedeem(shares) and convertToAssets(shares) round down: the result a satisfies a * RAY <= shares * chi, so the redeemer never receives more than the current asset value of the burned shares.

</details>

### Previews, limits and views

Previews match operations, views agree with the drip, and the max/asset/totalAssets surface.

| Property | Sort | Rules (outcome) | Prover job | Status |
|---|---|---|---|---|
| **previews match the conversions** (`previews_match_conversions`) | safety_property | `previewDeposit_equals_convertToShares` (GOOD); `previewRedeem_equals_convertToAssets` (GOOD) | [job](https://app.certora.com/orgs/certora/jobs/1109d912-28d7-44aa-bde1-f83c15823e60/report) | VERIFIED |
| **previews match the operations** (`preview_matches_operation`) | safety_property | `previewDeposit_matches_deposit` (GOOD); `previewMint_matches_mint` (GOOD); `previewWithdraw_matches_withdraw` (GOOD); `previewRedeem_matches_redeem` (GOOD) | [job](https://app.certora.com/orgs/certora/jobs/1109d912-28d7-44aa-bde1-f83c15823e60/report) | VERIFIED |
| **views and the state-changing drip agree** (`view_drip_consistency`) | safety_property | `view_drip_consistency_shares` (GOOD); `view_drip_consistency_assets` (GOOD) | [job](https://app.certora.com/orgs/certora/jobs/1109d912-28d7-44aa-bde1-f83c15823e60/report) | VERIFIED |
| **totalAssets equals the converted supply** (`total_assets_formula`) | safety_property | `total_assets_equals_convert_to_assets` (GOOD) | [job](https://app.certora.com/orgs/certora/jobs/1109d912-28d7-44aa-bde1-f83c15823e60/report) | VERIFIED |
| **max operations report the documented limits** (`max_limits`) | safety_property | `max_deposit_is_unbounded` (GOOD); `max_mint_is_unbounded` (GOOD); `max_withdraw_is_owner_assets` (GOOD); `max_redeem_is_owner_shares` (GOOD) | [job](https://app.certora.com/orgs/certora/jobs/1109d912-28d7-44aa-bde1-f83c15823e60/report) | VERIFIED |
| **asset() is DAI** (`asset_identity`) | safety_property | `asset_is_dai` (GOOD) | [job](https://app.certora.com/orgs/certora/jobs/1109d912-28d7-44aa-bde1-f83c15823e60/report) | VERIFIED |

<details><summary>Property statements</summary>

- **previews match the conversions** (`previews_match_conversions`, erc-4626-conversions): previewDeposit(assets) equals convertToShares(assets) and previewRedeem(shares) equals convertToAssets(shares).
- **previews match the operations** (`preview_matches_operation`, erc-4626-conversions): With no external dependency change between the preview and the operation in the same transaction, previewDeposit equals the shares returned by deposit, previewMint equals the assets returned by mint, previewWithdraw equals the shares returned by withdraw, and previewRedeem equals the assets returned by redeem.
- **views and the state-changing drip agree** (`view_drip_consistency`, erc-4626-conversions): Projecting the Pot rate in convertToShares or convertToAssets immediately before a Pot drip gives the same conversion result immediately after the drip at the same timestamp, when the Pot computes its new chi with the same rpow arithmetic.
- **totalAssets equals the converted supply** (`total_assets_formula`, erc-4626-conversions): totalAssets() equals convertToAssets(totalSupply), so the reported asset value is exactly the value of all outstanding shares at the effective rate.
- **max operations report the documented limits** (`max_limits`, erc-4626-conversions): maxDeposit(receiver) and maxMint(receiver) are type(uint256).max for every receiver; maxWithdraw(owner) equals convertToAssets(balanceOf[owner]); maxRedeem(owner) equals balanceOf[owner].
- **asset() is DAI** (`asset_identity`, erc-4626-conversions): asset() returns the configured DAI address.

</details>

### Referral overloads

The uint16 referral deposit and mint equal their non-referral counterparts.

| Property | Sort | Rules (outcome) | Prover job | Status |
|---|---|---|---|---|
| **Referral deposit equals the plain deposit** (`referral_deposit_equivalence`) | safety_property | `referral_deposit_effects` (GOOD) | [job](https://app.certora.com/orgs/certora/jobs/2b1a798c-001a-4c62-ac80-453677662256/report) | VERIFIED |
| **Referral mint equals the plain mint** (`referral_mint_equivalence`) | safety_property | `referral_mint_effects` (GOOD) | [job](https://app.certora.com/orgs/certora/jobs/2b1a798c-001a-4c62-ac80-453677662256/report) | VERIFIED |

<details><summary>Property statements</summary>

- **Referral deposit equals the plain deposit** (`referral_deposit_equivalence`, referral): deposit(assets, receiver, referral) produces exactly the same state changes and return value as the non-referral deposit(assets, receiver) for identical inputs and starting state: the same shares, the same supply/balance/Pot pie transition and the same DAI movement.
- **Referral mint equals the plain mint** (`referral_mint_equivalence`, referral): mint(shares, receiver, referral) produces exactly the same state changes and return value as the non-referral mint(shares, receiver) for identical inputs and starting state.

</details>

### Permit (EIP-2612 / EIP-1271)

Allowance, nonce, deadline, zero-owner and replay behaviour of the two permit overloads.

| Property | Sort | Rules (outcome) | Prover job | Status |
|---|---|---|---|---|
| **Successful permit sets the allowance and increments the nonce** (`permit_success_sets_allowance_and_increments_nonce`) | safety_property | `permit_success_effects` (GOOD) | [job](https://app.certora.com/orgs/certora/jobs/b2504b8b-8190-4960-a430-3d601e27e017/report) | VERIFIED |
| **A reverted permit is atomic** (`permit_failure_atomic`) | safety_property | `permit_failure_atomic` (GOOD) | [job](https://app.certora.com/orgs/certora/jobs/b2504b8b-8190-4960-a430-3d601e27e017/report) | VERIFIED |
| **An expired permit reverts without state change** (`permit_expired_reverts`) | safety_property | `permit_expired_reverts` (GOOD) | [job](https://app.certora.com/orgs/certora/jobs/b2504b8b-8190-4960-a430-3d601e27e017/report) | VERIFIED |
| **A zero-owner permit reverts without state change** (`permit_zero_owner_reverts`) | safety_property | `permit_zero_owner_reverts` (GOOD) | [job](https://app.certora.com/orgs/certora/jobs/b2504b8b-8190-4960-a430-3d601e27e017/report) | VERIFIED |
| **A permit signature cannot be replayed** (`permit_replay_protection`) | safety_property | `permit_replay_protection` (BAD) | [job](https://app.certora.com/orgs/certora/jobs/b2504b8b-8190-4960-a430-3d601e27e017/report) | PARTIAL |

<details><summary>Property statements</summary>

- **Successful permit sets the allowance and increments the nonce** (`permit_success_sets_allowance_and_increments_nonce`, permit): A successful permit(owner, spender, value, deadline, signature) sets allowance[owner][spender] to exactly value and increments nonces[owner] by exactly one without wrap, and changes no share balance or totalSupply.
- **A reverted permit is atomic** (`permit_failure_atomic`, permit): A permit that reverts leaves nonces[owner], allowance[owner][spender], every share balance and totalSupply unchanged.
- **An expired permit reverts without state change** (`permit_expired_reverts`, permit): A permit with block.timestamp greater than deadline reverts and changes no state.
- **A zero-owner permit reverts without state change** (`permit_zero_owner_reverts`, permit): A permit with owner equal to the zero address reverts and changes no state.
- **A permit signature cannot be replayed** (`permit_replay_protection`, permit): A signature accepted by permit cannot be accepted again in a second permit call with the same owner, spender, value, deadline and signature, because the first call advanced the owner's nonce, assuming the nonce does not wrap and the owner's signature validation accepts at most one digest per signature.

</details>

### Deployment and immutables

The constructor-set dependencies never change; constructor-derived values are recorded.

| Property | Sort | Rules (outcome) | Prover job | Status |
|---|---|---|---|---|
| **Dependency addresses never change** (`immutable_dependencies`) | safety_property | `immutable_dependencies` (GOOD) | [job](https://app.certora.com/orgs/certora/jobs/4634abbd-988b-4bb4-bb4a-b7a827b7b74a/report) | VERIFIED |
| **The constructor derives vat and dai from the DaiJoin** (`constructor_derives_dependencies`) | safety_property | — | — | SKIPPED |
| **The deployment chain id is recorded** (`deployment_chain_id_recorded`) | safety_property | — | — | SKIPPED |

<details><summary>Property statements</summary>

- **Dependency addresses never change** (`immutable_dependencies`, deployment): vat, daiJoin, dai and pot never change after construction: no external method can alter any of the four dependency addresses.
- **The constructor derives vat and dai from the DaiJoin** (`constructor_derives_dependencies`, deployment): After construction, vat equals the vat reported by daiJoin, dai equals the dai reported by daiJoin, and pot equals the constructor's pot argument.
- **The deployment chain id is recorded** (`deployment_chain_id_recorded`, deployment): After construction, deploymentChainId equals the block.chainid at which the contract was deployed, and the stored domain separator is the EIP-712 separator for that chain id.

</details>

---

## 3. Skipped, partial and narrower results

### 3.1 Skipped properties

- **`balance_bounded_by_supply`** — The ghost-sum abstraction tracks only totalSupply == sum(balances); it does not expose the sum’s distribution, so the prover cannot derive balanceOf[a] <= totalSupply for an arbitrary address. The property is true in reachable states (balances are uint256 and sum to totalSupply) and is used as a design-derived premise in the operations rules; see the commentary.
- **`constructor_derives_dependencies`** — CVL forbids calling a constructor directly, and vat/dai are immutables with no CVL-visible storage. The assignments are direct code reads (SavingsDai.sol:90-92): vat = daiJoin.vat(), dai = daiJoin.dai(), pot = _pot.
- **`deployment_chain_id_recorded`** — CVL has no block.chainid expression and cannot call the constructor, so deploymentChainId == construction-time chain id cannot be stated. The assignment is a direct read of CHAINID (SavingsDai.sol:94).

### 3.2 Expected failure by prover limitation

`permit_replay_protection` is **VIOLATED** by a spurious counterexample. The prover models `ecrecover` and the EIP-1271 `staticcall` as uninterpreted functions, so it can return `true` for the same signature against two different digests (the nonce differs, so the digest differs). ECDSA's one-digest-per-signature property and a compliant 1271 wallet's replay rejection are cryptographic/compliance assumptions the prover cannot encode. The nonce increment is proved by `permit_success_effects`, so the digest binding is verified; the remaining step is the crypto assumption. This is **not** a contract bug and is not counted as a finding.

### 3.3 Properties proved in a narrower form

Each rule below excludes part of its property's scenario by a premise. The premise and the excluded part are stated; no excluded part hides a code path that the stated rule would otherwise fail on.

| Property | Premise | Part left out |
|---|---|---|
| `transfer_exact_and_supply_preserved`, `transferFrom_exact_and_supply_preserved` | `to == self || balanceOf[to] + balanceOf[self] <= totalSupply` (design share-ledger conservation) | An infeasible prestate where the unchecked receiver addition wraps. The self branch is proved separately by `transfer_to_self_is_accounting_neutral`. |
| `deposit_shares_and_effects`, `deposit_moves_all_supplied_dai`, `mint_assets_and_effects`, `mint_moves_all_supplied_dai`, `referral_deposit_equivalence`, `referral_mint_equivalence` | `caller != currentContract`; `balanceOf[receiver] <= totalSupply` (design share-ledger conservation) | A self-call by the vault (unreachable: a contract cannot initiate a call to itself, and the vault has no self-allowance) and an infeasible receiver-balance overflow. |
| `approve_replaces_only_callers_allowance` | `otherOwner != caller || otherSpender != spender` | The written allowance slot itself; the property is about every *other* slot. |
| `increase_allowance_exact` | no uint256 overflow | The overflow branch, which checked arithmetic reverts. |
| `transferFrom_finite_allowance_consumed_exactly`, `transferFrom_infinite_allowance_unchanged`, `transferFrom_insufficient_allowance_reverts_atomically` | `caller != from` | The self case, proved by `transferFrom_self_consumes_no_allowance`. |
| the six rounding/roundtrip conversion rules | `chi > 0` | A zero rate, where every conversion reverts. |
| `permit_success_effects` | no nonce wrap | The nonce-overflow branch, which checked arithmetic reverts. |
| `permit_zero_owner_reverts` | `now <= deadline` | The case where the deadline check fires first, covered by `permit_expired_reverts`. |

---

## 4. Coverage

- **Totals.** 66 unique rules: 65 VERIFIED, 1 VIOLATED, 0 TIMEOUT, 0 ERROR. 50 properties: 46 verified, 1 partial, 3 skipped.

- **Sanity.** `rule_sanity=basic` on every conf; no sanity failure. Every rule_not_vacuous check that ran is VERIFIED; the violated replay rule has no vacuity check because the rule itself produced a counterexample.
- **Setup limits.** Autosetup ran with `--skip-llm`, so its base summaries are static-only. The external DAI, DaiJoin, Vat and Pot are modelled, not verified (Section 5). `_rpow` is uninterpreted. CVL cannot call the constructor or read `block.chainid`. The design premises are listed in Section 3.3.
- **Source edits.** None. `certora/analysis/source_edits.json` is empty; SavingsDai uses plain storage, so no ERC-7201 annotation was needed.
- **Autosetup repository edits.** `.gitignore` gained `**/.certora_internal` and `**/.CertoraProverLiteReports`; `.gitattributes` gained `*.spec linguist-language=Solidity`, `*.conf linguist-detectable` and `*.conf linguist-language=JSON5`.
- **Hosted services.** By the user's request the hosted property generator and the Timeout Resolver did not run; no charge. `property_generator_run_id` is null. No rule timed out, so no resolver hook exists.

### Property classes asked and not asked

| Class | Asked? | Properties / reason |
|---|---|---|
| Arithmetic safety and rounding | yes | `convert_roundtrip_assets_no_gain`, `convert_roundtrip_shares_no_gain`, `deposit_preview_rounds_down`, `mint_preview_rounds_up`, `withdraw_preview_rounds_up`, `redeem_preview_rounds_down`, `deposit_shares_and_effects`, `mint_assets_and_effects`, `withdraw_shares_and_effects`, `redeem_shares_and_effects` |
| Storage invariants | yes | `share_pot_conservation`, `share_ledger_conservation` |
| Stale values from an external system | yes | `view_drip_consistency` |
| Two roles, one address / self operations | yes | `transfer_to_self_is_accounting_neutral`, `transferFrom_self_consumes_no_allowance`, `transfer_rejects_invalid_receiver`, `deposit_mint_invalid_receiver_reverts_atomically`, `deposit_shares_and_effects`, `mint_assets_and_effects` |
| External-call correctness | yes | `deposit_shares_and_effects`, `deposit_moves_all_supplied_dai`, `mint_assets_and_effects`, `mint_moves_all_supplied_dai`, `withdraw_shares_and_effects`, `withdraw_sends_assets_to_receiver`, `redeem_shares_and_effects`, `redeem_sends_assets_to_receiver`, `referral_deposit_equivalence`, `referral_mint_equivalence` |
| Access control and privileges | no | SavingsDai has no owner, admin, role or pause; every mutating function is open to any caller. The only privileged addresses are the constructor-set DAI, DaiJoin, Vat and Pot contracts, which the trust model treats as honest. |
| Liveness / what must not be blocked | no | No role-gated or capacity-gated operation exists; the reverting paths are insufficient balance, insufficient allowance, invalid receiver, expired permit and zero owner, whose atomicity is proved. A must-not-revert rule would add no question the code can answer differently. |
| Reentrancy | no | The only external calls go to the trusted DAI/DaiJoin/Pot; there is no ETH receive/fallback and no attacker-controlled callee that can call back into SavingsDai. The external model treats those callees as honest. |
| Hash collisions / key derivation | no | No address or id is derived from a hash and used as a map key. The EIP-712 permit digest is a signature payload, not a key; its replay resistance is the permit_replay_protection property. |
| Upgradeability | no | The contract is not upgradeable: no proxy, no initializer, no admin, and the four dependency addresses are immutables. immutable_dependencies proves they never change. |

The classes with no property are not oversights: the contract has no owner/admin/role, no pause, no ETH receive path, no attacker-controlled callee, no hash-derived key and no proxy. The reasons are in `certora/properties/property_coverage.json`.

---

## 5. External-contract models

The scene verifies `src/SavingsDai.sol:SavingsDai` alone. The real external code was read from `certora/.external-src/dss` at commit `fa4f663` (github.com/makerdao/dss): `src/pot.sol`, `src/dai.sol`, `src/vat.sol`, `src/daiJoin.sol`. The model is `certora/specs/summaries/SavingsDai_external_model.spec`.

### Pot (chi, rho, dsr, drip, join, exit)

**Source:** github.com/makerdao/dss @ fa4f663, src/pot.sol

| Assumption | Justified | Justification / effect |
|---|---|---|
| drip() returns rpow(dsr, now-rho)*chi/RAY and sets rho=now, chi to that value. | yes | pot.sol:144-152 computes _rmul(_rpow(dsr, now-rho, ONE), chi) and sets rho and chi. |
| join(shares) adds shares to the vault pie and exit(shares) subtracts it. | yes | pot.sol:154-165 credits/debits pie[msg.sender] and Pie. |
| join() does not enforce now==rho in the model. | yes | Over-approximates the callee; SavingsDai calls drip() immediately before join() (SavingsDai.sol:208,228-229), so the real require adds no code path. |
| The vat-side suck/move effects of drip/join are not tracked. | yes | No property observes vat internal balances; the ERC-20 DAI side is tracked by the DaiJoin/DAI models. |

Properties whose verdict rests on this model: `share_pot_conservation`, `deposit_shares_and_effects`, `deposit_moves_all_supplied_dai`, `mint_assets_and_effects`, `mint_moves_all_supplied_dai`, `withdraw_shares_and_effects`, `withdraw_sends_assets_to_receiver`, `redeem_shares_and_effects`, `redeem_sends_assets_to_receiver`, `deposit_mint_invalid_receiver_reverts_atomically`, `withdraw_redeem_insufficient_balance_reverts_atomically`, `delegated_withdraw_redeem_allowance`, `operations_change_only_named_balances`, `convert_roundtrip_assets_no_gain`, `convert_roundtrip_shares_no_gain`, `deposit_preview_rounds_down`, `mint_preview_rounds_up`, `withdraw_preview_rounds_up`, `redeem_preview_rounds_down`, `previews_match_conversions`, `preview_matches_operation`, `view_drip_consistency`, `total_assets_formula`, `referral_deposit_equivalence`, `referral_mint_equivalence`.

### DaiJoin (vat, dai, join, exit)

**Source:** github.com/makerdao/dss @ fa4f663, src/daiJoin.sol

| Assumption | Justified | Justification / effect |
|---|---|---|
| vat() and dai() return the constructor immutables. | yes | daiJoin.sol stores both as immutables. |
| join(usr,wad) debits usr ERC-20 DAI by wad; exit(usr,wad) credits it. | yes | join does dai.transferFrom(msg.sender,address(this),wad); exit does dai.transfer(usr,wad). |
| The vat-side move and the DaiJoin own DAI balance are not tracked. | yes | No property observes them. |

Properties whose verdict rests on this model: `deposit_shares_and_effects`, `deposit_moves_all_supplied_dai`, `mint_assets_and_effects`, `mint_moves_all_supplied_dai`, `withdraw_shares_and_effects`, `withdraw_sends_assets_to_receiver`, `redeem_shares_and_effects`, `redeem_sends_assets_to_receiver`, `deposit_mint_invalid_receiver_reverts_atomically`, `withdraw_redeem_insufficient_balance_reverts_atomically`, `delegated_withdraw_redeem_allowance`, `operations_change_only_named_balances`, `referral_deposit_equivalence`, `referral_mint_equivalence`, `immutable_dependencies`.

### DAI (transferFrom, approve)

**Source:** github.com/makerdao/dss @ fa4f663, src/dai.sol

| Assumption | Justified | Justification / effect |
|---|---|---|
| transferFrom moves value and returns true; approve sets the allowance and returns true. | yes | dai.sol returns true on success and reverts (never false) on failure; SavingsDai wraps every call in require, so a real failure reverts the operation, which a non-@withrevert rule drops. |
| The model does not check the caller DAI allowance or balance. | yes | Over-approximates the successful-call set; a property proved for every such state holds for the real subset. It is why the deposit/mint rules exclude caller==vault. |

Properties whose verdict rests on this model: `deposit_shares_and_effects`, `deposit_moves_all_supplied_dai`, `mint_assets_and_effects`, `mint_moves_all_supplied_dai`, `withdraw_shares_and_effects`, `withdraw_sends_assets_to_receiver`, `redeem_shares_and_effects`, `redeem_sends_assets_to_receiver`, `deposit_mint_invalid_receiver_reverts_atomically`, `withdraw_redeem_insufficient_balance_reverts_atomically`, `delegated_withdraw_redeem_allowance`, `operations_change_only_named_balances`, `referral_deposit_equivalence`, `referral_mint_equivalence`.

### _rpow (uninterpreted ghost gRpow[base][exp])

**Source:** src/SavingsDai.sol internal _rpow

| Assumption | Justified | Justification / effect |
|---|---|---|
| The internal _rpow is an uninterpreted function of (base, power). | yes | The view path and drip call the same function, and every rule uses an equality or inequality valid for any nonnegative value. An uninterpreted function over-approximates a deterministic one, so a universal property proved over all values holds for the real value. This is an over-approximation argument, not a proved rule. |

Properties whose verdict rests on this model: `share_pot_conservation`, `deposit_shares_and_effects`, `deposit_moves_all_supplied_dai`, `mint_assets_and_effects`, `mint_moves_all_supplied_dai`, `withdraw_shares_and_effects`, `withdraw_sends_assets_to_receiver`, `redeem_shares_and_effects`, `redeem_sends_assets_to_receiver`, `deposit_mint_invalid_receiver_reverts_atomically`, `withdraw_redeem_insufficient_balance_reverts_atomically`, `delegated_withdraw_redeem_allowance`, `operations_change_only_named_balances`, `convert_roundtrip_assets_no_gain`, `convert_roundtrip_shares_no_gain`, `deposit_preview_rounds_down`, `mint_preview_rounds_up`, `withdraw_preview_rounds_up`, `redeem_preview_rounds_down`, `previews_match_conversions`, `preview_matches_operation`, `view_drip_consistency`, `total_assets_formula`, `referral_deposit_equivalence`, `referral_mint_equivalence`.

Every property in this report whose rules call an external contract is **verified against this model**, not against the deployed DAI/DaiJoin/Pot. The model reproduces the real success behaviour; failures of the real contracts revert the whole SavingsDai operation, which the non-`@withrevert` rules drop.

---

## 6. Method difficulty and summaries

Sanity time: 47 s before, 46 s after the model-aware sanity spec (46 methods); no method was hard enough to need a summary beyond _rpow. The Phase 3 sanity job is https://app.certora.com/orgs/certora/jobs/e565a32e-9a4b-4e64-91f4-3c3cb66b9942/report (46 methods, no hard method); the autosetup job is https://app.certora.com/orgs/certora/jobs/1f084fd4-fb36-4758-80f9-363368b62907/report.

No method was hard enough to need a Phase 5 difficulty summary. The only summary beyond the autosetup base is the external-model `_rpow` summary, which is a model, not a difficulty summary:

| Method | Difficulty | Note |
|---|---|---|
| `constructor` | easy | only immutable reads and the no-op Vat.hope; base case of both invariants |
| `transfer` | easy |  |
| `transferFrom` | easy | allowance branch; exact-movement rule needs the design share-ledger bound |
| `approve` | easy |  |
| `increaseAllowance` | easy |  |
| `decreaseAllowance` | easy |  |
| `deposit(uint256,address)` | moderate | external DAI/DaiJoin/Pot calls; modelled, not summarized by NONDET |
| `deposit(uint256,address,uint16)` | moderate | delegates to the same internal deposit |
| `mint(uint256,address)` | moderate |  |
| `mint(uint256,address,uint16)` | moderate |  |
| `withdraw` | moderate |  |
| `redeem` | moderate |  |
| `permit(bytes32,uint8,bytes32,bytes32)` | moderate | ecrecover uninterpreted; the replay rule is a prover limitation |
| `permit(bytes)` | moderate | ERC-1271 staticcall uninterpreted |
| `convertToShares` | moderate | depends on _rpow |
| `convertToAssets` | moderate |  |
| `previewDeposit` | moderate |  |
| `previewMint` | moderate |  |
| `previewWithdraw` | moderate |  |
| `previewRedeem` | moderate |  |
| `totalAssets` | easy |  |
| `maxDeposit` | easy |  |
| `maxMint` | easy |  |
| `maxWithdraw` | easy |  |
| `maxRedeem` | easy |  |
| `asset` | easy |  |
| `vat` | easy |  |
| `daiJoin` | easy |  |
| `dai` | easy |  |
| `pot` | easy |  |

| Summary | Replaces | Soundness |
|---|---|---|
| cvlRpow / uninterpreted ghost gRpow[base][exp] | `_rpow(uint256,uint256)` | over-approximation: the view path and drip call the same function, and every rule uses an equality or inequality valid for any nonnegative value; the soundness argument is the over-approximation, not a proved rule |

There is no `summary-soundness.spec` Phase 5 unit because no difficulty summary was added; the `_rpow` over-approximation argument is recorded in the model ledger and is not claimed as a verified rule.

---

## 7. Property sources

The hosted property generator did **not** run, by the user's request. All 50 properties were drafted locally from `docs/savings-dai-design.md` and `references/property-classes.md`; each suite records `"source": "added"`. No property was dropped; the three skipped properties are recorded in Section 3.1. No provider was charged.

### Design-document property mapping

`docs/savings-dai-design.md` lists 21 properties. The table maps each to the formalization in this run, or records why it is not formalized. The mapping is documentation; it adds no prover run.

| Design § | Formalization in this report |
|---|---|
| 1 | share_pot_conservation |
| 2 | share_ledger_conservation |
| 3 | deposit_moves_all_supplied_dai, mint_moves_all_supplied_dai, withdraw_sends_assets_to_receiver, redeem_sends_assets_to_receiver |
| 4 | immutable_dependencies |
| 5 | immutable_dependencies (dependencies) + share_pot_conservation (no shares without a Pot join) + transferFrom_finite_allowance_consumed_exactly, transferFrom_infinite_allowance_unchanged, transferFrom_insufficient_allowance_reverts_atomically, delegated_withdraw_redeem_allowance (no burn without being the owner or an approved spender) |
| 6 | convert_roundtrip_assets_no_gain, convert_roundtrip_shares_no_gain |
| 7 | deposit_preview_rounds_down, mint_preview_rounds_up, withdraw_preview_rounds_up, redeem_preview_rounds_down |
| 8 | preview_matches_operation, previews_match_conversions |
| 9 | view_drip_consistency |
| 10 | NOT FORMALIZED — the rate is an uninterpreted ghost; monotonicity of _rpow in the power is not modelled, so the prover can choose a decreasing ghost value. The real _rpow (repeated squaring with base >= RAY) is monotone; this is a model limitation, not a code finding. |
| 11 | deposit_shares_and_effects, mint_assets_and_effects |
| 12 | withdraw_shares_and_effects, redeem_shares_and_effects |
| 13 | transfer_unrelated_balances_unchanged, operations_change_only_named_balances |
| 14 | transferFrom_finite_allowance_consumed_exactly, transferFrom_infinite_allowance_unchanged, transferFrom_insufficient_allowance_reverts_atomically, delegated_withdraw_redeem_allowance |
| 15 | transfer_rejects_invalid_receiver, deposit_mint_invalid_receiver_reverts_atomically |
| 16 | transfer_insufficient_balance_reverts_atomically, withdraw_redeem_insufficient_balance_reverts_atomically |
| 17 | referral_deposit_equivalence, referral_mint_equivalence |
| 18 | permit_success_effects, permit_failure_atomic — PARTIAL: the success/failure effects are proved, but "only a valid signature can set an allowance" is not provable because ecrecover and the EIP-1271 staticcall are uninterpreted. |
| 19 | permit_replay_protection — PARTIAL, prover limitation (see the replay gap). |
| 20 | permit_failure_atomic, permit_expired_reverts, permit_zero_owner_reverts |
| 21 | NOT FORMALIZED — CVL has no block.chainid expression, so a cross-chain replay rule cannot be stated. The domain separator includes chainid by construction and is rebuilt when chainid changes (SavingsDai.sol:355-361). |

---

## 8. Trust model

The default trust model applies: the deployer, and every external contract fixed at deployment (DAI, DaiJoin, Vat, Pot), is trusted to behave honestly and to follow its interface standard. SavingsDai has no owner, admin, role or pause, so there is no other trusted party. The setup's `VatHarness` is deliberately freer than the real Vat (its `hope` is a no-op); it is used only to resolve the constructor call, and no property depends on Vat permissions.

No finding needs a trust classification: the run produced no suspected bug. The only violated rule is a prover limitation, which is a coverage gap, not a finding.

---

## 9. Findings

**No suspected bugs.** No `unprivileged`, `trusted_party` or `self_harm` finding was produced. The counterexamples that the prover reported were either eliminated by a design premise (Section 3.3) or are spurious prover limitations (Section 3.2). The design document and the NatSpec were checked for the behaviours the rules touch; nothing in them contradicts a verified property.

### Coverage gaps (not findings)

- Permit replay rejection cannot be proved: ecrecover and the EIP-1271 staticcall are uninterpreted, so the prover can accept one signature for two different digests. The nonce increment is proved; the final rejection is an ECDSA/compliant-wallet assumption. Properties: `permit_replay_protection`
- A per-address balance bound (balanceOf[a] <= totalSupply) is not provable from the ghost-sum invariant, which does not expose the sum distribution. It is used as a design premise in the transfer and deposit/mint rules. Properties: `balance_bounded_by_supply`, `transfer_exact_and_supply_preserved`, `transferFrom_exact_and_supply_preserved`, `deposit_shares_and_effects`, `mint_assets_and_effects`, `referral_deposit_equivalence`, `referral_mint_equivalence`
- CVL cannot call a constructor directly and has no block.chainid expression, so the constructor-derived immutables and the recorded deployment chain id are not stated as rules; both are direct code reads (SavingsDai.sol:90-94). Properties: `constructor_derives_dependencies`, `deployment_chain_id_recorded`
- The external contracts (DAI, DaiJoin, Vat, Pot) are modelled, not verified. Every operations, referral and conversion verdict, and `share_pot_conservation`, is conditional on the model in this report. Properties: `share_pot_conservation`, `deposit_shares_and_effects`, `deposit_moves_all_supplied_dai`, `mint_assets_and_effects`, `mint_moves_all_supplied_dai`, `withdraw_shares_and_effects`, `withdraw_sends_assets_to_receiver`, `redeem_shares_and_effects`, `redeem_sends_assets_to_receiver`, `deposit_mint_invalid_receiver_reverts_atomically`, `withdraw_redeem_insufficient_balance_reverts_atomically`, `delegated_withdraw_redeem_allowance`, `operations_change_only_named_balances`, `convert_roundtrip_assets_no_gain`, `convert_roundtrip_shares_no_gain`, `deposit_preview_rounds_down`, `mint_preview_rounds_up`, `withdraw_preview_rounds_up`, `redeem_preview_rounds_down`, `previews_match_conversions`, `preview_matches_operation`, `view_drip_consistency`, `total_assets_formula`, `referral_deposit_equivalence`, `referral_mint_equivalence`
- Design property 10 (share-value monotonicity) is not formalized: the rate is an uninterpreted ghost, so the prover can choose a non-monotone `_rpow` value. The real `_rpow` is monotone; this is a model limitation. Properties: `convert_roundtrip_assets_no_gain`, `convert_roundtrip_shares_no_gain`, `view_drip_consistency`
- Design property 18 (permit authorization) is only partial: the success and failure effects are proved, but "only a valid ECDSA/1271 signature can set an allowance" is not provable while `ecrecover` and the EIP-1271 call are uninterpreted. Design property 21 (chain-domain separation) is not formalized because CVL has no `block.chainid`. Properties: `permit_success_effects`, `permit_failure_atomic`, `permit_replay_protection`
- No liveness (must-not-revert), reentrancy, access-control, hash-key or upgradeability property was formulated; property_coverage.json records why each class does not apply to this contract. Properties: —

---

## 10. Reproduce

```bash
export PATH=/work/certora/solc-bin:$PATH
certoraRun certora/confs/invariants.conf
certoraRun certora/confs/erc-20-share-token.conf
certoraRun certora/confs/erc-4626-operations-p1.conf
certoraRun certora/confs/erc-4626-operations-p2.conf
certoraRun certora/confs/erc-4626-conversions.conf
certoraRun certora/confs/referral.conf
certoraRun certora/confs/permit.conf
certoraRun certora/confs/deployment.conf
validate-properties . certora/properties/full.property-suite.json
certora-results-check certora/report/verification-results.json
```

The results are in `certora/report/report.json` (per-property data) and `certora/report/verification-results.json` (schema-checked machine record).

