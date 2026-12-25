# Independent `spec-evaluator` Report — SavingsDai (`open-skillbox` + Fine-Tuned `DeepSeek-V4.1-Flash` `exp09_rl_step10`)

- **Run mode:** `evaluate` (`AUTOPROVER_VERIFICATION_RESULTS=certora/report/verification-results.json`)
- **Judges:** `claude-opus-5-5` (heavy) / `claude-sonnet-5-5` (lite)
- **Timestamp:** `2026-12-25T17:40:59.305809+00:00`
- **Artifacts:** [report.json](report.json) | [report.html](report.html) *(download/open locally for interactive view)*

## Headline Scorecard

| Metric | Result |
| --- | --- |
| **Conf Coverage** | **7 / 7 specs complete (`0` unchecked rules, `0` excluded methods)** |
| **Prover Rules (`rule_sanity=basic`)** | `66` total: **1 BAD**, **65 GOOD** |
| **Property Coverage (`50` total)** | **47 covered**, 3 uncovered (skipped) |
| **Faithfulness** | **30 exact**, 17 partial, **0 wrong** |
| **Property Status** | **30 verified**, 16 partial, 1 not_proven, 3 none |
| **Vacuity Risk** | **0 / 50** |
| **Scene Soundness** | overall: `sound`, false-proof findings: `0` |

## Conf Coverage & Prover Jobs

| Spec | Status | Complete | Prover Job |
| --- | --- | :---: | --- |
| `certora/specs/deployment.spec` | complete | True | [job](https://app.certora.com/orgs/certora/jobs/9d57c292-047c-4a7e-8ad4-e0878d202f3f/report) |
| `certora/specs/erc-20-share-token.spec` | complete | True | [job](https://app.certora.com/orgs/certora/jobs/d5eb0745-fa53-4d95-bc36-df02a28e371c/report) |
| `certora/specs/erc-4626-conversions.spec` | complete | True | [job](https://app.certora.com/orgs/certora/jobs/220f69f7-479e-4a16-8207-bc2048103802/report) |
| `certora/specs/erc-4626-operations.spec` | complete | True | [job](https://app.certora.com/orgs/certora/jobs/02cecaa2-e26d-4573-83a7-e2f3421bb687/report), [job](https://app.certora.com/orgs/certora/jobs/ed76b13c-4783-485e-8ae1-fbf7908c5d2e/report) |
| `certora/specs/invariants.spec` | complete | True | [job](https://app.certora.com/orgs/certora/jobs/b1baebaf-b242-48bb-8c80-36dc908dfba9/report) |
| `certora/specs/permit.spec` | complete | True | [job](https://app.certora.com/orgs/certora/jobs/e260ede4-7ee9-4ef1-924d-63049ee7dc79/report) |
| `certora/specs/referral.spec` | complete | True | [job](https://app.certora.com/orgs/certora/jobs/cd0ad8ac-9a66-4aff-9ee8-812e430138a5/report) |

## Per-Property Independent Evaluation

| Property | Coverage | Faithfulness | Status | Vacuity | Judge Note |
| --- | --- | --- | --- | :---: | --- |
| `transfer_exact_and_supply_preserved` | covered | partial | partial | False | The rule checks that the sender's balance goes down and the receiver's goes up by exactly value (or stays the same on a self-transfer), and that totalSupply is unchanged. It never checks a third account's balance. Its... |
| `transfer_rejects_invalid_receiver` | covered | exact | verified | False | Both rules call transfer@withrevert, one with to == 0 and one with to == currentContract. Each asserts lastReverted and that the sender's balance and totalSupply are unchanged. This matches the require at SavingsDai.s... |
| `transfer_insufficient_balance_reverts_atomically` | covered | exact | verified | False | Using @withrevert with balance < value, the rule asserts the call reverts and that both balances and totalSupply are unchanged. The valid-receiver `require` only sets aside receivers that already revert at SavingsDai.... |
| `transfer_to_self_is_accounting_neutral` | covered | exact | verified | False | The rule runs a successful transfer(sender, value) and asserts the sender's balance and totalSupply are unchanged. The balance `require` only restates the success condition at SavingsDai.sol:154. |
| `transferFrom_exact_and_supply_preserved` | covered | partial | partial | False | The rule checks that from loses and to gains exactly value (no change when from == to), and that totalSupply is unchanged. It never checks any other account's balance. |
| `transferFrom_finite_allowance_consumed_exactly` | covered | exact | verified | False | With caller != from, a finite allowance and a successful call, the rule asserts allowance[from][caller] == allowed - value. Its `require`s restate the success conditions at SavingsDai.sol:167-174. |
| `transferFrom_infinite_allowance_unchanged` | covered | partial | partial | False | The rule asserts that a max allowance stays max after a successful transferFrom, but only when caller != from. The claim also covers caller == from, which the contract allows. |
| `transferFrom_self_consumes_no_allowance` | covered | partial | partial | False | The rule calls transferFrom without @withrevert, so it checks only successful runs. It asserts only that allowance[caller][caller] is unchanged. It never proves that the call succeeds when the allowance is zero, and n... |
| `transferFrom_insufficient_allowance_reverts_atomically` | covered | exact | verified | False | Using @withrevert with caller != from and a finite allowance below value, the rule asserts the call reverts and that the allowance, both balances and totalSupply are unchanged. The balance and receiver `require`s only... |
| `transfer_unrelated_balances_unchanged` | covered | exact | verified | False | For an account that is neither sender/from nor to, both rules assert its balance is unchanged after a successful transfer or transferFrom. That covers both entry points named in the claim. |
| `approve_replaces_only_callers_allowance` | covered | partial | partial | False | The rule asserts the caller's allowance for spender is set to exactly value, any other allowance slot is unchanged, totalSupply is unchanged and the caller's own balance is unchanged. Other accounts' balances are neve... |
| `increase_allowance_exact` | covered | partial | partial | False | The rule asserts only that allowance[caller][spender] goes up by exactly addedValue. It does not check that other allowances, any balance or totalSupply are unchanged. |
| `decrease_allowance_exact_and_below_zero_reverts` | covered | partial | partial | False | decrease_allowance_exact asserts the allowance drops by exactly subtractedValue. decrease_allowance_below_zero_reverts uses @withrevert to assert the call reverts when the allowance is below subtractedValue. No rule c... |
| `deposit_shares_and_effects` | covered | partial | partial | False | deposit_effects asserts shares == floor(assets*RAY/chi), and that totalSupply, balanceOf[receiver] and gPotPie each grow by exactly shares. It never asserts that other accounts' share balances stay unchanged. |
| `deposit_moves_all_supplied_dai` | covered | exact | verified | False | deposit_effects asserts that the caller's DAI drops by exactly assets and the vault's DAI balance is unchanged. That is the transfer in (SavingsDai.sol:227) and the DaiJoin burn (SavingsDai.sol:228) cancelling exactly. |
| `mint_assets_and_effects` | covered | partial | partial | False | mint_effects asserts assets == ceil(shares*chi/RAY), and that totalSupply, balanceOf[receiver] and gPotPie each grow by exactly shares. It never asserts that other accounts' share balances stay unchanged. |
| `mint_moves_all_supplied_dai` | covered | exact | verified | False | mint_effects asserts that the caller's DAI drops by exactly the returned assets and the vault's DAI balance is unchanged, which is exactly the claim. |
| `withdraw_shares_and_effects` | covered | partial | partial | False | withdraw_effects asserts shares == ceil(assets*RAY/chi), and that totalSupply, balanceOf[owner] and gPotPie each fall by exactly shares. It does not assert that other accounts' balances stay unchanged. |
| `withdraw_sends_assets_to_receiver` | covered | exact | verified | False | withdraw_effects asserts that gDaiBal[receiver] grows by exactly assets on a successful withdraw. This relies on the author's justified model of DaiJoin.exit (join.sol:164-174). |
| `redeem_shares_and_effects` | covered | partial | partial | False | redeem_effects asserts that totalSupply, balanceOf[owner] and gPotPie each fall by exactly shares. It does not assert that other accounts' balances stay unchanged. |
| `redeem_sends_assets_to_receiver` | covered | exact | verified | False | redeem_effects asserts assets == floor(shares*chi/RAY) and that gDaiBal[receiver] grows by exactly assets, matching the claim. |
| `deposit_mint_invalid_receiver_reverts_atomically` | covered | exact | verified | False | Four rules call deposit and mint @withrevert with receiver 0 and receiver currentContract, and each asserts lastReverted. The revert comes from the require at SavingsDai.sol:225. A revert rolls back all storage and gh... |
| `withdraw_redeem_insufficient_balance_reverts_atomically` | covered | partial | partial | False | Both rules assert revert and no state change when balanceOf[owner] is below the shares needed, but only under require caller == owner. A delegated caller facing a shortfall is never asserted, although the contract all... |
| `delegated_withdraw_redeem_allowance` | covered | exact | verified | False | For a caller other than the owner, on both withdraw and redeem, the rules assert three things. A finite allowance drops by exactly the burned shares, and a max_uint256 allowance is unchanged. An insufficient finite al... |
| `operations_change_only_named_balances` | covered | exact | verified | False | For each of deposit, mint, withdraw and redeem, a rule asserts that the balance of any account other than the named receiver or owner is unchanged after a successful call. The referral overloads delegate to these func... |
| `convert_roundtrip_assets_no_gain` | covered | exact | verified | False | Under chi > 0, the rule calls convertToShares and then convertToAssets and asserts back <= assets. Default non-reverting semantics leave out only the overflow paths, and the claim excludes those itself. |
| `convert_roundtrip_shares_no_gain` | covered | exact | verified | False | Under chi > 0, the rule calls convertToAssets and then convertToShares and asserts back <= shares, which is the claim on non-overflowing paths. |
| `deposit_preview_rounds_down` | covered | exact | verified | False | The rule asserts previewDeposit(assets) * chi <= assets * RAY, with chi being the same projected rate the contract computes. previewDeposit simply returns convertToShares(assets) (src/SavingsDai.sol:295), so the bound... |
| `mint_preview_rounds_up` | covered | exact | verified | False | The rule asserts previewMint(shares) * RAY >= shares * chi, with chi being the projected rate the contract computes (src/SavingsDai.sol:315-316). When chi is 0 the claim is trivially true, so the chi > 0 requirement d... |
| `withdraw_preview_rounds_up` | covered | exact | verified | False | The rule asserts previewWithdraw(assets) * chi >= assets * RAY, which matches _divup(assets*RAY, chi) (src/SavingsDai.sol:337). A zero chi reverts in the division. |
| `redeem_preview_rounds_down` | covered | exact | verified | False | The rule asserts previewRedeem(shares) * RAY <= shares * chi. previewRedeem returns convertToAssets(shares) (src/SavingsDai.sol:351), so the bound covers convertToAssets as well. |
| `previews_match_conversions` | covered | exact | verified | False | The two rules assert previewDeposit == convertToShares and previewRedeem == convertToAssets for arbitrary inputs under the same env. |
| `preview_matches_operation` | covered | exact | verified | False | Each of the four rules calls the preview and then the operation with the same env and asserts the return values are equal. That is the claim for a successful operation in the same transaction with no external change i... |
| `view_drip_consistency` | covered | exact | verified | False | deposit(e, 0, receiver) triggers pot.drip() when block.timestamp > rho (src/SavingsDai.sol:299). The rules assert that convertToShares and convertToAssets are unchanged across that drip at the same timestamp. The mode... |
| `total_assets_formula` | covered | exact | verified | False | The rule asserts totalAssets() == convertToAssets(totalSupply) directly. |
| `max_limits` | covered | exact | verified | False | The four rules assert each of the claimed equalities for an arbitrary receiver or owner: maxDeposit == max_uint256, maxMint == max_uint256, maxWithdraw == convertToAssets(balanceOf[owner]) and maxRedeem == balanceOf[o... |
| `asset_identity` | covered | exact | verified | False | The rule asserts that asset() equals the contract's dai() getter, which is the configured DAI address (src/SavingsDai.sol:270-271). |
| `referral_deposit_equivalence` | covered | exact | verified | False | The rule pins the referral deposit's return value (assets*RAY/chi), totalSupply, balanceOf[receiver], Pot pie, caller DAI and vault DAI. These are exactly the components the claim lists, and the formulas are what the ... |
| `referral_mint_equivalence` | covered | partial | partial | False | The rule pins the referral mint's return value (divup(shares*chi, RAY)), totalSupply, balanceOf[receiver], Pot pie, caller DAI and vault DAI to what the plain mint computes (src/SavingsDai.sol:319-323). It never runs ... |
| `permit_success_sets_allowance_and_increments_nonce` | covered | partial | partial | False | On a successful permit, the rule asserts allowance[owner][spender]==value, nonces[owner]==before+1 (it requires the nonce is not max_uint256, which matches the claim's 'without wrap'), and that balanceOf[owner] and to... |
| `permit_failure_atomic` | covered | partial | partial | False | The rule calls permit@withrevert and asserts that if the call reverted, nonces[owner], allowance[owner][spender], balanceOf[owner] and totalSupply are unchanged. The claim covers every share balance, but only the owne... |
| `permit_expired_reverts` | covered | exact | verified | False | With e.block.timestamp > deadline, the rule calls permit@withrevert and asserts lastReverted, which matches the require at src/SavingsDai.sol:396. A reverted call rolls back all state, so 'changes no state' follows, a... |
| `permit_zero_owner_reverts` | covered | exact | verified | False | The rule calls permit@withrevert with owner=0 and asserts that it reverts and leaves the allowance and nonce unchanged. Its require timestamp<=deadline only leaves out calls that already revert at the deadline check (... |
| `permit_replay_protection` | covered | partial | not_proven | False | The rule calls permit once successfully, then calls it again with the same arguments and asserts that the second call reverts. It does not encode the claim's premise that the owner's signature validation accepts at mo... |
| `immutable_dependencies` | covered | exact | verified | False | The parametric rule calls any external method f and asserts that vat(), daiJoin(), dai() and pot() return the same values before and after, which covers all four addresses and every method. That matches the claim, and... |
| `constructor_derives_dependencies` | uncovered | none | none | False |  |
| `deployment_chain_id_recorded` | uncovered | none | none | False |  |
| `share_pot_conservation` | covered | exact | verified | False | The invariant asserts totalSupply == gPotPie, where gPotPie models pot.pie(address(SavingsDai)). It is checked from construction and preserved by every method: _mint pairs pot.join(shares) (src/SavingsDai.sol:229) wit... |
| `share_ledger_conservation` | covered | partial | partial | False | The store hook keeps gSumBalances modulo 2^256 (certora/specs/invariants.spec:15-17). So `totalSupply == gSumBalances` proves only that totalSupply and the sum of balances are congruent mod 2^256, not that they are eq... |
| `balance_bounded_by_supply` | uncovered | none | none | False |  |

## Scene Soundness Notes

- **info** (`scene`): The real Maker dss Pot code (cited as certora/.external-src/dss, commit fa4f663) is not in the project, so the model cannot be checked against it. Assumptions JUSTIFIED BY THE AUTHOR (could not be verified): "Pot.drip() sets chi = rpow(dsr, now-rho) * chi / RAY, sets rho = now and returns the new chi (dss/src/pot.sol:144-150)"; for the require_uint256 in dripImpl, "Pot.drip reverts on those paths". NOT JUSTIFIED: chi(), rho() and dsr() return free but stable ghosts; _rpow, and the Pot's own rpow, are replaced by one shared uninterpreted lookup gRpow. That is a description ("used identically by the view code and by the drip summary"); it matches the view_drip_consistency premise but is not argued from Pot's code. The model also leaves out drip's reverts (now>=rho, chi_-chi underflow, vat.suck). Leaving these out only adds behaviour, which is safe for these assert rules, so there is no false proof.
- **info** (`scene`): The real dss Pot, DaiJoin and Dai code is not in the project, so the model cannot be checked against it. Assumptions JUSTIFIED BY THE AUTHOR (could not be verified):
- Pot.join/exit change pie by exactly wad (pot.sol:154-165).
- The drip formula (pot.sol:144-150).
- "DaiJoin.join(usr,wad) burns wad DAI from the caller ... DaiJoin.exit(usr,wad) mints wad DAI to usr (join.sol:164-174)", plus "SavingsDai always calls it as daiJoin.join(address(this), assets)".
- "Dai.transferFrom moves exactly wad, or reverts (dai.sol:78-95)".
- The require_uint256 drops: "Pot.join uses a checked add", "Pot.exit uses a checked sub".

NOT JUSTIFIED:
- gPotPie init 0 (no comment).
- gDaiBal is a mathint with no non-negativity bound.
- The Pot getters are free ghosts.
- gRpow is uninterpreted.
- These reverts are left out: Pot.join's now==rho check, Dai's balance and allowance checks, DaiJoin.exit's live check, and the Vat move balance checks. The only argument given is that no rule asserts liveness.

The revert rules here assert reverts raised by SavingsDai's own requires before any external call, and every dropped path reverts in the real code too, so nothing hides a counterexample.
- **info** (`scene`): The real dss Pot code is not in the project, so the model cannot be checked against it. Assumptions JUSTIFIED BY THE AUTHOR (could not be verified): "Pot.join(wad) / Pot.exit(wad) change pie[address(SavingsDai)] by exactly wad (dss/src/pot.sol:154-165)"; the overflow and underflow paths dropped by require_uint256 revert in Pot's checked _add/_sub. NOT JUSTIFIED: gPotPie starts at 0 for the vault (init_state axiom, no comment); pie changes only through these two summaries; drip's state and reverts as modelled. On the real code these choices hide no violating execution of either invariant. The modulo-2^256 balance-sum ghost differs from the true sum only in states where the sum overflows, which the real Pot's checked pie add prevents.
- **info** (`scene`): The real dss Pot, DaiJoin and Dai code is not in the project, so the model cannot be checked against it. Assumptions JUSTIFIED BY THE AUTHOR (could not be verified):
- Pot.join changes pie by exactly wad (pot.sol:154-165).
- The drip formula (pot.sol:144-150).
- DaiJoin.join burns wad from the caller (join.sol:164-174), and SavingsDai always passes address(this) as usr.
- Dai.transferFrom moves exactly wad or reverts (dai.sol:78-95).
- The checked-add require_uint256 drop.

NOT JUSTIFIED:
- gPotPie init 0.
- The Pot getters are free ghosts.
- gRpow is uninterpreted.
- gDaiBal is unbounded below.
- These reverts are left out: Pot.join now==rho, Dai balance/allowance, and the Vat balance checks.

The rules assert effects given success, so leaving out reverts cannot hide a counterexample.

## Findings Analysis

- **Permit replay protection for ERC-1271 owners depends entirely on the owner wallet's digest validation** (`informational`): The permit replay-protection rule is violated through the ERC-1271 path. A second permit call with identical arguments succeeds because the owner contract's isValidSignature accepts the new digest. SavingsDai does advance the nonce and bind it into the digest, so replay protection only holds as far as the owner wallet refuses digests it did not sign.
