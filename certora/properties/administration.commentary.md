# Administration unit: commentary (round 1)

Contract: `src/SUsds.sol:SUsds`. Scope: wards / rely / deny / file("ssr"), file's `rho == block.timestamp` precondition, and how a rate change interacts with accrual.

## Spec files and parts

| Spec | Why it is separate | Imports |
|---|---|---|
| `certora/specs/administration.spec` | main spec | base summaries, call resolution, erc7201, difficulty (`rpowG`), `invariants.spec` |
| `certora/specs/administration-upgrade.spec` | must **call** `upgradeToAndCall`. `SUsds_base_summaries.spec` imports `UUPSUpgradeable.spec`, which makes `upgradeToAndCall` `HAVOC_ALL DELETE`, so this spec does NOT import the base summaries. | call resolution, erc7201, difficulty |
| `certora/specs/administration-rpow.spec` | `accepted_ssr_keeps_drip_live` is about overflow reverts of the **real** `_rpow`, and `ward_can_always_drip_then_file_without_overflow` must exclude them on the real code. The `rpowG` summary never reverts, so this spec does NOT import the difficulty summaries. | base summaries, call resolution, erc7201 |

A full run is all 5 parts (34 rules and invariants, each exactly once):
- p1 (`administration.spec`, 15 non-parametric rules): initialize_succeeds_at_most_once, rely_exact_and_local, deny_exact_and_local, rely_deny_repeat_idempotent, rely_deny_later_call_decides, rely_deny_distinct_users_commute, file_ssr_reverts_when_chi_stale, file_sets_exactly_ssr, file_repeat_idempotent_and_replaces, file_succeeds_when_preconditions_hold, rely_deny_always_succeed_for_ward, file_unknown_param_reverts, deny_cannot_remove_last_ward, ward_can_always_drip_then_file, unit_rate_drip_mints_nothing
- p2 (`administration.spec`, 8 parametric rules and invariants): admin_calls_by_non_ward_revert, wards_zero_or_one, ward_implies_initialized, wards_change_only_via_rely_deny_initialize, admin_calls_do_not_move_funds, funds_move_only_through_token_and_vault_flows, dripping_entrypoints_leave_file_reachable, chi_update_sets_rho_to_now
- p3 (`administration.spec`, the arithmetic-heavy part): unit_rate_no_party_creates_sin_or_usds, same_block_step_never_increases_caller_value, deposit_drip_file_redeem_same_block, mint_drip_file_withdraw_same_block, file_does_not_change_current_values, rate_applies_only_after_change
- p4 (`administration-upgrade.spec`): non_ward_upgrade_reverts, denied_account_locked_out_until_rely, initialize_reverts_once_a_ward_exists
- p5 (`administration-rpow.spec`): accepted_ssr_keeps_drip_live, ward_can_always_drip_then_file_without_overflow

## Decisions per property

- **admin_functions_require_ward**
  - `admin_calls_by_non_ward_revert` covers rely, deny and file. Its second assert ("a reverting call leaves wards and ssr unchanged") is the property's own clause. Because a revert undoes every write, it holds by EVM semantics.
  - `non_ward_upgrade_reverts` covers upgradeToAndCall.
  - The "after deny(u) ... until rely(u)" clause is the sequence rule `denied_account_locked_out_until_rely`:
    - deny(u) by a ward (u may be that ward itself);
    - then one arbitrary call by anyone, where a rely is only rely(v) with v != u;
    - then u calls rely, deny, file or upgradeToAndCall, chosen by `which`, and the rule asserts it reverts.
  - Longer intermediate sequences follow by induction with `wards_change_only_via_rely_deny_initialize`.
  - Two calls are excluded from the intermediate step:
    - `upgradeToAndCall`: it is ward-only and replaces the code.
    - `initialize`: `initialize_reverts_once_a_ward_exists` shows it reverts once any ward exists. The prover had reported that instance as vacuous, which is what led to excluding it.
  - The "proxy is initialized when a ward exists" fact is the helper invariant `ward_implies_initialized` in administration.spec (VERIFIED in p2). The upgrade spec cannot import administration.spec because of the base summaries, so it uses that fact as a `require` that names the invariant.
- **wards_change_only_via_rely_deny_initialize**
  - The 0/1 part is my own invariant `wards_zero_or_one`.
  - Parametric rule: rely, deny and initialize are called with explicit arguments, so the changed key and the new value can be checked; every other method must leave every wards entry unchanged.
  - "The single initialize()" is covered by `initialize_succeeds_at_most_once`.
  - `upgradeToAndCall` is DELETEd in this spec (it is ward-only, see above).
- **rely_deny_exact_and_local**
  - Exact and local effects: one rule each for rely and deny.
  - The consequences each have their own rule: idempotence (whole-storage equality), "the later call decides", and commutation on distinct users (whole-storage equality, both orders).
  - Scope of the commute rule: the calls are made without `@withrevert`, so it proves equal end states only on paths where both orders succeed. Example: if e1.msg.sender == v and e2 denies v, the v-first order makes the rely revert. The property presents commutation as a consequence of the effects on state, so this reading fits it.
- **admin_cannot_move_user_funds_without_upgrade**
  - rely, deny and file change no share balance, allowance or totalSupply, and not the vault's USDS.
  - Parametric over every SUsds method outside the ERC-20/ERC-4626 mutators, with the same asserts. drip is the accrual step of the 4626 flow, so it is allowed only to *increase* the vault's USDS.
  - `requireInvariant inv_usds_supply_covers_balances` is used because a pre-state with a USDS balance above USDS totalSupply let Usds.mint's unchecked balance add wrap (run 1 counterexample).
- **file_ssr_requires_fresh_chi**, **file_succeeds_when_preconditions_hold**, **rely_deny_always_succeed_for_ward**, **file_unknown_param_reverts**: direct revert / no-revert rules. The premises are exactly the property's.
- **file_sets_exactly_ssr**
  - Field-by-field checks on SUsds.
  - Whole-storage equality for UsdsMock (which includes the vault's USDS balance), VatMock (which includes dai) and UsdsJoinMock.
  - Repeat and replace in the same block: whole-storage equality.
- **rate_change_not_retroactive**
  - In the same block, file leaves chi, convertToAssets, previewRedeem, previewWithdraw and totalAssets unchanged.
  - At a later time t with no accrual in between (which is what the property's formula describes), every view and drip use `chi_at_file * rpowG(x, t - rho_at_file) / RAY`.
- **file_reachable_after_any_dripping_entrypoint**
  - After any successful drip, deposit (2 overloads), mint (2 overloads), withdraw or redeem: `rho == now`, and a ward's file(ssr, x >= RAY, msg.value 0) then succeeds in the same block.
  - Parametric: chi changes only together with `rho := now`.
- **unit_rate_mints_nothing**
  - drip at ssr == RAY leaves chi unchanged and returns chi. It changes no Vat or USDS storage at all, which means diff == 0, so no sin is added to the vow and no USDS is minted. rho becomes now.
  - "No party" is formalized as any caller that is not a ward: between initialize and the init spell, the only ward is governance, and the spell is the governance action.
  - Parametric over SUsds methods: ssr stays RAY, and sin[vow], vice and USDS totalSupply are unchanged.
  - rely, deny and file are filtered out because a non-ward call to them always reverts (vacuous otherwise).
- **same_block_round_trip_not_profitable**
  - The step rule fixes one block. Its quantity is `V = usds.balanceOf[c]*RAY + balanceOf[c]*chi_in_force`, in RAY units with no rounding.
  - Over every entry/exit by c (exits burn c's own shares, owner == c) and every drip and file by anyone, it asserts that the chi in force is unchanged and that V does not increase. Any same-block sequence follows by induction.
  - Two explicit sequences are also checked: deposit, drip, file, drip, redeem returns ≤ the deposit; and mint, drip, file, drip, withdraw(paid) burns ≥ the minted shares.
- **accepted_ssr_keeps_drip_live**: uses the real `_rpow`. With `loop_iter` 3 the loop is explored exactly for elapsed time < 16 s, so the horizon is bounded to ≤ 15 s. That is a narrower horizon, but it is already enough to violate the property (finding).
- **drip_failure_must_not_lock_rate_changes**
  - `ward_can_always_drip_then_file` is the strict rule.
  - `ward_can_always_drip_then_file_without_overflow` (in administration-rpow.spec, real `_rpow`, elapsed ≤ `MAX_ELAPSED()` = 15 s) has the same scenario, with every overflow on drip's path excluded as a premise. The bounds and why each one suffices are in the rule header: ssr ≤ 2·RAY, chi ≤ 2^128, totalSupply ≤ 2^96, Vat accumulators ≤ 2^200, USDS supply ≤ 2^128. Its counterexample is therefore a real-code trace of the authorization failure.
  - Round 1 had this variant in administration.spec under the `rpowG` summary. Its counterexample (ssr ≈ 2^255 with `rpowG` ≈ RAY) was not a real `_rpow` value, so the judge rejected it; the rule was moved.
  - Both are expected to fail (finding).
- **deny_cannot_remove_last_ward**: assert `exists a. invG_isWard[a] == 1` after deny. It uses the wards mirror of invariants.spec, which is tied to storage by an Sload hook on every read. Expected to fail (finding).

## Assumptions (each also justified at the `require`)

- `block.timestamp <= max_uint64`: rho is uint64 (L61) and initialize/drip store `uint64(block.timestamp)`. In run 1, time values ≥ 2^64 produced spurious failures in `chi_update_sets_rho_to_now`, `dripping_entrypoints_leave_file_reachable`, `unit_rate_drip_mints_nothing` and `same_block_step_*`.
- `rho <= block.timestamp`: time is monotone and rho is only ever set to the current time.
- `c != SUsds` and `msg.sender != SUsds`: SUsds makes no self-calls.
- `block.timestamp > 0` together with `inv_uninitialized_or_rates_at_least_ray` and `inv_uninitialized_vault_cannot_drip`. These exclude the chi == 0 pre-state behind run 1's counterexample to `mint_drip_file_withdraw_same_block` (shares minted for 0 assets at chi == 0, unreachable).
- In the expected-to-fail drip rules, chi ≥ RAY and ssr ≥ RAY (invariants.spec `inv_uninitialized_or_rates_at_least_ray`) and the vault's Vat hope (set in initialize, never removed) are required. They only make the counterexample more realistic.
- administration-rpow.spec:
  - Excluded causes, because the property is about overflow only: Vat ward, hope, Usds ward of UsdsJoin, and Vat/USDS accumulators ≤ 2^200 rad / 2^128 wad.
  - Reachable-state bounds: chi ≥ RAY, and totalSupply ≤ 2^128.

## Summaries

- `_rpow` is replaced by `rpowG` in administration.spec and administration-upgrade.spec. This is the Phase 5 summary; its axioms are checked by the summary-soundness unit.
  - The axioms these rules use: rpowG(x,0)=RAY (the same-block case of `rate_applies_only_after_change`), rpowG(RAY,n)=RAY (`unit_rate_*`), and x ≥ RAY ⇒ rpowG ≥ RAY.
  - The summary never reverts, so it is sound for every "if it succeeds then" rule here.
  - The no-revert rules that touch drip are of two kinds:
    - `dripping_entrypoints_leave_file_reachable` asserts non-revert only for file, which does not call _rpow.
    - `ward_can_always_drip_then_file` is the only expected-to-fail drip rule left under the summary. Its counterexample values are not real `_rpow` values; it rests on the real-code witness from p5 (see Expected failures).
    - The other drip-lock rules (`accepted_ssr_keeps_drip_live`, `ward_can_always_drip_then_file_without_overflow`) run on the real `_rpow` in administration-rpow.spec.
- `upgradeToAndCall`: HAVOC_ALL DELETE (base summaries) in administration.spec and administration-rpow.spec; real code in administration-upgrade.spec.

## Model ledger

| External contract | Rules depending on it | What the rule sees | Preconditions / reverts kept |
|---|---|---|---|
| Vat (dss vat.sol) | file_sets_exactly_ssr, unit_rate_*, dripping_entrypoints_*, same_block_*, funds_move_*, drip rules | real code via `test/mocks/VatMock.sol` (identical to dss `suck`, `move`, `hope`, `wish`) | All kept: suck `auth`, checked adds on sin/dai/vice/debt; move `wish` (hope) and checked sub/add. Nothing removed. |
| UsdsJoin (usds/src/UsdsJoin.sol) | same | real code via `UsdsJoinMock` (minus event fields) | exit: vat.move(msg.sender → join, RAY*wad), usds.mint. All kept. |
| Usds (usds/src/Usds.sol) | same, plus deposit/mint/withdraw/redeem rules | real token code via `UsdsMock` | mint `auth`, address checks, checked totalSupply add (unchecked balance add); transfer/transferFrom balance/allowance/address checks. All kept. |
| Vow | unit_rate_* | an address (`sUsds.vow` immutable); only Vat.sin[vow] is observed | n/a |
| new implementation in upgradeToAndCall | administration-upgrade.spec | real OZ UUPSUpgradeable v5 code; the rules only reach the revert before `proxiableUUID`/delegatecall (onlyProxy, then `_authorizeUpgrade` auth) | n/a |

Links (call resolution spec): sUsds.vat → VatMock, sUsds.usdsJoin → UsdsJoinMock, sUsds.usds → UsdsMock, usdsJoin.vat/usds → same. The narrowing of usds is justified in that file.

## Expected failures (findings)

1. **deny_cannot_remove_last_ward**: `deny` has no last-ward guard.
   - Counterexample: the only ward (0xff..ff) calls `deny(itself)`. Afterwards no address has `wards == 1`.
   - Who acts: the sole ward itself, i.e. governance (PauseProxy) through a spell, or a mistaken spell.
   - Consequence: rely, file and upgradeToAndCall are lost for good. There is no recovery path, because SUsds has no other admin.
2. **accepted_ssr_keeps_drip_live**: file accepts any ssr ≥ RAY with no upper bound.
   - Counterexample (real `_rpow`): a ward calls `file("ssr", 0xc0000000000000000000000000000000)` (≈ 2.55e11·RAY) at t=6. `drip()` at t=12 (6 s later) then reverts inside `_rpow` (squaring overflow, loop iteration 2).
   - Any external precondition was set healthy: Vat ward, hope, Usds ward of UsdsJoin, and small accumulators.
   - From then on, every dripping entry point reverts (deposit, mint, withdraw, redeem, and file because rho cannot advance), so funds are locked until an upgrade.
   - Who acts: a ward (governance) sets the excessive rate. No other party is needed.
3. **drip_failure_must_not_lock_rate_changes**: drip has external failure modes that a SUsds ward cannot fix through SUsds.
   - `ward_can_always_drip_then_file` counterexample: a huge accepted ssr makes `_rpow(ssr, 4)*chi` overflow, so drip reverts and rho stays behind now. `file("ssr", RAY)` then reverts with `chi-not-up-to-date`. This is the same root cause as finding 2.
     - Its `rpowG` value (2^255) is not one the real `_rpow` returns; on the real code the same state reverts at `_rpow`'s first squaring, so the violation stands.
     - The code-faithful witness is the p5 counterexample of `accepted_ssr_keeps_drip_live` (real `_rpow`, ssr = 0xc0…0, revert 6 s later in loop iteration 2).
   - `ward_can_always_drip_then_file_without_overflow` counterexample (round 2, real `_rpow`, every overflow excluded):
     - Start state: ssr = chi = RAY, totalSupply = 0, rho = 4, now = 12. `_rpow(RAY, 8)` runs on the real code and returns RAY.
     - `vat.suck(vow, SUsds, 0)` reverts because `Vat.wards[SUsds] == 0`. The `auth` check applies even though rad is 0. So drip reverts, and the ward's `file(ssr, RAY)` then reverts with chi-not-up-to-date.
     - Side note: before the init spell relies the vault on the Vat, every dripping entry point reverts in every block after initialize's block, even at ssr == RAY.
     - Who acts: Vat governance has denied the vault, or never relied it. Normally that is the same PauseProxy that is the SUsds ward, but acting on the Vat.
     - A SUsds ward cannot change ssr, not even to RAY for a shutdown, until the Vat re-relies the vault or SUsds is upgraded.
     - The same lock-out happens if UsdsJoin loses its Usds ward (usds.mint auth).
   - The hope cannot disappear: SUsds never calls `vat.nope`.

No rule is expected to fail because of a prover limitation.

## Invariants relied on

- invariants.spec: `inv_uninitialized_or_rates_at_least_ray`, `inv_uninitialized_vault_cannot_drip` (same_block_*), `inv_usds_supply_covers_balances` (funds_move_only_through_token_and_vault_flows). The `invG_isWard` mirror ghost is used in deny_cannot_remove_last_ward.
- administration.spec (own): `ward_implies_initialized` (VERIFIED), used as a named require in administration-upgrade.spec.

## Runs

- run 1 (5 parts): spurious failures from time ≥ 2^64, the chi == 0 pre-state and USDS balance > supply; vacuous instances (initialize as the intermediate step; rely/deny/file by a non-ward). All fixed as above.
- run 2 (p1–p4): everything VERIFIED except the 4 expected-to-fail rules; p5 unchanged.
- run 3 (round 1 final, 5 parts): clean apart from the 4 expected-to-fail rules.
- run 4 (round 2 final, 5 parts): the `_without_overflow` variant moved to p5 (real `_rpow`); methods block removed (it only had entries with neither `envfree` nor a summary); `MAX_ELAPSED()` named. Job links are in `certora/logs/handover-administration-round2.md`.
