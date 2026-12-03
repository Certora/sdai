# rate-accumulator — commentary (round 2)

Round 2 addresses judge round 1 (`rate-accumulator.judge-round1.md`), required changes 1-4 and the minor items.

## Files
- `certora/specs/rate-accumulator.spec` — main spec, uses the `_rpow` summary (`rpowG`) and imports `invariants.spec`.
- `certora/specs/rate-accumulator-rpow.spec` — rules that need relations between different `_rpow` values
  (split-vs-single drift, monotonicity in time, monotonicity in ssr). It does NOT import
  `SUsds_difficulty_summaries.spec`, so these rules run on the REAL `_rpow`. Because `invariants.spec`
  imports the summary, this file cannot import it either: the invariant `inv_uninitialized_or_rates_at_least_ray`
  is restated there as `requireRatesInvariant()` (a weaker predicate: the ward-count conjunct is dropped), whose
  reason names the invariant.
- Confs: `certora/confs/rate-accumulator-p1..p5.conf` (base `SUsds.conf` + overlay). p4 and p5 verify the rpow spec.

## Part partition (final full run, run 8)
- p1 (`rate-accumulator.spec`, 5 parametric): drip_second_call_in_same_block_changes_nothing, drip_mints_exactly_diff_to_vault,
  drip_success_implies_vault_funded_and_vow_charged, drip_reverts_when_suck_or_exit_fails,
  drip_no_callback_and_state_written_after_calls, no_callback_into_vault_from_any_entry_point (P),
  drip_external_calls_are_observed, vat_accounting_balanced (P), vat_calls_fixed_and_not_steerable (P),
  chi_rho_ssr_writers (P), views_never_write_storage (P).
- p2 (`rate-accumulator.spec`, 16): 6 accrual rules, drip_stored_chi_equals_computed_nchi, drip_stored_rho_equals_timestamp,
  drip_compounds_chi_over_elapsed_time, drip_noop_when_rho_is_current, drip_changes_only_chi_and_rho,
  drip_succeeds_for_any_caller_when_setup_and_no_overflow, drip_effects_independent_of_caller,
  holder_gain_tracks_accumulator_and_redeem_pays, split_vs_single_drip_minted_telescopes,
  split_vs_single_drip_minted_bounded_by_chi_drift.
- p3 (`rate-accumulator.spec`): the 9 `<view>_same_before_and_after_drip` rules.
- p4 (`rate-accumulator-rpow.spec`, `-splitParallel true`, no parametric rule, 19): split_drip_vs_single_drip_drift_bounded,
  chi_drift_in_ray_precision_{1_1,1_2,1_3,1_4,2_1,2_2,2_4,4_1,4_2,5_1}, the 3 time-monotonicity rules,
  drip_chi_monotone_in_ssr_dt_{1_1,2_3,4_7}, drip_diff_monotone_in_ssr_dt_{1_1,2_3}.
- p5 (`rate-accumulator-rpow.spec`, `-splitParallel true`, 8, the rules that timed out before): chi_drift_in_ray_precision_{1_5,2_3,3_1,3_2,3_3},
  drip_chi_monotone_in_ssr_dt_8_15, drip_diff_monotone_in_ssr_dt_{4_7,8_15}.
  Two slow parts instead of one because the rpow rules number 27 (> 20 per part); the rules that always time out
  are isolated in p5 so they do not starve the others (run 6 showed contention: two rules that had VERIFIED in
  runs 3-4 timed out there).

## Decisions
- **Accumulator reference.** `simChi(ts)` in CVL recomputes `rpowG(ssr, ts-rho) * chi / RAY` (or `chi` when no time
  elapsed) from storage — exactly SUsds.sol:218 / 335. Asserting contract outputs against it is an independent
  check of the code path (views, drip, deposit/mint/withdraw/redeem), not a tautology.
- **Sequences kept as sequences**: idempotency = drip then drip in the same block; views = view, drip, view;
  holder = view at t1, optional drip by anyone at tMid, view at t2, redeem at t2; drift = drip(t1), drip(t2) vs
  drip(t2) from the same saved storage; ssr monotonicity = ward file(ssr) at rho then drip, for two rates from the
  same storage.
- **Reentrancy** (guideline 26, kind 1): the rules call drip / every SUsds entry point with the real scene code
  (Vat, UsdsJoin, Usds linked). CALL and STATICCALL hooks record any call whose target is SUsds from another
  contract (persistent flag, never cleared during the call). A `satisfy` rule (drip_external_calls_are_observed)
  shows the hook sees drip's two calls. An Sstore hook on chi/rho records how many SUsds-made calls happened
  before the write: exactly 2 (suck, exit), so chi/rho are written after both calls.
- **vat_authority_not_steerable** is a parametric rule (not an invariant: it is a statement about every call).
  The CALL hook classifies SUsds→Vat calls by `selector` (suck / hope / other); effect-level asserts pin the
  debtor (only `sin[vow]` changes), the amount (0 or `diff*RAY` computed from pre-state storage + timestamp,
  independent of calldata), the recipient (no Vat dai lands on any account except the join, the vault nets 0 —
  together with vat_accounting_balanced), and the permission (`can[SUsds][a]` only changes for `a == usdsJoin`
  to 1; `can == 1` is never revoked).
- **only_drip_and_initialize_write_chi_rho**: the ssr clause allows `initialize()` setting ssr = RAY in addition
  to a ward's `file`. The literal sentence says "ssr changes only through a ward's file"; initialize is the
  one-time initializer the same property names as the other writer of the accumulator state (and the invariants
  unit's `ssr_never_below_ray` text names it too). Recorded as the reading used.
- **Environment assumption `block.timestamp < 2^64`** (definition `TS_FITS_UINT64`) in
  drip_second_call_in_same_block_changes_nothing, the 9 view rules and the holder rule. Without it, the
  counterexamples of run 1 were all the rho truncation (timestamp >= 2^64: drip stores a truncated rho, so a
  second drip / the views see time elapsed again). That truncation is exposed separately and strictly by
  drip_stored_rho_equals_timestamp (expected-to-fail, finding). Year of 2^64 s ≈ 584 billion.
- **holder_receives_accrued_yield_bounded**: the gain is compared with `s*(chi(t2)-chi(t1))/RAY` where chi(t) is
  the accumulator the contract computes (path-dependent if someone drips in between); the bound is the two
  floors of `convertToAssets` (source: SUsds.sol:341 floors each conversion) — strictly less than 1 wei of USDS
  either side. The deviation of the path-dependent accumulator from an exact single compounding is the drift
  rules (also tagged with this property). Redeem: `receiver != vault` (a redeem to the vault itself moves no
  USDS out; degenerate).
- **frequent_drip_compounding_drift_bounded** — three parts:
  1. *Chi, literal absolute reading* (`split_drip_vs_single_drip_drift_bounded`, real `_rpow`):
     |chiSplit − chiSingle| <= 10 wei (`DRIFT_WEI_PER_EXTRA_DRIP`; "few" fixed at 10). The verdict does not depend on
     the constant: drift grows with chi and the rpow factors, so no constant bound holds. Calibration note (judge
     round 1): a Python port of `_rpow` gives <= 8 wei only for gaps < 16 s with chi <= 2·RAY; at realistic rates
     (6/10/50 % APY, chi ≈ 1.0–1.1·RAY) over gaps of up to a year the worst drift per extra drip is 10–17 wei
     (judge's independent port), outside this rule's < 16 s scope. To keep the violation search tractable the rule
     fixes one instance: gaps (1, 2) and ssr = 2^92 (a value a ward can file); chi free. A violation of one instance
     refutes the universal claim. (Unrestricted, it found the violation in runs 2 and 4 but timed out in runs 6, 7.)
  2. *Chi, ray-precision reading — the GENERATOR'S READING* (`chi_drift_in_ray_precision_<a>_<b>`, real `_rpow`):
     |chiSplit − chiSingle|·RAY <= 10·chiSingle + 3·RAY. The `10·chiSingle/RAY` term is "a few wei per RAY of chi":
     each half-up rounding inside `_rpow` and each `* chi_ / RAY` changes a factor by at most one ray unit, so the
     drift those steps cause scales with chi (Python port: ratio <= 3.15 over gaps < 16 s, chi up to 1e36, ssr up to
     RAY+1e29). The constant `3·RAY` term replaces round 1's `10·RAY` slack and is justified by a rounding argument:
     drip floors `rpow·chi_/RAY` once per drip (SUsds.sol:218), two floors on the split path and one on the single
     path, each losing < 1 wei of chi whatever chi's size. Split by the concrete pair (t1 − t0, t2 − t1) for every
     pair with t2 − t0 <= 6 (15 rules), so every `_rpow` call has a constant exponent (third formulation, after the
     unsplit rule in run 2 and gap buckets in runs 3–4).
  3. *Minted USDS* (`split_vs_single_drip_minted_telescopes`, `split_vs_single_drip_minted_bounded_by_chi_drift`,
     main spec, every elapsed time): both paths mint `floor(T·chiEnd/RAY) − floor(T·chi0/RAY)` (exact identity),
     hence |Δminted|·RAY < T·|Δchi| + RAY. This clause relates minted USDS to the end chi values and does not depend
     on how `_rpow` computes them, so it runs under the deterministic `rpowG` summary, not narrowed to 16 s.

## Summaries and soundness
- `_rpow → rpowG` (shared, `SUsds_difficulty_summaries.spec`): deterministic, so drip and the views see the same
  value for the same (ssr, dt) — which is what makes the views-equal-after-drip rules meaningful. Soundness rules:
  `summary-soundness` unit. The summary never reverts; the real `_rpow` reverts on overflow. This only matters for
  `drip_succeeds_for_any_caller_when_setup_and_no_overflow` (a no-revert claim): its premise "nothing overflows"
  includes `_rpow`'s internal overflow, which the summary removes; the rule restates the remaining checked
  operations (rpow·chi, T·nChi, diff·RAY, the Vat adds, the join's dai add, Usds supply add) as premises.
- `upgradeToAndCall` is `HAVOC_ALL DELETE` (shared `UUPSUpgradeable.spec`), so the parametric rules do not
  range over it (upgrades are the upgradeability unit's; vat_authority_not_steerable's text excludes upgrades).
- Unresolved call: the ERC-1271 staticcall in `permit` (AUTO). The parametric rules all VERIFIED on both permit
  overloads, so that havoc did not touch Vat/Usds/SUsds accounting.
- Real `_rpow` in `rate-accumulator-rpow.spec`: `loop_iter: 3` + `optimistic_loop` ⇒ only exponents n < 16 are
  explored (after the first halving the loop runs floor(log2 n) times). Every elapsed time in those rules is
  < 16 s: recorded as **narrower** in property_rules.

## Model ledger
| External contract | Rules depending on it | How the rule sees it | Preconditions / revert conditions |
|---|---|---|---|
| Vat (dss `vat.sol`) | all drip-related rules | Real code via `test/mocks/VatMock.sol` (faithful copy of `suck`, `move`, `hope`, `wish`; closure.json) linked as `SUsds.vat` and `UsdsJoin.vat` | `suck`: auth `wards[msg.sender]==1`, checked `sin[u]+rad`, `dai[v]+rad`, `vice+rad`, `debt+rad` — all kept (real code). `move`: `wish(src,msg.sender)` (`can[src][sender]==1` or equal), checked `dai[src]-rad`, `dai[dst]+rad` — kept. Liveness rule states the auth/hope/no-overflow premises explicitly (model direction: rule needs success; nothing removed). |
| UsdsJoin (usds `UsdsJoin.sol`) | drip rules | Real code via `UsdsJoinMock.sol` (equal minus event fields) | `exit`: `vat.move(msg.sender, this, RAY*wad)` then `usds.mint(usr, wad)` — kept. |
| Usds (usds `Usds.sol`) | drip, accrual, holder rules | Real token logic via `UsdsMock.sol` | `mint`: auth (`wards[join]==1`), `to != 0 && to != usds`, checked `totalSupply+value`, unchecked balance add — kept. `transfer/transferFrom` as real. Unchecked balance add is made safe by `requireInvariant inv_usds_supply_covers_balances` (balances sum to supply). |
| Vow | vat rules | Just an address (`SUsds.vow` immutable), arbitrary | none (only `sin[vow]` is touched). |
| ERC-1271 signer | none of the VERIFIED claims depend on it | AUTO havoc of a staticcall | — |

## Trust assumptions / requires
- `block.timestamp < 2^64` (environment, see above).
- `requireInvariant inv_usds_supply_covers_balances()` (drip_mints_exactly_diff_to_vault,
  drip_success_implies_vault_funded_and_vow_charged, holder rule): run-1 counterexamples had the vault's USDS
  balance near 2^256 > USDS totalSupply, so Usds.mint's unchecked add wrapped.
- `requireInvariant inv_uninitialized_or_rates_at_least_ray()` (liveness rule, holder rule): run-1 holder
  counterexample had ssr < RAY (rpowG = 115) so chi decreased.
- `requireInvariant inv_uninitialized_or_rates_at_least_ray()` + `inv_uninitialized_vault_cannot_drip()` in
  drip_stored_rho_equals_timestamp (round 2, reachable start states).
- In the rpow spec, `requireRatesInvariant()` restates inv_uninitialized_or_rates_at_least_ray (file cannot import
  invariants.spec); used by every rpow rule. convertToShares_antitone_in_time adds `require chi() != 0`:
  in the invariant's other case (uninitialized, chi == 0) convertToShares divides by chi_ = 0 and reverts, so the
  property has no instance there.
- `upgradeToAndCall` is excluded from the parametric rules (shared DELETE summary). For
  drip_vat_accounting_balanced this exclusion is stated explicitly: an upgrade runs arbitrary new code, about
  which the property cannot speak.
- `require` premises of properties (same block, dt > 0, ssrLow <= ssrHigh, rho <= t1 <= t2, ts > rho for the
  cast/compounding cases, ts == rho for the no-op case, ward/hope/no-overflow for liveness) are the properties' own.
- Case split `require`s in the rpow spec: the ssr dt buckets cover every dt explored (< 16); the drift pairs cover
  every pair with t2 − t0 <= 6 (narrower: nothing about larger gaps); the absolute drift rule fixes one instance
  (gaps (1,2), ssr = 2^92), which is enough to refute a universal claim.

## Expected failures
- **drip_stored_rho_equals_timestamp — VIOLATED, finding (informational).** Round 2 adds
  `requireInvariant inv_uninitialized_or_rates_at_least_ray()` and `requireInvariant inv_uninitialized_vault_cannot_drip()`
  (round 1's counterexample started from an uninitialized vault that had hoped the join, which the latter invariant
  excludes). Still VIOLATED from an initialized vault. Run-5 counterexample: chi = RAY+1, ssr = RAY, rho = 1,
  totalSupply ≈ 1.2e50, block.timestamp = 2^65, diff = 0; the Vat ward and the join hope are in place; any caller
  (no role). drip takes the `block.timestamp > rho` branch, calls suck/exit with 0, and stores
  `rho = uint64(2^65) = 0` without reverting (SUsds.sol:224, explicit narrowing cast, no check). The final runs
  (7, 8) show the same violation with other initialized states (chi ≥ RAY, rho = 2^63 − 1, timestamp ≈ 1.7e38).
  Consequence for timestamps >= 2^64: drip never catches up, a second drip in the same block compounds again, the
  views disagree with drip. Vat/UsdsJoin/Usds behaved as their real code. Not reachable before about the year
  584 billion.
- **split_drip_vs_single_drip_drift_bounded — VIOLATED, finding (informational; the absolute reading of the
  property does not hold).** Run-4 counterexample (unrestricted rule): rho = 0, t1 = 1, t2 = 3, chi = RAY+1,
  ssr = 2^92 ≈ 4.95·RAY per second (≈ 395 % per second), T = 0. drip(1); drip(3) gives
  chi = 0x18851a0b548ea3c99552fc2f8; a single drip(3) gives …fc30f; 23 wei apart (the judge reproduced both values
  with an independent Python port). Who acts: a **ward** must have filed the extreme ssr (`file("ssr", 2^92)`;
  `file` accepts any value >= RAY when rho is current); then anyone (no role) calls drip at t1 and t2. The
  violation holds for any constant bound: drift is proportional to chi and the rpow factors (run 2 had ≈ 6e12 wei
  at chi ≈ 1.3e48). At realistic rates the absolute drift is still 10–17 wei per extra drip over gaps of months
  (outside the proven < 16 s scope). Relative error ≈ 1e-26 or less: economically negligible. The final run's
  verdict is for the pinned instance (gaps (1,2), ssr = 2^92, chi free).
- **Prover limitations (TIMEOUT, expected-to-fail)**, nonlinear 256-bit multiplication/division chains in the real
  `_rpow` with symbolic base and chi:
  - chi_drift_in_ray_precision_{1_5,2_3,3_1,3_2,3_3}: third formulation (unsplit run 2, gap buckets runs 3–4,
    concrete pairs runs 5–8). The pairs (1,1),(1,2),(1,3),(1,4),(2,1),(2,2),(2,4),(4,1),(4,2),(5,1) VERIFIED, so
    the ray-precision reading is proven for every pair with t2 − t0 <= 3 and for 10 of the 15 pairs with
    t2 − t0 <= 6; nothing is proven for t2 − t0 >= 7.
  - drip_chi_monotone_in_ssr_dt_8_15, drip_diff_monotone_in_ssr_dt_{4_7,8_15} (closed in round 1 after 2 fixes).

## Final status (final full run = run 8, every part from the same specs)
p1 https://app.certora.com/orgs/certora/jobs/4e4af1cd-7325-494b-9346-a4a8cb289f61/report ,
p2 https://app.certora.com/orgs/certora/jobs/da67fe48-1427-4fcd-99bf-e4fd11c4218a/report ,
p3 https://app.certora.com/orgs/certora/jobs/0de7ec29-dacb-431c-9996-0da03c930780/report ,
p4 https://app.certora.com/orgs/certora/jobs/f5aff208-23f6-459b-a601-ec425335744d/report ,
p5 https://app.certora.com/orgs/certora/jobs/56cf7974-cc1b-4665-b68c-0ba2dd988a57/report .

- `rate-accumulator.spec`: 36 rules, 35 VERIFIED (5 parametric over all SUsds methods). drip_stored_rho_equals_timestamp is
  VIOLATED, expected-to-fail (finding); the counterexample is from an initialized vault.
- `rate-accumulator-rpow.spec`: 27 rules.
  - 18 VERIFIED: 10 drift pairs, 3 time-monotonicity rules, chi-in-ssr dt 1–7, diff-in-ssr dt 1–3.
  - split_drip_vs_single_drip_drift_bounded is VIOLATED, expected-to-fail (finding). Its run-8 counterexample is chi = RAY+1, ssr = 2^92, gaps (1,2), drift 23 wei.
  - 8 TIMEOUT, expected-to-fail (prover limitation): drift pairs (1,5),(2,3),(3,1),(3,2),(3,3); chi-in-ssr dt 8–15; diff-in-ssr dt 4–7 and 8–15.

Round 2 runs: run 5 (rule-filtered pilot, 2 jobs), runs 6, 7, 8 (full, 5 jobs each). That is 17 jobs and 104 prover-minutes.
Unit total: 30 jobs, 206 minutes.
