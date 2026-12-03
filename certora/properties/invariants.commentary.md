# Commentary: unit `invariants` (round 1)

Spec: `certora/specs/invariants.spec`. Confs: `certora/confs/invariants-p1.conf`, `-p2.conf` and `-p3.conf`.

## Final full run (run 4): every rule and invariant VERIFIED
- p1 (parametric: SUsds): https://app.certora.com/orgs/certora/jobs/21f2d673-32bf-4846-8bd5-cf7349163704/report
- p2 (parametric: SUsds, UsdsMock, UsdsJoinMock, VatMock): https://app.certora.com/orgs/certora/jobs/34530539-e300-4613-b255-e878effc3bfa/report
- p3 (parametric: SUsds): https://app.certora.com/orgs/certora/jobs/2d532024-ea57-4b1d-b562-c35668347ffd/report

## Part partition
- p1: inv_wards_are_zero_or_one, inv_uninitialized_or_rates_at_least_ray, inv_init_flag_zero_means_uninitialized (helper), ssr_never_below_ray, chi_at_least_ray_and_non_decreasing, inv_no_shares_at_zero_or_vault, chi_never_decreases, ssr_changes_only_via_initialize_or_ward_file, file_reverts_for_ssr_below_ray, file_sets_ssr_to_data.
- p2: vault_usds_covers_all_shares, inv_usds_supply_covers_balances, inv_vault_never_approves_usds, inv_uninitialized_vault_cannot_drip (helper), vault_usds_plus_pending_drip_covers_assets, two_holders_claims_covered, vault_usds_never_exceeds_usds_supply.
- p3: total_supply_equals_sum_of_balances.

Parametric scope: p1 and p3 hold invariants over SUsds storage only, so their scope is SUsds. No other scene contract can write SUsds storage:
- The mocks contain no delegatecall and no call into SUsds.
- The only call that can reach SUsds is Usds.permit's ERC-1271 `staticcall`, which cannot modify state.

p2 holds the invariants that involve USDS or Vat state, so its scope includes every scene contract that can change that state. DummyERC20Impl is not linked anywhere and holds none of this state.

## Decisions
- **Uninitialized proxy vs. implementation base case.** The prover's base case resets SUsds storage and runs the implementation constructor, which sets the Initializable flag to `max`. The real proxy starts from all-zero storage. Every invariant also holds in the all-zero state: chi = ssr = rho = 0, no wards, no shares, flag 0. So the induction step covers the proxy from its creation.
- **"Initialized".** This is `Initializable._initialized == 1`, read through `currentContract.ext_openzeppelin_storage_Initializable._initialized` (enabled by storage_extension_annotation). It is the only value the `initializer` modifier writes. With it:
  - `ssr_never_below_ray` is `(ssr == 0 || ssr >= RAY) && (flag == 1 => ssr >= RAY)`.
  - `chi_at_least_ray_and_non_decreasing` is `flag == 1 => chi >= RAY`.
- **Helper `inv_init_flag_zero_means_uninitialized`.** It states `flag == 0 => chi == 0 && ssr == 0 && no ward`. It shows initialize() cannot lower chi or reset ssr. It is used by chi_never_decreases and by the ssr transition rule.
- **Helper `inv_uninitialized_vault_cannot_drip`.** It states `chi == 0 => rho == 0 && vat.can[SUsds][usdsJoin] == 0 && totalSupply == 0`. Without it there are two problems:
  - initialize() on a vault with shares but chi == 0 would break solvency.
  - _mint's unchecked `totalSupply + shares` could wrap in the uninitialized state.

  It rests on the premise `block.timestamp > 0`: no transaction runs at unix time 0. With that premise, every drip() in the uninitialized state reaches `vat.move(src = SUsds, …)`, which reverts because `wish(SUsds, usdsJoin)` is false.
- **Sums.** Ghost mirror mappings are kept for SUsds.balanceOf, Usds.balanceOf and `(wards[a] == 1)`:
  - An Sstore hook writes each mirror on every store.
  - An Sload hook `require`s equality on every read. This is sound because the mirror is, by construction, the stored value.
  - Init_state axioms set each entry and the `usum` to 0.

  `usum` gives the solver "the sum is ≥ any finite subset", so no hand-written pair lemma is needed for the unchecked `+=` in transfers and mint. The ward count is `usum` over the 0/1 mirror.
- **vault_usds_covers_all_shares.** It is stated with the **stored** chi: `usds.balanceOf(vault) >= floor(totalSupply * chi / RAY)`. This holds in every state, which is stronger than "where chi is current". The "plus what drip would mint now" form is the rule `vault_usds_plus_pending_drip_covers_assets`. That rule computes drip's nChi with the same `rpowG` expression as `drip()` and `convertToAssets()`, and compares against `convertToAssets(totalSupply)`. The "sum of floor(balanceOf[u]*chi/RAY)" consequence is proven for any two distinct holders (`two_holders_claims_covered`). This is a bounded instance; the general case follows from floor-superadditivity together with total_supply_equals_sum_of_balances.
- **Transition parts.**
  - `chi_never_decreases`: parametric over all non-view SUsds methods.
  - `ssr_changes_only_via_initialize_or_ward_file`: parametric; ssr changes only in initialize (to RAY) or file by a ward.
  - `file_sets_ssr_to_data`
  - `file_reverts_for_ssr_below_ray`: for any `what`, which includes "ssr".
- **No methods block.** All reads are direct storage reads or calls with an explicit env, so importing components cannot clash with this file. Ghost names use the prefix `invG_`, definitions use `inv*`, and aliases are `invUsds`, `invJoin` and `invVat`.

## Summaries used, and their soundness
- `SUsds_difficulty_summaries.spec`: `_rpow` → `rpowG` with four axioms. Its soundness is the summary-soundness unit's job. It never reverts, so it admits more executions; that is sound for invariants and for "if it succeeds" rules. The rules here use it in these ways:
  - `chi_never_decreases` and `chi_at_least_ray` rely on the axiom `x >= RAY ⇒ rpowG >= RAY`.
  - The pending-drip rule uses the same `rpowG` the contract uses.
- `SUsds_base_summaries.spec` → `UUPSUpgradeable.spec`: `upgradeToAndCall` is `HAVOC_ALL DELETE`, so it is excluded from every parametric check here. Justifications:
  - In this scene SUsds is the implementation itself, so `onlyProxy` (`address(this) != __self`) makes it revert anyway.
  - An upgrade to arbitrary code is a ward-only trust action that no structural invariant can survive. The upgradeability unit covers it.

## Assumptions (preserved blocks), each justified in the spec
1. `invNotFromVault`: `e.msg.sender != SUsds` for every top-level call in the parametric checks. SUsds never calls itself. It calls Usds, UsdsJoin and Vat only inside its own functions (`_mint`, `_burn`, `drip`, `initialize`), and those are checked as SUsds methods.
2. `block.timestamp > 0`: in `inv_uninitialized_vault_cannot_drip` and `total_supply_equals_sum_of_balances`.
3. Usds.permit with `owner == SUsds` is excluded in `inv_vault_never_approves_usds`:
   - SUsds has no `isValidSignature` and no fallback, so the ERC-1271 staticcall fails.
   - An ECDSA signature for a CREATE-derived address costs about 2^160 work.
4. Constructor (base-case) preserved blocks. The prover resets only SUsds storage, while the other contracts' storage is arbitrary:
   - `Usds.totalSupply == 0`: USDS's own creation state. SUsds's constructor writes no USDS storage, and every USDS method is in scope.
   - `Usds.allowance[SUsds][spender] == 0` and `Vat.can[SUsds][usdsJoin] == 0`: nothing can act as the SUsds address before it is deployed. It has no code before CREATE and no known key.

## Model ledger
| External contract | Seen as | Notes |
|---|---|---|
| Usds (UsdsMock) | real code via mock (== usds/src/Usds.sol token logic, per closure.json) | all of its methods are in p2's parametric scope; permit's ERC-1271 staticcall is unresolved (havoc of a staticcall: no state change) |
| UsdsJoin (UsdsJoinMock) | real code via mock (== usds/src/UsdsJoin.sol minus event fields) | linked; exit → vat.move + usds.mint |
| Vat (VatMock) | real code via mock (dss vat.sol semantics for suck/move/hope) | `wish`/`can` semantics are what `inv_uninitialized_vault_cannot_drip` relies on: move reverts unless src == msg.sender or can[src][msg.sender] == 1 (dss vat.sol `move`) |
| Vow | address only | receives sin in vat.suck; holds no state these invariants use |
| ERC-1271 signer | havoc (staticcall) | cannot write state |

No hand-written model of an external contract is used.

## Expected failures
None.

## Run history (4 runs)
1. Full run: failures from the scalar ward-count ghost, missing usum init axioms, arbitrary non-SUsds base state, the vault-balance conjunct read through a CVL storage read, and missing requireInvariants. All were fixed as described above.
2. Full run: two remaining failures, each fixed by adding a requireInvariant.
   - Solvency for withdraw/redeem: added `total_supply_equals_sum_of_balances`.
   - The uninitialized helper: added `inv_uninitialized_or_rates_at_least_ray`.
3. Filtered run of those two invariants: VERIFIED.
4. Final full run (links above): all VERIFIED.
