# Unit `invariants` — commentary (round 2)

Spec: `certora/specs/invariants.spec` (single writer: this unit). Conf: `certora/confs/invariants-p1.conf`
(scene: SavingsDai, DummyERC20Impl, VatHopeMock; one part: 8 rules/invariants, 6 of them parametric).

## Rules and properties

| property | rule / invariant | what it checks |
|---|---|---|
| total_supply_equals_sum_of_balances | `totalSupplyIsSumOfBalances` | `totalSupply == sumOfBalances` (mathint ghost over `balanceOf`), base = constructor, step = every method. A wrapped unchecked add/sub in transfer/transferFrom/_mint/_burn would make the uint256 write differ from the mathint sum by 2^256 and break the equality, so the "cannot wrap" sentence is part of this invariant. |
| total_supply_equals_sum_of_balances | `balanceAtMostTotalSupply` | stated consequence `balanceOf[a] <= totalSupply`, from the invariant through the contract's `balanceOf` getter. |
| total_supply_equals_vault_pie | `totalSupplyEqualsVaultPie` | `totalSupply == potPie[SavingsDai]`. |
| no_shares_at_zero_or_vault_address | `noSharesAtZeroOrVault` | `balanceOf[0] == 0 && balanceOf[SavingsDai] == 0`. |
| no_shares_at_zero_or_vault_address | `transferFromZeroOrVaultReverts` | stated consequence: `transferFrom(from, to, v)` with `from ∈ {0, SavingsDai}` and `v > 0` reverts (the two requires are the property's own premises). |
| daijoin_dai_allowance_max_and_never_lowered | `vaultDaiAllowanceToDaiJoinIsMax` | `daiAllow[SavingsDai][daiJoin] == max_uint256`; base = constructor (calls `dai.approve(daiJoin, max)` and ignores the bool), step = all 13 state-changing methods (deposit/mint/withdraw/redeem and overloads, transfer/transferFrom, approve/increase/decreaseAllowance, both permits). |
| vault_vat_authorisations_persist | `vaultVatAuthorisationsPersist` | `vatCan[SavingsDai][daiJoin] && vatCan[SavingsDai][pot]`. |
| vault_vat_authorisations_persist | `vaultVatAuthorisationsNeverRevoked` | parametric over every method: once set, neither authorisation is cleared. |

## Assumptions (all justified at the place they are written)

- `sumOfBalances` `init_state axiom == 0`: SavingsDai's storage is zero before its constructor; the constructor writes no balance.
- `Sload` hook `require sumOfBalances >= balanceOf[a]`: each balance is a non-negative summand of the sum (standard sum-of-balances lemma).
- `totalSupplyIsSumOfBalances` preserved: `requireInvariant totalSupplyEqualsVaultPie()` (proven in this unit) — `_mint`'s unchecked `totalSupply + shares` cannot wrap because Pot.join added `shares` to `pie[SavingsDai] == totalSupply` with a checked add.
- `totalSupplyEqualsVaultPie` `preserved constructor()`: `require potPie[SavingsDai] == 0`. **Trust assumption (Maker state at deployment)**: dss pot.sol writes `pie[usr]` only in `join`/`exit` with `usr = msg.sender`; no code runs at SavingsDai's address before its constructor, and the constructor never joins/exits. Maker ghosts are otherwise arbitrary at the start of the constructor check.
- **Round 2: the round-1 entry `unresolved external in SavingsDai._ => DISPATCH [] default NONDET` is deleted** (judge round 1, 5b: an empty-list NONDET drops the side effect of Vat.hope, and its claim "can only make a vatCan check fail, never pass" was wrong for negative vatCan facts). No contract-wide catch-unresolved entry remains.
- Scene: `certora/mocks/VatHopeMock.sol` is in `files` (body identical to dss vat.sol `hope`: `can[msg.sender][usr] = 1`). invariants.spec declares `using VatHopeMock as vatHopeMock`, the constructor-scoped `unresolved external in SavingsDai.constructor(address,address) => DISPATCH [vatHopeMock.hope(address)] default NONDET`, and `hook Sstore vatHopeMock.can[a][b] { vatCan[a][b] = v != 0 }`, with the justification at the entry. invariants.spec is the only file that declares these three; every conf whose spec imports invariants.spec lists the mock (the `using` makes a missing file a typecheck error).
- **Which mechanism takes effect (call-resolution report of the final run a87580c9):** both constructor calls `vat.hope(address(daiJoin))` / `vat.hope(address(pot))` (SavingsDai.sol:97-98) are now resolved with selector `0xa3b22fc4` and summarized by maker_model.spec:71 `_.hope => vatHopeCVL(e.msg.sender, usr)` ("applied to calls where no callee could be resolved"); the dispatch entry is NOT applied (no call is left with an unknown selector). The selector recovery comes from the mock being in the scene: a test job with VatHopeMock in `files` but WITHOUT the using/dispatch/hook (5efec2b6, rule vaultVatAuthorisationsPersist only) shows the same resolution to vatHopeCVL and VERIFIED 14/14. The dispatch entry is kept only as a safety net: if the selector were ever lost again, it would route the call to the dss-identical mock instead of an AUTO havoc; its `default NONDET` covers only a non-hope unresolved constructor call, and the constructor has none (daiJoin.vat(), daiJoin.dai(), dai.approve are resolved to the model, see the same report).
- Effect on the three other base cases: with the hope calls resolved, no constructor call is havocked, so the base cases of totalSupplyIsSumOfBalances, totalSupplyEqualsVaultPie and vaultDaiAllowanceToDaiJoinIsMax no longer depend on any workaround.
- `depsDistinct()` is NOT required anywhere in this unit.

## Model ledger (maker_model.spec, dss @ fa4f663)

| external op | used by | real code | model | notes |
|---|---|---|---|---|
| Pot.join / Pot.exit | totalSupplyEqualsVaultPie, totalSupplyIsSumOfBalances (steps for deposit/mint/withdraw/redeem) | pot.sol | exact CVL (`potJoinCVL`/`potExitCVL`): `rho == now` check, checked add/sub on `pie[msg.sender]` and `Pie`, `vat.move` with `wish` check | all reverts kept |
| Pot.drip / chi / rho / dsr | same steps | pot.sol | `potDripCVL` exact except A1 (rpow uninterpreted, rpow overflow reverts dropped) and A2 (suck's sin/vice/debt not modelled) | neither touches `pie`, `totalSupply` or balances |
| Vat.move | via Pot/DaiJoin | vat.sol | exact (`wish`, checked sub/add) | |
| Vat.hope | constructor; vaultVatAuthorisationsPersist base | vat.sol `can[msg.sender][usr] = 1` | exact: `vatHopeCVL` (maker_model.spec:71), reached in the constructor (selector 0xa3b22fc4 resolved, job a87580c9); fallback dispatch to VatHopeMock (dss-identical body, Sstore hook into vatCan) never applied | positive and negative vatCan facts both faithful |
| DaiJoin.vat / dai | constructor | join.sol public immutables-like getters | ghosts `daiJoinVatG`/`daiJoinDaiG` | arbitrary values, as at deployment |
| DaiJoin.join / exit | deposit/mint/withdraw/redeem steps | join.sol + dai.sol burn/mint | exact; A3 (DaiJoin is a ward of Dai) | `burn` leaves `allowance[SavingsDai][daiJoin]` untouched when it is max (dai.sol) |
| Dai.approve | constructor; vaultDaiAllowanceToDaiJoinIsMax base | dai.sol `allowance[msg.sender][usr] = wad; return true` | exact (`daiApproveCVL`) | the bool the constructor ignores is always true in dai.sol; the base case shows the allowance is max after deployment with the real Dai behaviour |
| Dai.transferFrom | deposit/mint steps | dai.sol | exact | only `allowance[src][SavingsDai]` can change, never `[SavingsDai][daiJoin]` |

Maker state is arbitrary at rule/invariant start; the induction steps of all five invariants needed no Maker-side fact.

## Runs (round 2, this unit)

| job | what | result |
|---|---|---|
| a87580c9 | part 1 round 2 iter 1 (FINAL full run): VatHopeMock in scene, using/constructor dispatch/hook, `SavingsDai._` entry deleted | all 8 VERIFIED, incl. vaultVatAuthorisationsPersist 14/14 (constructor base + 13 methods) |
| 5efec2b6 | test: VatHopeMock in `files` only, no using/entry/hook (temporary spec copy), rule vaultVatAuthorisationsPersist | VERIFIED 14/14; hope resolved to vatHopeCVL, same as a87580c9 |

## Runs (round 1, this unit)


| job | what | result |
|---|---|---|
| e0eec8b0 | part 1 iter 1 (full) | 3 base cases VIOLATED (AUTO havoc of hope) |
| fe7895db | test: `_.hope ... ALL` | hope still unresolved (AUTO) |
| e3b47a20 | part 1 iter 3 (full): `unresolved external in SavingsDai.constructor(...)` | entry not applied, same 3 base-case failures |
| b202bc5e | test: scope `SavingsDai._` + solc_optimize 200 | NONDET applied; sum/pie base cases VERIFIED; hope still unresolved under the optimizer |
| cfee447b | test: scope `SavingsDai._`, base compiler settings | same as above |
| 3f5f498d | part 1 iter 5 (FINAL full run) | all VERIFIED except the base case of vaultVatAuthorisationsPersist |

(Log-name note: `invariants-p1_run3.log` holds the link of the hope-ALL test job and `invariants-test_run2.log` the link of the iter-3 job; the saved reports `invariants-test_run2.report.json` = fe7895db and `invariants-p1_run3.report.json` = e3b47a20.)

## Expected failures

None (round 2). The round-1 expected failure of `vaultVatAuthorisationsPersist` (constructor base case) was a model artefact of the empty-list NONDET entry, not a code issue; it is VERIFIED now.

## Final status

Final full run (1 part): https://app.certora.com/orgs/certora/jobs/a87580c9-f09b-44fe-b791-91e6468fb0d4/report

| rule | status |
|---|---|
| totalSupplyIsSumOfBalances | VERIFIED (14/14: base + 13 methods) |
| balanceAtMostTotalSupply | VERIFIED |
| totalSupplyEqualsVaultPie | VERIFIED (14/14) |
| noSharesAtZeroOrVault | VERIFIED (14/14) |
| transferFromZeroOrVaultReverts | VERIFIED |
| vaultDaiAllowanceToDaiJoinIsMax | VERIFIED (14/14) |
| vaultVatAuthorisationsPersist | VERIFIED (14/14, constructor base included) |
| vaultVatAuthorisationsNeverRevoked | VERIFIED (40/40) |

Budget used by this unit in round 2: 2 jobs (round 1: 6 jobs, about 11 min).

## Confs of importing units changed in round 2 (only their `files` list: + certora/mocks/VatHopeMock.sol)

erc-20-share-token-p1..p4, erc-4626-deposit-and-mint-p1..p3, erc-4626-withdraw-and-redeem-p1..p2, rate-projection-and-conversions-p1..p5 (all typecheck). construction-and-immutable-dependencies-p1..p4 already listed it. construction-and-immutable-dependencies.spec does NOT typecheck against this invariants.spec until it removes its own `using VatHopeMock as vatHopeMock;`, its `unresolved external in SavingsDai.constructor(address,address) => DISPATCH [vatHopeMock.hope(address)] default NONDET;` and its `hook Sstore vatHopeMock.can[...]` (error: "Registered contract alias vatHopeMock more than once"); with those three removed it typechecks (checked on a temporary copy).

## Round 1 history


Final full run (1 part): https://app.certora.com/orgs/certora/jobs/3f5f498d-73f7-4760-8393-30be0860746e/report

| rule | status |
|---|---|
| totalSupplyIsSumOfBalances | VERIFIED (14/14: base + 13 methods) |
| balanceAtMostTotalSupply | VERIFIED |
| totalSupplyEqualsVaultPie | VERIFIED (14/14) |
| noSharesAtZeroOrVault | VERIFIED (14/14) |
| transferFromZeroOrVaultReverts | VERIFIED |
| vaultDaiAllowanceToDaiJoinIsMax | VERIFIED (14/14) |
| vaultVatAuthorisationsPersist | expected-to-fail (prover limitation): 13 steps VERIFIED, constructor base VIOLATED |
| vaultVatAuthorisationsNeverRevoked | VERIFIED (40/40) |

No SANITY_FAILED leaves. Budget used by this unit in round 1: 6 jobs (about 11 min).
