# construction-and-immutable-dependencies — commentary (round 2)

Spec: `certora/specs/construction-and-immutable-dependencies.spec`
Confs (final full run): `certora/confs/construction-and-immutable-dependencies-p{1,2,3,4}.conf`
Final full run (round 2, run 5), all parts SUCCEEDED:
- p1 https://app.certora.com/orgs/certora/jobs/bfaa1b7e-adab-4ccc-bfa1-c53197bc0aae/report
- p2 https://app.certora.com/orgs/certora/jobs/1d6f5514-6f78-4e20-974d-b0a2d087da64/report
- p3 https://app.certora.com/orgs/certora/jobs/7b58db47-b88a-46e8-96f5-749f4ec81353/report
- p4 https://app.certora.com/orgs/certora/jobs/413d17bf-2c24-45b1-9038-4c9c5dac4755/report

## Decisions

- **Constructor facts are invariants.** The CVL docs say invariants are the only way to state properties of
  constructors: the base step runs the constructor with arbitrary arguments. A fact that holds only right after
  construction (empty ledger, chain id at deployment) is an invariant with `filtered { f -> false }`. Only its
  base step is checked, which is exactly the claim "immediately after construction". `preserved constructor()`
  blocks hold the pre-deployment facts about Maker state, each with a reason (see the ledger).
- **The constructor's `vat.hope` calls (round 2 correction).** `using VatHopeMock as vatHopeMock`, the
  constructor-scoped `unresolved external in SavingsDai.constructor(address,address) => DISPATCH
  [vatHopeMock.hope(address)] default NONDET` entry and the `hook Sstore vatHopeMock.can[a][b]` now live only in
  `invariants.spec` (owned by the invariants unit), which this spec imports; this spec's own copies were deleted
  (they made the alias registered twice, a typecheck error). The round-1 claim that the dispatch entry is what
  applies was wrong: the invariants unit's call-resolution report (job a87580c9, and test job 5efec2b6 with the
  mock in `files` but no entry/hook) shows that once `VatHopeMock.sol` is in `files`, both constructor calls
  `vat.hope(address(daiJoin))` / `vat.hope(address(pot))` are resolved with selector `0xa3b22fc4` and summarized
  by maker_model.spec `_.hope => vatHopeCVL(e.msg.sender, usr)`, i.e. dss vat.sol `can[msg.sender][usr] = 1`
  written directly into `vatCan`. The dispatch entry is an unused fallback. An independent CALL hook checks that
  exactly two `hope` calls are made, both to `daiJoinVatG` (the Vat read from DaiJoin). (Conf: `VatHopeMock.sol`
  and `DomainDigestHelper.sol` are in `files`.)
- **Chain id.** `env` has no `block.chainid`. The persistent ghost `chainIdG` stands for the transaction's chain
  id. A `CHAINID` hook pins every read to it (EVM: CHAINID is constant within a transaction). A rule chooses a
  chain by constraining `chainIdG`, or leaves it free for "any chain".
- **External calls** are observed with CALL/STATICCALL/DELEGATECALL/CALLCODE opcode hooks, restricted to
  `executingContract == currentContract`. The helper `callHooksObserveDeposit` (satisfy, VERIFIED) shows that
  the hooks fire on summarized Maker calls, and the two `permitDigestCaptureReachable*` rules show the same for
  the summarized 1271 staticcall. permit's ecrecover precompile call (address 1, 128-byte input) has no
  selector: its first 4 bytes are digest bytes. It is therefore classified by `addr == 1 && argsLength == 128`,
  not by selector (run 1 had spurious counterexamples where the digest prefix matched `vat()` or
  `isValidSignature`).
- **EIP-712 references** come from `certora/mocks/DomainDigestHelper.sol`, a pure Solidity helper. It computes
  the canonical domain separator (literal "Savings Dai", "1", chain id, verifying contract) and the permit
  digest for a *given* separator. Hashes are compared, never concrete keccak constants, so equality rests only
  on the Prover's injective hashing.
- **permit digest.** `permitDigestUsesDomainSeparatorView` asserts `capturedDigest ==
  digestWithSeparator(DOMAIN_SEPARATOR(), owner, spender, value, nonce, deadline)` with any `chainIdG` and both
  overloads. The digest is captured from the EIP-1271 query. It is computed once, before the ECDSA/1271
  branch, and both branches use that variable. On ECDSA-success paths the 1271 call is not made, so the digest
  is not observed there; the variable is the same. Reachability on and off the deployment chain is shown by
  the two satisfy helpers.
- **Lifecycle (fresh_deployment_full_lifecycle_reachable).** The one-rule deposit-then-redeem sequence timed out
  on the SMT timeout (run 1, about 330 s). Splitting off the deposit step still left the redeem-after-deposit
  rule timing out (run 2). It is now three rules over one sequence:
  1. `freshDeploymentDepositSucceeds`: from the fresh deployment, `deposit(a, user)` does not revert.
  2. `freshDeploymentDepositLeavesRedeemReadyState`: that deposit, performed from the same premises, leaves
     `redeemReadyState(user, t_redeem)`.
  3. `freshDeploymentRedeemSucceedsAfterDeposit`: from `redeemReadyState`, `redeem(balanceOf[user], user, user)`
     does not revert.

  The premise of rule 3 is exactly what rule 2 proves (a justification rule followed by a `require`). The
  "fresh deployment" premises are proven post-constructor facts: `initialStateIsEmpty`,
  `constructorHopesDaiJoinAndPot` and `daiJoinApprovalStaysMax`.
- **Invariants relied on (conditional until proven by the invariants unit):**
  `invariants.spec:totalSupplyIsSumOfBalances` and `invariants.spec:totalSupplyEqualsVaultPie`, both
  `requireInvariant`ed in `sharesLeaveOnlyWithOwnerConsent`, `sharesMintedOnlyWithMatchingPotJoin` and
  `supplyAndPieChangeOnlyViaVaultOperations`. Without them, run 1 showed the unchecked `balanceOf[to] += value`,
  `balanceOf[receiver] + shares` and `totalSupply +/- shares` wrapping from impossible prestates.
  Importing `invariants.spec` also brings in its VatHopeMock `using`, constructor dispatch entry and Sstore hook
  (see the `vat.hope` item above).
- **`deployedPotUsesVaultVat` (round 2 reformulation).** Round 1 compared a free ghost `potVatG` with `vat()`,
  which no contract code could influence. Now `vatOfG[x]` is "the Vat contract x reports via `vat()`". The
  shared model answers every `vat()` query with `daiJoinVatG` whatever the callee (maker_model.spec
  `_.vat() => daiJoinVatG`; this is an implicit "every queried contract reports DaiJoin's Vat", judge suggestion
  3). The STATICCALL hook ties the per-callee answer to it: for each `vat()` query SavingsDai makes to address x,
  `require vatOfG[x] == daiJoinVatG` (the answer it got is x's Vat). Addresses SavingsDai never queries keep an
  unconstrained `vatOfG`. The invariant is `pot() != 0 => vatOfG[pot()] == vat()`. A constructor that did
  `require(PotLike(_pot).vat() == vat)` would query the Pot, which forces `vatOfG[pot] == daiJoinVatG == vat()`,
  and the base step would pass; the real constructor never queries the Pot, so it fails. The verdict depends on
  the contract. `pot() == 0` is excluded here because it is the separate finding `deployedPotIsNonZero`.
- **`viewsDoNotDependOnCaller` (round 2).** Compares revert status AND return values for every view that takes
  an `env`: DOMAIN_SEPARATOR, PERMIT_TYPEHASH, totalAssets, convertToShares, convertToAssets, maxDeposit,
  previewDeposit, maxMint, previewMint, maxWithdraw, previewWithdraw, maxRedeem, previewRedeem, called via the
  selector-dispatched helper `callViewWithRevert` with the same arguments for both callers, the second call `at
  init`. The other views are declared `envfree` (totalSupply, balanceOf, allowance, nonces, vat, daiJoin, dai,
  pot, deploymentChainId, asset, decimals, name, symbol, version): the Prover's envfree static check proves they
  do not read the env, msg.sender included; for them the rule compares revert status.
- **`noPrivilegedCaller` (round 2).** The compared non-caller post-state now also includes `nonces(a1)`,
  `nonces(a2)`, `vatDai[vault]`, `potChi`, `potRho`, `potPieTotal`, `vatDai[pot]`, `vatDai[daiJoin]`,
  `daiBal[vault]`, `daiBal[a2]` and `daiSupply`, besides totalSupply, balanceOf(a1/a2), `potPie[vault]`,
  `daiBal[a1]`, `allowance(a1, a2)` and the return value.

## Assumptions (all at the `require` / `preserved` site with a reason string)

- Pre-deployment Maker state (`preserved constructor()`): nothing in Vat.can, Dai.allowance or Pot.pie is keyed
  by SavingsDai's address before its constructor runs. Each of these is written only by `msg.sender`, by its
  signature, or by its own join/exit, and the address has no code and no key before deployment.
- STATICCALL hook: `daiJoin.vat()`/`dai()` to address 0 reverts, because a codeless account returns no data
  and solc 0.8.17's ABI decoder reverts on short return data. The DaiJoin model answers for any target, so
  this restores the revert.
- `depsDistinct()` is a deployment fact that the constructor does NOT check. It is required only in
  `vatDustExactAndNeverDecreases` and in the lifecycle rules (premise "canonical dependencies").
- Lifecycle Maker facts (`makerFacts`, `dripSucceedsFrom`, `lifecyclePremises`): DaiJoin live; Pot solvency;
  `daiSupply*RAY <= vat.dai(daiJoin)` (A3); balances are summands of supply; the Vat DAI sum fits in `uint256`
  (Vat.debt); `rho <= now`; drip succeeds. Drip succeeding means `rpow*chi` does not overflow (design doc
  "Reverts and acceptable limits": arithmetic overflow is a numeric boundary) and `tmp >= chi`, i.e.
  `dsr >= ONE`. dss `file("dsr")` does NOT enforce `dsr >= ONE`; otherwise drip reverts in `_sub(tmp, chi)`
  (pot.sol:147), which is Maker's own failure, not SavingsDai's. Source (corrected in round 2): the design
  doc's "Out of scope" list, "governance choosing an appropriate `dsr`" and "liveness when an external
  dependency reverts". (Round 1 wrongly cited line 56, which assumes `dsr >= RAY` only for properties about
  increasing share value.) `chi >= RAY` is the property's own premise.
- **Autosetup link (precondition of every rule, including the constructor base steps).**
  `summaries/SavingsDai_call_resolution.spec` has `links { savingsDai.dai => [dummyERC20Impl, savingsDai]; }`
  (every counterexample shows "Immutable link SavingsDai:dai=DummyERC20Impl, SavingsDai"). So `dai()` and,
  through `constructorDerivesVatAndDaiFromDaiJoin`, DaiJoin's answer `daiJoinDaiG` are restricted to those two
  scene addresses; e.g. a deployment with `daiJoin.dai() == 0` or any other DAI address is excluded. It does not
  affect this unit's properties: no property is about the value of the DAI address (none is about `dai == 0`);
  every DAI call is replaced by the maker_model.spec Dai model (`ALL` summaries of transferFrom/approve, keyed by
  ghosts, not by the token's address), so which of the two addresses `dai` is does not change any behaviour;
  `dai == SavingsDai` is excluded wherever it matters by `depsDistinct()` (the lifecycle and vat_dust rules) and
  the rules that inspect calls compare targets against `currentContract.dai` whatever it is.
- `e.msg.sender != currentContract`: SavingsDai never calls itself (no self-call in the source).

## Model ledger

| External contract | What the VERIFIED rules see | Notes |
|---|---|---|
| Pot (dss pot.sol) | hand-written model `maker_model.spec` (orchestrator-owned): chi/rho/dsr views, drip, join, exit with all dss revert conditions; rpow uninterpreted (A1) | Pot.vat: `vatOfG[pot]`, local to this spec, constrained only by `vat()` queries SavingsDai makes (none to the Pot), used by `deployedPotUsesVaultVat`. The shared `_.vat() => daiJoinVatG` answers `vat()` identically for every callee (implicit "every queried contract reports DaiJoin's Vat"); the STATICCALL hook makes that per-callee via `vatOfG`. The model is exact on the paths used; lifecycle rules (success direction) rely on it keeping every revert, which it does (A1 drops only rpow's own overflow reverts, and `dripSucceedsFrom` assumes those away explicitly). |
| Vat (dss vat.sol) | model: `vatDai`, `vatCan`, move with `wish` check and checked arithmetic, hope | Constructor hope: resolved (selector 0xa3b22fc4) to maker_model `_.hope => vatHopeCVL` (dss `can[msg.sender][usr] = 1`); the VatHopeMock dispatch + Sstore hook from invariants.spec is an unapplied fallback. A2 (Vat.suck in drip) drops the `_add` overflow reverts of `sin[vow]`, `vice` and `debt` (vat.sol:231-234): the lifecycle success rules rely on that permissive gap; justification: design doc "Reverts and acceptable limits", arithmetic overflow is a numeric boundary. Single Vat: two Vats cannot be represented (see narrower). |
| DaiJoin (dss join.sol) | model: vat()/dai() ghosts, join (move + burn with allowance), exit (live check, move, mint (A3)) | `daiJoinDaiG` (= `dai()`) is restricted by the autosetup link to {DummyERC20Impl, SavingsDai} (see Assumptions). |
| Dai (dss dai.sol) | model: transferFrom, approve, balances, allowances, supply (all dss reverts) | `decimals() == 18` of DAI is dss's constant, cited in `tokenMetadataValues`. Autosetup link `savingsDai.dai => [dummyERC20Impl, savingsDai]`: precondition of every rule; the `ALL` model summaries replace both targets. |
| EIP-1271 wallet | arbitrary answer: uninterpreted `walletAnswerG(wallet, digest, chainId, timestamp, origin)`; staticcall, so no state change | Over-approximates every wallet. |
| ecrecover | Prover's precompile model | Stateless. |

## Expected failures (findings)

All three come from the constructor base step of the final run (p1, bfaa1b7e). In run 5 the `deployedPotUsesVaultVat` counterexample has `daiJoin = ...fe82`, `pot() = ...f254` (nonzero, distinct from DaiJoin), `vat() = daiJoinVatG = ...ffff`, `vatOfG[pot] = ...f2f8`; the constructor's only `vat()` query went to DaiJoin, and both hopes were resolved to `vatHopeCVL` (call trace).

1. **`deployedPotIsNonZero`** (mismatched_pot_or_zero_dependency_deployment). The deployer (any account; no
   role exists) deploys with `_pot = address(0)` and a working DaiJoin (the model answers `vat()`/`dai()`). The
   constructor succeeds, `pot() == 0`, and `vat.hope(address(0))` and `dai.approve(daiJoin, max)` are executed.
   No external contract misbehaves: the root cause is the missing check. In the real system, later deposits
   then revert (`pot.rho()` on a codeless address returns no data), so the vault is unusable, but deployment
   succeeds.
2. **`vaultNeverAuthorisesZeroAddress`** (same property, "hope grants must not authorise a wrong address"). The
   same deployment ends with `vat.can(SavingsDai, address(0)) == 1`. Address 0 has no code, so in practice the
   grant cannot be used. It does show that the vault grants Vat authority to whatever `_pot` is, unchecked.
3. **`deployedPotUsesVaultVat`**. The constructor never reads `pot.vat()`: its only `vat()` query goes to
   DaiJoin, so `vatOfG[pot]` is unconstrained. The counterexample is a deployment with a nonzero Pot that
   reports a Vat different from `daiJoin.vat()`, and deployment succeeds (deployer: any account, no role). For an honest Maker deployment the two coincide (chainlog). A
   deployer that passes a Pot bound to another Vat gets a vault whose Pot.join/exit move DAI in a Vat the
   DaiJoin does not use, and whose `hope(pot)` authorises that Pot over the vault's DAI in `vat`.

`deployedDaiJoinIsNonZero` is VERIFIED: `_daiJoin == 0` makes `daiJoin.vat()` revert (no return data).

## Narrower / not expressible

- constructor_derives_vat_and_dai_and_asset_from_daijoin: `daiJoin() == _daiJoin` and `pot() == _pot` are not
  stated against the constructor ARGUMENTS, because CVL does not expose them (a `preserved constructor()` block
  does not capture them). What is proven: the stored `daiJoin()` is the address the constructor queried for
  `vat()`/`dai()`; `vat()`/`dai()` equal those answers; `asset() == dai()`; deposit pulls DAI only via
  `transferFrom` on `dai()` (`externalCallsOnlyToImmutableDependencies`: `transferFromToNonAsset` never
  happens); the stored `pot()` is the address the constructor hoped.
- mismatched_pot_or_zero_dependency_deployment: "deposits that later become unredeemable" under a Pot on
  another Vat is not modelled (one Vat in the model). The missing check itself is shown by the three violated
  invariants.
- external_calls_only_to_immutable_dependencies: the code also makes read-only staticcalls to `pot.chi/rho/dsr`
  and to the ecrecover precompile. The rule allows exactly those, plus the 1271 staticcall, which
  `permitStaticcallOnlyToOwner` and `permitVrsStaticcallOnlyToOwner` pin to `owner`. Every state-changing call
  is one of dai.transferFrom, daiJoin.join/exit, pot.drip/join/exit. There is no delegatecall/callcode, and no
  approve or hope after deployment.

## Partition (final full run)

- p1 (8 invariants): constructorDerivesVatAndDaiFromDaiJoin, constructorHopesDaiJoinAndPot,
  onlyDaiJoinAndPotAreVatAuthorised, onlyDaiJoinIsApprovedForVaultDai, deployedPotIsNonZero,
  deployedDaiJoinIsNonZero, deployedPotUsesVaultVat, vaultNeverAuthorisesZeroAddress.
- p2 (4 invariants + 4 parametric + 9 rules): initialStateIsEmpty, daiJoinApprovalStaysMax,
  deploymentChainIdIsConstructionChainId, cachedDomainSeparatorIsDomainHash, tokenMetadataNeverChanges,
  immutableDependenciesNeverChange, externalCallsOnlyToImmutableDependencies, viewsDoNotDependOnCaller,
  domainSeparatorOnDeploymentChainIsDomainHash, permitDigestUsesDomainSeparatorView,
  permitDigestCaptureReachableOffDeploymentChain, permitDigestCaptureReachableOnDeploymentChain,
  tokenMetadataValues, assetIsDaiDerivedFromDaiJoin, callHooksObserveDeposit, permitStaticcallOnlyToOwner,
  permitVrsStaticcallOnlyToOwner.
- p3 (4 parametric + 2 rules): vaultDaiBalanceNeverDecreases, supplyAndPieChangeOnlyViaVaultOperations,
  sharesMintedOnlyWithMatchingPotJoin, sharesLeaveOnlyWithOwnerConsent, depositPullsExactCallerDai,
  mintPullsExactCallerDai.
- p4 (slow part): vatDustExactAndNeverDecreases, noPrivilegedCaller, freshDeploymentDepositSucceeds,
  freshDeploymentDepositLeavesRedeemReadyState, freshDeploymentRedeemSucceedsAfterDeposit.

## Final status (round 2 full run, run 5)

Every rule and invariant is VERIFIED except the three expected-to-fail findings above (deployedPotIsNonZero,
deployedPotUsesVaultVat, vaultNeverAuthorisesZeroAddress: VERIFIED 13, VIOLATED 1 each, the violation being the
constructor base step; every method preservation step VERIFIED). viewsDoNotDependOnCaller VERIFIED 27 (all
views), noPrivilegedCaller VERIFIED with the extended state. No TIMEOUT, no SANITY_FAILED, no ERROR.

## Run history / budget

| Run | Kind | Jobs | Result |
|---|---|---|---|
| 1 | full (4 parts) | 4 | lifecycle TIMEOUT; precompile-selector false positives; ledger wraps without invariants |
| 2 | filtered (1) | 1 | fixes confirmed; redeem-after-deposit TIMEOUT |
| 3 | filtered (1) | 1 | all VERIFIED after the hook fix and the 3-step lifecycle |
| 4 | final full round 1 (4 parts) | 4 | clean (3 expected findings) |
| 5 | final full round 2 (4 parts) | 4 | clean (3 expected findings); judge round-1 changes in |

Round 2: 1 of 8 runs, 4 jobs, about 13 prover minutes (allowance 20 jobs / 400 min). Unit total: 14 jobs, 50 min.
