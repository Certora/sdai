# Upgradeability unit: commentary (round 1)

Spec: `certora/specs/upgradeability.spec`. Confs: `certora/confs/upgradeability-p1.conf` and `-p2.conf`.
Helper scripts: `certora/scripts_upg/mkconf.py` builds the confs.

## Decisions

- **Imports.** The spec does NOT import `summaries/SUsds_base_summaries.spec`. That file only imports
  `UUPSUpgradeable.spec`, which declares `_.upgradeToAndCall => HAVOC_ALL DELETE`, and that would remove
  the entry point this unit is about. The spec imports `SUsds_call_resolution.spec`, `erc7201.spec` and
  `SUsds_difficulty_summaries.spec` verbatim. The `_rpow` summary only matters for the parametric
  rules that reach drip, deposit, mint, withdraw or redeem. Those rules are of the form "if it succeeds
  then", and the summary is sound for that form.
- **Two execution contexts, one verified contract.** The prover leaves the private immutable
  `UUPSUpgradeable.__self` unconstrained, because it is not linked. CVL reads it by direct immutable
  access (`currentContract.__self`).
  - `isBare()` (`__self == currentContract`) models the implementation called directly.
  - `!isBare()` models SUsds code running by delegatecall on the proxy's storage, where `address(this)`
    is the proxy.
  
  The real `onlyProxy` and `notDelegated` checks run unchanged. No harness changes the verified contract.
- **Reading the slots.**
  - The Initializable ERC-7201 struct is exposed by the existing `storage_extension_annotation: true`, as
    `currentContract.ext_openzeppelin_storage_Initializable._initialized/_initializing`.
  - The ERC-1967 implementation slot is exposed by the storage-extension harness
    `certora/harnesses/ERC1967ImplementationSlotExtension.sol`, through the conf entry
    `storage_extension_harnesses: ["SUsds=ERC1967ImplementationSlotExtension"]`. The file is also added to
    `files`. The harness contains no code. It only declares that the slot
    `0x3608…2bbc` holds an address. The traces confirm that `ERC1967Utils.getImplementation` and
    `_setImplementation` load and store `SUsds.erc1967Implementation`.
- **Bare-implementation facts are helper invariants, without property tags:**
  - `bare_initializers_disabled`: `isBare ⇒ _initialized == max_uint64 && !_initializing`. The base
    case runs the real constructor, including `_disableInitializers`.
  - `bare_vat_permission_never_granted(usr)`: `isBare ⇒ vat.can[impl][usr] == 0`.
  - `uninitialized_has_no_wards(x)`: `_initialized == 0 ⇒ wards[x] == 0`.
- **upgradeToAndCall with non-empty data.** The delegatecall target holds arbitrary code. The prover
  applies its AUTO summary to that call, which havocs everything; the trace shows "All non-persistent
  ghosts were havoc'd". That is the right model of an unknown new implementation, so it stays in every
  rule that calls `upgradeToAndCall` with arbitrary data. Some properties are statements about SUsds
  code: `rho_never_in_future_and_monotonic` and the invariant `uninitialized_has_no_wards`. For those,
  the upgrade step is checked with empty data. The delegated call that follows runs newImpl's code.
  When newImpl is SUsds-compatible, that call is one of the SUsds entry points, which the same
  parametric rule or induction already covers. This decomposition is written next to the filter and
  next to the preserved block.
- **Sequence for `upgrade_call_cannot_rerun_initialize`.** The prover cannot resolve the delegatecall
  of arbitrary `data` to `initialize()`. The rule therefore performs the transaction's two steps in order:
  1. `upgradeToAndCall(newImpl, "")` with the same sender and `msg.value == 0`. This runs auth, the UUID
     check and `_setImplementation`; only the empty-data branch adds the non-payable check.
  2. `initialize()` on the same storage with the original env and any `msg.value`. Delegatecall keeps
     the sender and the value.

## Summaries and models: soundness

| Model | What it stands for | Direction / soundness |
|---|---|---|
| `_.proxiableUUID() => proxiableUUIDModel(calledContract) ALL` | the STATICCALL to the new implementation (`UUPSUpgradeable._upgradeToAndCallUUPS`) | The callee is arbitrary. The model returns any bytes32 or reverts, chosen per callee. A staticcall cannot change state. A malformed return also ends in a revert. The model therefore covers every behaviour of a real callee, which is the direction the "withstands" rules need. |
| `VatMock.hope(usr) => hopeModel(executingContract, usr)` | dss `Vat.hope` (`VatMock.sol:177`, the same as dss vat.sol) | If `hopeRevertsG` is set, the call reverts. Otherwise it runs the REAL `VatMock.hope` with `msg.sender` = the vault. This is a superset of the real behaviour, because the real hope never reverts at 0 value. That is sound for the "if success then" rules and the "reverts" rules here. No rule in this unit claims that initialize succeeds. |
| `hook EXTCODESIZE` ⇒ `codeSizeG[a]` | `address.code.length` | It only makes repeated reads of one account consistent. Any value is allowed. The rule premises name `codeSizeG[currentContract] > 0` ("proxy deployed") explicitly. |
| delegatecall in `ERC1967Utils.upgradeToAndCall` | newImpl code in the proxy context | AUTO havoc: arbitrary effects, which is the most general model. |
| `_rpow => rpowG` (imported) | the pure `_rpow` | See `SUsds_difficulty_summaries.spec`; its soundness is checked by the summary-soundness unit. |

## Model ledger (external contracts that VERIFIED rules depend on)

- **Vat (VatMock = dss vat.sol hope/move/suck semantics).** The real code runs, apart from `hope`, which
  is modelled as described above. The rules involved are:
  - `initialize_sets_exact_state` and `initialize_reverts_if_hope_reverts` assert `can[vault][usdsJoin] == 1`.
  - `bare_implementation_cannot_issue_shares` uses the real `move`, which reverts on `!wish(src,
    msg.sender)`, together with the real `suck`, which reverts unless the caller is a ward.
  
  Revert conditions kept: `move`'s wish check and `suck`'s auth check, both from the real code. Left out:
  none.
- **UsdsJoin (UsdsJoinMock = usds/src/UsdsJoin.sol).** The real code runs. `exit` reaches `vat.move`
  with `src = msg.sender`.
- **Usds (UsdsMock = usds/src/Usds.sol).** The real code runs. It is read for the balance and supply
  checks.
- **New implementation.** It is a hand model: `proxiableUUID` returns an arbitrary value or reverts, and
  the delegatecall is a havoc. The real preconditions are that the target has code and that its
  `proxiableUUID` returns the slot. Both stay as free inputs, so the rules check that the contract
  enforces them.
- **ERC1967Proxy.** It is not in the scene. It is represented by the proxy context described above. Rule
  premises use two facts about it, with their sources:
  - Its constructor makes exactly one delegatecall, the `initialize` data, on a fresh account whose
    storage is zero (OZ ERC1967Proxy constructor). That gives the premises of `initialize_sets_exact_state`.
  - After construction it has code (`codeSizeG[currentContract] > 0`).

## Trust assumptions (requires that are not premises of the property)

- `e.block.timestamp <= max_uint64`. `rho` is a uint64 (`src/SUsds.sol:61`), and unix time reaches 2^64 s
  only after about 5.8e11 years. Used in `initialize_sets_exact_state`, `rho_never_in_future_and_monotonic`
  and the two accrual rules.
- `e.block.timestamp > 0` in `bare_implementation_cannot_issue_shares`. Every block after genesis has a
  positive timestamp. At timestamp 0 (with rho == 0), `drip` is a no-op and `mint` would credit shares
  for 0 assets.
- `preserved constructor()` of `bare_vat_permission_never_granted` assumes `vat.can[impl][usr] == 0`.
  The base case resets only SUsds's storage. A not-yet-deployed CREATE/CREATE2 address has no key and no
  code, so it never called `hope`.
- The preserved block of `uninitialized_has_no_wards` checks `upgradeToAndCall` with `data.length == 0`;
  see the decomposition in Decisions.
- `require e.msg.sender != currentContract` in the ETH rules. The vault never calls its own entry
  points: no SUsds code makes an external self-call.

## Expected failures (findings)

1. **`plain_upgrade_requires_current_accumulator` and `upgrade_with_call_requires_current_accumulator`:
   VIOLATED, finding (property `upgrade_without_drip_retroactive_accrual`).**
   - Counterexample (run 2): a ward (`wards[sender] == 1`) calls `upgradeToAndCall(newImpl, "")` in the
     proxy context. The newImpl has code and returns the right UUID. `rho` is `0xfffffffffffff07c` and
     is below `block.timestamp`, and the call succeeds. With data (length 3, value 2) it also succeeds
     with `rho` 5 below now.
   - Cause: `_authorizeUpgrade` checks only `auth`. Unlike `file("ssr")` (`src/SUsds.sol:206`), it does
     not require `rho == block.timestamp`. If the new implementation changes the accrual semantics, the
     interval [rho, now] is priced by the new logic.
   - Who acts: a ward (governance spell), with an honest new implementation; no external contract
     misbehaves. Mitigation is procedural: the spell must call `drip()` in the same transaction, or pass
     it in `data` as a call that runs before the new semantics take effect. The code does not enforce it.
     Severity is low or informational.
2. **`getImplementation_after_upgrade_with_call`: VIOLATED, finding (by design, informational).**
   - With non-empty data, the delegatecalled newImpl code runs in the proxy context and can write the
     ERC-1967 slot. For example, an SUsds-compatible newImpl reached through
     `upgradeToAndCall(other, "")` with the same ward as sender passes `onlyProxy`, because the slot
     already equals newImpl's `__self`.
   - Counterexample: a ward and data of length 268435399; the delegatecall havoc sets the slot to
     `0xffff…ffff`.
   - Who acts: the ward chooses `data`. The empty-data form is VERIFIED.
3. **`upgrade_with_call_eth_balance_never_grows`: VIOLATED, finding (informational).**
   - `upgradeToAndCall` is `payable`. With non-empty data, `ERC1967Utils.upgradeToAndCall` skips
     `_checkNonPayable`, so the proxy accepts ETH.
   - Counterexample: a ward sends 1 wei with data of length 9.
   - Who acts: only a ward, by choice. The proxy has no way to move ETH out unless a future
     implementation adds one. Every other entry point (`eth_balance_never_grows`, parametric) and the
     empty-data upgrade are VERIFIED.

The property `initialize_once_proxy_only_exact_state` also carries a note. OZ's `initializer` allows a
second `initialize` while `_initialized == 1 && address(this).code.length == 0`, which is a window that
only exists inside the proxy constructor. The ERC1967Proxy constructor makes exactly one delegatecall, so
"at most once" holds for the deployed system. The rules state "later call" with the proxy having code.

## Part partition

- p1 has 16 non-parametric rules:
  - initialize: `initialize_sets_exact_state`, `initialize_touches_only_its_fields`,
    `initialize_reverts_once_initialized`, `initialize_twice_reverts`, `bare_initialize_always_reverts`,
    `initialize_reverts_if_hope_reverts`;
  - upgrade authorization and context: `upgradeToAndCall_requires_ward`,
    `bare_upgradeToAndCall_always_reverts`, `proxiableUUID_reverts_when_delegated`;
  - getImplementation: `getImplementation_after_plain_upgrade`, `getImplementation_after_upgrade_with_call`;
  - accrual: `plain_upgrade_requires_current_accumulator`, `upgrade_with_call_requires_current_accumulator`;
  - other upgrade rules: `plain_upgrade_preserves_state`, `upgrade_rejects_non_uups_implementation`,
    `upgrade_with_initialize_call_reverts`.
- p2 has 3 invariants and 5 parametric rules (8 in total), plus 4 non-parametric rules:
  - invariants: `bare_initializers_disabled`, `bare_vat_permission_never_granted`,
    `uninitialized_has_no_wards`;
  - parametric rules: `implementation_slot_changes_only_by_ward_upgrade`, `bare_never_delegatecalls`,
    `rho_never_in_future_and_monotonic`, `bare_implementation_cannot_issue_shares`,
    `eth_balance_never_grows`;
  - non-parametric rules: `upgrade_without_call_rejects_eth`, `upgrade_with_call_eth_balance_never_grows`,
    `delegatecall_hook_is_live` (a reachability witness for the DELEGATECALL hook), and
    `getImplementation_returns_slot`.

## Runs

- Run 1 (full):
  - p1: https://app.certora.com/orgs/certora/jobs/b5f276bf-f9dd-4e5b-95e8-6346c927a445/report
  - p2: https://app.certora.com/orgs/certora/jobs/9b0b9d03-9d4e-49a3-9df0-ffacd88bf928/report
  
  Two helper invariants failed:
  - `uninitialized_has_no_wards` failed on `rely`. Fix: requireInvariant for `msg.sender`.
  - `bare_vat_permission_never_granted` failed in the base case, because the Vat storage is not reset.
    Fix: a `preserved constructor()`.
- Run 2 (rule-filtered): https://app.certora.com/orgs/certora/jobs/fcb220c3-3a68-49a3-a887-cb2b6c8c6c0e/report.
  The fixes hold. The accrual counterexamples are now realistic: timestamp < 2^64.
- Run 3 (FINAL full run, same spec text modulo comments): p1 https://app.certora.com/orgs/certora/jobs/bca1958b-b046-44ae-a445-7830ae0f3aa1/report , p2 https://app.certora.com/orgs/certora/jobs/341d6cb1-6d9b-400c-a289-726022af4805/report . 24 rules/invariants VERIFIED (incl. the delegatecall_hook_is_live witness), 4 VIOLATED as expected (the findings above). After it only `// EXPECTED TO FAIL` comment lines were added to the spec.
