import json, sys
it = sys.argv[1]
base = json.load(open('/work/certora/confs/SUsds.conf'))
p2 = ["bare_initializers_disabled","bare_vat_permission_never_granted","uninitialized_has_no_wards",
      "implementation_slot_changes_only_by_ward_upgrade","bare_never_delegatecalls","rho_never_in_future_and_monotonic",
      "bare_implementation_cannot_issue_shares","eth_balance_never_grows",
      "upgrade_without_call_rejects_eth","upgrade_with_call_eth_balance_never_grows","delegatecall_hook_is_live","getImplementation_returns_slot"]
p1 = ["initialize_sets_exact_state","initialize_touches_only_its_fields","initialize_reverts_once_initialized",
      "initialize_twice_reverts","bare_initialize_always_reverts","initialize_reverts_if_hope_reverts",
      "upgradeToAndCall_requires_ward","bare_upgradeToAndCall_always_reverts","proxiableUUID_reverts_when_delegated",
      "getImplementation_after_plain_upgrade","getImplementation_after_upgrade_with_call",
      "plain_upgrade_requires_current_accumulator","upgrade_with_call_requires_current_accumulator",
      "plain_upgrade_preserves_state","upgrade_rejects_non_uups_implementation","upgrade_with_initialize_call_reverts"]
parts = {1: p1, 2: p2}
if len(sys.argv) > 2:  # rule-filtered single part
    parts = {1: sys.argv[2].split(',')}
for k, rules in parts.items():
    c = dict(base)
    c["files"] = base["files"] + ["certora/harnesses/ERC1967ImplementationSlotExtension.sol"]
    c.update({
        "verify": "SUsds:certora/specs/upgradeability.spec",
        "parametric_contracts": ["SUsds"],
        "optimistic_loop": True,
        "rule_sanity": "basic",
        "wait_for_results": "none",
        "global_timeout": 1800,
        "storage_extension_harnesses": ["SUsds=ERC1967ImplementationSlotExtension"],
        "rule": rules,
        "msg": f"upgradeability part {k} iter {it}",
    })
    json.dump(c, open(f'/work/certora/confs/upgradeability-p{k}.conf', 'w'), indent=1)
print(len(p1)+len(p2))
