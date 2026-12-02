# Phase 4 record: property classes (references/property-classes.md)

The hosted property generator (run eb898247-5c19-4c40-847e-106ca8f01fc3) produced 108 properties in six components, which match the six Phase 2 components of SavingsDai one for one. Assignment: 1:1 by component name, except that permit_allowance_equivalent_to_approve_and_usable moved from "ERC-20 share token" to "EIP-2612 permit with EIP-1271" (it is about permit's effect), and three purely structural invariants (total_supply_equals_sum_of_balances, no_shares_at_zero_or_vault_address, daijoin_dai_allowance_max_and_never_lowered) moved to the Structural invariants batch so that each is formalized once, by the unit that owns the invariant file. No property was dropped: none is about event emission, off-chain events, hash collisions or what the type system already guarantees.

One local round per component, with the generated list as the record of what was considered. The local round added nothing to any component (stop signal); it added two structural invariants (total_supply_equals_vault_pie, vault_vat_authorisations_persist), which other units need as preconditions.

| Class | Where it is covered / why not |
|---|---|
| Value conservation | pot_backing_covers_all_share_claims, supply_balance_and_pie_move_together, total_supply_equals_sum_of_balances, vat_dust_exact_and_never_decreases, entry_pulls_exact_caller_dai_and_strands_none, exact_dai_to_receiver_param |
| Who absorbs a change in value over time | share_price_monotone_in_time, no_operation_decreases_share_value, share_value_continuous_across_dsr_change, operations_use_rate_equal_to_drip_regardless_of_third_party_drip |
| What going first is worth | same_block_operations_commute, third_party_cannot_block_or_devalue_exit, allowance_overwrite_frontrun_double_spend, permit_frontrun_grief_bounded |
| Which way each division rounds | round_trip_not_profitable, splitting_never_benefits_user, deposit/redeem/mint/withdraw rounding properties (61-64), entry_rounding_loss_bounded, rounding_favours_vault_with_bounded_loss |
| Empty state and first participant | donations_do_not_affect_pricing_or_liveness, zero_share_deposit_does_not_corrupt_accounting, initial_state_is_empty. No share-price inflation surface: the price comes from the Pot, not from a ratio of vault balances. |
| What must not be blocked | max_exit_feasible_and_live, share_transfer_liveness, deposit_liveness, owner_can_always_revoke_allowance, owner_can_cancel_outstanding_permit, third_party_cannot_invalidate_pending_permit, exits_survive_maker_shutdown |
| Who the attacker is allowed to be | no_privileged_role_exists, balance_decrease_requires_owner_or_allowance, allowance_changed_only_by_owner_or_spending. SavingsDai has no roles; Maker governance is trusted. |
| Whether two inputs can share a key | permit_digest_binds_all_fields. No key is derived from a truncated hash (mappings are keyed by full addresses). |
| How stale a value from elsewhere is allowed to be | operations_use_rate_equal_to_drip_regardless_of_third_party_drip, effective_chi_definition, rate_used_equals_pot_chi_at_join |
| What a re-entering actor can do | burn_settled_before_external_calls, permit_1271_cannot_change_state, permit_1271_observes_consistent_nonce. Calls go only to trusted Maker contracts and a staticcall. |
| Fees, splits and intermediaries | No fees, splits or intermediaries exist in SavingsDai; referral is event-only (referral_overloads_equivalent). |
| Lifecycle | fresh_deployment_full_lifecycle_reachable, exits_survive_maker_shutdown; no pause or upgrade state exists. |
| Two roles, one address | self_transfer_neutral, transferFrom_by_owner_equals_transfer, exit_amounts_independent_of_caller, permit_owner_self_contract_rejected |
