# Phase 4 rounds

Round 1 for every component is the hosted property generator's set (run b4fe8ccd-ceb0-45cd-aec2-5ab94808ff3b, dev deployment), assigned to the Phase 2 components (certora/propgen/assignment.json). Round 2 is a local pass over references/property-classes.md against that list. Round 3 added nothing for any component (stop signal).

Scope decision (user focus): properties about ERC-20 transfer/approve/metadata logic that is unchanged from SavingsDai (Certora/sdai 64bdcb2, verified separately) were dropped with that reason. Properties where that surface meets the changed logic were kept: balance_decrease_authorization, allowance_change_authorization, erc20_mutations_leave_vault_state_and_yield_untouched.

## Class record (round 2)

| Class | Rate accumulator | ERC-4626 vault | Share token / permit | Administration | Upgradeability |
|---|---|---|---|---|---|
| Value conservation | drip_mints_exactly_share_value_increase, drip_vat_accounting_balanced; solvency invariant vault_usds_covers_all_shares | vault_usds_balance_exact_deltas | no value held | admin_cannot_move_user_funds_without_upgrade | plain_upgrade_preserves_state |
| Who absorbs change over time | accrual_before_share_changes, holder_receives_accrued_yield_bounded | same_block_round_trip_not_profitable | n/a: no time-dependent value | rate_change_not_retroactive | upgrade_without_drip_retroactive_accrual |
| What going first is worth | views_match_post_drip_state_without_side_effects (dripping first changes no price) | same_block_entries_commute, exit_not_blockable_by_third_party | permit_frontrun_grief_harmless | file_ssr_requires_fresh_chi | n/a: upgrades are ward-only |
| Rounding direction | chi_cast_lossless | entry_exit_rounding_favours_vault, cross_path_equivalence, split_operations_no_gain | n/a: no division | n/a | n/a |
| Empty state / first participant | unit_rate_mints_nothing | initial_exchange_rate_one_to_one, donation_does_not_move_price | n/a | n/a | bare_implementation_cannot_issue_shares |
| Must not be blocked | drip_permissionless_and_caller_independent | max_withdraw_redeem_achievable, all_holders_exit_in_any_order, exits_not_blocked_by_vat_failure, zero_yield_exit_not_blocked_by_vat_auth | permit_independent_of_vault_state | drip_failure_must_not_lock_rate_changes, file_succeeds_when_preconditions_hold, accepted_ssr_keeps_drip_live | n/a beyond initialize liveness |
| Who the attacker may be | drip_permissionless_and_caller_independent | non_owner_exit_consumes_allowance | permit_caller_independent | admin_functions_require_ward; ADDED deny_cannot_remove_last_ward (role handover leaving no holder) | upgrade_requires_ward_and_proxy_context |
| Two inputs share a key | n/a: no truncated hashes | n/a | permit digest uses full keccak256 (>= 2^128), excluded | n/a | ERC-7201/1967 slot overlap dropped (full keccak) |
| Staleness | views_match_post_drip_state_without_side_effects | previews_match_actions | domain_separator_current_chain_and_proxy (separator no longer cached) | file_ssr_requires_fresh_chi | n/a |
| Re-entrancy | drip_no_reentrant_double_mint | no_reentrancy_inconsistent_state | erc1271_call_cannot_mutate_state | n/a: no external calls | n/a |
| Fees / splits | n/a: no fees; drip_vat_accounting_balanced covers the vow/vault split | n/a | n/a | n/a | n/a |
| Lifecycle | unit_rate_mints_nothing | n/a | n/a | deny_cannot_remove_last_ward | initialize_once_proxy_only_exact_state, initialize_reverts_atomically_if_hope_fails |
| Two roles, one address | n/a | exit_to_vault_receiver_safe | ADDED permit_codeless_owner_never_consults_erc1271 (owner = precompile/EOA answering a staticcall) | rely_deny_always_succeed_for_ward (usr == msg.sender) | n/a |

Structural invariants (mine): inv_uninitialized_or_rates_at_least_ray, inv_wards_are_zero_or_one, inv_no_shares_at_zero_or_vault, inv_vault_never_approves_usds, inv_usds_supply_covers_balances; plus the generated invariants that other components rely on (vault_usds_covers_all_shares, total_supply_equals_sum_of_balances, chi_at_least_ray_and_non_decreasing, ssr_never_below_ray), moved to the invariants batch so each invariant file has one owner.
