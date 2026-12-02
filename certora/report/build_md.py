#!/usr/bin/env python3
"""Write certora/report/report.json and report.md from the assembled results."""
import json, os
os.chdir("/work")
A = json.load(open("certora/report/verification-results.json"))
UNITS = ["erc-20-share-token", "erc-4626-deposit-and-mint", "erc-4626-withdraw-and-redeem",
         "rate-projection-and-conversions", "eip-2612-permit-with-eip-1271",
         "construction-and-immutable-dependencies", "invariants"]
suites = {u: json.load(open(f"certora/properties/{u}.property-suite.json")) for u in UNITS}
meta = {}
for u in UNITS:
    for p in suites[u]["properties"]:
        meta[p["id"]] = dict(p, component=suites[u]["component"]["name"])
assign = {a["title"]: a for a in json.load(open("certora/propgen/assignment.json"))}
OUT = {"verified": "GOOD", "violated": "BAD", "error": "ERROR", "timeout": "TIMEOUT"}

# audit-style groups: (title, description, [property ids or predicate])
G = [
 ("Share ledger conservation", "totalSupply equals the sum of balances and the vault's Pot pie; no shares at invalid addresses.",
  ["total_supply_equals_sum_of_balances", "total_supply_equals_vault_pie", "no_shares_at_zero_or_vault_address", "supply_balance_and_pie_move_together", "pot_backing_covers_all_share_claims", "initial_state_is_empty"]),
 ("Exact DAI flows of vault operations", "Deposits pull exactly the computed DAI from the caller and strand none; exits send exactly the computed DAI to the receiver.",
  ["entry_pulls_exact_caller_dai_and_strands_none", "exact_dai_to_receiver_param", "payer_is_msg_sender", "vat_dust_exact_and_never_decreases", "zero_share_deposit_does_not_corrupt_accounting", "zero_amount_operations_neutral", "operations_never_move_value_from_remaining_holders"]),
 ("Rounding in favour of the vault", "Every conversion and operation rounds against the caller, with bounded loss; round trips and splits are not profitable.",
  ["round_trip_not_profitable", "splitting_never_benefits_user", "equivalent_entry_exit_paths_agree_within_one_rounding_step", "deposit_shares_never_exceed_asset_value", "redeem_assets_never_exceed_share_value", "mint_charges_at_least_share_value", "withdraw_burns_at_least_asset_value", "entry_rounding_loss_bounded", "rounding_favours_vault_with_bounded_loss", "redeem_nonzero_shares_nonzero_assets", "pricing_monotonic_in_input", "sum_of_holder_values_bounded_by_total_assets"]),
 ("Rate projection and previews", "Views project the Pot rate exactly as drip would, previews equal operation results, and limits are reported correctly.",
  ["effective_chi_definition", "operations_use_rate_equal_to_drip_regardless_of_third_party_drip", "rate_used_equals_pot_chi_at_join", "view_and_operation_revert_consistency", "preview_equals_operation_result", "preview_deposit_redeem_equal_conversions", "total_assets_definition", "unit_rate_identity", "max_limits_values", "max_deposit_mint_reflect_reverting_deposits", "max_exit_limits_tight", "views_do_not_modify_state", "views_do_not_revert_where_actions_work", "exit_limits_follow_own_balance_only"]),
 ("Share value over time and across actions", "No action decreases share value; donations and other users' operations do not move pricing.",
  ["share_price_monotone_in_time", "no_operation_decreases_share_value", "share_value_continuous_across_dsr_change", "exchange_rate_independent_of_user_operations", "donations_do_not_affect_pricing_or_liveness", "same_block_operations_commute"]),
 ("Exits and liveness", "Holders can always exit their full position and nobody can block them; receivers are valid.",
  ["max_exit_feasible_and_live", "full_redeem_clears_position", "third_party_cannot_block_or_devalue_exit", "received_shares_fully_redeemable", "exits_survive_maker_shutdown", "exit_to_vault_or_zero_receiver_destroys_value", "burn_settled_before_external_calls", "exit_amounts_independent_of_caller", "deposit_liveness", "fresh_deployment_full_lifecycle_reachable", "share_transfer_liveness"]),
 ("Deposit and mint behaviour", "Receiver checks, referral equivalence and exact mint transitions.",
  ["entry_invalid_receiver_reverts_atomically", "referral_overloads_equivalent", "vault_operation_locality"]),
 ("ERC-20 transfers", "Transfers move exact amounts, respect invalid recipients and behave additively.",
  ["transfer_and_transferFrom_move_exact_value", "self_transfer_neutral", "transfer_invalid_recipient_reverts", "transferFrom_by_owner_equals_transfer", "zero_value_transfer_allowed", "split_transfer_additive", "independent_transfers_commute", "insufficient_balance_reverts_atomically"]),
 ("Allowances and delegated spending", "Allowances are set only by the owner, consumed exactly, bounded across calls and revocable.",
  ["approve_sets_exact_value", "increase_decrease_allowance_exact", "infinite_allowance_sentinel_exact", "delegated_allowance_consumption_rules", "delegated_spend_bounded_by_allowance_across_calls", "allowance_changed_only_by_owner_or_spending", "balance_decrease_requires_owner_or_allowance", "owner_can_always_revoke_allowance", "allowance_overwrite_frontrun_double_spend"]),
 ("Permit authorisation and replay", "Only owner signatures over the current nonce and domain set allowances; replays and cross-chain reuse fail.", None),
 ("Construction and dependencies", "Dependencies are derived and fixed at deployment; the vault grants authority only to DaiJoin and the Pot; no privileged role.", None),
]
assigned = set()
groups = []
for title, desc, ids in G:
    if ids is None:
        comp = "EIP-2612 permit with EIP-1271" if title.startswith("Permit") else "Construction and immutable dependencies"
        ids = [p for p in meta if meta[p]["component"] == comp and p not in assigned]
    ids = [i for i in ids if i not in assigned]
    assigned |= set(ids)
    groups.append({"title": title, "description": desc, "properties": ids})
rest = [p for p in meta if p not in assigned]
groups[-1]["properties"] += [p for p in rest if meta[p]["component"] == "Construction and immutable dependencies"]
other = [p for p in rest if meta[p]["component"] != "Construction and immutable dependencies"]
if other:
    groups.append({"title": "Structural vault authorisations", "description": "The vault's standing DAI approval and Vat authorisations persist.", "properties": other})
allp = [p for g in groups for p in g["properties"]]
assert sorted(allp) == sorted(meta), set(meta) ^ set(allp)

props = []
for p in A["properties"]:
    m = meta[p["id"]]
    props.append({"title": p["id"], "sort": m["sort"], "description": m["description"], "component": m["component"],
                  "source": m["source"], "generator_rank": assign.get(p["id"], {}).get("rank"),
                  "status": p["status"], "status_note": p.get("status_note"), "findings": p["findings"],
                  "rules": [{"rule": r["rule"], "spec": r["spec"], "outcome": OUT.get(r["result"], "UNKNOWN"), "link": r["job_url"]} for r in p["rules"]]})

findings = []
for f in A["findings"]:
    findings.append(dict(f, trusted_preconditions=([f["trusted_precondition"]] if f.get("trusted_precondition") else [])))

from collections import Counter
rule_out = Counter()
seen = set()
for p in A["properties"]:
    for r in p["rules"]:
        if (r["spec"], r["rule"]) not in seen:
            seen.add((r["spec"], r["rule"])); rule_out[OUT.get(r["result"], "UNKNOWN")] += 1
prop_out = Counter(p["status"] for p in A["properties"])
md_diff = json.load(open("certora/analysis/method_difficulty.json"))

report = {
 "main_contract": "src/SavingsDai.sol:SavingsDai", "commit": A["run"]["source"]["commit"],
 "design_document": "docs/savings-dai-design.md",
 "totals": {"properties": dict(prop_out), "tagged_rules": dict(rule_out)},
 "groups": groups, "properties": props, "findings": findings,
 "coverage_gaps_prover_limitation": [],
 "skipped": [], "dropped": [],
 "narrower": [{"property": g["properties"][0], "left_out": g["description"]} for g in A["gaps"] if len(g["properties"]) == 1],
 "models": A["models"], "gaps": A["gaps"],
 "confidence_notes": [
   "Autosetup ran with --skip-llm: its summaries are static only (none applied to SavingsDai).",
   "No call is left unresolved as NONDET: Pot, Vat, DaiJoin and Dai calls are summarized by the CVL model in certora/specs/maker_model.spec, written from dss source; the EIP-1271 staticcall is dispatched to a wallet model that can return anything.",
   "SavingsDai._rpow is replaced by an uninterpreted function shared with the Pot model; rpow's overflow reverts are dropped and rpow facts used by some rules are hand-proved.",
   "Trust assumptions introduced by require are listed per model in 'models' and justified at the point of use in the specs.",
   "The permit properties rely on cachedDomainSeparatorIsDomainHash, proven in certora/specs/construction-and-immutable-dependencies.spec.",
   "Autosetup's sanity run bounded loops to 3 iterations; with rpow summarized, no remaining SavingsDai code path has a loop."],
 "property_classes_without_property": [{"class": "Fees, splits and intermediaries", "reason": "SavingsDai has no fees, splits or intermediaries; referral codes only emit an event (covered by referral_overloads_equivalent)."}],
 "source_edits": [], "autosetup_repo_edits": [".gitignore: appended '# Certora directories', '**/.certora_internal', '**/.CertoraProverLiteReports'", ".gitattributes (new): '*.spec linguist-language=Solidity', '*.conf linguist-detectable', '*.conf linguist-language=JSON5'"],
 "method_difficulty": md_diff,
 "property_sources": {"property_generator_run_id": A["run"]["property_generator_run_id"], "charged_usd": "13.7899",
    "generated": 108, "added_locally": ["total_supply_equals_vault_pie", "vault_vat_authorisations_persist"], "dropped": []},
 "resolver_hooks": [],
 "budget": {"jobs": 84, "minutes": 214, "of": {"jobs": 500, "minutes": 5000}},
 "decisions": [
   "Verification setup contains only SavingsDai; Maker's contracts are modelled in CVL from dss source because the repository's mocks are not faithful (PotMock has no drip).",
   "solc8.17 alias points to Foundry's native aarch64 0.8.17 build; the solc-select build is x86-64 and does not run on this host.",
   "Hosted property generator used (all 108 properties kept); the local round added only two structural invariants.",
   "Three generated invariants were assigned to the structural-invariant batch so each is proven once; one permit property was moved to the permit component.",
   "_rpow summarized by an uninterpreted function to remove autosetup's 3-iteration loop bound (which limited time since the last drip to under 8 seconds).",
   "Parallel mode with separate generator and judge agents; all units converged in two rounds.",
   "Findings needing Maker governance or the deployer to act are classified trusted_party and graded informational, per the design document's trust boundaries."]}
json.dump(report, open("certora/report/report.json", "w"), indent=1)

# ---------------- markdown ----------------
L = []
w = L.append
w("# SavingsDai formal verification report\n")
w(f"Contract `src/SavingsDai.sol:SavingsDai` at commit `{A['run']['source']['commit']}` (https://github.com/Certora/sdai). Design document: `docs/savings-dai-design.md`.\n")
w("## Summary\n")
w(f"- Properties: {len(A['properties'])} — " + ", ".join(f"{k} {v}" for k, v in prop_out.items()) + ".")
w(f"- Tagged rules: " + ", ".join(f"{k} {v}" for k, v in rule_out.items()) + ". No TIMEOUT, ERROR or sanity failure in any final run.")
w(f"- Findings: {len(findings)}, none above low severity. Prover budget used: 84 jobs / 214 min of 500 / 5000.\n")
def fmd(f):
    w(f"### {f['id']}: {f['title']}\n")
    w(f"- Severity: **{f['severity']}**; trust class: `{f['trust_class']}`" + (f"; trusted precondition: {f['trusted_precondition']}" if f.get('trusted_precondition') else ""))
    w(f"- {f['description']}")
    w(f"- Impact: {f.get('impact')}")
    j = f["justification"]
    w(f"- Counterexample: {j['pre_state']} Steps: " + " → ".join(j["steps"]))
    w(f"- Why it is real: {j['not_a_model_artefact']} Reachability: {j['reachability']}")
    w(f"- Severity reasoning: {f['severity_justification']['reasoning']}")
    for e in f["evidence"]:
        w(f"- Evidence `{e['property']}`: " + ", ".join(f"[{r['rule']}]({r['job_url']})" for r in e["rules"]) + f" — {e['how']}")
    w("")
w("## Findings (no privilege needed)\n")
for f in findings:
    if f["trust_class"] == "unprivileged": fmd(f)
w("## Findings that need a trusted party\n")
for f in findings:
    if f["trust_class"] == "trusted_party": fmd(f)
w("## Self-harm findings\n")
for f in findings:
    if f["trust_class"] == "self_harm": fmd(f)
w("## Coverage gaps from prover limitations\n\nNone: every rule that fails shows a behaviour of SavingsDai or of the real Maker code, and none timed out.\n")
w("## Properties proved only in a narrower form, and unmodelled paths\n")
for g in A["gaps"]:
    w(f"- {', '.join('`'+p+'`' for p in g['properties'])}: {g['description']}")
w("\n## Models of external contracts\n")
for m in A["models"]:
    w(f"### {m['name']}\nSource: {m['source']}\n")
    for a in m["assumptions"]:
        w(f"- {'Justified' if a['justified'] else 'NOT justified'}: {a['text']} — {a.get('justification')}")
    w(f"\nProperties whose verified rules rest on this model ({len(m.get('properties') or [])}) are verified against this model, not against deployed bytecode.\n")
w("## Coverage notes\n")
for n in report["confidence_notes"]: w(f"- {n}")
w("- Property classes with no property: Fees, splits and intermediaries — SavingsDai has none; referral is event-only.")
w("- Lines added to the user's Solidity sources: none. Autosetup appended Certora directories to `.gitignore` and created `.gitattributes` with linguist lines for `*.spec`/`*.conf`.\n")
w("## Method difficulty\n")
w("All 40 methods passed autosetup's sanity check (25 s in total), so no difficulty summary was added. `_rpow` is replaced by an uninterpreted function shared with the Pot model. It asserts nothing about rpow's value, so it needs no soundness rule; its trust assumptions are listed in the models section.\n")
w("## Property sources\n")
w(f"108 properties came from the hosted property generator (run `{A['run']['property_generator_run_id']}`, charged $13.79), and none were dropped. The local round added `total_supply_equals_vault_pie` and `vault_vat_authorisations_persist`. No Timeout Resolver was used, so no resolver hooks were added.\n")
w("## Decisions taken without asking\n")
for d in report["decisions"]: w(f"- {d}")
w("\n## Properties by group\n")
st = {p["id"]: p for p in A["properties"]}
for g in groups:
    w(f"### {g['title']}\n{g['description']}\n")
    w("| property | sort | status | rules (outcome) |\n|---|---|---|---|")
    for pid in g["properties"]:
        p = st[pid]
        rs = ", ".join(f"[{r['rule']}]({r['job_url']}) {OUT.get(r['result'],'UNKNOWN')}" for r in p["rules"])
        w(f"| `{pid}` | {meta[pid]['sort']} | {p['status']}{' ('+', '.join(p['findings'])+')' if p['findings'] else ''} | {rs} |")
    w("")
open("certora/report/report.md", "w").write("\n".join(L) + "\n")
print("groups", len(groups), [len(g["properties"]) for g in groups])
