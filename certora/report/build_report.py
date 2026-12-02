#!/usr/bin/env python3
"""Assemble the Phase 7 report files from the suites, specs, confs and final prover results."""
import glob, json, re, os, datetime, subprocess

ROOT = "/work"
os.chdir(ROOT)
UNITS = ["erc-20-share-token", "erc-4626-deposit-and-mint", "erc-4626-withdraw-and-redeem",
         "rate-projection-and-conversions", "eip-2612-permit-with-eip-1271",
         "construction-and-immutable-dependencies", "invariants"]

# ---------- full suite ----------
json.dump({"imports": [f"{u}.property-suite.json" for u in UNITS]},
          open("certora/properties/full.property-suite.json", "w"), indent=1)

suites = {u: json.load(open(f"certora/properties/{u}.property-suite.json")) for u in UNITS}
prules = {u: json.load(open(f"certora/properties/{u}.property_rules.json")) for u in UNITS}
assign = {a["title"]: a for a in json.load(open("certora/propgen/assignment.json"))}

# ---------- tags: property id -> [(rule, spec)] ----------
tag_re = re.compile(r"^\s*///\s*@property\s+(.+?)\s*$")
decl_re = re.compile(r"^\s*(?:strong\s+|weak\s+)?(rule|invariant)\s+(\w+)")
tags = {}
rule_spec = {}
for u in UNITS:
    spec = f"certora/specs/{u}.spec"
    lines = open(spec).read().splitlines()
    for i, l in enumerate(lines):
        m = tag_re.match(l)
        if m and i + 1 < len(lines):
            d = decl_re.match(lines[i + 1])
            if not d:
                continue
            for pid in [x.strip() for x in m.group(1).split(",") if x.strip()]:
                tags.setdefault(pid, []).append((d.group(2), spec))
            rule_spec[d.group(2)] = spec

# ---------- rule -> conf, job, result ----------
rule_info = {}
for u in UNITS:
    parts = prules[u]["final_run"]["parts"]
    for k, link in enumerate(parts, 1):
        conf = f"certora/confs/{u}-p{k}.conf"
        c = json.load(open(conf))
        rep = json.load(open(f"certora/report/raw/{u}-p{k}.json"))
        for rname, r in rep["rules"].items():
            counts = r["counts"]
            if set(counts) <= {"VERIFIED"}:
                res = "verified"
            elif "VIOLATED" in counts:
                res = "violated"
            elif "TIMEOUT" in counts:
                res = "timeout"
            elif "SANITY_FAILED" in counts:
                res = "sanity_failed"
            elif "ERROR" in counts:
                res = "error"
            else:
                res = "unknown"
            rule_info[(u, rname)] = {"conf": conf, "job_url": link, "result": res, "counts": counts}
        # sanity: every rule of the conf has a result
        for rn in c.get("rule", []):
            assert (u, rn) in rule_info, (u, rn, conf)

def unit_of_spec(spec):
    return os.path.basename(spec)[:-5]

def rr(rule, spec):
    u = unit_of_spec(spec)
    i = rule_info[(u, rule)]
    return {"rule": rule, "spec": spec, "conf": i["conf"], "result": i["result"], "job_url": i["job_url"]}

# ---------- findings ----------
def ev(prop, rules, how):
    return {"property": prop, "how": how,
            "rules": [rr(r, rule_spec[r]) for r in rules]}

FINDINGS = [
 {"id": "F01", "title": "maxDeposit and maxMint report no limit for receivers that every deposit and mint rejects",
  "severity": "informational", "trust_class": "unprivileged",
  "description": "maxDeposit(address) and maxMint(address) (SavingsDai.sol:281-283, 306-308) are pure and return type(uint256).max for every receiver, including address(0) and address(SavingsDai). _mint (SavingsDai.sol:225) rejects both receivers, so every deposit or mint to them reverts. ERC-4626 requires maxDeposit/maxMint to return 0 when the operation would revert for a vault-side or receiver reason.",
  "impact": "ERC-4626 integrators that size or route deposits by maxDeposit/maxMint are told that an always-reverting receiver accepts unlimited deposits. No funds move: the deposit reverts.",
  "justification": {
    "pre_state": "Any state; maxDeposit(address(0)) and maxDeposit(address(SavingsDai)) return 2^256 - 1 regardless of storage.",
    "steps": ["Any account calls maxDeposit(address(0)) or maxMint(address(SavingsDai)) and receives type(uint256).max.",
              "Any account calls deposit(assets, address(0)) or mint(shares, address(SavingsDai)); the call reverts with SavingsDai/invalid-address."],
    "reachability": "Holds in every state, including right after deployment: the limit functions read no storage and the receiver check does not depend on state.",
    "not_a_model_artefact": "Both behaviours are SavingsDai's own code: maxDeposit/maxMint are pure and the revert comes from the require in _mint before any external call. A separate rule shows every deposit and mint to these receivers reverts."},
  "severity_justification": {"impact": "none", "likelihood": "low", "reasoning": "A standards-compliance gap; the misreported limit cannot cause a loss because the operation reverts."},
  "evidence": [ev("max_deposit_mint_reflect_reverting_deposits", ["maxDepositZeroForUnusableReceiver", "maxMintZeroForUnusableReceiver"],
                  "The rules assert maxDeposit/maxMint return 0 for address(0) and SavingsDai, whose deposits always revert; both are violated with maxDeposit(address(0)) = 2^256 - 1.")],
  "merged_from": [{"unit": "Rate projection and conversions", "finding": "maxDepositZeroForUnusableReceiver"},
                  {"unit": "Rate projection and conversions", "finding": "maxMintZeroForUnusableReceiver"}]},
 {"id": "F02", "title": "permit advances the nonce before the EIP-1271 wallet validates the signature",
  "severity": "informational", "trust_class": "unprivileged",
  "description": "permit increments nonces[owner] (SavingsDai.sol:400, `nonce = nonces[owner]++`) before it calls owner.isValidSignature through _isValidSignature (SavingsDai.sol:381). The digest is built over the old nonce n, but while the wallet runs, nonces(owner) already returns n + 1. The allowance is written only after the call, so the allowance a wallet reads is the old one.",
  "impact": "A contract wallet that rebuilds the expected digest from SavingsDai's current nonces(owner) during isValidSignature computes the digest for n + 1 and rejects every legitimate permit. Interoperability only: no funds move and no state is corrupted.",
  "justification": {
    "pre_state": "nonces[wallet] = 7113; the owner is a contract wallet; the signature is not a 65-byte ECDSA signature recovering to the owner.",
    "steps": ["Any account submits permit(wallet, spender, value, deadline, signature).",
              "SavingsDai builds the digest over nonce 7113 and sets nonces[wallet] = 7114.",
              "SavingsDai static-calls wallet.isValidSignature(digest, signature); during that call SavingsDai.nonces(wallet) returns 7114."],
    "reachability": "Any owner nonce is reachable by earlier successful permits; the scenario needs no special state.",
    "not_a_model_artefact": "The ordering is SavingsDai's own code (the post-increment at line 400 precedes the static call at line 381 in execution order). The value read during the call is SavingsDai's storage observed at the static call; the wallet's answer plays no part in the violation."},
  "severity_justification": {"impact": "low", "likelihood": "low", "reasoning": "Only wallets that read the vault's nonce during validation are affected, and their permits fail safely (revert)."},
  "evidence": [ev("permit_1271_observes_consistent_nonce", ["permit1271NonceViewMatchesDigestNonce"],
                  "The rule reads nonces(owner) at the moment of the EIP-1271 static call and asserts it equals the nonce in the digest; it is violated (digest nonce 7113, nonces(owner) = 7114).")],
  "merged_from": [{"unit": "EIP-2612 permit with EIP-1271", "finding": "permit1271NonceViewMatchesDigestNonce"}]},
 {"id": "F03", "title": "decreaseAllowance after a partial spend succeeds instead of reverting",
  "severity": "informational", "trust_class": "unprivileged",
  "description": "decreaseAllowance (SavingsDai.sol:209-220) reverts only when the current allowance is below subtractedValue. When an owner who granted A tries to move to B < A with decreaseAllowance(spender, A - B) after the spender has already spent sh with 0 < sh <= B, the call succeeds and leaves B - sh, rather than reverting as the property states.",
  "impact": "None beyond the wording: the spender's total (already spent plus still spendable) never exceeds max(A, B), which a separate rule proves, so the front-running double-spend the property guards against is not possible.",
  "justification": {
    "pre_state": "allowance[owner][spender] = 146; balanceOf[owner] >= 3.",
    "steps": ["The spender (no role) calls transferFrom(owner, to, 3); the allowance becomes 143.",
              "The owner calls decreaseAllowance(spender, 138), intending B = 8; the call succeeds and leaves an allowance of 5."],
    "reachability": "Reached from any state by approve(spender, 146) followed by the two calls.",
    "not_a_model_artefact": "Only SavingsDai's ERC-20 code runs; no external contract is involved."},
  "severity_justification": {"impact": "none", "likelihood": "medium", "reasoning": "The behaviour is the usual decreaseAllowance semantics and the verified bound max(A, B) holds; it is listed because the property's literal sentence is false for this code."},
  "evidence": [ev("allowance_overwrite_frontrun_double_spend", ["decreaseAllowanceRevertsAfterPartialSpend"],
                  "The rule performs approve, a partial spend and decreaseAllowance(A - B) and asserts the last call reverts; it is violated with A = 146, spend 3, B = 8.")],
  "merged_from": [{"unit": "ERC-20 share token", "finding": "decreaseAllowanceRevertsAfterPartialSpend"}]},
 {"id": "F04", "title": "transferFrom(from, from, 0) reverts when from is address(0) or SavingsDai",
  "severity": "informational", "trust_class": "unprivileged",
  "description": "transferFrom rejects to == address(0) and to == address(this) (SavingsDai.sol:167). A self-transfer transferFrom(from, from, 0) with from equal to either address therefore reverts, while self_transfer_neutral states that a self-transfer with v <= balance succeeds. The revert is what transfer_invalid_recipient_reverts requires; the two properties conflict on these two addresses.",
  "impact": "None: neither address can hold shares, and the call moves nothing.",
  "justification": {
    "pre_state": "balanceOf[SavingsDai] = 0 (true in every reachable state).",
    "steps": ["Any account calls transferFrom(SavingsDai, SavingsDai, 0); it reverts with SavingsDai/invalid-address."],
    "reachability": "Holds in every reachable state; the balance of SavingsDai is always 0.",
    "not_a_model_artefact": "Only SavingsDai's ERC-20 code runs; no external contract is involved."},
  "severity_justification": {"impact": "none", "likelihood": "low", "reasoning": "A specification conflict with no effect on any balance."},
  "evidence": [ev("self_transfer_neutral", ["selfTransferFromNeutralAnyFrom"],
                  "The rule asserts transferFrom(from, from, v) succeeds for every from with v <= balance; it is violated for from = SavingsDai, v = 0.")],
  "merged_from": [{"unit": "ERC-20 share token", "finding": "selfTransferFromNeutralAnyFrom"}]},
 {"id": "F05", "title": "The constructor accepts any _pot: zero, or a Pot on a different Vat, and authorises it on the Vat",
  "severity": "informational", "trust_class": "trusted_party",
  "trusted_precondition": "Deployer: must pass _pot = address(0) or a Pot whose vat() differs from DaiJoin's vat().",
  "description": "The constructor (SavingsDai.sol:88-102) stores _pot without any check and calls vat.hope(_pot). Deployment with _pot = address(0) succeeds, leaves pot() == address(0) and sets vat.can(SavingsDai, address(0)). The constructor never queries pot.vat(), so a Pot bound to another Vat than daiJoin.vat() is accepted.",
  "impact": "A misconfigured deployment would be unusable or inconsistent (operations call a zero or wrong Pot). With an honest deployer using the Maker chainlog (script/Deploy.s.sol) this does not occur. Without trusting the deployer, the severity would be low: users can check pot() before depositing.",
  "justification": {
    "pre_state": "Deployment: DaiJoin answers vat() and dai(); _pot = address(0) (or a nonzero Pot that reports a Vat different from DaiJoin's).",
    "steps": ["The deployer calls the constructor with (_daiJoin, _pot = address(0)); it succeeds.",
              "Afterwards pot() == address(0) and the vault has granted Vat authority to address(0)."],
    "reachability": "This is the deployment itself; the scenario starts from construction.",
    "not_a_model_artefact": "The missing checks are in SavingsDai's constructor. The Vat authorisation is modelled exactly as dss Vat.hope (can[msg.sender][usr] = 1); the vat() answer of a Pot is left free, so a constructor that checked pot.vat() would pass the same rule."},
  "severity_justification": {"impact": "low", "likelihood": "low", "reasoning": "Requires the trusted deployer to pass a wrong argument; the deploy script reads the addresses from the Maker chainlog."},
  "recommendation": None,
  "evidence": [],
  "merged_from": [{"unit": "Construction and immutable dependencies", "finding": "deployedPotIsNonZero"},
                  {"unit": "Construction and immutable dependencies", "finding": "deployedPotUsesVaultVat"},
                  {"unit": "Construction and immutable dependencies", "finding": "vaultNeverAuthorisesZeroAddress"}]},
 {"id": "F06", "title": "If Maker governance cages DaiJoin, every withdraw and redeem reverts while maxDeposit still reports no limit",
  "severity": "informational", "trust_class": "trusted_party",
  "trusted_precondition": "Maker governance: must call DaiJoin.cage() (auth-only), which sets live = 0 irreversibly.",
  "description": "_burn (SavingsDai.sol:259) always calls daiJoin.exit, and dss DaiJoin.exit begins with require(live == 1). After DaiJoin.cage(), every withdraw and redeem reverts, for any amount. DaiJoin.join has no live check, so deposit and mint still succeed, and maxDeposit/maxMint still return type(uint256).max, although DAI deposited then can never be withdrawn through SavingsDai.",
  "impact": "Holders cannot exit through SavingsDai while DaiJoin is caged, and new deposits are accepted into a vault they cannot leave. Maker's emergency shutdown (End.cage) does not cage DaiJoin; under it, full exits succeed and pay full value (verified).",
  "justification": {
    "pre_state": "DaiJoin.live == 0; Pot, Vat and DAI otherwise as in dss; the owner holds shares.",
    "steps": ["Maker governance calls DaiJoin.cage().",
              "The owner calls redeem(5, 0x401, owner); it reverts with DaiJoin/not-live.",
              "Any user calls maxDeposit(user) and receives type(uint256).max; a deposit succeeds, and every later withdraw or redeem reverts."],
    "reachability": "Requires a governance action on DaiJoin; not established from deployment beyond that call.",
    "not_a_model_artefact": "The revert is the real dss join.sol check (require(live == 1)) on a path SavingsDai always takes; the model reproduces it exactly. With DaiJoin live, the same exits are verified to succeed."},
  "severity_justification": {"impact": "medium", "likelihood": "low", "reasoning": "Needs a trusted Maker governance action outside the documented emergency-shutdown path; availability of Maker dependencies is outside the design's scope. Without that trust it would be medium: funds stay locked until DaiJoin is replaced."},
  "evidence": [ev("exits_survive_maker_shutdown", ["redeemAllSurvivesShutdown", "withdrawMaxSurvivesShutdown"],
                  "With DaiJoin live == 0 as the property's premise, the rules assert full redeem and withdraw succeed; both revert in DaiJoin.exit."),
               ev("max_deposit_mint_reflect_reverting_deposits", ["maxDepositAndMintZeroWhileDaiJoinCaged"],
                  "The rule asserts maxDeposit/maxMint are 0 while DaiJoin is caged; it is violated with type(uint256).max.")],
  "merged_from": [{"unit": "ERC-4626 withdraw and redeem", "finding": "redeemAllSurvivesShutdown"},
                  {"unit": "ERC-4626 withdraw and redeem", "finding": "withdrawMaxSurvivesShutdown"},
                  {"unit": "Rate projection and conversions", "finding": "maxDepositAndMintZeroWhileDaiJoinCaged"}]},
 {"id": "F07", "title": "With dsr below RAY the views keep projecting a rate that no operation can use",
  "severity": "informational", "trust_class": "trusted_party",
  "trusted_precondition": "Maker governance: must set pot.dsr below RAY with Pot.file('dsr', x), which dss does not bound.",
  "description": "The views (convertToAssets, totalAssets, maxWithdraw, previewRedeem, previewMint) project rpow(dsr, now - rho) * chi / RAY (SavingsDai.sol:270-279). When dsr < RAY the projection is below chi, and dss Pot.drip reverts in _sub(tmp, chi). So after rho every deposit, mint, withdraw and redeem reverts in drip while those views succeed and report a decreasing share value.",
  "impact": "Views disagree with operations; all operations stop until governance cages the Pot (which resets dsr to RAY). After dsr < RAY is set, Pot.file cannot set it back, because it requires now == rho, which needs a successful drip.",
  "justification": {
    "pre_state": "chi = RAY, dsr = 0, now = rho + 1 (another reachable instance: chi = 170141183466469231731687303715884105740, rho = 7, now = 8, dsr = 12).",
    "steps": ["Maker governance has set dsr below RAY.",
              "Any account calls convertToAssets(0); it succeeds with a projected rate of 0.",
              "Any account calls redeem(0, receiver, owner); it reverts in Pot.drip."],
    "reachability": "chi >= RAY and dsr are reachable Pot states (Pot.file has no lower bound); the run did not establish the governance call itself.",
    "not_a_model_artefact": "The revert is dss Pot.drip's _sub(tmp, chi), modelled exactly; the rpow value used (rpow(x, 1) = x) is the real assembly's value, proved by hand."},
  "severity_justification": {"impact": "medium", "likelihood": "low", "reasoning": "Needs Maker governance to configure a negative savings rate, which the design document allows to break the monotonicity properties. Without trusting governance it would be medium (operations halt)."},
  "evidence": [ev("view_and_operation_revert_consistency", ["viewProjectionAndRefreshRevertTogetherReachable", "viewProjectionAndRefreshRevertTogether"],
                  "The rules assert a view's rate projection succeeds exactly when an operation's rate refresh does; with dsr < RAY the view succeeds and redeem reverts in Pot.drip.")],
  "merged_from": [{"unit": "Rate projection and conversions", "finding": "viewProjectionAndRefreshRevertTogether"},
                  {"unit": "Rate projection and conversions", "finding": "viewProjectionAndRefreshRevertTogetherReachable"}]},
 {"id": "F08", "title": "withdraw and redeem send DAI to address(0) or to SavingsDai itself without a receiver check",
  "severity": "low", "trust_class": "self_harm",
  "description": "_burn (SavingsDai.sol:241-266) passes receiver straight to daiJoin.exit with no check, while _mint, transfer and transferFrom reject address(0) and address(this). dss DaiJoin.exit and Dai.mint do not check the address either. A withdraw or redeem with receiver = address(0) burns the DAI; with receiver = SavingsDai the DAI lands in the vault outside the Pot, is not counted by totalAssets and cannot be retrieved by any function.",
  "impact": "The owner (or a spender acting with the owner's allowance) permanently loses the exited DAI through a mistaken receiver, a plausible integration error (an unset receiver of address(0)), which the deposit path guards against.",
  "justification": {
    "pre_state": "The owner holds shares; Maker state as in dss (DaiJoin live, Pot solvent).",
    "steps": ["The owner, or an approved spender, calls redeem(12, SavingsDai, owner) or withdraw(assets, address(0), owner).",
              "The shares are burned and the DAI is minted to SavingsDai (uncounted, unrecoverable) or to address(0)."],
    "reachability": "A further reachable-state example (satisfy) shows a spender redeeming the owner's positive shares for positive DAI into SavingsDai: the vault's DAI balance rises and totalAssets falls.",
    "not_a_model_artefact": "The missing check is in SavingsDai's _burn; the DAI destination follows dss DaiJoin.exit/Dai.mint, which the model reproduces exactly."},
  "severity_justification": {"impact": "medium", "likelihood": "low", "reasoning": "Only the caller's own (or delegated) funds are lost, through a wrong receiver argument; the deposit side rejects the same addresses, so integrators may rely on symmetric protection."},
  "recommendation": None,
  "evidence": [ev("exit_to_vault_or_zero_receiver_destroys_value", ["withdrawReceiverNeverVaultOrZero", "redeemReceiverNeverVaultOrZero"],
                  "The rules assert a successful withdraw or redeem never has receiver address(0) or SavingsDai; both succeed with such receivers.")],
  "merged_from": [{"unit": "ERC-4626 withdraw and redeem", "finding": "withdrawReceiverNeverVaultOrZero"},
                  {"unit": "ERC-4626 withdraw and redeem", "finding": "redeemReceiverNeverVaultOrZero"}]},
]
# F05 evidence: find which properties tag those rules
f05_rules = ["deployedPotIsNonZero", "deployedPotUsesVaultVat", "vaultNeverAuthorisesZeroAddress"]
by_prop = {}
for pid, lst in tags.items():
    for r, s in lst:
        if r in f05_rules:
            by_prop.setdefault(pid, []).append(r)
for pid, rs in by_prop.items():
    FINDINGS[4]["evidence"].append(ev(pid, rs, "The invariant's constructor step is violated: deployment succeeds with _pot = address(0), granting Vat authority to address(0), or with a Pot on another Vat."))
for f in FINDINGS:
    if f.get("recommendation") is None:
        f.pop("recommendation", None)

rule_finding = {}
for f in FINDINGS:
    for e in f["evidence"]:
        for r in e["rules"]:
            rule_finding[r["rule"]] = f["id"]

# ---------- properties ----------
narrower = {}
for u in UNITS:
    narrower.update(prules[u].get("narrower") or {})
skipped = {}
for u in UNITS:
    skipped.update(prules[u].get("skipped") or {})

props_out = []
for u in UNITS:
    for p in suites[u]["properties"]:
        pid = p["id"]
        rules = [rr(r, s) for r, s in tags.get(pid, [])]
        fids = sorted({rule_finding[r["rule"]] for r in rules if r["rule"] in rule_finding})
        res = {r["result"] for r in rules}
        note = None
        if pid in skipped:
            status, faith, rules = "skipped", None, []
            note = skipped[pid]
        elif not rules:
            status, faith = "not_proven", None
            note = "No rule formalizes this property."
        elif "violated" in res:
            assert all(r["result"] in ("verified", "violated") for r in rules)
            bad = [r["rule"] for r in rules if r["result"] == "violated" and r["rule"] not in rule_finding]
            assert not bad, (pid, bad)
            status = "violated"
            faith = "partial" if pid in ("mismatched_pot_or_zero_dependency_deployment",) else "exact"
            if pid in narrower:
                note = narrower[pid]
        elif res == {"verified"}:
            if pid in narrower:
                status, faith, note = "partial", "partial", narrower[pid]
            else:
                status, faith = "verified", "exact"
        else:
            status, faith = "not_proven", "exact"
            note = "Some rules ended without a verdict: " + ", ".join(sorted(res))
        e = {"id": pid, "status": status, "rules": rules, "findings": fids, "faithfulness": faith}
        if note:
            e["status_note"] = note
        props_out.append(e)

# ---------- models and gaps ----------
maker_props = sorted({p["id"] for u in UNITS if u != "eip-2612-permit-with-eip-1271" for p in suites[u]["properties"]})
MODELS = [
 {"name": "Maker Pot, Vat, DaiJoin and Dai (CVL ghost model, certora/specs/maker_model.spec)",
  "source": "https://github.com/makerdao/dss at commit fa4f6630afb0624d04a003e920b0d71a00331d98: src/pot.sol, src/vat.sol, src/join.sol, src/dai.sol",
  "assumptions": [
   {"text": "Pot.join/exit/drip/chi/rho/dsr, Vat.move/hope, DaiJoin.join/exit and Dai.transferFrom/approve/burn/mint are modelled with every require and checked-arithmetic revert of the real code on the paths SavingsDai uses.", "justified": True, "justification": "Written line by line from the dss source named above."},
   {"text": "rpow is an uninterpreted function shared by SavingsDai._rpow and Pot.drip; rpow's own overflow reverts are not modelled.", "justified": True, "justification": "SavingsDai._rpow and dss Pot._rpow (base ONE) are the same assembly, so they return the same value for the same inputs; dropping their overflow reverts is recorded as a gap for properties that assert success."},
   {"text": "Where a rule needs a value of rpow, it assumes rpow(x,0) = RAY, rpow(x,1) = x, rpow(RAY,n) = RAY, x >= RAY implies rpow(x,n) >= RAY, and rpow(x,n) non-decreasing in n for x >= RAY.", "justified": True, "justification": "Derived by hand from the rpow assembly (SavingsDai.sol:119-141, identical to pot.sol); not checked by the prover."},
   {"text": "Vat.suck inside Pot.drip credits the Pot's Vat DAI; its auth check and its checked additions to sin, vice and debt are not modelled.", "justified": True, "justification": "The Pot is a ward of the Vat in the deployed system; the overflow of those Maker-internal counters is an environmental boundary in the design document, and rules that assert success state the premise that covers it."},
   {"text": "DaiJoin is authorised to mint DAI.", "justified": True, "justification": "Deployment fact of Maker MCD: DaiJoin is a ward of Dai."},
   {"text": "Rules that need them assume Maker-side facts: chi >= RAY, Pot solvency (the Pot holds Pie * chi Vat DAI), DaiJoin holding enough Vat DAI, DaiJoin live.", "justified": True, "justification": "Each is stated where used, citing the dss code that maintains it (chi starts at ONE and drip never lowers it; join/exit/drip keep the Pot's balance equal to Pie * chi)."},
   {"text": "Where needed, pot, daiJoin, dai and vat are distinct, nonzero and different from SavingsDai.", "justified": True, "justification": "script/Deploy.s.sol takes MCD_JOIN_DAI and MCD_POT from the Maker chainlog; the constructor does not check it (see the finding on the constructor)."},
   {"text": "The Pot balance of SavingsDai is 0 when it is deployed.", "justified": True, "justification": "dss Pot.join credits only msg.sender, and no code runs at the address before the constructor."},
   {"text": "The verification setup restricts the dai address to one of two contracts (a generic ERC-20 mock or SavingsDai); the DAI model replaces both.", "justified": True, "justification": "The model keys DAI state by account address, not by token address, so the restriction does not change what the properties observe."}],
  "properties": maker_props},
 {"name": "EIP-1271 contract wallet (certora/mocks wallet used for permit)",
  "source": "interface and documentation only (EIP-1271); the wallet is untrusted",
  "assumptions": [
   {"text": "The wallet may revert or return data of any length and content; an account without code answers like an EOA; for properties that assume an approving owner, an honest wallet accepts exactly one digest and signature.", "justified": True, "justification": "Covers every response SavingsDai can observe (success flag, return length, first word)."},
   {"text": "ECDSA collisions are excluded only at the specific digests of each rule (different digests recover different addresses; no key recovers to a contract's address).", "justified": True, "justification": "Each would cost an attacker at least 2^128 hash evaluations; no key recovering to SavingsDai's address relies on an honest deployer (Maker governance)."},
   {"text": "The chain id is fixed within one rule; the cross-chain case is expressed through the chain id in the digest.", "justified": True, "justification": "A transaction cannot observe two chain ids; separation across chains is checked by a separate rule."}],
  "properties": sorted(p["id"] for p in suites["eip-2612-permit-with-eip-1271"]["properties"])},
 {"name": "Vat.hope helper contract (certora/mocks/VatHopeMock.sol)",
  "source": "https://github.com/makerdao/dss src/vat.sol hope(), same body",
  "assumptions": [{"text": "Present so the constructor's two vat.hope calls resolve to the Vat model's hope.", "justified": True, "justification": "Its body equals dss Vat.hope; the calls resolve to the shared model, which sets can[msg.sender][usr] = 1."}],
  "properties": ["vault_vat_authorisations_persist", "constructor_hopes_daijoin_and_pot", "vault_never_grants_dai_or_vat_authority_to_others"]},
]
GAPS = [{"description": n, "properties": [pid]} for pid, n in narrower.items()]
GAPS += [
 {"description": "rpow's own overflow reverts are not modelled, so properties asserting that a call through the rate projection or Pot.drip succeeds do not cover those reverts.",
  "properties": ["deposit_liveness", "max_exit_feasible_and_live", "views_do_not_revert_where_actions_work", "fresh_deployment_full_lifecycle_reachable"]},
 {"description": "Vat.suck's auth check and its sin/vice/debt overflow checks inside Pot.drip are not modelled; properties asserting success along drip rely on their 'Maker live / no overflow' premises.",
  "properties": ["deposit_liveness", "max_exit_feasible_and_live", "fresh_deployment_full_lifecycle_reachable", "same_block_operations_commute"]},
 {"description": "Values of rpow used by monotonicity and drip-agreement properties rest on hand-proved facts about the rpow assembly, not on prover results.",
  "properties": ["share_price_monotone_in_time", "no_operation_decreases_share_value", "operations_use_rate_equal_to_drip_regardless_of_third_party_drip", "effective_chi_definition", "share_value_continuous_across_dsr_change"]},
]
json.dump({"findings": FINDINGS, "properties": props_out, "models": MODELS, "gaps": GAPS},
          open("certora/report/_assembled.json", "w"), indent=1)

# ---------- verification-results.json ----------
sha = subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip()
vr = {"schema": "certora-autoprover-results/1",
      "run": {"source": {"repository": "https://github.com/Certora/sdai", "commit": sha},
              "main_contract": "src/SavingsDai.sol:SavingsDai",
              "property_suite": "certora/properties/full.property-suite.json",
              "skill_version": "0.10.0",
              "generated_at": datetime.datetime.now(datetime.timezone.utc).isoformat(timespec="seconds"),
              "property_generator_run_id": json.load(open("certora/propgen/run.json"))["id"]},
      "findings": FINDINGS, "properties": props_out, "models": MODELS, "gaps": GAPS}
json.dump(vr, open("certora/report/verification-results.json", "w"), indent=1)

from collections import Counter
print(Counter(p["status"] for p in props_out))
print(Counter(r["result"] for (u, r_), r in [((k[0], k[1]), v) for k, v in rule_info.items()]))
print(len(props_out), "properties", len(rule_info), "rules")
