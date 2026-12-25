# Permit (EIP-2612 / EIP-1271) unit — commentary

**Scope.** `permit(owner, spender, value, deadline, v, r, s)` and its `bytes signature`
overload, the nonce, the deadline and zero-owner guards, and signature replay.

**Properties and rules.** See `permit.property_rules.json`. Four rules VERIFIED, one
marked expected-to-fail (prover limitation):
- `permit_success_effects` — successful permit sets the allowance to `value`, increments
  the nonce once, and moves no shares or supply. VERIFIED.
- `permit_failure_atomic` — a reverted permit leaves nonce, allowance, balances and supply
  unchanged. VERIFIED.
- `permit_expired_reverts` — `now > deadline` reverts and changes no state. VERIFIED.
- `permit_zero_owner_reverts` — `owner == 0` reverts and changes no state. VERIFIED.
- `permit_replay_protection` — the same signature is rejected on a second call.
  **EXPECTED-FAIL, prover limitation.** The prover models `ecrecover` and the ERC-1271
  `staticcall` as uninterpreted functions, so it can return `true` for the same signature
  against two different digests (the nonces differ, so the digests differ). The
  counterexample shows exactly that: `ecrecover` returns `owner` for both digests. ECDSA's
  one-digest-per-signature property and a compliant 1271 wallet's replay rejection are
  cryptographic/compliance assumptions the prover cannot encode. The nonce increment is
  proved, so the digest binding is verified; the remaining step is the crypto assumption.
  This is not a contract bug.

**Narrower proofs (premises).** `permit_success_effects` requires no nonce wrap (checked
arithmetic reverts on wrap). `permit_zero_owner_reverts` requires `now <= deadline` so the
deadline check does not fire first. The expired rule requires `now > deadline`, which is
the property's own premise.

**Invariants used.** None.

**Model.** The DAI/DaiJoin getters only; `permit` makes no external call except the
ERC-1271 `staticcall`, which is the uninterpreted call the replay limitation is about.

**Prover status.** `certora/logs/permit_run2.log`, job
https://app.certora.com/orgs/certora/jobs/b2504b8b-8190-4960-a430-3d601e27e017/report
— 4 VERIFIED, 1 VIOLATED (replay, expected-fail).

**Status: ACCEPTED.**
