# share-token-erc-20-and-permit: commentary (round 1)

Spec: `certora/specs/share-token-erc-20-and-permit.spec`. Confs: `certora/confs/share-token-erc-20-and-permit-p{1,2,3}.conf`
(base `SUsds.conf` + overlay; `files` additionally lists `certora/harnesses/Eip712PermitHelper.sol`).

## Decisions

- **Independent EIP-712 reference.** `certora/harnesses/Eip712PermitHelper.sol` (pure, no state, not parametric) computes the
  domain separator and permit digest from the EIP-712 / ERC-2612 definitions with the literals "Savings USDS" and "1".
  CVL's `keccak256` cannot express the 66-byte `"\x19\x01" || ds || structHash` pre-image (it hashes a `bytes` value or
  abi-encoded primitives only), so the digest is computed in this helper. It also provides `encodeSig(r,s,v) = r||s||v`
  so rules can pass every 65-byte signature to `permit(bytes)` with named (r,s,v).
- **Chain id**: CVL `env` has no chain id; a `CHAINID` opcode hook records the value SUsds reads. Where two calls are
  compared (same block), a require states the chain id is the same in both.
- **ECDSA**: the contract's ecrecover precompile and CVL's `ecrecover` are the same uninterpreted function (confirmed by
  the VERIFIED liveness rules, which need it). Where a rule needs "the same (v,r,s) does not recover owner for a different
  digest" it is a per-rule require on the two specific digests: for fixed (v,r,s) secp256k1 recovery Q = r^-1(sR - zG) is
  injective in z mod n; a second digest z' = z + n needs a keccak output hitting a fixed 256-bit target (>= 2^128 work,
  `references/hash-collisions.md`). Trust assumption.
- **"Signer has code"**: `EXTCODESIZE` hook records the address/size SUsds observed; the ERC-1271 model flags any
  isValidSignature call not preceded by an observed positive code size of the signer.
- **Hooks see the summarized staticcall** (run 1 trace: STATICCALL hook fired with selector 0x1626ba7e on the model call),
  and the ecrecover precompile call is a STATICCALL to 0x01.
- **Sequences as sequences**: front-run (attacker then owner), re-submission, two permits for one nonce, ERC-20 mutation
  then drip vs drip alone.
- **Rejection rules** (`*_rejects_*_other_terms`): the owner authorized one signed tuple (chain id, verifying contract,
  spender, value, nonce, deadline); the submitted tuple differs in some component; covers altered spender/value
  (front-runner), nonce n+1 / older nonces, other chain id, other verifying contract (implementation, L2 token).
  Premises: ECDSA recovery injectivity (above) and "the ERC-1271 owner approves only the signed digest". The prover must
  show that the digest differs, i.e. that every term enters the digest.
- `permit_vrs_external_interaction_is_static_and_vault_free` uses `require depsNotAtPrecompile()`: in run 2 the prover
  placed a scene contract (Vat/UsdsJoin/USDS) at address 0x01 so the ecrecover precompile call looked like a call to it.
  Real deployed contracts are never at a precompile address.
- `balance_decrease_authorization` uses `invNotFromVault(e)` from invariants.spec (SUsds makes no self-calls) and
  `e.block.timestamp > 0` (as invariants.spec). Run 1/2 counterexamples came from msg.sender == SUsds and an
  uninitialized vault with chi == 0, rho == max, huge totalSupply. That state is excluded by `inv_uninitialized_vault_cannot_drip`.
- P16 rules require `ssr_never_below_ray`, `inv_uninitialized_or_rates_at_least_ray`, `inv_no_shares_at_zero_or_vault`
  and `invNotFromVault` so that the remaining counterexample comes from a reachable state (run 1 had ssr < RAY).
- Revert ⇒ no state change (the "otherwise permit reverts with no change" and "a reverting permit leaves nonces unchanged"
  parts) is EVM revert semantics; no separate rule.
- `upgradeToAndCall` is `HAVOC_ALL DELETE` (shared `SUsds_base_summaries.spec` → `UUPSUpgradeable.spec`), so parametric
  rules (nonces, allowance, balance) do not cover upgrades. That is in scope of the upgradeability unit.

## Summaries / models and soundness

- `_.isValidSignature(bytes32,bytes)` → CVL `erc1271Model` (wildcard, applied to the unresolved staticcall at SUsds.sol:430).
  It may revert for any input, and otherwise returns an arbitrary 32-byte word: the magic value, a wrong value, or the
  magic with dirty low bytes. It records signer, digest and keccak(signature), and changes no state (STATICCALL, EIP-214).
  It is deterministic per (signer, digest, signature).
  - Direction "contract withstands the signer" (permit_requires_valid_signature, codeless, rejection rules): the model
    allows revert and every 32-byte answer, but **not return data of other lengths**. So the `result.length == 32`
    check (SUsds.sol:434) is not exercised by the main spec. Round 2 closes this gap with the second spec file (see below). The
    other properties do not depend on the length.
  - Determinism: a real signer may answer differently over time. The rules that call the signer twice are the replay,
    front-run and two-run comparison rules. For the replay rules, determinism is the adversarial "approves every digest it has seen" behaviour
    the property names. For the caller-independence / equivalence comparisons, it states that the signer gives the same
    answer to the same (digest, signature) in the same block and state. A signer that reads gasleft()/tx.origin is
    outside what "permit's effect does not depend on msg.sender" is about (tx.origin is held equal).
- `_rpow` → `rpowG` (shared difficulty summary): used by drip/conversions in P15/P16 rules; sound for "if it succeeds"
  rules. The rpow summary never reverts. That is relevant to `erc20_mutation_does_not_change_next_drip`, which compares revert status
  of two drips with identical rpow inputs, so both sides use the same function.

## Model ledger

| External contract | Rules depending on it | Seen as | Preconditions / reverts kept | Left out | Source |
|---|---|---|---|---|---|
| ERC-1271 signer (owner with code) | all permit rules of the main spec | hand CVL model `erc1271Model` | revert (any input), any 32-byte return, no state change (STATICCALL) | non-32-byte return data (covered by part 4); answers that change between calls with identical input; signatures longer than hashing_length_bound (1024 bytes) when the model hashes them | EIP-1271; SUsds.sol:429-436 |
| ERC-1271 signer, raw (owner == harness) | part 4 rules | real code of `certora/harnesses/Erc1271SignerHarness.sol` via DISPATCHER(true) (report: resolved to Erc1271SignerHarness.isValidSignature) | revert, ANY return length (capped at 64: every length != 32 is equivalent for SUsds), ANY content, per digest from arbitrary storage | answers that depend on the signature bytes (they depend on the digest only; the rule quantifies over all digests' answers) | EIP-1271; SUsds.sol:429-436 |
| ecrecover precompile | permit rules | prover built-in uninterpreted `ecrecover` (same in CVL and code) | returns any address incl. 0 | — ; injectivity in digest added per rule as justified require | EVM precompile 0x01 |
| Vat | P15 drip rule, P14/P13/P6 parametric (drip path) | real code via VatMock (== dss vat.sol for suck/move/hope) | all (auth on suck, wish on move, overflow) | — | certora/analysis/closure.json |
| UsdsJoin | same | real code via UsdsJoinMock (== usds UsdsJoin.sol minus event fields) | all | — | closure.json |
| USDS | P14 (mint/deposit/withdraw/redeem), P15 | real code via UsdsMock (== Usds.sol token logic) | all | — | closure.json |
| EIP-712 reference | permit rules | helper `Eip712PermitHelper` (standards-derived) | — | — | EIP-712, ERC-2612 |

## Trust assumptions

1. ECDSA unforgeability: without the owner's private key, no one can produce a (v,r,s) that recovers the owner for a digest the owner did not sign. In addition, for fixed (v,r,s) key recovery is injective in the digest. Both are stated as per-rule requires on two specific full-keccak digests (>= 2^128 work).
2. Same block ⇒ same chain id and same code at an address (two-call rules).
3. EVM STATICCALL semantics (EIP-214): the signer cannot write state or re-enter a state-changing function during the
   isValidSignature call. The spec proves that permit makes no CALL/DELEGATECALL/CALLCODE. Its only external calls are
   STATICCALLs.
4. Vat/UsdsJoin/USDS are not deployed at the ecrecover precompile address.
5. nonces[owner] < 2^256-1 (one increment per successful permit transaction) in the "+1" nonce rules. The frame rules
   assert the unchecked (n+1) mod 2^256 without this premise.
6. SUsds is never msg.sender of a top-level call (invariants.spec `invNotFromVault`); block.timestamp > 0.

## Expected failures

1. `permit_makes_no_call_to_vault_dependencies` (strict wording of permit_independent_of_vault_state, "makes no call
   to ... the Vat, UsdsJoin or USDS"): **finding, informational**. Scenario (run 3/4): any caller submits
   `permit(owner = UsdsJoin address, ..., signature)` with a signature that is not a valid ECDSA signature for it. SUsds
   sees code at UsdsJoin and staticcalls `UsdsJoin.isValidSignature(digest, sig)` (SUsds.sol:429-431). Actors: an
   arbitrary caller, no role. The external contract only receives a staticcall. The real UsdsJoin / Vat / Usds have no
   isValidSignature and no matching fallback, so the call fails and permit reverts. No vault state is read or changed. The
   refined rules (`permit_*_external_interaction_is_static_and_vault_free`, VERIFIED) prove that the only contact with
   those contracts is this owner-addressed isValidSignature staticcall, and that permit never runs drip or reads chi/rho/ssr.
2. `transfer_combined_assets_never_increase`, `transferFrom_combined_assets_never_increase` (part "never increases" of
   transfer_preserves_aggregate_redeemable): **finding, low (rounding)**. Run 3 counterexample: effective chi = 1.75 RAY;
   from has 5 shares (convertToAssets 8), to has 1 share (1). transfer(to, 5) leaves from 0 (0) and to 6 (10): combined
   9 → 10. transferFrom variant: chi ≈ 1.1667 RAY, 5→5 and 1→1 (6), after 0 and 6→7 (7). Cause: convertToAssets floors
   per account (SUsds.sol:341). Merging balances can recover a rounding remainder. Actors: any holder (or approved spender) and
   any recipient, no roles; no external contract involved. Impact: the combined *quoted* value of two accounts rises by at
   most 1 wei. The `*_within_one_wei` rules (VERIFIED) prove the 1-wei bound that the property states. No USDS is created; redemption
   still goes through the vault's own floor rounding.

## Round 2 changes (judge round 1)

- **Wrong-length ERC-1271 answers.** New spec `certora/specs/share-token-erc-20-and-permit-erc1271-raw.spec`, run as
  part 4 (`-p4.conf`; `files` adds `certora/harnesses/Erc1271SignerHarness.sol`).
  - It has its own file because summaries apply to the whole spec, and this case needs a different model of the same
    call site. It summarizes `_.isValidSignature` with DISPATCHER(true) and fixes owner == harness.
  - The harness returns, per digest and from arbitrary storage, a revert or data of any length and content.
  - Rules (vrs, bytes65, non-65): if permit succeeds and ECDSA is not valid, then:
    - SUsds presented the expected EIP-712 digest (Sload hook on `revertFor[digest]`);
    - the signer did not revert;
    - its answer is exactly 32 bytes;
    - the word is exactly 0x1626ba7e followed by 28 zero bytes.
  - Two satisfy rules show the accept path and the wrong-length path are both reached.
  - permit_requires_valid_signature is now **formalized**.
- **Hidden view preconditions removed.**
  - `erc20_mutations_leave_vault_state_untouched` now has no view calls before the action.
  - New `erc20_mutations_leave_conversion_views_unchanged` calls convertToAssets, convertToShares, previewMint,
    previewWithdraw and totalAssets with @withrevert, before and after. It asserts the same revert status and, when
    there is no revert, the same value.
  - The maxRedeem rules no longer call maxWithdraw. The new `transfer[From]_keeps_third_party_max_withdraw` rules
    compare maxWithdraw with @withrevert.
- The reason strings of the ECDSA requires now cite unforgeability as well as injectivity.

## Part partition

- p1: permit signature / binding / domain / external-interaction rules (16).
- p2: liveness (bytes), deadline, zero owner, caller independence, frame, equivalence, nonces parametric (12; 1 parametric).
- p3: nonce +1, allowance/balance authorization, ERC-20 vs vault state and views, transfer aggregates, model reachability (16; 5 parametric).
- p4 (spec share-token-erc-20-and-permit-erc1271-raw.spec): raw ERC-1271 answer rules + 2 reachability satisfies (5).

## Runs

- run1 (full, 3 parts): p1 861b10f1-1d90-4399-ac85-9a458820e062, p2 1ebee8d1-146a-4408-ab08-0cdce3d6f964, p3 db1a8f60-3785-4588-8993-dff4faf8583c
- run2 (filtered): cb7d03dd-fffa-4405-b1f0-cb931b0dcb0e
- run3 (filtered): c9d6ee60-b8be-44ed-82db-804c3bf452b7
- run4 (final full, from the final spec): p1 https://app.certora.com/orgs/certora/jobs/c831ebee-093b-4cd3-b62c-304495cd2997/report ,
  p2 https://app.certora.com/orgs/certora/jobs/6b270182-c218-43d4-8279-f351f4fcb2a8/report ,
  p3 https://app.certora.com/orgs/certora/jobs/cf5b3528-78c5-452a-93ba-8af31ce78e6b/report .
  The result: 38 rules VERIFIED, the 3 expected-to-fail rules VIOLATED, and the satisfy reachability check passes.
- Round 2 final full run (4 parts):
  p1 https://app.certora.com/orgs/certora/jobs/055b2c79-b6bf-44a5-a8b1-447a3a0a111e/report ,
  p2 https://app.certora.com/orgs/certora/jobs/d988174b-2e44-4bce-9f49-e9c51085b13a/report ,
  p3 https://app.certora.com/orgs/certora/jobs/751949b8-6785-4cc0-8f8c-fca244f503bc/report ,
  p4 https://app.certora.com/orgs/certora/jobs/da84cea9-453e-47a5-b566-10f0736a84c3/report .
  The result: every rule VERIFIED except the 3 expected-to-fail findings, which are VIOLATED. All satisfy checks pass.
