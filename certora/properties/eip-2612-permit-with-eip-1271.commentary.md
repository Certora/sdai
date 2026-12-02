# eip-2612-permit-with-eip-1271: generator commentary (round 1)

Spec: `certora/specs/eip-2612-permit-with-eip-1271.spec`. Confs: `certora/confs/eip-2612-permit-with-eip-1271-p{1,2,3}.conf`.
These are the base conf plus the overlay, with two extra files: `certora/mocks/Permit1271WalletMock.sol` and `certora/mocks/PermitDigestHelper.sol`.

## Final full run (run 3, iter 3)

| part | job | rules |
|---|---|---|
| p1 | https://app.certora.com/orgs/certora/jobs/25890e3e-11cb-406f-bd80-2270059878f8/report | 17 non-parametric (sequence / ECDSA / 1271 rules) |
| p2 | https://app.certora.com/orgs/certora/jobs/0aaa212e-a8a1-426b-903c-13a11f739c70/report | 12 non-parametric (codeless, domain, atomicity, overloads, caller, deadline, self-owner, approve-equivalence) |
| p3 | https://app.certora.com/orgs/certora/jobs/0bfb3f1b-0065-4b28-8e76-c07bc52cfc54/report | 3 parametric + 3 allowance-usage rules |

Every rule is VERIFIED except `permit1271NonceViewMatchesDigestNonce`, which is VIOLATED. That rule is expected to fail and is reported as a finding (see below). No rule ended SANITY_FAILED, TIMEOUT or ERROR, and every job finished in a few minutes.

Per-rule status (final run):
- p1: ownerCanConsumePendingPermitSoRevocationIsFinal V, revokeThenOldPermitRestoresAllowanceWitness V (satisfy, untagged), frontrunPermitHasExactEffect V, permit1271NonceViewMatchesDigestNonce **VIOLATED (expected: finding)**, permit1271AllowanceViewIsPrePermit V, ecdsaPermitOnlyAtCurrentNonce V, ecdsaPermitCannotBeReplayed V, permit1271NeverReusesConsumedNonce V, ownerCanCancelOutstandingPermit V, permit1271StrictMagicValueNon65 V, permit1271StrictMagicValueBadEcdsa V, permitOnlyWritesNonceAndAllowance V, permit1271FallbackForNon65Signature V, permit1271FallbackForNonRecoveringSignature V, permitZeroOwnerAlwaysReverts V, zeroRecoveryNeverAuthorises V, permitDigestBindsAllFields V.
- p2: codelessOwnerRejectsNon65Signature V, codelessOwnerNeedsEcdsaRecovery V, domainSeparatorRecomputedOffDeploymentChain V, ecdsaSignatureBoundToChain V, permitFailureAtomic V, permitOverloadsEquivalent V, permitCallerIndependent V, permitValidEcdsaAlwaysSucceeds V, permitExpiredReverts V, permitAtDeadlineNotExpired V, permitSelfOwnerRejected V, permitEqualsOwnerApprovePlusNonce V.
- p3: thirdPartyCannotInvalidatePendingEcdsaPermit V (40/40 methods), thirdPartyCannotInvalidatePending1271Permit V (40/40), nonceChangesOnlyViaPermit V (40/40), permitAllowanceUsableByTransferFrom V, permitAllowanceUsableByRedeem V, permitAllowanceUsableByWithdraw V.

The partition is 3 parts: p1 has 17 rules, p2 has 12, p3 has 6, of which 3 are parametric. Together they cover all 35 rules, each exactly once.

## How each property is formalized

| property | rules | notes |
|---|---|---|
| outstanding_permit_cannot_resurrect_revoked_allowance | ownerCanConsumePendingPermitSoRevocationIsFinal | Covers the property's disjunct "the owner has an on-chain path… at minimum self-submit, then approve(spender,0) is final". The rule runs a sequence: (1) the owner submits its own pending permit (asserted to succeed), (2) the owner revokes with `approve(spender,0)` or `decreaseAllowance(spender, all)`, chosen by a boolean, (3) anyone resubmits the old permit at any time: it must revert and the allowance must stay 0. The untagged satisfy rule `revokeThenOldPermitRestoresAllowanceWitness` shows the scenario the property describes: revoking first and then submitting the old permit restores `allowance = value`. The owner is an ECDSA signer, as the property says ("has signed"). |
| permit_frontrun_grief_bounded | frontrunPermitHasExactEffect, permitDigestBindsAllFields | After the front-run, `allowance == value` and `nonce == n+1`. The front-runner's balance, allowances (other than owner/spender) and nonce are unchanged, and so is totalSupply. The victim's later identical call reverts. "Cannot alter spender or value" is the digest-binding rule: any changed field makes the call revert. |
| permit_1271_observes_consistent_nonce | permit1271NonceViewMatchesDigestNonce (**finding**), permit1271AllowanceViewIsPrePermit | A STATICCALL hook reads `nonces[target]` and `allowance[target][spender]` at the 1271 query. A STATICCALL cannot change SavingsDai, so these are the views the wallet sees. |
| permit_nonce_bound_no_replay | ecdsaPermitOnlyAtCurrentNonce, ecdsaPermitCannotBeReplayed, permit1271NeverReusesConsumedNonce | Stale and future nonces fail. After a success, any signature that recovers the owner over the consumed digest fails, both the identical one and a malleated one (`n < max` is the property's "not wrapped" premise). For a 1271 owner, an honest wallet that approved only D(n) accepts the first call, and the second call is rejected, so the second digest is not over n. |
| third_party_cannot_invalidate_pending_permit | thirdPartyCannotInvalidatePendingEcdsaPermit, thirdPartyCannotInvalidatePending1271Permit | Parametric `f@withrevert` by any address covers successful and failed operations, permits for other owners included. Afterwards, `nonce unchanged ⇒ the pending permit still succeeds`, and `nonce changed ⇒ f is a permit`. A permit only changes `nonces[owner]` when owner == its owner argument (permitOnlyWritesNonceAndAllowance), and it only succeeds through `_isValidSignature(owner, …)`, which is the owner's authorisation. One rule covers ECDSA EOAs, the other honest 1271 wallets. |
| owner_can_cancel_outstanding_permit | ownerCanCancelOutstandingPermit | The start state is arbitrary: balances, allowances and other users. The second permit for nonce n succeeds (asserted), the nonce becomes n+1, and the original signature then fails. |
| permit_1271_strict_magic_value | permit1271StrictMagicValueNon65, permit1271StrictMagicValueBadEcdsa | Raw wallet mode. The wallet may revert, return any length (empty included), or return any first word (dirty magic included). Asserts `success ⇔ (no revert ∧ len == 32 ∧ word == clean magic)`, and that a failure leaves SavingsDai's storage unchanged. One rule covers non-65-byte signatures, the other 65-byte signatures that do not recover to the owner. |
| permit_1271_cannot_change_state | permitOnlyWritesNonceAndAllowance | Asserts that permit executes no CALL, DELEGATECALL or CALLCODE (opcode hooks), so the wallet is reached only by STATICCALL. A successful permit changes only `nonces[owner]` and `allowance[owner][spender]`. The wallet's storage, ETH balances and Maker ghost state (daiBal, daiAllow, vatDai, potPie, potChi) are unchanged. |
| permit_1271_fallback_for_contract_owners | permit1271FallbackForNon65Signature, permit1271FallbackForNonRecoveringSignature | The wallet returns magic only for exactly (D(n), the keccak of the full signature bytes). The permit succeeds, which shows that the same digest and the full bytes were passed. The hook shows exactly one query, made to the owner. |
| permit_zero_owner_and_zero_recovery_never_authorise | permitZeroOwnerAlwaysReverts, zeroRecoveryNeverAuthorises | When `ecrecover == 0`, success implies owner != 0, exactly one 1271 query was made to the owner, and the wallet accepted. |
| permit_digest_binds_all_fields | permitDigestBindsAllFields | The signature is over (owner0, spender0, value0, nonce0, deadline0, chain0, verifying contract vc0). A call with any field different (owner, spender, value, deadline, current nonce, current chain, or vc0 != this) reverts. |
| permit_codeless_owner_requires_ecdsa | codelessOwnerRejectsNon65Signature, codelessOwnerNeedsEcdsaRecovery | Codeless mode: a STATICCALL that succeeds with empty data counts as a rejection. |
| domain_separator_chain_dependent | domainSeparatorRecomputedOffDeploymentChain, ecdsaSignatureBoundToChain, permitValidEcdsaAlwaysSucceeds | Off the deployment chain, `DOMAIN_SEPARATOR() == EIP-712 domain(current chain) != cached`. A signature over chain0's domain fails on a chain != chain0. The valid-signature rule, run on any chain (deployment chain or not), shows that permit uses the current chain's separator. |
| nonce_changes_only_via_successful_permit | nonceChangesOnlyViaPermit, permitOnlyWritesNonceAndAllowance | Parametric: a nonce changes only through permit, by exactly +1 (mod 2^256). The frame rule shows it is the owner's nonce, and that it strictly increases when below max. |
| permit_failure_atomic | permitFailureAtomic | A revert leaves SavingsDai's storage and the wallet unchanged. Expiry or a zero owner makes the call revert. An invalid ECDSA signature together with a rejecting, reverting or non-magic wallet (raw or honest mode) makes it revert. |
| permit_vrs_overload_equivalence | permitOverloadsEquivalent | `sig` is constrained, through the helper's split, to be the 65-byte `r‖s‖v`. Both calls start from the same state and give the same revert outcome and the same final SavingsDai storage. |
| permit_caller_independent | permitCallerIndependent | Two calls that differ only in msg.sender have the same outcome and the same final SavingsDai storage. The caller's own nonce and allowances are untouched unless caller == owner. |
| permit_valid_ecdsa_always_succeeds | permitValidEcdsaAlwaysSucceeds | Both overloads, any spender, value and sender, any wallet mode (owner with or without code). The 1271 hook count stays 0, so the fallback is not consulted. |
| permit_deadline_inclusive_boundary | permitExpiredReverts, permitAtDeadlineNotExpired | |
| permit_owner_self_contract_rejected | permitSelfOwnerRejected | |
| permit_allowance_equivalent_to_approve_and_usable | permitEqualsOwnerApprovePlusNonce, permitOnlyWritesNonceAndAllowance, permitAllowanceUsableByTransferFrom/Redeem/Withdraw | Compared with the owner's own `approve(spender,value)` from the same state: every allowance, balance and totalSupply is equal, and the only difference is `nonces[owner] + 1`. For usability, after the permit the spender's transferFrom, redeem or withdraw is compared with the same call made by the owner itself, which uses no allowance. Up to `value` shares the outcomes are equal. Beyond `value` the spender's call reverts (unless value == max). The allowance left is exactly `value - used`, or max if value == max. |

Nothing is skipped and no property is recorded as narrower.

## Expected failure (finding)

**permit1271NonceViewMatchesDigestNonce** (property `permit_1271_observes_consistent_nonce`). Final-run counterexample, part 1:
- Start: `nonces[wallet] = 7113`.
- Any caller (no role) submits `permit(owner = wallet, …, signature)`, where the signature is not 65 bytes, so only the 1271 path is used.
- `permit` runs `nonce = nonces[owner]++` (SavingsDai.sol:400), giving `nonces[wallet] = 7114`, and builds the digest over 7113.
- `_isValidSignature` then STATICCALLs `wallet.isValidSignature(digest, sig)` (line 381). During that call, SavingsDai's `nonces(wallet)` returns 7114.
- The wallet acts within EIP-1271: it is a view function that may read public state. An honest wallet that recomputes the expected digest from `nonces(owner)` would use 7114 and reject every legitimate permit. A wallet that signs digests "for the current nonce" would be validating an n+1 digest against an n-digest request.
- Maker contracts play no role.
- The allowance view is consistent: `permit1271AllowanceViewIsPrePermit` is VERIFIED, because the allowance is written only after the call.

Impact: interoperability or design-level, low severity. No funds move. This is the same ordering as many EIP-2612 implementations.

## Model ledger

| external party | what the rules see | source / justification |
|---|---|---|
| Owner's EIP-1271 wallet (arbitrary address) | Hand-written model `Permit1271WalletMock`, reached by `DISPATCHER(true)` on `_.isValidSignature(bytes32,bytes)` (the low-level staticcall is resolved by selector; traces show the dispatch). Its storage is symbolic. | Real behaviour: any view function. A single call can (a) revert, (b) return any number of bytes with any content, or (c) be an honest EIP-1271 wallet. Raw mode is (a)/(b): SavingsDai reads only success, `returndata.length` and the first word, so raw mode covers every response of one call. Honest mode is (c): magic only for one (digest, keccak(signature)). Codeless mode (no revert, length 0) is the EVM behaviour of a STATICCALL to an account without code. The wallet cannot change state because isValidSignature is view and is called by STATICCALL. Which mode each rule uses: rules that check that SavingsDai withstands the wallet (strict magic, failure atomicity, caller independence, frame, zero recovery, valid-ECDSA success with any mode) use raw mode or leave the mode free, which covers every single response. Rules whose subject is an ECDSA owner use codeless mode (the owner is an EOA). Rules that need an honest 1271 owner use honest mode. In multi-call rules one mock instance answers for every owner address: (i) in the parametric third-party rules, other owners' permits inside `f` see the same mode. That does not reduce coverage, because a successful permit for another owner through ECDSA changes the same state. (ii) In `permitOverloadsEquivalent` the wallet is restricted to raw mode. Both calls send identical (digest, bytes) in identical state, so every deterministic wallet answers both the same way, and raw mode ranges over that common answer. Honest mode was dropped there because the Prover's keccak of the 65-byte calldata signature differed from its keccak of the `abi.encodePacked` memory buffer (run 1, a hashing imprecision for non-word-aligned lengths). |
| owner == SavingsDai (permitSelfOwnerRejected) | mock with `revertAll` | SavingsDai has no `isValidSignature` and no fallback, so solc's dispatcher reverts a call with an unknown selector. |
| ecrecover precompile | the Prover's uninterpreted ecrecover, shared with CVL `ecrecover` | Real secp256k1 facts are added only as instances at the rule's specific digests (see the trust assumptions). |
| EIP-712 digest | `PermitDigestHelper.digest/domainSeparator`, written from EIP-712/EIP-2612 and not copied from SavingsDai | `permitValidEcdsaAlwaysSucceeds` (VERIFIED) shows that SavingsDai validates exactly this digest. |
| Pot / Vat / DaiJoin / Dai | `maker_model.spec`, unmodified. Only the 3 usage rules and the parametric rules reach them. | The usage rules compare two runs from the same Maker state (spender vs owner), so no Maker fact is required. |

## Trust assumptions and justified requires

1. **`requireCachedSeparator`**: `_DOMAIN_SEPARATOR == EIP712Domain("Savings Dai","1",deploymentChainId,this)`. This is a constructor fact. It is proven as `cachedDomainSeparatorIsDomainHash` in `construction-and-immutable-dependencies.spec`, and used here as a bare `require` (that spec cannot be imported because its hooks would collide with ours). The dependency is conditional on that invariant being VERIFIED in that unit.
2. **Chain id**: CVL's `env` has no chain id field. A `CHAINID` hook ties the opcode to the ghost `chainIdG`, so all steps of one rule run on one chain. Cross-chain claims are expressed through the digest's chain id (`ecdsaSignatureBoundToChain`, `permitDigestBindsAllFields`).
3. **`ecdsaDistinctDigests`** (instances only): for a fixed (v,r,s), two different digests recover different addresses. The recovered key Q(h) = r⁻¹(sR − hG) is injective in h mod n. h1 ≠ h2 with h1 ≡ h2 (mod n) needs a keccak output below 2^256 − n (probability about 2^-127.7). Equal addresses for different keys need a 160-bit second preimage (2^160). Both are at or above the 2^128 line in hash-collisions.md.
4. **`permitDigestBindsAllFields`**: `owner1 == owner0 || ecrecover(D1,v,r,s) != owner1`. owner1 is an existing account fixed before the signature, and making the same (v,r,s) recover to it over another digest is a 160-bit second preimage. Without this, the prover picks owner1 := ecrecover(D1,v,r,s), a fresh address whose key nobody knows. That would be a "permit for nobody", which is no attack.
5. **`permitSelfOwnerRejected`**: no key recovers to SavingsDai's CREATE address (160-bit preimage, 2^160).
6. **`requireCodelessOwner`**: the ECDSA owner is an EOA (EVM semantics of a STATICCALL to an account without code).
7. **`permit1271NeverReusesConsumedNonce`**: when the signature is 65 bytes, no key recovers to the wallet contract's address over D(n+1) (2^160).
8. **`e.msg.value == 0`** in the rules that assert a permit succeeds: permit is non-payable, so a call that carries ETH reverts in solc's callvalue check.
9. **`n < max_uint256`** in the replay rules: this is the property's own premise ("while the nonce has not wrapped").

No structural invariant from `invariants.spec` is used.

## Iteration log

- Run 1 (full, 3 parts): 6 rules failed. Five failures in honest-mode rules came from the mock checking `revertAll` before `conditional`, so the honest-wallet premise did not exclude a reverting wallet. I added the `walletHonestFor` definition (`!revertAll && conditional && …`). `permitOverloadsEquivalent` failed on the keccak imprecision described above, and I restricted it to raw mode with the determinism argument. `permit1271SeesStateConsistentWithDigest` failed as expected (the finding).
- Run 2 (rule filter, 7 rules): all VERIFIED.
- Run 3 (final full run): I split the observes-consistent rule into a nonce rule (expected fail) and an allowance rule (VERIFIED) so each gets its own verdict. Clean apart from the finding.

I also added `sigHash(r,s,v)` to `certora/mocks/PermitDigestHelper.sol`. It is a spec-only helper of this unit.

Budget: 7 jobs, about 13 prover minutes (allowance: 30 jobs / 430 min). 3 prover runs of the 8 allowed.
