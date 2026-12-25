# Judge — permit — round 1

Verdict: ACCEPT

1. **Code smells.** No issue. The success rule asserts allowance, nonce, balance and
   supply from independent before-values; the failure/expired/zero-owner rules use
   `@withrevert` and assert unchanged state. The replay rule is the only violated one and
   is explicitly expected-to-fail.
2. **Guideline compliance.** No issue. `@withrevert` calls do not read return values;
   every rule ends in `assert`; no `persist` ghost; the nonce-wrap require is checked
   arithmetic, not a pointless bound.
3. **Precondition validity.** `permit_success_effects` requires no nonce wrap; the code's
   checked increment would revert on wrap, so this is the successful branch. The
   zero-owner rule requires `now <= deadline` so the deadline check does not preempt it.
4. **Overconstrained inputs.** The requires are the properties' own premises (success,
   expired, zero-owner) plus no-wrap. No unsourced tolerance.
5. **Models.** No external model is used except the DAI/DaiJoin getters; the ERC-1271
   `staticcall` is the uninterpreted call behind the replay limitation, documented.
6. **Obvious errors.** The replay violation is not a contract bug: the prover's
   uninterpreted `ecrecover`/1271 call returns true for two different digests. The nonce
   increment is proved, so the digest binding is verified; the remaining step is the
   cryptographic/compliance assumption. Marking it expected-to-fail is correct, not a
   weakened rule.
7. **Meaningful interaction.** The rules call `permit` and assert on `allowance`, `nonces`,
   `balanceOf`, `totalSupply`.
8. **Coverage.** All five permit properties map to a rule. Chain-domain separation (a
   signature for one chain id rejected on another) is not in the suite; it is a property
   of the domain separator that CVL cannot test because `block.chainid` is not a CVL
   expression. The suite does not claim it. Within the suite, coverage is total. Accepted.
