# Judge — referral overloads — round 1

Verdict: ACCEPT

1. **Code smells.** No issue. Each rule asserts the referral overload's return value and
   five independent effects; the values are computed from the rate and the input, not
   copied from the code.
2. **Guideline compliance.** No issue. `mathint` for the rate/ghost reads; `uint256` for
   call arguments; every rule ends in `assert`; `requireInvariant` is the proven invariant.
3. **Precondition validity.** Same as the operations deposit/mint rules: the invariant
   supplies the burn/supply relation, and the two design premises are documented.
4. **Overconstrained inputs.** `caller != currentContract` and
   `balanceOf[receiver] <= totalSupply` are the same sourced premises as the operations
   unit (source-level unreachability and the design's share-ledger conservation). No
   unsourced tolerance.
5. **Models.** The Pot/DaiJoin/DAI model; same justification as the operations unit. No
   NONDET.
6. **Obvious errors.** No issue.
7. **Meaningful interaction.** The rules call the referral overload (which runs the real
   internal deposit/mint) and assert on storage and the modelled ledger.
8. **Coverage.** Both referral properties map to a rule. The "same state changes and return
   value as the non-referral operation" is formalized transitively: this unit proves the
   transition formula for the referral overload, the operations unit proves the same
   formula for the non-referral overload. CVL cannot run two calls from one prestate; the
   commentary states the argument. The referral value is unused by the code (it is only
   emitted), which is why the effects are identical; the rules confirm that. Accepted.
