# Judge — deployment / immutables — round 1

Verdict: ACCEPT

1. **Code smells.** No issue. The immutable rule asserts four getter equalities after an
   arbitrary method; the getters are contract reads, not free variables.
2. **Guideline compliance.** No issue. Parametric `method f`/`calldataarg` is the
   guideline-25 form for "no entry point changes these"; `address` locals; every rule ends
   in `assert`.
3. **Precondition validity.** No issue. The rule starts from an arbitrary state and calls
   any method; immutables cannot change, so the assertion is true on every path.
4. **Overconstrained inputs.** No bare `require`.
5. **Models.** The DaiJoin `vat()`/`dai()` getters; the rule compares the contract's
   getters before/after, so it does not depend on the model's chosen values.
6. **Obvious errors.** No issue.
7. **Meaningful interaction.** The verdict depends on the contract's immutable getters and
   on `f` being a real method; removing the getters or making them mutable would fail it.
8. **Coverage.** `immutable_dependencies` is proved. The two skips are genuine CVL
   limitations I verified: a direct constructor call is rejected by the typechecker
   (observed error), and `block.chainid` is not a CVL expression. Both assignments are
   direct code reads at SavingsDai.sol:90-94. The skips are recorded with those reasons,
   not hidden. Accepted.
