# Deployment / immutables unit — commentary

**Scope.** The constructor-set dependency addresses (`vat`, `daiJoin`, `dai`, `pot`) and the
deployment chain id.

**Properties and rules.** See `deployment.property_rules.json`.
- `immutable_dependencies` — VERIFIED over 40 parametric paths: no external method changes
  any of the four dependency getters.
- `constructor_derives_dependencies` — SKIPPED. CVL forbids calling a constructor directly
  (`certoraRun` typecheck: "It is not allowed to call a constructor function directly"),
  and `vat`/`dai` are immutables with no CVL-visible storage. The assignments are direct
  code reads (SavingsDai.sol:90-92).
- `deployment_chain_id_recorded` — SKIPPED. CVL has no `block.chainid` expression and
  cannot call the constructor, so the equality cannot be stated. The assignment is a
  direct `CHAINID` read (SavingsDai.sol:94).

**Invariants used.** None.

**Model.** The DaiJoin `vat()`/`dai()` getters in `external-model.commentary.md`; the
constructor calls them, which is why the immutable rule's getters return the same ghosts.
The `immutable_dependencies` rule reads the getters after an arbitrary method and asserts
equality, so it does not depend on the model's values.

**Prover status.** `certora/logs/deployment_run2.log`, job
https://app.certora.com/orgs/certora/jobs/4634abbd-988b-4bb4-bb4a-b7a827b7b74a/report
— `immutable_dependencies` VERIFIED (40 paths).

**Status: ACCEPTED.**
