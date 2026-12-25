# Referral overloads unit — commentary

**Scope.** The two `uint16 referral` overloads, `deposit(assets, receiver, referral)` and
`mint(shares, receiver, referral)`, and whether they are equivalent to the non-referral
operations.

**Properties and rules.** See `referral.property_rules.json`; two properties, two rules,
both VERIFIED:
- `referral_deposit_effects` asserts the referral deposit returns `assets*RAY/chi`, mints
  `shares`, credits `receiver`, joins `shares` into the Pot, debits the caller `assets`
  DAI and leaves the vault's DAI unchanged — exactly the transition the non-referral
  `deposit_effects` rule proves for `deposit(assets, receiver)`.
- `referral_mint_effects` asserts the same for `mint`, with `assets = divup(shares*chi, RAY)`,
  matching `mint_effects`.

**Why this formalizes "same state changes and return value".** CVL cannot run two calls
from the same prestate in one rule. The two overloads run the same internal
`deposit`/`mint` after the referral path (SavingsDai.sol:298-309, 319-330), and the two
rules assert the same transition formula for each overload. The non-referral rule proves
the formula for `deposit`/`mint`, the referral rule proves it for the referral overload, so
by transitivity the overloads agree on return value and every asserted effect.

**Narrower proofs (premises).** Same as the operations deposit/mint rules:
`requireInvariant share_pot_conservation()`, `caller != currentContract` (the vault cannot
call itself and has no self-allowance), and
`balanceOf[receiver] <= totalSupply` (design share-ledger conservation).

**Invariants used.** `certora/specs/invariants.spec:share_pot_conservation` (VERIFIED).

**Model.** The Pot/DaiJoin/DAI model in `external-model.commentary.md`.

**Prover status.** `certora/logs/referral_run3.log`, job
https://app.certora.com/orgs/certora/jobs/2b1a798c-001a-4c62-ac80-453677662256/report
— 2/2 VERIFIED.

**Status: ACCEPTED.**
