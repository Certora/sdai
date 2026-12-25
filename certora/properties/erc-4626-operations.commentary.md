# ERC-4626 operations unit — commentary

**Scope.** `deposit`, `mint`, `withdraw`, `redeem` (both overloads are covered: the
non-referral here, the referral overload in the referral unit), their effects, revert
atomicity, delegated allowances, and bystander balances.

**Properties and rules.** See `erc-4626-operations.property_rules.json`; 12 properties map
to 20 rules, all VERIFIED, split into two prover parts:
- part 1 (`erc-4626-operations-p1.conf`, 8 rules): the four operation-effect rules and the
  four invalid-receiver rules;
- part 2 (`erc-4626-operations-p2.conf`, 12 rules): insufficient balance, delegated
  allowance, and unrelated-balance rules.

**Invariants used.** `requireInvariant share_pot_conservation()` in all four effect rules
and in the six delegated-allowance rules; it is a proven invariant
(`certora/specs/invariants.spec`, VERIFIED). It supplies `totalSupply >= shares` for the
burn arithmetic, which the ghost-sum invariant cannot.

**Narrower proofs (premises).**
- `deposit_effects`/`mint_effects` require `caller != currentContract`. A contract cannot
  initiate a call to itself, and SavingsDai never calls `deposit`/`mint`; moreover the
  constructor approves only the DaiJoin (SavingsDai.sol:91), so the vault has no
  self-allowance and a real `dai.transferFrom(vault, vault, assets)` would revert. The
  require excludes a path that is unreachable in the deployed system and whose DAI
  accounting is degenerate (the caller and the vault are one account). The property for a
  real depositor is unaffected.
- `deposit_effects`/`mint_effects` require `balanceOf[receiver] <= totalSupply`. This is the
  design's share-ledger conservation: `totalSupply == sum of balances` and balances are
  nonnegative, so no single balance exceeds the total. It rules out an infeasible prestate
  in which the unchecked receiver addition wraps. `balance_bounded_by_supply` is not proved
  as an invariant (see the invariants commentary), so this is stated as a design premise,
  not as a `requireInvariant`.
- The withdrawal-side DAI transfer is out of the vault's ERC-20 balance (the DaiJoin holds
  it), so no vault DAI bound is needed there.

**Model.** The Pot rate model, the DaiJoin join/exit, and the DAI transfer model in
`external-model.commentary.md`. The "no stranded DAI" clause rests on `daiJoinJoinImpl`
debiting the vault by exactly `assets`; the real `DaiJoin.join` does
`dai.transferFrom(msg.sender, address(this), wad)` (daiJoin.sol), which is that debit.

**Prover status.**
- part 1: https://app.certora.com/orgs/certora/jobs/36e97eaa-2ec6-4621-b50d-086586096fec/report
  — 8/8 VERIFIED.
- part 2: https://app.certora.com/orgs/certora/jobs/d9f90ec0-bf50-40de-889b-2cba76d3c48d/report
  — 12/12 VERIFIED.

**Status: ACCEPTED.**
