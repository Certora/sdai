# Judge — ERC-4626 operations — round 1

Verdict: ACCEPT

1. **Code smells.** No issue. The effect rules assert four independent outputs (return
   value, supply, balance, Pot pie, DAI movement); the "no stranded DAI" assertion is
   contract-derived (the vault's modelled DAI after the two-call sequence), not
   tautological. The revert rules use `@withrevert`/`lastReverted` and assert unchanged
   state. `requireInvariant` is not a bare require.
2. **Guideline compliance.** No issue. `mathint` for ghost reads and the rate; `uint256`
   for call arguments; every rule ends in `assert`; no `persist` ghost; the summary
   `requireInvariant` is the proven invariant.
3. **Precondition validity.** The `requireInvariant share_pot_conservation()` supplies
   `totalSupply >= shares`; without it the burn's `totalSupply -= shares` can underflow in
   an arbitrary prestate. The balance-bound and caller premises are addressed under 4.
4. **Overconstrained inputs.** Two premises need scrutiny:
   - `caller != currentContract`: a contract cannot call itself, SavingsDai never calls
     `deposit`/`mint`, and the constructor approves only the DaiJoin (SavingsDai.sol:91),
     so the vault has no self-allowance. The excluded path is unreachable and its DAI
     accounting is degenerate (caller and vault are one account). This is not a
     "realistic deployment" hand-wave; it is a source-level unreachability fact.
   - `balanceOf[receiver] <= totalSupply`: the design's share-ledger conservation. The
     ghost-sum invariant does not expose the distribution, so it is stated as a design
     premise, and the commentary says so. It rules out an infeasible wrapping prestate, not
     a real receiver.
   No unsourced tolerance. The withdrawal-side DAI bound is unnecessary (the DaiJoin holds
   the DAI).
5. **Models.** The DAI model returns `true` for `transferFrom` without an allowance check;
   that is an over-approximation of the successful-call set, and the only property-false
   case it admits (caller == vault) is excluded by 4. The Pot `join` model omits
   `now == rho`; the code always drips first, so no path is added. The DaiJoin join debit
   is the real `dai.transferFrom(msg.sender, ...)`. No NONDET on a value-moving function.
6. **Obvious errors.** No issue. The "no stranded DAI" rule failed only on the
   caller == vault degenerate path, now excluded with source evidence; the real depositor
   path is proved.
7. **Meaningful interaction.** The rules assert on `totalSupply`, `balanceOf`, the modelled
   Pot pie and the DAI ledger after real calls; the verdict depends on the contract's
   internal `_mint`/`_burn`/`join`/`exit` calls.
8. **Coverage.** All 12 properties map to 20 rules. The four effect rules carry two
   properties each (effects and DAI movement), and both clauses are asserted. The
   invalid-receiver property has four rules (deposit/mint × zero/vault). The delegated
   allowance property has all six rules. Nothing is left to another unit; the referral
   overload is the referral unit's property. Accepted.
