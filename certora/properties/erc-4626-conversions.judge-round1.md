# Judge — ERC-4626 conversions — round 1

Verdict: ACCEPT

1. **Code smells.** No issue. Every rule asserts an independently-computed relation
   (`previewed*chi <= assets*RAY`, `shares == previewed`, `totalAssets == convertToAssets(...)`)
   rather than restating the code. The new definitional rules (`previewDeposit ==
   convertToShares`, `asset == dai`, max limits) are contract-output checks, not
   tautologies: they read two separate getters.
2. **Guideline compliance.** No issue. `mathint` for the rate and products; `uint256` for
   call arguments; every rule ends in `assert`; no `require` beyond the nonzero-rate
   premise.
3. **Precondition validity.** `chi > 0` is the design's nonzero-rate premise; a zero rate
   reverts, so the rules are about the live path. `deposit(e, 0, receiver)` in the
   view/drip rules is a real state-changing drip trigger; its reverting receiver cases are
   dropped, and the successful cases are the ones the property is about.
4. **Overconstrained inputs.** The only bare require is `chi > 0`, sourced from the design
   (SavingsDai.sol:6-7). No unsourced tolerance; the rounding rules state the strict
   inequality the design's rounding direction implies.
5. **Models.** The Pot rate and the uninterpreted `_rpow`. The view/drip rules use the same
   `_rpow` on both sides, so the equality holds for any value; the rounding rules use
   algebraic relations valid for any nonnegative rate. The model is an over-approximation,
   not a trivialization.
6. **Obvious errors.** No issue.
7. **Meaningful interaction.** Every rule calls the contract's view or operation and
   asserts on its return value/storage; the `totalAssets` and max rules read the contract's
   own getters.
8. **Coverage.** All 12 properties map to 20 rules, including the four I previously saw
   unmapped: `previews_match_conversions` (2 rules), `total_assets_formula` (1),
   `max_limits` (4), `asset_identity` (1). The preview==operation rules call the operation,
   so they check the code path, not just two views. No property is left to another unit.
   Accepted.
