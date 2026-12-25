# ERC-4626 conversions unit — commentary

**Scope.** The read-only ERC-4626 surface: `convertToShares`, `convertToAssets`,
`previewDeposit`, `previewMint`, `previewWithdraw`, `previewRedeem`, `totalAssets`,
`maxDeposit`, `maxMint`, `maxWithdraw`, `maxRedeem`, `asset`, and the `drip`-consistency
of the views.

**Properties and rules.** See `erc-4626-conversions.property_rules.json`; 12 properties
map to 20 rules, all VERIFIED in one job:
- roundtrip no-gain (2), rounding direction (4), preview==conversion (2), preview==operation
  (4), view/drip consistency (2), totalAssets formula (1), max limits (4), asset identity (1).

**Narrower proofs (premises).** The six rounding/roundtrip rules require `chi > 0`, the
design's nonzero-rate premise (SavingsDai.sol:6-7); a zero rate makes the conversions
revert. The preview==operation rules call the operation and drop its reverting paths, so
they state the claim for successful operations, which is what "preview matches operation"
means.

**Invariants used.** None.

**Model.** The Pot rate model in `external-model.commentary.md`; the view/drip rules rely
on `drip`/`chi`/`rho` and on `_rpow` being the same uninterpreted function in the view and
the state-changing path.

**Prover status.** `certora/logs/erc-4626-conversions_run2.log`, job
https://app.certora.com/orgs/certora/jobs/1109d912-28d7-44aa-bde1-f83c15823e60/report
— 20/20 VERIFIED.

**Status: ACCEPTED.**
