# External-contract model ledger (shared by every unit)

The scene verifies `src/SavingsDai.sol:SavingsDai` alone. DAI, DaiJoin, Vat and Pot are
external and are modelled in `certora/specs/summaries/SavingsDai_external_model.spec`.
The real code was read from `certora/.external-src/dss` at commit
`fa4f663` (github.com/makerdao/dss), files `src/pot.sol`, `src/dai.sol`, `src/vat.sol`
and `src/daiJoin.sol`. Every rule in every unit imports this model; the properties whose
VERIFIED rules rest on it are listed at the end.

## Pot — `chi()`, `rho()`, `dsr()`, `drip()`, `join(uint256)`, `exit(uint256)`
- Model: `gChi = pot.chi`, `gRho = pot.rho`, `gDsr = pot.dsr`; `drip()` returns
  `projectedChi(e) = rpow(gDsr, now-gRho)*gChi/RAY` and sets `gChi`/`gRho`; `join(shares)`
  adds `shares` to `gPotPie`; `exit(shares)` subtracts it.
- Justified: the real `drip()` (pot.sol:144-152) computes
  `_rmul(_rpow(dsr, now - rho, ONE), chi)` and sets `rho = now`, exactly `projectedChi`.
  `join` (pot.sol:154-159) credits `pie[msg.sender]` and `Pie` and requires `now == rho`;
  SavingsDai calls `drip()` immediately before `join()` (SavingsDai.sol:208, 228-229), so
  `rho == now` holds on every path and the model's omission of that require adds no path.
  `exit` is not called by SavingsDai; modelling it is inert.
- Not justified / abstracted: `drip()`'s `vat.suck` and `join()`'s `vat.move` (internal vat
  DAI) are not tracked; no property depends on vat balances. The model does not enforce
  `now == rho` in `join`, which over-approximates the callee but cannot add a code path
  because the code always drips first.
- Direction: the model is used where the contract needs the Pot to accumulate the rate and
  the pie; it reproduces the real success behaviour. The real `join` cannot fail on the
  code's path (it drips first), so no failure condition is omitted for these properties.

## DaiJoin — `vat()`, `dai()`, `join(address,uint256)`, `exit(address,uint256)`
- Model: `vat()`/`dai()` return the ghosts `gDaiJoinVatAddr`/`gDaiJoinDaiAddr`;
  `join(usr,wad)` debits `gDaiBal[usr]` by `wad`; `exit(usr,wad)` credits it.
- Justified: the real getters return the constructor immutables; `join` (daiJoin.sol)
  does `dai.transferFrom(msg.sender, address(this), wad)` and `vat.move(address(this), usr, wad)`,
  so the caller's ERC-20 DAI falls by `wad`; `exit` does `dai.transfer(usr, wad)`, so `usr`'s
  ERC-20 DAI rises by `wad`. The model tracks only the ERC-20 side, which is what the
  properties observe.
- Not justified / abstracted: the vat-side moves and the DaiJoin's own ERC-20 balance are
  not tracked; no property observes them. The constructor's `vat.hope(daiJoin)` is a no-op
  model (`VatHarness` + `_.hope()` summary); no property depends on vat permissions.

## DAI — `transferFrom(address,address,uint256)`, `approve(address,uint256)`
- Model: `transferFrom` moves `value` from `from` to `to` and returns `true`; `approve`
  sets the allowance and returns `true`.
- Justified: the real DAI (dai.sol) returns `true` on success and reverts (never returns
  `false`) when the balance or allowance is insufficient. SavingsDai wraps every call in
  `require`, so a real failure reverts the whole operation, which a non-`@withrevert` rule
  drops. The model's always-`true` therefore matches every *successful* real call.
- Not justified: the model does not check the caller's DAI allowance or balance, so it
  admits caller states in which the real `transferFrom` would revert. That is an
  over-approximation of the successful-call set: a property proved for every such state
  holds for the real subset. It is why the deposit/mint rules exclude the degenerate
  caller == SavingsDai case (the vault has no self-allowance; see the operations
  commentary).

## `_rpow` (internal)
- Model: the internal `_rpow` is summarized by the uninterpreted ghost
  `gRpow[base][exp]` (`cvlRpow`). No prover rule proves it equals the real power computation.
- Justification: the view path and `drip` both call the same `_rpow`, and every rule that
  uses it states an equality or inequality that holds for *any* nonnegative value (for
  example `previewDeposit == convertToShares`, or the roundtrip bound). An uninterpreted
  function is an over-approximation of a deterministic one, so a universal property proved
  over all its values holds for the real value. The soundness argument is this
  over-approximation, not a proved rule; it is recorded as a model, not claimed verified.

## Properties whose VERIFIED rules rest on this model
Every property in `erc-20-share-token`, `erc-4626-operations`, `erc-4626-conversions`,
`referral`, `permit` and `deployment`, and both invariants. The ERC-20 and deployment
units use only the DAI/DaiJoin getters and the (irrelevant-to-them) Pot/Vat models; the
conversion, operations, referral and invariant units use the Pot rate model.
