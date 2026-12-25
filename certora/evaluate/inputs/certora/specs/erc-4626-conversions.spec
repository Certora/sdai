import "summaries/SavingsDai_base_summaries.spec";
import "summaries/SavingsDai_call_resolution.spec";
import "summaries/SavingsDai_external_model.spec";

/// @property convert_roundtrip_assets_no_gain
rule convert_roundtrip_assets_no_gain(env e, uint256 assets) {
    mathint chi = projectedChi(e);
    // the design's nonzero-rate premise; a zero rate makes the conversion revert
    require chi > 0, "nonzero effective rate";
    uint256 shares = convertToShares(e, assets);
    uint256 back = convertToAssets(e, shares);
    assert back <= assets, "deposit-then-redeem must not return more assets than supplied";
}

/// @property convert_roundtrip_shares_no_gain
rule convert_roundtrip_shares_no_gain(env e, uint256 shares) {
    mathint chi = projectedChi(e);
    require chi > 0, "nonzero effective rate";
    uint256 assets = convertToAssets(e, shares);
    uint256 back = convertToShares(e, assets);
    assert back <= shares, "redeem-then-deposit must not return more shares than supplied";
}

/// @property deposit_preview_rounds_down
rule deposit_preview_rounds_down(env e, uint256 assets) {
    mathint chi = projectedChi(e);
    require chi > 0, "nonzero effective rate";
    uint256 previewed = previewDeposit(e, assets);
    assert previewed * chi <= assets * RAY(), "deposit preview must round down";
}

/// @property mint_preview_rounds_up
rule mint_preview_rounds_up(env e, uint256 shares) {
    mathint chi = projectedChi(e);
    require chi > 0, "nonzero effective rate";
    uint256 previewed = previewMint(e, shares);
    assert previewed * RAY() >= shares * chi, "mint preview must round up";
}

/// @property withdraw_preview_rounds_up
rule withdraw_preview_rounds_up(env e, uint256 assets) {
    mathint chi = projectedChi(e);
    require chi > 0, "nonzero effective rate";
    uint256 previewed = previewWithdraw(e, assets);
    assert previewed * chi >= assets * RAY(), "withdraw preview must round up";
}

/// @property redeem_preview_rounds_down
rule redeem_preview_rounds_down(env e, uint256 shares) {
    mathint chi = projectedChi(e);
    require chi > 0, "nonzero effective rate";
    uint256 previewed = previewRedeem(e, shares);
    assert previewed * RAY() <= shares * chi, "redeem preview must round down";
}

/// @property preview_matches_operation
rule previewDeposit_matches_deposit(env e, uint256 assets, address receiver) {
    uint256 previewed = previewDeposit(e, assets);
    uint256 shares = deposit(e, assets, receiver);
    assert shares == previewed, "deposit must return previewDeposit's value";
}

/// @property preview_matches_operation
rule previewMint_matches_mint(env e, uint256 shares, address receiver) {
    uint256 previewed = previewMint(e, shares);
    uint256 assets = mint(e, shares, receiver);
    assert assets == previewed, "mint must return previewMint's value";
}

/// @property preview_matches_operation
rule previewWithdraw_matches_withdraw(env e, uint256 assets, address receiver, address owner) {
    uint256 previewed = previewWithdraw(e, assets);
    uint256 shares = withdraw(e, assets, receiver, owner);
    assert shares == previewed, "withdraw must return previewWithdraw's value";
}

/// @property preview_matches_operation
rule previewRedeem_matches_redeem(env e, uint256 shares, address receiver, address owner) {
    uint256 previewed = previewRedeem(e, shares);
    uint256 assets = redeem(e, shares, receiver, owner);
    assert assets == previewed, "redeem must return previewRedeem's value";
}

/// @property view_drip_consistency
rule view_drip_consistency_shares(env e, uint256 assets, address receiver) {
    mathint before = convertToShares(e, assets);
    // a zero deposit triggers the same drip the state-changing operations use,
    // without changing any accounting value
    deposit(e, 0, receiver);
    mathint after = convertToShares(e, assets);
    assert after == before, "a drip must not change the projected share conversion";
}

/// @property view_drip_consistency
rule view_drip_consistency_assets(env e, uint256 shares, address receiver) {
    mathint before = convertToAssets(e, shares);
    deposit(e, 0, receiver);
    mathint after = convertToAssets(e, shares);
    assert after == before, "a drip must not change the projected asset conversion";
}

/// @property previews_match_conversions
rule previewDeposit_equals_convertToShares(env e, uint256 assets) {
    assert previewDeposit(e, assets) == convertToShares(e, assets), "previewDeposit must equal convertToShares";
}

/// @property previews_match_conversions
rule previewRedeem_equals_convertToAssets(env e, uint256 shares) {
    assert previewRedeem(e, shares) == convertToAssets(e, shares), "previewRedeem must equal convertToAssets";
}

/// @property total_assets_formula
rule total_assets_equals_convert_to_assets(env e) {
    assert totalAssets(e) == convertToAssets(e, currentContract.totalSupply), "totalAssets must equal convertToAssets(totalSupply)";
}

/// @property max_limits
rule max_deposit_is_unbounded(env e, address receiver) {
    assert maxDeposit(e, receiver) == max_uint256, "maxDeposit must be unbounded";
}

/// @property max_limits
rule max_mint_is_unbounded(env e, address receiver) {
    assert maxMint(e, receiver) == max_uint256, "maxMint must be unbounded";
}

/// @property max_limits
rule max_withdraw_is_owner_assets(env e, address owner) {
    assert maxWithdraw(e, owner) == convertToAssets(e, currentContract.balanceOf[owner]), "maxWithdraw must be the owner's asset value";
}

/// @property max_limits
rule max_redeem_is_owner_shares(env e, address owner) {
    assert maxRedeem(e, owner) == currentContract.balanceOf[owner], "maxRedeem must be the owner's share balance";
}

/// @property asset_identity
rule asset_is_dai(env e) {
    assert asset(e) == dai(e), "asset() must return the configured DAI";
}
