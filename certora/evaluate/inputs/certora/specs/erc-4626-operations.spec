import "summaries/SavingsDai_base_summaries.spec";
import "summaries/SavingsDai_call_resolution.spec";
import "summaries/SavingsDai_external_model.spec";
import "invariants.spec";

/// @property deposit_shares_and_effects, deposit_moves_all_supplied_dai
rule deposit_effects(env e, uint256 assets, address receiver) {
    address caller = e.msg.sender;
    require caller != currentContract, "the caller is a user, not the vault itself";
    requireInvariant share_pot_conservation();
    // follows from the verified share-ledger conservation (totalSupply == sum of all balances);
    // the ghost-sum abstraction does not expose the sum's distribution, so state it explicitly
    require currentContract.balanceOf[receiver] <= currentContract.totalSupply, "design share-ledger conservation";
    uint256 supplyBefore = currentContract.totalSupply;
    uint256 receiverBefore = currentContract.balanceOf[receiver];
    mathint pieBefore = gPotPie;
    mathint callerDaiBefore = gDaiBal[caller];
    mathint vaultDaiBefore = gDaiBal[currentContract];
    mathint chi = projectedChi(e);
    uint256 shares = deposit(e, assets, receiver);
    assert shares == assets * RAY() / chi, "deposit must return floor(assets * RAY / chi)";
    assert currentContract.totalSupply == supplyBefore + shares, "totalSupply must grow by shares";
    assert currentContract.balanceOf[receiver] == receiverBefore + shares, "receiver must gain exactly shares";
    assert gPotPie == pieBefore + shares, "Pot pie must grow by shares";
    assert gDaiBal[caller] == callerDaiBefore - assets, "the caller must supply exactly assets DAI";
    assert gDaiBal[currentContract] == vaultDaiBefore, "no supplied DAI may be stranded in the vault";
}

/// @property mint_assets_and_effects, mint_moves_all_supplied_dai
rule mint_effects(env e, uint256 shares, address receiver) {
    address caller = e.msg.sender;
    require caller != currentContract, "the caller is a user, not the vault itself";
    requireInvariant share_pot_conservation();
    require currentContract.balanceOf[receiver] <= currentContract.totalSupply, "design share-ledger conservation";
    uint256 supplyBefore = currentContract.totalSupply;
    uint256 receiverBefore = currentContract.balanceOf[receiver];
    mathint pieBefore = gPotPie;
    mathint callerDaiBefore = gDaiBal[caller];
    mathint vaultDaiBefore = gDaiBal[currentContract];
    mathint chi = projectedChi(e);
    uint256 assets = mint(e, shares, receiver);
    assert assets == divup(shares * chi, RAY()), "mint must return ceil(shares * chi / RAY)";
    assert currentContract.totalSupply == supplyBefore + shares, "totalSupply must grow by shares";
    assert currentContract.balanceOf[receiver] == receiverBefore + shares, "receiver must gain exactly shares";
    assert gPotPie == pieBefore + shares, "Pot pie must grow by shares";
    assert gDaiBal[caller] == callerDaiBefore - assets, "the caller must supply exactly assets DAI";
    assert gDaiBal[currentContract] == vaultDaiBefore, "no supplied DAI may be stranded in the vault";
}

/// @property withdraw_shares_and_effects, withdraw_sends_assets_to_receiver
rule withdraw_effects(env e, uint256 assets, address receiver, address owner) {
    requireInvariant share_pot_conservation();
    uint256 supplyBefore = currentContract.totalSupply;
    uint256 ownerBefore = currentContract.balanceOf[owner];
    mathint pieBefore = gPotPie;
    mathint receiverDaiBefore = gDaiBal[receiver];
    mathint chi = projectedChi(e);
    uint256 shares = withdraw(e, assets, receiver, owner);
    assert shares == divup(assets * RAY(), chi), "withdraw must burn ceil(assets * RAY / chi) shares";
    assert currentContract.totalSupply == supplyBefore - shares, "totalSupply must fall by shares";
    assert currentContract.balanceOf[owner] == ownerBefore - shares, "owner must lose exactly shares";
    assert gPotPie == pieBefore - shares, "Pot pie must fall by shares";
    assert gDaiBal[receiver] == receiverDaiBefore + assets, "receiver must receive exactly assets DAI";
}

/// @property redeem_shares_and_effects, redeem_sends_assets_to_receiver
rule redeem_effects(env e, uint256 shares, address receiver, address owner) {
    requireInvariant share_pot_conservation();
    uint256 supplyBefore = currentContract.totalSupply;
    uint256 ownerBefore = currentContract.balanceOf[owner];
    mathint pieBefore = gPotPie;
    mathint receiverDaiBefore = gDaiBal[receiver];
    mathint chi = projectedChi(e);
    uint256 assets = redeem(e, shares, receiver, owner);
    assert assets == shares * chi / RAY(), "redeem must return floor(shares * chi / RAY)";
    assert currentContract.totalSupply == supplyBefore - shares, "totalSupply must fall by shares";
    assert currentContract.balanceOf[owner] == ownerBefore - shares, "owner must lose exactly shares";
    assert gPotPie == pieBefore - shares, "Pot pie must fall by shares";
    assert gDaiBal[receiver] == receiverDaiBefore + assets, "receiver must receive exactly assets DAI";
}

/// @property deposit_mint_invalid_receiver_reverts_atomically
rule deposit_zero_receiver_reverts(env e, uint256 assets) {
    address caller = e.msg.sender;
    uint256 supplyBefore = currentContract.totalSupply;
    mathint pieBefore = gPotPie;
    mathint callerDaiBefore = gDaiBal[caller];
    deposit@withrevert(e, assets, 0);
    assert lastReverted, "deposit to zero must revert";
    assert currentContract.totalSupply == supplyBefore, "reverted deposit must not change supply";
    assert gPotPie == pieBefore, "reverted deposit must not change Pot pie";
    assert gDaiBal[caller] == callerDaiBefore, "reverted deposit must not move DAI";
}

/// @property deposit_mint_invalid_receiver_reverts_atomically
rule deposit_self_receiver_reverts(env e, uint256 assets) {
    address caller = e.msg.sender;
    uint256 supplyBefore = currentContract.totalSupply;
    mathint pieBefore = gPotPie;
    mathint callerDaiBefore = gDaiBal[caller];
    deposit@withrevert(e, assets, currentContract);
    assert lastReverted, "deposit to the vault itself must revert";
    assert currentContract.totalSupply == supplyBefore, "reverted deposit must not change supply";
    assert gPotPie == pieBefore, "reverted deposit must not change Pot pie";
    assert gDaiBal[caller] == callerDaiBefore, "reverted deposit must not move DAI";
}

/// @property deposit_mint_invalid_receiver_reverts_atomically
rule mint_zero_receiver_reverts(env e, uint256 shares) {
    address caller = e.msg.sender;
    uint256 supplyBefore = currentContract.totalSupply;
    mathint pieBefore = gPotPie;
    mathint callerDaiBefore = gDaiBal[caller];
    mint@withrevert(e, shares, 0);
    assert lastReverted, "mint to zero must revert";
    assert currentContract.totalSupply == supplyBefore, "reverted mint must not change supply";
    assert gPotPie == pieBefore, "reverted mint must not change Pot pie";
    assert gDaiBal[caller] == callerDaiBefore, "reverted mint must not move DAI";
}

/// @property deposit_mint_invalid_receiver_reverts_atomically
rule mint_self_receiver_reverts(env e, uint256 shares) {
    address caller = e.msg.sender;
    uint256 supplyBefore = currentContract.totalSupply;
    mathint pieBefore = gPotPie;
    mathint callerDaiBefore = gDaiBal[caller];
    mint@withrevert(e, shares, currentContract);
    assert lastReverted, "mint to the vault itself must revert";
    assert currentContract.totalSupply == supplyBefore, "reverted mint must not change supply";
    assert gPotPie == pieBefore, "reverted mint must not change Pot pie";
    assert gDaiBal[caller] == callerDaiBefore, "reverted mint must not move DAI";
}

/// @property withdraw_redeem_insufficient_balance_reverts_atomically
rule withdraw_insufficient_balance_reverts(env e, uint256 assets, address receiver, address owner) {
    address caller = e.msg.sender;
    mathint chi = projectedChi(e);
    // a nonzero rate; at chi == 0 the Solidity division itself reverts, a separate case
    require chi > 0, "nonzero rate";
    mathint sharesNeeded = divup(assets * RAY(), chi);
    // the owner withdraws directly, so the balance check is the only gate
    require caller == owner, "the owner withdraws directly";
    require currentContract.balanceOf[owner] < sharesNeeded, "the property is about a real shortfall";
    uint256 ownerBefore = currentContract.balanceOf[owner];
    uint256 supplyBefore = currentContract.totalSupply;
    mathint pieBefore = gPotPie;
    mathint allowanceBefore = currentContract.allowance[owner][caller];
    mathint receiverDaiBefore = gDaiBal[receiver];
    withdraw@withrevert(e, assets, receiver, owner);
    assert lastReverted, "withdraw beyond the owner's balance must revert";
    assert currentContract.balanceOf[owner] == ownerBefore, "reverted withdraw must not burn shares";
    assert currentContract.totalSupply == supplyBefore, "reverted withdraw must not change supply";
    assert gPotPie == pieBefore, "reverted withdraw must not change Pot pie";
    assert currentContract.allowance[owner][caller] == allowanceBefore, "reverted withdraw must not consume allowance";
    assert gDaiBal[receiver] == receiverDaiBefore, "reverted withdraw must not send DAI";
}

/// @property withdraw_redeem_insufficient_balance_reverts_atomically
rule redeem_insufficient_balance_reverts(env e, uint256 shares, address receiver, address owner) {
    address caller = e.msg.sender;
    // the owner redeems directly, so the balance check is the only gate
    require caller == owner, "the owner redeems directly";
    require currentContract.balanceOf[owner] < shares, "the property is about a real shortfall";
    uint256 ownerBefore = currentContract.balanceOf[owner];
    uint256 supplyBefore = currentContract.totalSupply;
    mathint pieBefore = gPotPie;
    mathint allowanceBefore = currentContract.allowance[owner][caller];
    mathint receiverDaiBefore = gDaiBal[receiver];
    redeem@withrevert(e, shares, receiver, owner);
    assert lastReverted, "redeem beyond the owner's balance must revert";
    assert currentContract.balanceOf[owner] == ownerBefore, "reverted redeem must not burn shares";
    assert currentContract.totalSupply == supplyBefore, "reverted redeem must not change supply";
    assert gPotPie == pieBefore, "reverted redeem must not change Pot pie";
    assert currentContract.allowance[owner][caller] == allowanceBefore, "reverted redeem must not consume allowance";
    assert gDaiBal[receiver] == receiverDaiBefore, "reverted redeem must not send DAI";
}

/// @property delegated_withdraw_redeem_allowance
rule withdraw_delegated_allowance_consumed(env e, uint256 assets, address receiver, address owner) {
    requireInvariant share_pot_conservation();
    address caller = e.msg.sender;
    mathint chi = projectedChi(e);
    require chi > 0, "nonzero rate";
    mathint sharesNeeded = divup(assets * RAY(), chi);
    uint256 allowedBefore = currentContract.allowance[owner][caller];
    // premises: a delegated withdraw that the allowance and balance permit
    require caller != owner, "a delegated withdraw";
    require allowedBefore != max_uint256 && allowedBefore >= sharesNeeded, "a sufficient finite allowance";
    require currentContract.balanceOf[owner] >= sharesNeeded, "a sufficient balance";
    uint256 shares = withdraw(e, assets, receiver, owner);
    assert currentContract.allowance[owner][caller] == allowedBefore - shares, "allowance must drop by exactly the burned shares";
}

/// @property delegated_withdraw_redeem_allowance
rule withdraw_infinite_allowance_unchanged(env e, uint256 assets, address receiver, address owner) {
    requireInvariant share_pot_conservation();
    address caller = e.msg.sender;
    mathint chi = projectedChi(e);
    require chi > 0, "nonzero rate";
    mathint sharesNeeded = divup(assets * RAY(), chi);
    // premises: a delegated withdraw with an infinite allowance that succeeds
    require caller != owner, "a delegated withdraw";
    require currentContract.allowance[owner][caller] == max_uint256, "an infinite allowance";
    require currentContract.balanceOf[owner] >= sharesNeeded, "a sufficient balance";
    withdraw(e, assets, receiver, owner);
    assert currentContract.allowance[owner][caller] == max_uint256, "infinite allowance must stay infinite";
}

/// @property delegated_withdraw_redeem_allowance
rule withdraw_insufficient_allowance_reverts(env e, uint256 assets, address receiver, address owner) {
    address caller = e.msg.sender;
    mathint chi = projectedChi(e);
    require chi > 0, "nonzero rate";
    mathint sharesNeeded = divup(assets * RAY(), chi);
    uint256 allowedBefore = currentContract.allowance[owner][caller];
    // premises: a delegated withdraw with enough shares but too little allowance
    require caller != owner, "a delegated withdraw";
    require allowedBefore != max_uint256 && allowedBefore < sharesNeeded, "an insufficient finite allowance";
    require currentContract.balanceOf[owner] >= sharesNeeded, "a sufficient balance";
    uint256 ownerBefore = currentContract.balanceOf[owner];
    uint256 supplyBefore = currentContract.totalSupply;
    mathint pieBefore = gPotPie;
    mathint receiverDaiBefore = gDaiBal[receiver];
    withdraw@withrevert(e, assets, receiver, owner);
    assert lastReverted, "withdraw without enough allowance must revert";
    assert currentContract.allowance[owner][caller] == allowedBefore, "reverted withdraw must not consume allowance";
    assert currentContract.balanceOf[owner] == ownerBefore, "reverted withdraw must not burn shares";
    assert currentContract.totalSupply == supplyBefore, "reverted withdraw must not change supply";
    assert gPotPie == pieBefore, "reverted withdraw must not change Pot pie";
    assert gDaiBal[receiver] == receiverDaiBefore, "reverted withdraw must not send DAI";
}

/// @property delegated_withdraw_redeem_allowance
rule redeem_delegated_allowance_consumed(env e, uint256 shares, address receiver, address owner) {
    requireInvariant share_pot_conservation();
    address caller = e.msg.sender;
    uint256 allowedBefore = currentContract.allowance[owner][caller];
    // premises: a delegated redeem that the allowance and balance permit
    require caller != owner, "a delegated redeem";
    require allowedBefore != max_uint256 && allowedBefore >= shares, "a sufficient finite allowance";
    require currentContract.balanceOf[owner] >= shares, "a sufficient balance";
    redeem(e, shares, receiver, owner);
    assert currentContract.allowance[owner][caller] == allowedBefore - shares, "allowance must drop by exactly the burned shares";
}

/// @property delegated_withdraw_redeem_allowance
rule redeem_infinite_allowance_unchanged(env e, uint256 shares, address receiver, address owner) {
    requireInvariant share_pot_conservation();
    address caller = e.msg.sender;
    // premises: a delegated redeem with an infinite allowance that succeeds
    require caller != owner, "a delegated redeem";
    require currentContract.allowance[owner][caller] == max_uint256, "an infinite allowance";
    require currentContract.balanceOf[owner] >= shares, "a sufficient balance";
    redeem(e, shares, receiver, owner);
    assert currentContract.allowance[owner][caller] == max_uint256, "infinite allowance must stay infinite";
}

/// @property delegated_withdraw_redeem_allowance
rule redeem_insufficient_allowance_reverts(env e, uint256 shares, address receiver, address owner) {
    address caller = e.msg.sender;
    uint256 allowedBefore = currentContract.allowance[owner][caller];
    // premises: a delegated redeem with enough shares but too little allowance
    require caller != owner, "a delegated redeem";
    require allowedBefore != max_uint256 && allowedBefore < shares, "an insufficient finite allowance";
    require currentContract.balanceOf[owner] >= shares, "a sufficient balance";
    uint256 ownerBefore = currentContract.balanceOf[owner];
    uint256 supplyBefore = currentContract.totalSupply;
    mathint pieBefore = gPotPie;
    mathint receiverDaiBefore = gDaiBal[receiver];
    redeem@withrevert(e, shares, receiver, owner);
    assert lastReverted, "redeem without enough allowance must revert";
    assert currentContract.allowance[owner][caller] == allowedBefore, "reverted redeem must not consume allowance";
    assert currentContract.balanceOf[owner] == ownerBefore, "reverted redeem must not burn shares";
    assert currentContract.totalSupply == supplyBefore, "reverted redeem must not change supply";
    assert gPotPie == pieBefore, "reverted redeem must not change Pot pie";
    assert gDaiBal[receiver] == receiverDaiBefore, "reverted redeem must not send DAI";
}

/// @property operations_change_only_named_balances
rule deposit_unrelated_balance_unchanged(env e, uint256 assets, address receiver, address other) {
    require other != receiver, "a bystander account";
    uint256 otherBefore = currentContract.balanceOf[other];
    deposit(e, assets, receiver);
    assert currentContract.balanceOf[other] == otherBefore, "a deposit must not move a bystander's shares";
}

/// @property operations_change_only_named_balances
rule mint_unrelated_balance_unchanged(env e, uint256 shares, address receiver, address other) {
    require other != receiver, "a bystander account";
    uint256 otherBefore = currentContract.balanceOf[other];
    mint(e, shares, receiver);
    assert currentContract.balanceOf[other] == otherBefore, "a mint must not move a bystander's shares";
}

/// @property operations_change_only_named_balances
rule withdraw_unrelated_balance_unchanged(env e, uint256 assets, address receiver, address owner, address other) {
    require other != owner, "a bystander account";
    uint256 otherBefore = currentContract.balanceOf[other];
    withdraw(e, assets, receiver, owner);
    assert currentContract.balanceOf[other] == otherBefore, "a withdraw must not move a bystander's shares";
}

/// @property operations_change_only_named_balances
rule redeem_unrelated_balance_unchanged(env e, uint256 shares, address receiver, address owner, address other) {
    require other != owner, "a bystander account";
    uint256 otherBefore = currentContract.balanceOf[other];
    redeem(e, shares, receiver, owner);
    assert currentContract.balanceOf[other] == otherBefore, "a redeem must not move a bystander's shares";
}
