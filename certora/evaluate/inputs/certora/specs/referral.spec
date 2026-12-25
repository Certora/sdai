import "summaries/SavingsDai_base_summaries.spec";
import "summaries/SavingsDai_call_resolution.spec";
import "summaries/SavingsDai_external_model.spec";
import "invariants.spec";

/// @property referral_deposit_equivalence
rule referral_deposit_effects(env e, uint256 assets, address receiver, uint16 referral) {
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
    uint256 shares = deposit(e, assets, receiver, referral);
    // the same transition the non-referral deposit_effects rule proves for deposit(assets, receiver)
    assert shares == assets * RAY() / chi, "referral deposit must return the same shares as deposit";
    assert currentContract.totalSupply == supplyBefore + shares, "referral deposit must mint the same shares";
    assert currentContract.balanceOf[receiver] == receiverBefore + shares, "referral deposit must credit the same receiver";
    assert gPotPie == pieBefore + shares, "referral deposit must join the same shares";
    assert gDaiBal[caller] == callerDaiBefore - assets, "referral deposit must supply the same DAI";
    assert gDaiBal[currentContract] == vaultDaiBefore, "referral deposit must strand no DAI";
}

/// @property referral_mint_equivalence
rule referral_mint_effects(env e, uint256 shares, address receiver, uint16 referral) {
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
    uint256 assets = mint(e, shares, receiver, referral);
    // the same transition the non-referral mint_effects rule proves for mint(shares, receiver)
    assert assets == divup(shares * chi, RAY()), "referral mint must return the same assets as mint";
    assert currentContract.totalSupply == supplyBefore + shares, "referral mint must mint the same shares";
    assert currentContract.balanceOf[receiver] == receiverBefore + shares, "referral mint must credit the same receiver";
    assert gPotPie == pieBefore + shares, "referral mint must join the same shares";
    assert gDaiBal[caller] == callerDaiBefore - assets, "referral mint must supply the same DAI";
    assert gDaiBal[currentContract] == vaultDaiBefore, "referral mint must strand no DAI";
}
