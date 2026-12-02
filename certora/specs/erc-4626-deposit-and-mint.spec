/*
 * Unit `erc-4626-deposit-and-mint`: deposit / mint (all overloads) of SavingsDai and their effects on
 * SavingsDai storage and on the modelled Maker state (maker_model.spec). Several properties of this
 * unit also speak about withdraw / redeem (same_block_operations_commute, rate_used_equals_pot_chi_at_join,
 * supply_balance_and_pie_move_together, vault_operation_locality, zero_amount_operations_neutral,
 * rounding_favours_vault_with_bounded_loss, pot_backing_covers_all_share_claims): those parts are
 * formalized here as well.
 *
 * Only SavingsDai is real code; Pot/Vat/DaiJoin/Dai are the CVL model in maker_model.spec (written from
 * dss @ fa4f663). The Maker ghost state is arbitrary at rule start; every Maker-side fact a rule needs is
 * `require`d with the dss code that makes it true (see the commentary's model ledger).
 */
import "summaries/SavingsDai_base_summaries.spec";
import "summaries/SavingsDai_call_resolution.spec";
import "maker_model.spec";
import "invariants.spec";

/* ------------------------------------------------------------------------------------------------ */
/* helpers                                                                                          */
/* ------------------------------------------------------------------------------------------------ */

// Entry kinds: 0 = deposit(assets, receiver), 1 = deposit(assets, receiver, referral),
//              2 = mint(shares, receiver),   3 (and above) = mint(shares, receiver, referral).
definition isDepositKind(uint8 kind) returns bool = kind < 2;

// Calls the entry point `kind` and returns (shares minted, assets pulled). A revert of the entry point
// propagates (CVL >= 8); call the helper with @withrevert to observe it through lastReverted.
function entryCall(env e, uint8 kind, uint256 amt, address receiver, uint16 ref) returns (uint256, uint256) {
    uint256 ret;
    if (kind == 0) {
        ret = deposit(e, amt, receiver);
    } else if (kind == 1) {
        ret = deposit(e, amt, receiver, ref);
    } else if (kind == 2) {
        ret = mint(e, amt, receiver);
    } else {
        ret = mint(e, amt, receiver, ref);
    }
    if (isDepositKind(kind)) {
        return (ret, amt);
    }
    return (amt, ret);
}

// Exit kinds: 0 = withdraw(assets, receiver, owner), otherwise redeem(shares, receiver, owner).
// Returns (shares burned, assets sent). Reverts propagate as for entryCall.
function exitCall(env e, uint8 kind, uint256 amt, address receiver, address owner) returns (uint256, uint256) {
    uint256 ret;
    if (kind == 0) {
        ret = withdraw(e, amt, receiver, owner);
    } else {
        ret = redeem(e, amt, receiver, owner);
    }
    if (kind == 0) {
        return (ret, amt);
    }
    return (amt, ret);
}

/* ------------------------------------------------------------------------------------------------ */
/* supply_balance_and_pie_move_together                                                             */
/* ------------------------------------------------------------------------------------------------ */

// A successful deposit/mint (any overload) increases totalSupply, balanceOf[receiver] and the vault's
// pie each by exactly the shares, compared in mathint, so a wrap of the unchecked additions in _mint
// would be a violation.
/// @property supply_balance_and_pie_move_together
rule entryMovesSupplyBalanceAndPieByShares(env e, uint8 kind, uint256 amt, address receiver, uint16 ref) {
    // balanceOf[receiver] <= totalSupply == pie, and Pot.join adds `shares` to pie with a checked add:
    // this is what rules out the wrap. Both invariants are owned by the `invariants` unit.
    requireInvariant totalSupplyIsSumOfBalances();
    requireInvariant totalSupplyEqualsVaultPie();

    mathint supplyBefore = currentContract.totalSupply;
    mathint balBefore = currentContract.balanceOf[receiver];
    mathint pieBefore = potPie[currentContract];
    mathint pieTotalBefore = potPieTotal;

    uint256 shares; uint256 assets;
    shares, assets = entryCall(e, kind, amt, receiver, ref);

    assert to_mathint(currentContract.totalSupply) == supplyBefore + shares, "totalSupply grows by exactly shares";
    assert to_mathint(currentContract.balanceOf[receiver]) == balBefore + shares, "receiver balance grows by exactly shares";
    assert to_mathint(potPie[currentContract]) == pieBefore + shares, "pot.pie(SavingsDai) grows by exactly shares";
    assert to_mathint(potPieTotal) == pieTotalBefore + shares, "pot.Pie grows by exactly shares (pot.join(shares))";
}

// A successful withdraw/redeem decreases totalSupply, balanceOf[owner] and the vault's pie each by
// exactly the burned shares. pot.exit(wad) is the only operation of withdraw/redeem that changes
// pie[SavingsDai] and Pot.Pie, and it subtracts exactly wad from both (pot.sol exit), so equal deltas of
// pie and Pie show that pot.exit was called with exactly the burned shares.
/// @property supply_balance_and_pie_move_together
rule exitMovesSupplyBalanceAndPieByShares(env e, uint8 kind, uint256 amt, address receiver, address owner) {
    requireInvariant totalSupplyIsSumOfBalances();
    requireInvariant totalSupplyEqualsVaultPie();

    mathint supplyBefore = currentContract.totalSupply;
    mathint balBefore = currentContract.balanceOf[owner];
    mathint pieBefore = potPie[currentContract];
    mathint pieTotalBefore = potPieTotal;

    uint256 shares; uint256 assets;
    shares, assets = exitCall(e, kind, amt, receiver, owner);

    assert to_mathint(currentContract.totalSupply) == supplyBefore - shares, "totalSupply shrinks by exactly shares";
    assert to_mathint(currentContract.balanceOf[owner]) == balBefore - shares, "owner balance shrinks by exactly shares";
    assert to_mathint(potPie[currentContract]) == pieBefore - shares, "pot.pie(SavingsDai) shrinks by exactly shares";
    assert to_mathint(potPieTotal) == pieTotalBefore - shares, "pot.exit is called with exactly the burned shares";
}

// Inductive step of totalSupply == pot.pie(SavingsDai): every SavingsDai entry point changes both by the
// same amount. With the constructor case this is invariants.spec:totalSupplyEqualsVaultPie, which states
// the "every reachable state" part. The two invariants are needed because _mint/_burn update totalSupply
// in `unchecked` blocks: from an unreachable state (totalSupply near max_uint256 while pie is small, or
// totalSupply below a holder's balance) the unchecked add/sub wraps while Pot's checked pie update does
// not (counterexample of run 1). In a reachable state totalSupply == pie and totalSupply == sum of
// balances, so Pot.join's checked `pie + shares` and the balance check in _burn exclude the wrap.
/// @property supply_balance_and_pie_move_together, pot_backing_covers_all_share_claims
rule supplyAndVaultPieChangeTogether(env e, method f, calldataarg args) {
    requireInvariant totalSupplyIsSumOfBalances();
    requireInvariant totalSupplyEqualsVaultPie();
    mathint supplyBefore = currentContract.totalSupply;
    mathint pieBefore = potPie[currentContract];

    f(e, args);

    assert currentContract.totalSupply - supplyBefore == potPie[currentContract] - pieBefore,
        "totalSupply and pot.pie(SavingsDai) change by the same amount";
}

/* ------------------------------------------------------------------------------------------------ */
/* pot_backing_covers_all_share_claims                                                              */
/* ------------------------------------------------------------------------------------------------ */

// After every SavingsDai entry point: totalSupply == pie, and the value of all shares pooled
// (totalAssets() == floor(sum of balances * effectiveChi / RAY)) is covered by pie * effectiveChi.
// The effective chi is taken at an arbitrary later time t2 (any time the claims are evaluated).
/// @property pot_backing_covers_all_share_claims
rule potBackingCoversAllShareClaims(env e, method f, calldataarg args, env e2) {
    requireInvariant totalSupplyIsSumOfBalances();
    requireInvariant totalSupplyEqualsVaultPie();

    f(e, args);

    assert currentContract.totalSupply == potPie[currentContract], "totalSupply == pot.pie(SavingsDai) after the call";

    mathint c = effectiveChiCVL(e2.block.timestamp);
    uint256 ta = totalAssets@withrevert(e2);
    bool taReverted = lastReverted;

    assert !taReverted => to_mathint(ta) == (sumOfBalances * c) / RAY(),
        "totalAssets is the pooled value of all holders' shares at effectiveChi";
    assert !taReverted => ta * RAY() <= potPie[currentContract] * c,
        "the Pot value held for the vault covers the pooled value of all shares";
    // The same bound in mathint, independent of whether totalAssets() fits uint256. Since
    // sum_u floor(b_u*c/RAY) <= floor(sum_u b_u * c/RAY), this covers the per-holder sum of the property.
    assert RAY() * ((sumOfBalances * c) / RAY()) <= potPie[currentContract] * c,
        "pie * effectiveChi >= RAY * floor(sum of balances * effectiveChi / RAY)";
}

/* ------------------------------------------------------------------------------------------------ */
/* same_block_operations_commute                                                                    */
/* ------------------------------------------------------------------------------------------------ */

// Two successful deposits/mints (any overloads) by different callers in the same block, executed in
// both orders from the same state: both orders succeed, each caller gets the same return value, and
// the final state (SavingsDai storage and every Maker ghost) is identical.
/// @property same_block_operations_commute
rule entriesCommuteInSameBlock(
    env e1, uint8 k1, uint256 amt1, address rec1, uint16 ref1,
    env e2, uint8 k2, uint256 amt2, address rec2, uint16 ref2
) {
    require e1.msg.sender != e2.msg.sender, "property premise: different callers";
    require e1.block.timestamp == e2.block.timestamp && e1.block.number == e2.block.number,
        "property premise: same block";
    // Facts about the deployed system, none of which is a premise the property excludes:
    require depsDistinct(), "deployment fact (Deploy.s.sol, Maker chainlog): pot, daiJoin, dai, vat are distinct contracts, not SavingsDai; without it the model lets e.g. pot == daiJoin share one Vat balance";
    require e1.msg.sender != currentContract && e2.msg.sender != currentContract,
        "SavingsDai never calls its own external functions (no this.f() call in SavingsDai.sol), so it is never the caller";
    require to_mathint(vatDai[currentContract]) + vatDai[currentContract.pot] + vatDai[currentContract.daiJoin]
            + (to_mathint(e1.block.timestamp) > to_mathint(potRho) ? potPieTotal * (effectiveChiCVL(e1.block.timestamp) - potChi) : 0)
            <= max_uint256,
        "Maker state: vat.sol keeps debt == sum of all dai (every dai change is mirrored in debt, incl. suck), debt is a uint256 updated with checked add, and Pot.drip's vat.suck adds Pie*(chi'-chi) to dai[pot] and to debt; so these balances plus the drip fit in uint256";

    storage init = lastStorage;

    // order A: caller 1 then caller 2, both successful (premise)
    uint256 s1A; uint256 a1A; uint256 s2A; uint256 a2A;
    s1A, a1A = entryCall(e1, k1, amt1, rec1, ref1);
    s2A, a2A = entryCall(e2, k2, amt2, rec2, ref2);
    storage afterA = lastStorage;

    // order B: caller 2 then caller 1, from the same state
    // restore the starting state (a view call `at init` switches to the saved storage; e1 is non-payable-valid since order A succeeded)
    currentContract.totalSupply(e1) at init;
    uint256 s2B; uint256 a2B; uint256 s1B; uint256 a1B;
    s2B, a2B = entryCall@withrevert(e2, k2, amt2, rec2, ref2);
    bool rev2B = lastReverted;
    s1B, a1B = entryCall@withrevert(e1, k1, amt1, rec1, ref1);
    bool rev1B = lastReverted;

    assert !rev2B && !rev1B, "the other order succeeds too";
    assert s1A == s1B && a1A == a1B, "caller 1 gets the same shares and assets in both orders";
    assert s2A == s2B && a2A == a2B, "caller 2 gets the same shares and assets in both orders";
    assert lastStorage[savingsDai] == afterA[savingsDai], "same final SavingsDai storage (balances, totalSupply, ...)";
    assert lastStorage[potPie] == afterA[potPie] && lastStorage[potPieTotal] == afterA[potPieTotal], "same final pie";
    assert lastStorage[potChi] == afterA[potChi] && lastStorage[potRho] == afterA[potRho], "same final Pot rate";
    assert lastStorage[vatDai] == afterA[vatDai], "same final Vat DAI balances";
    assert lastStorage[daiBal] == afterA[daiBal] && lastStorage[daiAllow] == afterA[daiAllow]
        && lastStorage[daiSupply] == afterA[daiSupply], "same final DAI balances, allowances and supply";
}

// Two successful withdraws/redeems for different owners by different callers in the same block.
/// @property same_block_operations_commute
rule exitsCommuteInSameBlock(
    env e1, uint8 k1, uint256 amt1, address rec1, address own1,
    env e2, uint8 k2, uint256 amt2, address rec2, address own2
) {
    require e1.msg.sender != e2.msg.sender, "property premise: different callers";
    require own1 != own2, "property premise: different owners";
    require e1.block.timestamp == e2.block.timestamp && e1.block.number == e2.block.number,
        "property premise: same block";
    // Facts about the deployed system, none of which is a premise the property excludes:
    require depsDistinct(), "deployment fact (Deploy.s.sol, Maker chainlog): pot, daiJoin, dai, vat are distinct contracts, not SavingsDai; without it the model lets e.g. pot == daiJoin share one Vat balance";
    require e1.msg.sender != currentContract && e2.msg.sender != currentContract,
        "SavingsDai never calls its own external functions (no this.f() call in SavingsDai.sol), so it is never the caller";
    require to_mathint(vatDai[currentContract]) + vatDai[currentContract.pot] + vatDai[currentContract.daiJoin]
            + (to_mathint(e1.block.timestamp) > to_mathint(potRho) ? potPieTotal * (effectiveChiCVL(e1.block.timestamp) - potChi) : 0)
            <= max_uint256,
        "Maker state: vat.sol keeps debt == sum of all dai (every dai change is mirrored in debt, incl. suck), debt is a uint256 updated with checked add, and Pot.drip's vat.suck adds Pie*(chi'-chi) to dai[pot] and to debt; so these balances plus the drip fit in uint256";

    storage init = lastStorage;

    uint256 s1A; uint256 a1A; uint256 s2A; uint256 a2A;
    s1A, a1A = exitCall(e1, k1, amt1, rec1, own1);
    s2A, a2A = exitCall(e2, k2, amt2, rec2, own2);
    storage afterA = lastStorage;

    // restore the starting state (a view call `at init` switches to the saved storage; e1 is non-payable-valid since order A succeeded)
    currentContract.totalSupply(e1) at init;
    uint256 s2B; uint256 a2B; uint256 s1B; uint256 a1B;
    s2B, a2B = exitCall@withrevert(e2, k2, amt2, rec2, own2);
    bool rev2B = lastReverted;
    s1B, a1B = exitCall@withrevert(e1, k1, amt1, rec1, own1);
    bool rev1B = lastReverted;

    assert !rev2B && !rev1B, "the other order succeeds too";
    assert s1A == s1B && a1A == a1B, "caller 1 gets the same shares and assets in both orders";
    assert s2A == s2B && a2A == a2B, "caller 2 gets the same shares and assets in both orders";
    assert lastStorage[savingsDai] == afterA[savingsDai], "same final SavingsDai storage (balances, allowances, totalSupply)";
    assert lastStorage[potPie] == afterA[potPie] && lastStorage[potPieTotal] == afterA[potPieTotal], "same final pie";
    assert lastStorage[potChi] == afterA[potChi] && lastStorage[potRho] == afterA[potRho], "same final Pot rate";
    assert lastStorage[vatDai] == afterA[vatDai], "same final Vat DAI balances";
    assert lastStorage[daiBal] == afterA[daiBal] && lastStorage[daiAllow] == afterA[daiAllow]
        && lastStorage[daiSupply] == afterA[daiSupply], "same final DAI balances, allowances and supply";
}

/* ------------------------------------------------------------------------------------------------ */
/* rate_used_equals_pot_chi_at_join                                                                 */
/* ------------------------------------------------------------------------------------------------ */

// The chi the vault computes with is pot.chi() when pot.join runs: nothing after the drip/read changes
// potChi (join, exit, Vat/DaiJoin/Dai moves do not), so pot.chi() at join == pot.chi() after the call.
// The vault's result is the formula at that chi, and the Vat DAI the Pot debits from the vault at join
// is shares * that chi (vatDai[vault] changes by assets*RAY from DaiJoin minus shares*chi to the Pot).
/// @property rate_used_equals_pot_chi_at_join
rule entryRateIsPotChiAtJoin(env e, uint8 kind, uint256 amt, address receiver, uint16 ref) {
    require depsDistinct(), "deployment fact (Deploy.s.sol, Maker chainlog): pot, daiJoin, dai, vat are distinct contracts, not SavingsDai; needed to read the vault's Vat DAI delta";

    mathint rhoBefore = potRho;
    mathint vatVaultBefore = vatDai[currentContract];

    uint256 shares; uint256 assets;
    shares, assets = entryCall(e, kind, amt, receiver, ref);

    mathint chiAtJoin = potChi;
    assert rhoBefore < to_mathint(e.block.timestamp) => to_mathint(potRho) == to_mathint(e.block.timestamp), "after a drip rho == now";
    assert to_mathint(potRho) == to_mathint(e.block.timestamp), "pot.join ran with rho == now";
    assert isDepositKind(kind) => to_mathint(shares) == (assets * RAY()) / chiAtJoin, "deposit computed shares at pot.chi()";
    assert !isDepositKind(kind) => to_mathint(assets) == (shares * chiAtJoin + RAY() - 1) / RAY(), "mint computed assets at pot.chi()";
    assert to_mathint(vatDai[currentContract]) == vatVaultBefore + assets * RAY() - shares * chiAtJoin,
        "the Pot debited shares * pot.chi() from the vault at join";
}

// Same for withdraw/redeem at pot.exit.
/// @property rate_used_equals_pot_chi_at_join
rule exitRateIsPotChiAtExit(env e, uint8 kind, uint256 amt, address receiver, address owner) {
    require potChi > 0, "Maker state: pot.sol sets chi = ONE in its constructor and drip only replaces chi by tmp after _sub(tmp, chi) succeeds, so chi >= ONE > 0 in every reachable Pot state";
    require depsDistinct(), "deployment fact (Deploy.s.sol, Maker chainlog): pot, daiJoin, dai, vat are distinct contracts, not SavingsDai; needed to read the vault's Vat DAI delta";

    mathint rhoBefore = potRho;
    mathint vatVaultBefore = vatDai[currentContract];

    uint256 shares; uint256 assets;
    shares, assets = exitCall(e, kind, amt, receiver, owner);

    mathint chiAtExit = potChi;
    assert rhoBefore < to_mathint(e.block.timestamp) => to_mathint(potRho) == to_mathint(e.block.timestamp), "after a drip rho == now";
    assert kind == 0 => to_mathint(shares) == (assets * RAY() + chiAtExit - 1) / chiAtExit, "withdraw computed shares at pot.chi()";
    assert kind != 0 => to_mathint(assets) == (shares * chiAtExit) / RAY(), "redeem computed assets at pot.chi()";
    assert to_mathint(vatDai[currentContract]) == vatVaultBefore + shares * chiAtExit - assets * RAY(),
        "the Pot credited shares * pot.chi() to the vault at exit";
}

/* ------------------------------------------------------------------------------------------------ */
/* zero_share_deposit_does_not_corrupt_accounting                                                   */
/* ------------------------------------------------------------------------------------------------ */

// A successful deposit with assets * RAY < chi: mints zero shares, pulls the assets, keeps
// totalSupply == pie, leaves the value as the vault's Vat DAI, and changes no holder's balance or
// redeemable value (convertToAssets of its balance) nor totalAssets.
/// @property zero_share_deposit_does_not_corrupt_accounting
rule zeroShareDepositKeepsAccounting(env e, uint8 kind, uint256 assets, address receiver, uint16 ref, address holder) {
    require isDepositKind(kind), "the property is about deposit (both overloads)";
    require depsDistinct(), "deployment fact (Deploy.s.sol, Maker chainlog): pot, daiJoin, dai, vat are distinct contracts, not SavingsDai; needed to read the vault's Vat DAI delta";
    requireInvariant totalSupplyEqualsVaultPie();

    require assets * RAY() < effectiveChiCVL(e.block.timestamp), "property premise: assets*RAY < chi";

    mathint supplyBefore = currentContract.totalSupply;
    mathint holderBalBefore = currentContract.balanceOf[holder];
    mathint daiSenderBefore = daiBal[e.msg.sender];
    mathint vatVaultBefore = vatDai[currentContract];
    uint256 valueBefore = convertToAssets@withrevert(e, currentContract.balanceOf[holder]);
    bool valueRevBefore = lastReverted;
    uint256 taBefore = totalAssets@withrevert(e);
    bool taRevBefore = lastReverted;

    uint256 shares; uint256 pulled;
    shares, pulled = entryCall(e, kind, assets, receiver, ref);

    assert shares == 0, "zero shares minted";
    assert to_mathint(daiBal[e.msg.sender]) == daiSenderBefore - assets, "the assets are pulled from the caller";
    assert currentContract.totalSupply == potPie[currentContract], "totalSupply == pie kept";
    assert to_mathint(currentContract.totalSupply) == supplyBefore, "no shares created";
    assert to_mathint(vatDai[currentContract]) == vatVaultBefore + assets * RAY(), "the value stays as the vault's Vat DAI dust";
    assert to_mathint(currentContract.balanceOf[holder]) == holderBalBefore, "no holder balance changes";

    uint256 valueAfter = convertToAssets@withrevert(e, currentContract.balanceOf[holder]);
    bool valueRevAfter = lastReverted;
    uint256 taAfter = totalAssets@withrevert(e);
    bool taRevAfter = lastReverted;
    assert valueRevBefore == valueRevAfter && (!valueRevAfter => valueAfter == valueBefore),
        "no holder's redeemable value increases";
    assert taRevBefore == taRevAfter && (!taRevAfter => taAfter == taBefore), "totalAssets unchanged";
}

// No code path assumes positive assets imply positive shares: a deposit of a positive amount that
// mints zero shares can succeed (and see depositSucceedsUnderPremises, which has no shares > 0 premise).
/// @property zero_share_deposit_does_not_corrupt_accounting
rule zeroShareDepositCanSucceed(env e, uint8 kind, uint256 assets, address receiver, uint16 ref) {
    require isDepositKind(kind), "the property is about deposit (both overloads)";
    uint256 shares; uint256 pulled;
    shares, pulled = entryCall(e, kind, assets, receiver, ref);
    satisfy assets > 0 && shares == 0;
}

/* ------------------------------------------------------------------------------------------------ */
/* payer_is_msg_sender                                                                              */
/* ------------------------------------------------------------------------------------------------ */

// deposit/mint pull DAI only from msg.sender: no other address's DAI balance or DAI allowances change
// (including the receiver's and any address that approved SavingsDai), and msg.sender pays exactly
// the assets.
/// @property payer_is_msg_sender
rule payerIsMsgSender(env e, uint8 kind, uint256 amt, address receiver, uint16 ref, address other, address spender) {
    // The burn by DaiJoin.join consumes SavingsDai's DAI allowance to DaiJoin unless it is max.
    requireInvariant vaultDaiAllowanceToDaiJoinIsMax();
    require other != e.msg.sender, "the property is about every address other than msg.sender";

    mathint otherBalBefore = daiBal[other];
    mathint otherAllowBefore = daiAllow[other][spender];
    mathint senderBalBefore = daiBal[e.msg.sender];

    uint256 shares; uint256 assets;
    shares, assets = entryCall(e, kind, amt, receiver, ref);

    assert to_mathint(daiBal[other]) == otherBalBefore, "no DAI pulled from (or left at) any other address";
    assert to_mathint(daiAllow[other][spender]) == otherAllowBefore, "no other address's DAI allowance is used";
    assert to_mathint(daiBal[e.msg.sender]) == senderBalBefore - assets, "msg.sender pays exactly the assets";
}

/* ------------------------------------------------------------------------------------------------ */
/* vault_operation_locality                                                                         */
/* ------------------------------------------------------------------------------------------------ */

/// @property vault_operation_locality
rule entryChangesOnlyReceiverBalanceAndSupply(env e, uint8 kind, uint256 amt, address receiver, uint16 ref,
                                              address u, address a, address b, address n) {
    mathint balBefore = currentContract.balanceOf[u];
    mathint allowBefore = currentContract.allowance[a][b];
    mathint nonceBefore = currentContract.nonces[n];

    uint256 shares; uint256 assets;
    shares, assets = entryCall(e, kind, amt, receiver, ref);

    assert u != receiver => to_mathint(currentContract.balanceOf[u]) == balBefore, "only the receiver's balance changes";
    assert to_mathint(currentContract.allowance[a][b]) == allowBefore, "no allowance changes";
    assert to_mathint(currentContract.nonces[n]) == nonceBefore, "no nonce changes";
}

/// @property vault_operation_locality
rule exitChangesOnlyOwnerBalanceSupplyAndAllowance(env e, uint8 kind, uint256 amt, address receiver, address owner,
                                                   address u, address a, address b, address n) {
    mathint balBefore = currentContract.balanceOf[u];
    mathint allowBefore = currentContract.allowance[a][b];
    mathint nonceBefore = currentContract.nonces[n];

    uint256 shares; uint256 assets;
    shares, assets = exitCall(e, kind, amt, receiver, owner);

    assert u != owner => to_mathint(currentContract.balanceOf[u]) == balBefore,
        "only the owner's balance changes (not the receiver's)";
    assert !(a == owner && b == e.msg.sender && owner != e.msg.sender) => to_mathint(currentContract.allowance[a][b]) == allowBefore,
        "only allowance[owner][msg.sender] may change, and only when delegated";
    assert to_mathint(currentContract.nonces[n]) == nonceBefore, "no nonce changes";
}

/* ------------------------------------------------------------------------------------------------ */
/* entry_invalid_receiver_reverts_atomically                                                        */
/* ------------------------------------------------------------------------------------------------ */

/// @property entry_invalid_receiver_reverts_atomically
rule entryInvalidReceiverRevertsAtomically(env e, uint8 kind, uint256 amt, address receiver, uint16 ref,
                                           address u, address a, address b) {
    require receiver == 0 || receiver == currentContract, "property premise: invalid receiver";

    storage init = lastStorage;
    mathint supplyBefore = currentContract.totalSupply;
    mathint balBefore = currentContract.balanceOf[u];
    mathint allowBefore = currentContract.allowance[a][b];
    mathint nonceBefore = currentContract.nonces[u];
    mathint pieBefore = potPie[currentContract];
    mathint vatBefore = vatDai[currentContract];
    mathint callerDaiBefore = daiBal[e.msg.sender];

    uint256 shares; uint256 assets;
    shares, assets = entryCall@withrevert(e, kind, amt, receiver, ref);
    bool reverted = lastReverted;

    assert reverted, "deposit/mint to address(0) or SavingsDai reverts";
    // The substantive check is `assert reverted`. The "unchanged" asserts below hold by CVL/EVM revert
    // semantics once it holds (storage and ghosts are restored on revert); they restate the property's
    // "atomically / nothing changes" wording and are kept for that reason only.
    assert to_mathint(currentContract.totalSupply) == supplyBefore
        && to_mathint(currentContract.balanceOf[u]) == balBefore
        && to_mathint(currentContract.allowance[a][b]) == allowBefore
        && to_mathint(currentContract.nonces[u]) == nonceBefore, "SavingsDai state unchanged";
    assert to_mathint(potPie[currentContract]) == pieBefore && to_mathint(vatDai[currentContract]) == vatBefore
        && to_mathint(daiBal[e.msg.sender]) == callerDaiBefore, "pie, vat.dai(SavingsDai) and caller DAI unchanged";
    assert lastStorage == init, "no state at all changed";
}

/* ------------------------------------------------------------------------------------------------ */
/* referral_overloads_equivalent                                                                    */
/* ------------------------------------------------------------------------------------------------ */

/// @property referral_overloads_equivalent
rule referralDepositEquivalent(env e, uint256 assets, address receiver, uint16 referral) {
    storage init = lastStorage;

    uint256 sRef = deposit@withrevert(e, assets, receiver, referral);
    bool revRef = lastReverted;
    storage afterRef = lastStorage;

    uint256 sPlain = deposit@withrevert(e, assets, receiver) at init;
    bool revPlain = lastReverted;

    assert revRef <=> revPlain, "same revert behaviour";
    assert !revRef => sRef == sPlain, "same return value";
    assert lastStorage[savingsDai] == afterRef[savingsDai], "same SavingsDai storage changes";
    assert lastStorage[potPie] == afterRef[potPie] && lastStorage[potPieTotal] == afterRef[potPieTotal]
        && lastStorage[potChi] == afterRef[potChi] && lastStorage[potRho] == afterRef[potRho]
        && lastStorage[potDsr] == afterRef[potDsr], "same Pot changes";
    assert lastStorage[vatDai] == afterRef[vatDai] && lastStorage[vatCan] == afterRef[vatCan], "same Vat changes";
    assert lastStorage[daiBal] == afterRef[daiBal] && lastStorage[daiAllow] == afterRef[daiAllow]
        && lastStorage[daiSupply] == afterRef[daiSupply], "same Dai changes";
    assert lastStorage[daiJoinLive] == afterRef[daiJoinLive], "same DaiJoin changes";
}

/// @property referral_overloads_equivalent
rule referralMintEquivalent(env e, uint256 shares, address receiver, uint16 referral) {
    storage init = lastStorage;

    uint256 aRef = mint@withrevert(e, shares, receiver, referral);
    bool revRef = lastReverted;
    storage afterRef = lastStorage;

    uint256 aPlain = mint@withrevert(e, shares, receiver) at init;
    bool revPlain = lastReverted;

    assert revRef <=> revPlain, "same revert behaviour";
    assert !revRef => aRef == aPlain, "same return value";
    assert lastStorage[savingsDai] == afterRef[savingsDai], "same SavingsDai storage changes";
    assert lastStorage[potPie] == afterRef[potPie] && lastStorage[potPieTotal] == afterRef[potPieTotal]
        && lastStorage[potChi] == afterRef[potChi] && lastStorage[potRho] == afterRef[potRho]
        && lastStorage[potDsr] == afterRef[potDsr], "same Pot changes";
    assert lastStorage[vatDai] == afterRef[vatDai] && lastStorage[vatCan] == afterRef[vatCan], "same Vat changes";
    assert lastStorage[daiBal] == afterRef[daiBal] && lastStorage[daiAllow] == afterRef[daiAllow]
        && lastStorage[daiSupply] == afterRef[daiSupply], "same Dai changes";
    assert lastStorage[daiJoinLive] == afterRef[daiJoinLive], "same DaiJoin changes";
}

/* ------------------------------------------------------------------------------------------------ */
/* deposit_liveness                                                                                 */
/* ------------------------------------------------------------------------------------------------ */

// deposit/mint (all overloads) succeed under exactly the premises the property names. Each premise is
// spelled out below; "the Maker contracts are live" is spelled out from the dss code paths that
// deposit/mint reach (Pot.drip, Pot.join, Vat.move, Vat.suck, DaiJoin.join, Dai.transferFrom, Dai.burn).
//
// Real failure conditions on the drip path (now > rho) that maker_model.spec does NOT represent, so they
// cannot appear as a revert here; each is excluded by a premise of the property instead of a require:
//   - Vat.suck is `auth` (vat.sol l.230; Pot.drip calls it even when rad == 0): needs wards[pot] == 1 in
//     the Vat. In the deployed MCD the Pot is a ward of the Vat. Covered by "the Maker contracts are live"
//     (model assumption A2).
//   - Vat.suck's checked adds of sin[vow], vice and debt (vat.sol l.231, 233, 234): covered by "the
//     arithmetic does not overflow" (model assumption A2; only the dai[pot] add is modelled, and its
//     overflow is required away below).
//   - Pot._rpow's internal overflow reverts (pot.sol rpow assembly; dropped by A1, rpowG is total): covered
//     by "the arithmetic does not overflow".
// No other real check on these paths is dropped (Pot `live` is only read in cage/file, not in
// drip/join/exit).
/// @property deposit_liveness
rule depositSucceedsUnderPremises(env e, uint8 kind, uint256 amt, address receiver, uint16 ref) {
    address vault = currentContract;
    address pot = currentContract.pot;
    address join = currentContract.daiJoin;
    address sender = e.msg.sender;
    mathint t = e.block.timestamp;

    // SavingsDai's own standing set-up, proven as invariants by the `invariants` unit.
    requireInvariant vaultDaiAllowanceToDaiJoinIsMax();
    requireInvariant vaultVatAuthorisationsPersist();

    // --- premise: the receiver is valid ---
    require receiver != 0 && receiver != vault, "property premise: valid receiver";
    // deposit/mint are non-payable: a call carrying ETH is not a deposit call at all.
    require e.msg.value == 0, "deposit/mint are non-payable Solidity functions";

    // --- premise: chi > 0 (the chi the operation uses, i.e. effectiveChi(now)) ---
    mathint chi = effectiveChiCVL(e.block.timestamp);
    require chi > 0, "property premise: chi > 0";

    // --- premise: the Maker contracts are live (dss @ fa4f663) ---
    require depsDistinct(), "Maker live: Deploy.s.sol wires distinct chainlog contracts MCD_POT, MCD_JOIN_DAI, MCD_VAT, MCD_DAI";
    require to_mathint(potRho) <= t, "Maker live: pot.sol sets rho = now in its constructor and in drip, and time does not go back, so rho <= now (else Pot.drip and Pot.join revert)";
    require t > to_mathint(potRho) => rpowG(potDsr, require_uint256(t - potRho)) * potChi / RAY() >= to_mathint(potChi),
        "Maker live: Pot.drip's _sub(tmp, chi) succeeds (dsr >= ONE as set by governance; pot.sol constructor sets dsr = ONE)";
    require to_mathint(vatDai[join]) >= daiSupply * RAY(), "Maker live: join.sol DaiJoin is the only DAI minter (A3) and moves RAY*wad Vat DAI to itself before minting wad, so it holds Vat DAI for all ERC-20 DAI";
    require sender != vault => to_mathint(daiSupply) >= daiBal[sender] + daiBal[vault], "Maker live: dai.sol totalSupply is the sum of all balances";
    require to_mathint(daiSupply) >= to_mathint(daiBal[sender]), "Maker live: dai.sol totalSupply is the sum of all balances";

    // --- the computed amounts ---
    mathint shares = isDepositKind(kind) ? (amt * RAY()) / chi : to_mathint(amt);
    mathint assets = isDepositKind(kind) ? to_mathint(amt) : (amt * chi + RAY() - 1) / RAY();

    // --- premise: msg.sender has sufficient DAI balance and allowance for the computed assets ---
    require to_mathint(daiBal[sender]) >= assets, "property premise: sufficient DAI balance";
    require sender == vault || to_mathint(daiAllow[sender][vault]) >= assets, "property premise: sufficient DAI allowance";

    // --- premise: the arithmetic does not overflow (SavingsDai's checked math and dss's checked math) ---
    require chi <= max_uint256, "no overflow: effectiveChi (drip's rmul(rpow, chi)) fits uint256";
    require t > to_mathint(potRho) => rpowG(potDsr, require_uint256(t - potRho)) * potChi <= max_uint256, "no overflow: Pot.drip _mul(rpow, chi)";
    require t > to_mathint(potRho) => potPieTotal * (chi - potChi) + vatDai[pot] <= max_uint256, "no overflow: Pot.drip _mul(Pie, chi_) and Vat.suck dai[pot] add";
    require amt * RAY() <= max_uint256 && amt * chi <= max_uint256, "no overflow: SavingsDai assets*RAY / shares*chi";
    require assets * RAY() <= max_uint256, "no overflow: DaiJoin.join mul(ONE, wad)";
    require vatDai[vault] + assets * RAY() <= max_uint256, "no overflow: Vat.move dai[vault] add";
    require potPie[vault] + shares <= max_uint256 && potPieTotal + shares <= max_uint256, "no overflow: Pot.join pie/Pie adds";
    require shares * chi <= max_uint256 && vatDai[pot] + shares * chi + (t > to_mathint(potRho) ? potPieTotal * (chi - potChi) : 0) <= max_uint256,
        "no overflow: Pot.join mul(chi, wad) and Vat.move dai[pot] add";

    uint256 s; uint256 a;
    s, a = entryCall@withrevert(e, kind, amt, receiver, ref);

    assert !lastReverted, "deposit/mint succeed under the premises";
}

/* ------------------------------------------------------------------------------------------------ */
/* zero_amount_operations_neutral                                                                   */
/* ------------------------------------------------------------------------------------------------ */

/// @property zero_amount_operations_neutral
rule zeroAmountEntryIsNeutral(env e, uint8 kind, address receiver, uint16 ref, address u) {
    require depsDistinct(), "deployment fact (Deploy.s.sol, Maker chainlog): pot, daiJoin, dai, vat are distinct contracts, not SavingsDai; separates the Pot's Vat DAI from the others'";
    storage init = lastStorage;
    mathint vatBefore = vatDai[u];

    uint256 shares; uint256 assets;
    shares, assets = entryCall(e, kind, 0, receiver, ref);

    assert shares == 0 && assets == 0, "zero shares minted, zero DAI pulled";
    assert lastStorage[savingsDai] == init[savingsDai], "totalSupply, balances, allowances, nonces unchanged";
    assert lastStorage[daiBal] == init[daiBal] && lastStorage[daiAllow] == init[daiAllow]
        && lastStorage[daiSupply] == init[daiSupply], "no DAI moved, no DAI allowance consumed";
    assert lastStorage[potPie] == init[potPie] && lastStorage[potPieTotal] == init[potPieTotal], "pie unchanged";
    assert u != currentContract.pot => to_mathint(vatDai[u]) == vatBefore, "only the Pot rate refresh (drip) touches Vat DAI";
}

/// @property zero_amount_operations_neutral
rule zeroAmountExitIsNeutral(env e, uint8 kind, address receiver, address owner, address u) {
    require depsDistinct(), "deployment fact (Deploy.s.sol, Maker chainlog): pot, daiJoin, dai, vat are distinct contracts, not SavingsDai; separates the Pot's Vat DAI from the others'";
    storage init = lastStorage;
    mathint vatBefore = vatDai[u];

    uint256 shares; uint256 assets;
    shares, assets = exitCall(e, kind, 0, receiver, owner);

    assert shares == 0 && assets == 0, "nothing burned, nothing sent";
    assert lastStorage[savingsDai] == init[savingsDai], "totalSupply, balances, allowances, nonces unchanged";
    assert lastStorage[daiBal] == init[daiBal] && lastStorage[daiAllow] == init[daiAllow]
        && lastStorage[daiSupply] == init[daiSupply], "no DAI sent";
    assert lastStorage[potPie] == init[potPie] && lastStorage[potPieTotal] == init[potPieTotal], "pie unchanged";
    assert u != currentContract.pot => to_mathint(vatDai[u]) == vatBefore, "only the Pot rate refresh (drip) touches Vat DAI";
}

/* ------------------------------------------------------------------------------------------------ */
/* entry_rounding_loss_bounded, rounding_favours_vault_with_bounded_loss                            */
/* ------------------------------------------------------------------------------------------------ */

// chi = the chi the operation used = pot.chi() after the call; it is asserted to be effectiveChi(now).
/// @property entry_rounding_loss_bounded, rounding_favours_vault_with_bounded_loss
rule depositRoundingBounded(env e, uint8 kind, uint256 assets, address receiver, uint16 ref) {
    require isDepositKind(kind), "this rule is about deposit (both overloads); mint is mintRoundingBounded";
    mathint effChi = effectiveChiCVL(e.block.timestamp);

    uint256 shares; uint256 pulled;
    shares, pulled = entryCall(e, kind, assets, receiver, ref);
    mathint chi = potChi;

    assert chi == effChi, "the rate used is the current effectiveChi";
    assert shares * chi <= assets * RAY(), "deposit rounds in the vault's favour";
    assert assets * RAY() - shares * chi < chi, "depositor loses less than one share's value";
    assert RAY() * (assets - (shares * chi) / RAY()) < chi + RAY(), "a - floor(s*chi/RAY) < chi/RAY + 1";
    assert shares == 0 => assets * RAY() < chi, "zero shares only for assets*RAY < chi";
}

/// @property entry_rounding_loss_bounded, rounding_favours_vault_with_bounded_loss
rule mintRoundingBounded(env e, uint8 kind, uint256 shares, address receiver, uint16 ref) {
    require !isDepositKind(kind), "this rule is about mint (both overloads); deposit is depositRoundingBounded";
    mathint effChi = effectiveChiCVL(e.block.timestamp);

    uint256 minted; uint256 assets;
    minted, assets = entryCall(e, kind, shares, receiver, ref);
    mathint chi = potChi;

    assert chi == effChi, "the rate used is the current effectiveChi";
    assert assets * RAY() >= shares * chi, "mint rounds in the vault's favour";
    assert assets * RAY() - shares * chi < RAY(), "minter overpays by less than 1 wei";
}

/// @property rounding_favours_vault_with_bounded_loss
rule redeemRoundingBounded(env e, uint256 shares, address receiver, address owner) {
    mathint effChi = effectiveChiCVL(e.block.timestamp);

    uint256 assets = redeem(e, shares, receiver, owner);
    mathint chi = potChi;

    assert chi == effChi, "the rate used is the current effectiveChi";
    assert assets * RAY() <= shares * chi, "redeem rounds in the vault's favour";
    assert shares * chi - assets * RAY() < RAY(), "redeemer loses less than 1 wei";
    assert assets == 0 => shares * chi < RAY(), "zero assets only for shares*chi < RAY";
}

/// @property rounding_favours_vault_with_bounded_loss
rule withdrawRoundingBounded(env e, uint256 assets, address receiver, address owner) {
    // SavingsDai._divup(x, 0) returns 0 (assembly div by zero), so with chi == 0 withdraw "succeeds" with
    // 0 shares and the bound in chi is meaningless (counterexample of run 1). chi == 0 is not a Pot state:
    require potChi > 0, "Maker state: pot.sol sets chi = ONE in its constructor and drip only replaces chi by tmp after _sub(tmp, chi) succeeds, so chi >= ONE > 0 in every reachable Pot state";
    mathint effChi = effectiveChiCVL(e.block.timestamp);

    uint256 shares = withdraw(e, assets, receiver, owner);
    mathint chi = potChi;

    assert chi == effChi, "the rate used is the current effectiveChi";
    assert shares * chi >= assets * RAY(), "withdraw rounds in the vault's favour";
    assert shares * chi - assets * RAY() < chi, "withdrawer overpays by less than one share";
}
