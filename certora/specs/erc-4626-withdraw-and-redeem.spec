/*
 * Unit: erc-4626-withdraw-and-redeem
 * Contract: src/SavingsDai.sol:SavingsDai (withdraw, redeem and their effects on SavingsDai storage and on
 * the modelled Maker state).
 *
 * Maker's Pot, Vat, DaiJoin and Dai are the CVL model in maker_model.spec (written from dss @ fa4f6630).
 * Every Maker-side fact a rule relies on is `require`d with a reason that names the dss code making it
 * true; see the model ledger in certora/properties/erc-4626-withdraw-and-redeem.commentary.md.
 */
import "summaries/SavingsDai_base_summaries.spec";
import "summaries/SavingsDai_call_resolution.spec";
import "maker_model.spec";
import "invariants.spec";

methods {
    function balanceOf(address) external returns (uint256) envfree;
    function totalSupply() external returns (uint256) envfree;
    function allowance(address, address) external returns (uint256) envfree;
    function maxRedeem(address) external returns (uint256) envfree;
}

/* ------------------------------------------------------------------------------------------------
 * Observing the moment of the external calls (burn_settled_before_external_calls)
 *
 * _burn makes exactly two state-changing external calls: pot.exit(shares) and daiJoin.exit(receiver,
 * assets). The CALL hook below fires on the CALL opcode SavingsDai executes for each of them (hooks are
 * instrumented on every matching instruction of the bytecode, independent of how the call is then
 * summarized), and records what an outside party reading SavingsDai at that moment would see.
 * Selectors: exit(uint256) = 0x7f8661a1, exit(address,uint256) = 0xef693bed (cast sig).
 * The rule fixes the owner / spender it is interested in through ownerG / spenderG.
 * ------------------------------------------------------------------------------------------------ */
ghost address ownerG;
ghost address spenderG;

ghost mathint potExitCalls;
ghost mathint balAtPotExit;
ghost mathint supplyAtPotExit;
ghost mathint allowAtPotExit;
ghost mathint maxRedeemAtPotExit;

ghost mathint joinExitCalls;
ghost mathint balAtJoinExit;
ghost mathint supplyAtJoinExit;
ghost mathint allowAtJoinExit;
ghost mathint maxRedeemAtJoinExit;
ghost mathint pieAtJoinExit;

definition POT_EXIT_SELECTOR() returns uint32 = 0x7f8661a1;
definition DAIJOIN_EXIT_SELECTOR() returns uint32 = 0xef693bed;

hook CALL(uint g, address addr, uint value, uint argsOffset, uint argsLength, uint retOffset, uint retLength) uint rc {
    if (executingContract == currentContract && addr == currentContract.pot && selector == POT_EXIT_SELECTOR()) {
        potExitCalls = potExitCalls + 1;
        balAtPotExit = currentContract.balanceOf[ownerG];
        supplyAtPotExit = currentContract.totalSupply;
        allowAtPotExit = currentContract.allowance[ownerG][spenderG];
        maxRedeemAtPotExit = maxRedeem(ownerG);
    }
    if (executingContract == currentContract && addr == currentContract.daiJoin && selector == DAIJOIN_EXIT_SELECTOR()) {
        joinExitCalls = joinExitCalls + 1;
        balAtJoinExit = currentContract.balanceOf[ownerG];
        supplyAtJoinExit = currentContract.totalSupply;
        allowAtJoinExit = currentContract.allowance[ownerG][spenderG];
        maxRedeemAtJoinExit = maxRedeem(ownerG);
        // pot.exit has returned by the time daiJoin.exit is called (and daiJoin.exit never touches pie).
        pieAtJoinExit = potPie[currentContract];
    }
}

/* ------------------------------------------------------------------------------------------------
 * Maker-side facts needed for an exit to SUCCEED (liveness rules only).
 * Each is an invariant of the real dss contracts (dss @ fa4f6630, certora/.external-src/dss) or of
 * SavingsDai's own proven structure, as stated in each reason. DaiJoin's `live` flag is NOT fixed here:
 * each rule states its own assumption about it.
 * ------------------------------------------------------------------------------------------------ */
function requireExitLivenessFacts(env e, address owner, address receiver) {
    require depsDistinct(),
        "deployment fact (Deploy.s.sol, Maker chainlog): pot, daiJoin, dai, vat are four distinct deployed contracts, none SavingsDai or 0; NOT checked by the constructor";
    requireInvariant totalSupplyIsSumOfBalances();
    requireInvariant totalSupplyEqualsVaultPie();
    requireInvariant vaultVatAuthorisationsPersist();
    require e.msg.value == 0,
        "withdraw/redeem are non-payable: a call carrying ETH is not an exit attempt";
    require to_mathint(e.block.timestamp) >= to_mathint(potRho),
        "dss pot.sol: rho is set to `now` in the constructor and in drip, and block time never goes backwards";
    require to_mathint(potChi) >= RAY(),
        "dss pot.sol: chi = ONE in the constructor and drip computes chi_ = _sub(tmp, chi), so chi never decreases";
    require to_mathint(potPieTotal) >= to_mathint(potPie[currentContract]),
        "dss pot.sol: Pie is the sum of pie[a]; join/exit change pie[msg.sender] and Pie by the same wad with checked math";
    require to_mathint(vatDai[currentContract.pot]) >= potPieTotal * potChi,
        "dss pot.sol: Pot solvency - join moves chi*wad in, drip sucks Pie*(tmp-chi) in, exit moves chi*wad out, so vat.dai(pot) >= Pie*chi";
    require vatDai[currentContract.pot] + vatDai[currentContract] + vatDai[currentContract.daiJoin] <= max_uint256,
        "dss vat.sol: debt (uint256, checked) is the sum of dai[u] over all u (frob/suck/heal/fold change dai and debt together, move preserves the sum); pot, SavingsDai, daiJoin are distinct";
    require daiSupply * RAY() <= to_mathint(vatDai[currentContract.daiJoin]),
        "dss join.sol/dai.sol: DaiJoin is the only Dai minter (A3); exit moves wad*ONE into DaiJoin before minting wad, join moves wad*ONE out only while burning wad, holders' burns only lower supply";
    require daiBal[receiver] <= daiSupply,
        "dss dai.sol: totalSupply == sum of balanceOf (mint/burn change both by wad, transfer preserves the sum)";
}

// SavingsDai's projected chi equals the Pot's: both compute rpow(dsr, now - rho) * chi / RAY with the same
// rpowG (A1). For dsr = ONE the real rpow returns exactly ONE: with x = ONE every squaring step computes
// (ONE*ONE + ONE/2) / ONE = ONE, and z starts at ONE (n even) or x = ONE (n odd); ONE*ONE = 1e54 < 2^256,
// so no overflow revert either.
function requireRpowOfOneIsOne(env e) {
    if (to_mathint(e.block.timestamp) > to_mathint(potRho)) {
        require to_mathint(rpowG(require_uint256(RAY()), require_uint256(e.block.timestamp - potRho))) == RAY(),
            "dss pot.sol _rpow / SavingsDai._rpow: rpow(ONE, n, ONE) == ONE for every n (exact arithmetic, see comment)";
    }
}

/* ================================================================================================
 * exit_to_vault_or_zero_receiver_destroys_value
 * ================================================================================================ */

/// @property exit_to_vault_or_zero_receiver_destroys_value
rule withdrawReceiverNeverVaultOrZero(env e, uint256 assets, address receiver, address owner) {
    withdraw(e, assets, receiver, owner);
    assert receiver != 0 && receiver != currentContract,
        "a successful withdraw must not send the DAI to SavingsDai or to address(0)";
}

/// @property exit_to_vault_or_zero_receiver_destroys_value
rule redeemReceiverNeverVaultOrZero(env e, uint256 shares, address receiver, address owner) {
    redeem(e, shares, receiver, owner);
    assert receiver != 0 && receiver != currentContract,
        "a successful redeem must not send the DAI to SavingsDai or to address(0)";
}

// Witness (no property tag): an approved spender redeems a positive number of the owner's shares to
// SavingsDai itself, the DAI ends up held by the vault and totalAssets does not count it.
rule witnessSpenderRedeemsOwnerSharesIntoVault(env e, uint256 shares, address owner) {
    require e.msg.sender != owner, "witness: the caller is a spender, not the owner";
    // Keep the witness on a reachable Maker state (same dss facts as the liveness rules).
    requireExitLivenessFacts(e, owner, currentContract);
    require daiJoinLive, "dss join.sol: DaiJoin is live unless governance calls DaiJoin.cage";
    mathint vaultDaiBefore = daiBal[currentContract];
    uint256 totalAssetsBefore = totalAssets(e);
    uint256 assets = redeem(e, shares, currentContract, owner);
    uint256 totalAssetsAfter = totalAssets(e);
    satisfy shares > 0 && assets > 0
        && to_mathint(daiBal[currentContract]) == vaultDaiBefore + assets
        && totalAssetsAfter < totalAssetsBefore;
}

/* ================================================================================================
 * full_redeem_clears_position
 * ================================================================================================ */

/// @property full_redeem_clears_position
rule fullRedeemClearsPosition(env e, address receiver, address owner) {
    uint256 bal = balanceOf(owner);
    require e.msg.sender == owner || allowance(owner, e.msg.sender) >= bal,
        "premise of the property: called by the owner or by a spender with allowance >= balanceOf[owner]";
    redeem(e, bal, receiver, owner);
    assert balanceOf(owner) == 0, "redeem(balanceOf[owner]) must leave the owner with no shares";
}

/// @property full_redeem_clears_position
rule residualAfterMaxWithdrawIsClearedByRedeem(env e, address receiver, address owner) {
    requireExitLivenessFacts(e, owner, receiver);
    require daiJoinLive,
        "dss join.sol: DaiJoin.exit requires live == 1; End.cage (end.sol) does not cage DaiJoin, only a direct governance DaiJoin.cage does (that case is exits_survive_maker_shutdown)";
    require e.msg.sender == owner || allowance(owner, e.msg.sender) >= balanceOf(owner),
        "the exits are made by the owner or by a spender allowed to move the whole position";

    // step 1: withdraw(maxWithdraw(owner)) succeeds
    uint256 maxW = maxWithdraw(e, owner);
    withdraw(e, maxW, receiver, owner);

    // Vat's debt bound is an invariant of the real Vat at every state; the model drops `debt` (A2), so
    // the bound is re-stated for the state between the two calls (Vat.suck in drip adds to debt with a
    // checked add, so the real system keeps it).
    require vatDai[currentContract.pot] + vatDai[currentContract] + vatDai[currentContract.daiJoin] <= max_uint256,
        "dss vat.sol: debt (uint256, checked in suck) is the sum of dai[u] over all u";

    // step 2: the residual shares are redeemed
    uint256 residual = balanceOf(owner);
    redeem@withrevert(e, residual, receiver, owner);
    bool reverted = lastReverted;
    assert !reverted, "redeem(balanceOf[owner]) after withdraw(maxWithdraw(owner)) must succeed";
    assert balanceOf(owner) == 0, "the residual shares must be cleared";
}

/* ================================================================================================
 * exact_dai_to_receiver_param
 * ================================================================================================ */

/// @property exact_dai_to_receiver_param
rule withdrawSendsExactDaiToReceiver(env e, uint256 assets, address receiver, address owner, address other) {
    require other != receiver, "other is any address that is not the receiver (sender, owner, SavingsDai included)";
    mathint recvBefore = daiBal[receiver];
    mathint otherBefore = daiBal[other];
    mathint supplyBefore = daiSupply;

    withdraw(e, assets, receiver, owner);

    assert to_mathint(daiBal[receiver]) == recvBefore + assets, "receiver gets exactly `assets` DAI";
    assert to_mathint(daiSupply) == supplyBefore + assets, "exactly `assets` DAI are minted by daiJoin.exit";
    assert to_mathint(daiBal[other]) == otherBefore, "no address other than the receiver gains or loses DAI";
}

/// @property exact_dai_to_receiver_param
rule redeemSendsExactDaiToReceiver(env e, uint256 shares, address receiver, address owner, address other) {
    require other != receiver, "other is any address that is not the receiver (sender, owner, SavingsDai included)";
    mathint recvBefore = daiBal[receiver];
    mathint otherBefore = daiBal[other];
    mathint supplyBefore = daiSupply;

    uint256 assets = redeem(e, shares, receiver, owner);

    assert to_mathint(daiBal[receiver]) == recvBefore + assets, "receiver gets exactly the returned assets";
    assert to_mathint(daiSupply) == supplyBefore + assets, "exactly the returned assets are minted by daiJoin.exit";
    assert to_mathint(daiBal[other]) == otherBefore, "no address other than the receiver gains or loses DAI";
}

/* ================================================================================================
 * exits_survive_maker_shutdown
 * The shutdown state of the property: Pot caged (pot.sol cage: live = 0, dsr = ONE), DaiJoin.live == 0,
 * Vat not live. The Vat's live flag is not modelled because Vat.move (the only Vat function on the exit
 * path) does not read it (vat.sol move), and Pot.drip/exit do not read Pot.live (pot.sol).
 * ================================================================================================ */

/// @property exits_survive_maker_shutdown
rule redeemAllSurvivesShutdown(env e, address receiver, address owner) {
    requireExitLivenessFacts(e, owner, receiver);
    require potDsr == require_uint256(RAY()), "premise: Pot caged (pot.sol cage sets dsr = ONE)";
    require !daiJoinLive, "premise: DaiJoin live == 0";
    requireRpowOfOneIsOne(e);
    require to_mathint(potChi) * RAY() <= max_uint256,
        "design doc 'Reverts and acceptable limits': overflow of rmul(rpow, chi) in Pot.drip is a numeric boundary";
    uint256 bal = balanceOf(owner);
    require e.msg.sender == owner || allowance(owner, e.msg.sender) >= bal,
        "the holder exits, itself or through a spender allowed to move the whole position";
    mathint chiNow = effectiveChiCVL(e.block.timestamp);
    mathint recvBefore = daiBal[receiver];

    uint256 assets = redeem@withrevert(e, bal, receiver, owner);
    bool reverted = lastReverted;

    assert !reverted, "redeem(balanceOf[owner]) must succeed after shutdown";
    assert to_mathint(assets) == bal * chiNow / RAY(), "the holder is paid its full share value at the current chi";
    assert to_mathint(daiBal[receiver]) == recvBefore + assets, "the receiver gets that DAI";
}

/// @property exits_survive_maker_shutdown
rule withdrawMaxSurvivesShutdown(env e, address receiver, address owner) {
    requireExitLivenessFacts(e, owner, receiver);
    require potDsr == require_uint256(RAY()), "premise: Pot caged (pot.sol cage sets dsr = ONE)";
    require !daiJoinLive, "premise: DaiJoin live == 0";
    requireRpowOfOneIsOne(e);
    require to_mathint(potChi) * RAY() <= max_uint256,
        "design doc 'Reverts and acceptable limits': overflow of rmul(rpow, chi) in Pot.drip is a numeric boundary";
    uint256 bal = balanceOf(owner);
    require e.msg.sender == owner || allowance(owner, e.msg.sender) >= bal,
        "the holder exits, itself or through a spender allowed to move the whole position";
    mathint chiNow = effectiveChiCVL(e.block.timestamp);
    mathint recvBefore = daiBal[receiver];

    uint256 maxW = maxWithdraw(e, owner);
    withdraw@withrevert(e, maxW, receiver, owner);
    bool reverted = lastReverted;

    assert !reverted, "withdraw(maxWithdraw(owner)) must succeed after shutdown";
    assert to_mathint(maxW) == bal * chiNow / RAY(), "maxWithdraw is the full share value at the current chi";
    assert to_mathint(daiBal[receiver]) == recvBefore + maxW, "the receiver gets that DAI";
}

// Narrower companion: the shutdown End.cage actually performs (end.sol cage: vat, cat, dog, vow, spot,
// pot, cure are caged; DaiJoin is NOT). Same as above with DaiJoin live.
/// @property exits_survive_maker_shutdown
rule redeemAllSurvivesEndCage(env e, address receiver, address owner) {
    requireExitLivenessFacts(e, owner, receiver);
    require potDsr == require_uint256(RAY()), "premise: Pot caged (pot.sol cage sets dsr = ONE)";
    require daiJoinLive, "NARROWER: end.sol cage() does not cage DaiJoin, so DaiJoin.live stays 1";
    requireRpowOfOneIsOne(e);
    require to_mathint(potChi) * RAY() <= max_uint256,
        "design doc 'Reverts and acceptable limits': overflow of rmul(rpow, chi) in Pot.drip is a numeric boundary";
    uint256 bal = balanceOf(owner);
    require e.msg.sender == owner || allowance(owner, e.msg.sender) >= bal,
        "the holder exits, itself or through a spender allowed to move the whole position";
    mathint chiNow = effectiveChiCVL(e.block.timestamp);
    mathint recvBefore = daiBal[receiver];

    uint256 assets = redeem@withrevert(e, bal, receiver, owner);
    bool reverted = lastReverted;

    assert !reverted, "redeem(balanceOf[owner]) must succeed after End.cage";
    assert to_mathint(assets) == bal * chiNow / RAY(), "the holder is paid its full share value at the current chi";
    assert to_mathint(daiBal[receiver]) == recvBefore + assets, "the receiver gets that DAI";
}

/// @property exits_survive_maker_shutdown
rule withdrawMaxSurvivesEndCage(env e, address receiver, address owner) {
    requireExitLivenessFacts(e, owner, receiver);
    require potDsr == require_uint256(RAY()), "premise: Pot caged (pot.sol cage sets dsr = ONE)";
    require daiJoinLive, "NARROWER: end.sol cage() does not cage DaiJoin, so DaiJoin.live stays 1";
    requireRpowOfOneIsOne(e);
    require to_mathint(potChi) * RAY() <= max_uint256,
        "design doc 'Reverts and acceptable limits': overflow of rmul(rpow, chi) in Pot.drip is a numeric boundary";
    uint256 bal = balanceOf(owner);
    require e.msg.sender == owner || allowance(owner, e.msg.sender) >= bal,
        "the holder exits, itself or through a spender allowed to move the whole position";
    mathint chiNow = effectiveChiCVL(e.block.timestamp);
    mathint recvBefore = daiBal[receiver];

    uint256 maxW = maxWithdraw(e, owner);
    withdraw@withrevert(e, maxW, receiver, owner);
    bool reverted = lastReverted;

    assert !reverted, "withdraw(maxWithdraw(owner)) must succeed after End.cage";
    assert to_mathint(maxW) == bal * chiNow / RAY(), "maxWithdraw is the full share value at the current chi";
    assert to_mathint(daiBal[receiver]) == recvBefore + maxW, "the receiver gets that DAI";
}

/* ================================================================================================
 * burn_settled_before_external_calls
 * ================================================================================================ */

function requireCallObservationStart(address owner, address spender) {
    require ownerG == owner && spenderG == spender, "the hook observes this rule's owner and caller";
    require potExitCalls == 0 && joinExitCalls == 0, "no external exit call has been observed before the rule's call";
}

/// @property burn_settled_before_external_calls
rule withdrawBurnSettledBeforeExternalCalls(env e, uint256 assets, address receiver, address owner) {
    requireInvariant totalSupplyIsSumOfBalances();
    requireInvariant totalSupplyEqualsVaultPie();
    requireCallObservationStart(owner, e.msg.sender);
    mathint bal0 = balanceOf(owner);
    mathint ts0 = totalSupply();
    mathint allow0 = allowance(owner, e.msg.sender);

    uint256 shares = withdraw(e, assets, receiver, owner);

    mathint expAllow = (e.msg.sender != owner && allow0 != max_uint256) ? allow0 - shares : allow0;
    assert potExitCalls == 1 && joinExitCalls == 1, "withdraw calls pot.exit and daiJoin.exit once each";
    assert balAtPotExit == bal0 - shares && maxRedeemAtPotExit == bal0 - shares, "owner balance already burned at pot.exit";
    assert supplyAtPotExit == ts0 - shares, "totalSupply already reduced at pot.exit";
    assert allowAtPotExit == expAllow, "allowance already consumed at pot.exit";
    assert balAtJoinExit == bal0 - shares && maxRedeemAtJoinExit == bal0 - shares, "owner balance already burned at daiJoin.exit";
    assert supplyAtJoinExit == ts0 - shares, "totalSupply already reduced at daiJoin.exit";
    assert allowAtJoinExit == expAllow, "allowance already consumed at daiJoin.exit";
    assert supplyAtJoinExit == pieAtJoinExit, "totalSupply == pie once pot.exit has returned";
}

/// @property burn_settled_before_external_calls
rule redeemBurnSettledBeforeExternalCalls(env e, uint256 shares, address receiver, address owner) {
    requireInvariant totalSupplyIsSumOfBalances();
    requireInvariant totalSupplyEqualsVaultPie();
    requireCallObservationStart(owner, e.msg.sender);
    mathint bal0 = balanceOf(owner);
    mathint ts0 = totalSupply();
    mathint allow0 = allowance(owner, e.msg.sender);

    redeem(e, shares, receiver, owner);

    mathint expAllow = (e.msg.sender != owner && allow0 != max_uint256) ? allow0 - shares : allow0;
    assert potExitCalls == 1 && joinExitCalls == 1, "redeem calls pot.exit and daiJoin.exit once each";
    assert balAtPotExit == bal0 - shares && maxRedeemAtPotExit == bal0 - shares, "owner balance already burned at pot.exit";
    assert supplyAtPotExit == ts0 - shares, "totalSupply already reduced at pot.exit";
    assert allowAtPotExit == expAllow, "allowance already consumed at pot.exit";
    assert balAtJoinExit == bal0 - shares && maxRedeemAtJoinExit == bal0 - shares, "owner balance already burned at daiJoin.exit";
    assert supplyAtJoinExit == ts0 - shares, "totalSupply already reduced at daiJoin.exit";
    assert allowAtJoinExit == expAllow, "allowance already consumed at daiJoin.exit";
    assert supplyAtJoinExit == pieAtJoinExit, "totalSupply == pie once pot.exit has returned";
}

/* ================================================================================================
 * redeem_nonzero_shares_nonzero_assets
 * ================================================================================================ */

/// @property redeem_nonzero_shares_nonzero_assets
rule redeemPaysAtLeastSharesWhenChiAtLeastRay(env e, uint256 shares, address receiver, address owner) {
    require effectiveChiCVL(e.block.timestamp) >= RAY(), "premise of the property: effectiveChi >= RAY";
    require shares > 0, "premise of the property: shares > 0";
    mathint recvBefore = daiBal[receiver];

    uint256 assets = redeem@withrevert(e, shares, receiver, owner);
    bool reverted = lastReverted;

    assert !reverted => assets >= shares, "a successful redeem returns at least `shares` DAI";
    assert !reverted => to_mathint(daiBal[receiver]) >= recvBefore + shares, "and pays at least `shares` DAI";
}

/* ================================================================================================
 * exit_amounts_independent_of_caller
 * Same starting state, same arguments and block; one call by the owner, one by an approved spender.
 * ================================================================================================ */

/// @property exit_amounts_independent_of_caller
rule withdrawIndependentOfCaller(env eO, env eS, uint256 assets, address receiver, address owner,
                                 address a, address x, address y) {
    require eO.msg.sender == owner && eS.msg.sender != owner, "one call by the owner, one by a spender";
    require eO.block.timestamp == eS.block.timestamp && eO.block.number == eS.block.number
        && eO.msg.value == eS.msg.value && eO.tx.origin == eS.tx.origin,
        "identical environment apart from the caller";
    address spender = eS.msg.sender;
    storage init = lastStorage;
    mathint allow0 = allowance(owner, spender);

    uint256 sharesO = withdraw@withrevert(eO, assets, receiver, owner) at init;
    bool revO = lastReverted;
    mathint balO = balanceOf(a); mathint tsO = totalSupply(); mathint allowO = allowance(x, y);
    mathint pieO = potPie[a]; mathint pieTotO = potPieTotal; mathint vatO = vatDai[a];
    mathint daiO = daiBal[a]; mathint daiSupO = daiSupply; mathint chiO = potChi; mathint rhoO = potRho;

    uint256 sharesS = withdraw@withrevert(eS, assets, receiver, owner) at init;
    bool revS = lastReverted;
    mathint balS = balanceOf(a); mathint tsS = totalSupply(); mathint allowS = allowance(x, y);
    mathint allowOwnerSpenderS = allowance(owner, spender);

    assert !revS => !revO, "if the spender's exit succeeds, the owner's identical exit succeeds";
    assert (!revO && (allow0 == max_uint256 || allow0 >= to_mathint(sharesO))) => !revS,
        "a spender approved for the shares the exit burns succeeds whenever the owner does";
    assert (!revO && !revS) => (
        sharesO == sharesS && balO == balS && tsO == tsS
        && pieO == to_mathint(potPie[a]) && pieTotO == to_mathint(potPieTotal) && vatO == to_mathint(vatDai[a])
        && daiO == to_mathint(daiBal[a]) && daiSupO == to_mathint(daiSupply)
        && chiO == to_mathint(potChi) && rhoO == to_mathint(potRho)),
        "same shares, same DAI, same balance / supply / pie / Vat changes";
    assert (!revO && !revS && !(x == owner && y == spender)) => allowO == allowS,
        "no allowance other than allowance[owner][spender] differs";
    assert (!revO && !revS) => allowOwnerSpenderS == (allow0 == max_uint256 ? allow0 : allow0 - sharesS),
        "the delegated exit reduces allowance[owner][spender] by exactly the shares (unless infinite)";
}

/// @property exit_amounts_independent_of_caller
rule redeemIndependentOfCaller(env eO, env eS, uint256 shares, address receiver, address owner,
                               address a, address x, address y) {
    require eO.msg.sender == owner && eS.msg.sender != owner, "one call by the owner, one by a spender";
    require eO.block.timestamp == eS.block.timestamp && eO.block.number == eS.block.number
        && eO.msg.value == eS.msg.value && eO.tx.origin == eS.tx.origin,
        "identical environment apart from the caller";
    address spender = eS.msg.sender;
    storage init = lastStorage;
    mathint allow0 = allowance(owner, spender);

    uint256 assetsO = redeem@withrevert(eO, shares, receiver, owner) at init;
    bool revO = lastReverted;
    mathint balO = balanceOf(a); mathint tsO = totalSupply(); mathint allowO = allowance(x, y);
    mathint pieO = potPie[a]; mathint pieTotO = potPieTotal; mathint vatO = vatDai[a];
    mathint daiO = daiBal[a]; mathint daiSupO = daiSupply; mathint chiO = potChi; mathint rhoO = potRho;

    uint256 assetsS = redeem@withrevert(eS, shares, receiver, owner) at init;
    bool revS = lastReverted;
    mathint balS = balanceOf(a); mathint tsS = totalSupply(); mathint allowS = allowance(x, y);
    mathint allowOwnerSpenderS = allowance(owner, spender);

    assert !revS => !revO, "if the spender's exit succeeds, the owner's identical exit succeeds";
    assert (!revO && (allow0 == max_uint256 || allow0 >= to_mathint(shares))) => !revS,
        "a spender approved for the shares the exit burns succeeds whenever the owner does";
    assert (!revO && !revS) => (
        assetsO == assetsS && balO == balS && tsO == tsS
        && pieO == to_mathint(potPie[a]) && pieTotO == to_mathint(potPieTotal) && vatO == to_mathint(vatDai[a])
        && daiO == to_mathint(daiBal[a]) && daiSupO == to_mathint(daiSupply)
        && chiO == to_mathint(potChi) && rhoO == to_mathint(potRho)),
        "same assets, same DAI, same balance / supply / pie / Vat changes";
    assert (!revO && !revS && !(x == owner && y == spender)) => allowO == allowS,
        "no allowance other than allowance[owner][spender] differs";
    assert (!revO && !revS) => allowOwnerSpenderS == (allow0 == max_uint256 ? allow0 : allow0 - shares),
        "the delegated exit reduces allowance[owner][spender] by exactly the shares (unless infinite)";
}
