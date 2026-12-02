/*
 * Unit `erc-20-share-token`: the sDAI share ledger of SavingsDai (balances, totalSupply, allowances,
 * transfers), including the allowance/balance effects of the share-burning entry points withdraw and
 * redeem.
 *
 * Only SavingsDai is real code. Pot, Vat, DaiJoin and Dai are the CVL model in maker_model.spec
 * (written from dss @ fa4f663). Facts about Maker's own state that a rule needs are required below
 * with the dss code that makes them true (see the model ledger in the commentary).
 */
import "summaries/SavingsDai_base_summaries.spec";
import "summaries/SavingsDai_call_resolution.spec";
import "maker_model.spec";
import "invariants.spec";

methods {
    // Plain storage getters / pure reads: declaring them envfree also makes the Prover check that they
    // do not depend on the environment (msg.sender, msg.value, block), which property
    // exit_limits_follow_own_balance_only asks for maxRedeem.
    function balanceOf(address) external returns (uint256) envfree;
    function allowance(address, address) external returns (uint256) envfree;
    function nonces(address) external returns (uint256) envfree;
    function totalSupply() external returns (uint256) envfree;
    function maxRedeem(address) external returns (uint256) envfree;

    // permit's ERC-1271 check: `signer.staticcall(isValidSignature(digest, signature))` to an arbitrary,
    // possibly attacker-controlled contract. A STATICCALL cannot change any state, so the only thing the
    // callee decides is its return value (or a failure, which permit treats exactly like a wrong return
    // value: `success && ... == selector`). NONDET returns an arbitrary bytes4 and changes no state, which
    // covers every behaviour of every real signer contract, and keeps the Maker ghosts from being havoced
    // by the otherwise unresolved call.
    function _.isValidSignature(bytes32, bytes) external => NONDET;
}

/* =====================================================================================
 * Helpers
 * ===================================================================================== */

definition MAXUINT() returns mathint = max_uint256;

definition isApproveLike(method f) returns bool =
    f.selector == sig:approve(address, uint256).selector ||
    f.selector == sig:increaseAllowance(address, uint256).selector ||
    f.selector == sig:decreaseAllowance(address, uint256).selector;

definition isGrantByOwnerCall(method f) returns bool =
    f.selector == sig:approve(address, uint256).selector ||
    f.selector == sig:increaseAllowance(address, uint256).selector;

definition isPermit(method f) returns bool =
    f.selector == sig:permit(address, address, uint256, uint256, bytes).selector ||
    f.selector == sig:permit(address, address, uint256, uint256, uint8, bytes32, bytes32).selector;

definition isSpend(method f) returns bool =
    f.selector == sig:transferFrom(address, address, uint256).selector ||
    f.selector == sig:withdraw(uint256, address, address).selector ||
    f.selector == sig:redeem(uint256, address, address).selector;

definition isBalanceMover(method f) returns bool =
    f.selector == sig:transfer(address, uint256).selector || isSpend(f);

definition isLedgerOnly(method f) returns bool =
    f.selector == sig:transfer(address, uint256).selector ||
    f.selector == sig:transferFrom(address, address, uint256).selector ||
    isApproveLike(f) || isPermit(f);

definition validRecipient(address to) returns bool = to != 0 && to != currentContract;

// The rate (chi) that deposit/mint/withdraw/redeem use at time e.block.timestamp: pot.drip()'s return
// value when block.timestamp > rho, else pot.chi(). With the model's drip this is effectiveChiCVL.
function chiUsed(env e) returns mathint {
    return effectiveChiCVL(e.block.timestamp);
}

// A delegated or owner spend of `owner`'s shares by e.msg.sender. kind 0 = transferFrom(owner, to, amount),
// kind 1 = withdraw(amount assets, to, owner), otherwise redeem(amount shares, to, owner).
// Returns the number of shares debited from owner.
function spendShares(env e, uint8 kind, address owner, address to, uint256 amount) returns mathint {
    if (kind == 0) {
        transferFrom(e, owner, to, amount);
        return amount;
    } else if (kind == 1) {
        uint256 sh = withdraw(e, amount, to, owner);
        return sh;
    } else {
        redeem(e, amount, to, owner);
        return amount;
    }
}

// Same as spendShares but with @withrevert; returns whether it reverted.
function spendSharesMayRevert(env e, uint8 kind, address owner, address to, uint256 amount) returns bool {
    if (kind == 0) {
        transferFrom@withrevert(e, owner, to, amount);
    } else if (kind == 1) {
        withdraw@withrevert(e, amount, to, owner);
    } else {
        redeem@withrevert(e, amount, to, owner);
    }
    return lastReverted;
}

// A ledger operation for the commuting rule: kind 0 = transfer(to, v) by e.msg.sender,
// otherwise transferFrom(from, to, v) by e.msg.sender.
function ledgerOpMayRevert(env e, uint8 kind, address from, address to, uint256 v) returns bool {
    if (kind == 0) {
        transfer@withrevert(e, to, v);
    } else {
        transferFrom@withrevert(e, from, to, v);
    }
    return lastReverted;
}

// A share transfer from a to b (kind 0: transfer by a; otherwise transferFrom(a, b, v) by e.msg.sender).
function moveShares(env e, uint8 kind, address a, address b, uint256 v) {
    if (kind == 0) {
        require e.msg.sender == a, "kind 0 is a's own transfer";
        transfer(e, b, v);
    } else {
        transferFrom(e, a, b, v);
    }
    requireSupplyIsSumAfterCall();
}

// totalSupplyIsSumOfBalances holds in EVERY reachable state, so it may also be assumed in the state right
// after a successful call. Assuming it there rules out exactly the states in which an unchecked
// `balanceOf[to] += value` wrapped: a wrap changes the ghost sumOfBalances by -2^256 (it is updated in
// mathint by the Sstore hook in invariants.spec) while totalSupply is unchanged.
function requireSupplyIsSumAfterCall() {
    requireInvariant totalSupplyIsSumOfBalances();
}

/* ---------------- Maker-state facts (all hold in every reachable dss state) ---------------- */

// Facts about Maker's own state that the share-burning paths need. Each holds in every reachable state
// of the deployed dss contracts:
function requireMakerReachable(env e, address receiver) {
    require depsDistinct(),
        "deployment fact (Deploy.s.sol takes MCD_POT/MCD_JOIN_DAI from the chainlog; vat/dai are DaiJoin's): pot, daiJoin, dai, vat are distinct deployed contracts, not SavingsDai, not 0";
    require potRho <= e.block.timestamp,
        "dss pot.sol: rho is only ever set to `now` (constructor, drip), so it never exceeds the current timestamp";
    require vatDai[currentContract.pot] >= potPieTotal * potChi,
        "dss pot.sol: join moves chi*wad into vat.dai[pot] while Pie += wad, exit the reverse, drip sucks Pie*chi_ while chi += chi_; anyone else can only add vat DAI to the pot";
    require potPie[currentContract] <= potPieTotal,
        "dss pot.sol: Pie is the sum of pie[a] (join/exit change both by the same wad)";
    require vatDai[currentContract.pot] + vatDai[currentContract] + vatDai[currentContract.daiJoin] <= MAXUINT(),
        "dss vat.sol: the sum of dai[a] over all a equals debt (frob/fold/suck/heal change both equally, move preserves the sum), and debt is a uint256 updated with checked arithmetic";
    require daiBal[receiver] <= daiSupply,
        "dss dai.sol: totalSupply is the sum of balanceOf (mint/burn change both, transfer preserves the sum)";
    require daiSupply * RAY() <= vatDai[currentContract.daiJoin],
        "dss join.sol + dai.sol: DaiJoin is Dai's only minter (model A3); every DAI minted by DaiJoin.exit locks ONE*wad of vat DAI in DaiJoin, every burn via DaiJoin.join releases ONE*wad, other burns release nothing";
}

// Pot.drip in the owner's call does not overflow: rpow/rmul and the Vat.suck additions stay in uint256
// (the design doc, "Reverts and acceptable limits": arithmetic overflow and a failure of a trusted
// external contract are environmental boundaries), and chi does not decrease (Pot.drip reverts on
// sub(tmp, chi) < 0, i.e. when dsr < RAY; Maker liveness).
function requireDripNoOverflow(env e) {
    if (e.block.timestamp > potRho) {
        require rpowG(potDsr, assert_uint256(e.block.timestamp - potRho)) * potChi <= MAXUINT(),
            "Maker liveness (design doc: overflow is an environmental boundary): rmul(rpow(dsr, now - rho), chi) in Pot.drip fits in uint256";
        require effectiveChiCVL(e.block.timestamp) >= to_mathint(potChi),
            "Maker liveness: Pot.drip's sub(tmp, chi) does not underflow (dsr >= RAY)";
        require vatDai[currentContract.pot] + vatDai[currentContract] + vatDai[currentContract.daiJoin]
                + potPieTotal * (effectiveChiCVL(e.block.timestamp) - potChi) <= MAXUINT(),
            "Maker liveness (design doc: overflow is an environmental boundary): Vat.suck's checked additions to dai[pot] and debt (= sum of dai) in Pot.drip do not overflow";
    }
}

/* =====================================================================================
 * third_party_cannot_block_or_devalue_exit
 * ===================================================================================== */

// Common premises: o's call env `e`, the third party's env `e3` in the same block, the third party is
// not o and holds no allowance from o (it acts on its own position, not on o's shares).
function thirdPartyPremises(env e, env e3, address o) {
    require e.msg.sender == o, "the owner's own call";
    require e3.block.timestamp == e.block.timestamp, "the property is about actions in the same block";
    require e3.msg.sender != o, "a third party is not the owner";
    require allowance(o, e3.msg.sender) == 0,
        "a third party has no delegated right over o's shares (it acts on its own position; spending o's shares with o's approval is o's delegation, not a third-party action)";
}

// A third-party step outside SavingsDai: kind 0 = anyone calls pot.drip(); kind 1 = the third party
// sends `amt` DAI to the vault (dss dai.sol transfer == transferFrom(self, ...)); otherwise the third
// party moves `amt` rad of its Vat DAI to the vault (dss vat.sol move).
function makerThirdPartyStep(env e3, uint8 kind, uint256 amt) {
    if (kind == 0) {
        uint256 c = potDripCVL(e3);
    } else if (kind == 1) {
        bool ok = daiTransferFromCVL(e3.msg.sender, e3.msg.sender, currentContract, amt);
    } else {
        vatMoveCVL(e3.msg.sender, e3.msg.sender, currentContract, amt);
    }
}

/// @property third_party_cannot_block_or_devalue_exit
rule thirdPartyCannotBlockOrDevalueRedeem(method f, env e, env e3, calldataarg args, address o, address r)
{
    thirdPartyPremises(e, e3, o);
    requireInvariant totalSupplyIsSumOfBalances();
    requireInvariant totalSupplyEqualsVaultPie();
    requireInvariant vaultVatAuthorisationsPersist();
    requireInvariant vaultDaiAllowanceToDaiJoinIsMax();
    requireMakerReachable(e, r);

    storage init = lastStorage;
    // Without the third-party action: o redeems its whole balance.
    uint256 bal0 = balanceOf(o);
    redeem(e, bal0, r, o);
    mathint chi0 = potChi; // the rate the baseline redeem used (drip result or stored chi)

    // With the third-party action first.
    f(e3, args) at init;
    // the structural invariants hold again in the state after the third party's successful call
    requireInvariant totalSupplyIsSumOfBalances();
    requireInvariant totalSupplyEqualsVaultPie();
    requireInvariant vaultVatAuthorisationsPersist();
    requireInvariant vaultDaiAllowanceToDaiJoinIsMax();
    requireMakerReachable(e, r);
    requireDripNoOverflow(e);
    uint256 bal1 = balanceOf(o);
    uint256 assets1 = redeem@withrevert(e, bal1, r, o);
    bool reverted = lastReverted;

    assert to_mathint(bal1) >= to_mathint(bal0), "a third party must not lower o's balance";
    assert !reverted, "a third-party action must not make o's full redeem revert";
    assert to_mathint(assets1) >= (bal1 * chi0) / RAY(), "a third-party action must not lower the DAI per share o receives";
}

/// @property third_party_cannot_block_or_devalue_exit
rule thirdPartyMakerStepCannotBlockOrDevalueRedeem(env e, env e3, uint8 kind, uint256 amt, address o, address r) {
    thirdPartyPremises(e, e3, o);
    requireInvariant totalSupplyIsSumOfBalances();
    requireInvariant totalSupplyEqualsVaultPie();
    requireInvariant vaultVatAuthorisationsPersist();
    requireInvariant vaultDaiAllowanceToDaiJoinIsMax();
    requireMakerReachable(e, r);

    storage init = lastStorage;
    uint256 bal0 = balanceOf(o);
    redeem(e, bal0, r, o);
    mathint chi0 = potChi;

    uint256 dummy = totalSupply() at init;
    makerThirdPartyStep(e3, kind, amt);
    requireMakerReachable(e, r);
    requireDripNoOverflow(e);
    uint256 bal1 = balanceOf(o);
    uint256 assets1 = redeem@withrevert(e, bal1, r, o);
    bool reverted = lastReverted;

    assert to_mathint(bal1) == to_mathint(bal0), "a Maker-side action does not touch o's shares";
    assert !reverted, "a third-party Maker action must not make o's full redeem revert";
    assert to_mathint(assets1) >= (bal1 * chi0) / RAY(), "a third-party Maker action must not lower the DAI per share o receives";
}

/// @property third_party_cannot_block_or_devalue_exit
rule thirdPartyCannotBlockOrDevalueWithdraw(method f, env e, env e3, calldataarg args, address o, address r)
{
    thirdPartyPremises(e, e3, o);
    requireInvariant totalSupplyIsSumOfBalances();
    requireInvariant totalSupplyEqualsVaultPie();
    requireInvariant vaultVatAuthorisationsPersist();
    requireInvariant vaultDaiAllowanceToDaiJoinIsMax();
    requireMakerReachable(e, r);

    storage init = lastStorage;
    uint256 m0 = maxWithdraw(e, o);
    withdraw(e, m0, r, o);
    mathint chi0 = potChi;

    f(e3, args) at init;
    // the structural invariants hold again in the state after the third party's successful call
    requireInvariant totalSupplyIsSumOfBalances();
    requireInvariant totalSupplyEqualsVaultPie();
    requireInvariant vaultVatAuthorisationsPersist();
    requireInvariant vaultDaiAllowanceToDaiJoinIsMax();
    requireMakerReachable(e, r);
    requireDripNoOverflow(e);
    uint256 bal1 = balanceOf(o);
    uint256 m1 = maxWithdraw@withrevert(e, o);
    bool viewReverted = lastReverted;
    withdraw@withrevert(e, m1, r, o);
    bool reverted = lastReverted;

    assert !viewReverted && !reverted, "a third-party action must not make o's withdraw(maxWithdraw(o)) revert";
    assert to_mathint(m1) >= (bal1 * chi0) / RAY(), "a third-party action must not lower the DAI per share o receives";
}

/// @property third_party_cannot_block_or_devalue_exit
rule thirdPartyMakerStepCannotBlockOrDevalueWithdraw(env e, env e3, uint8 kind, uint256 amt, address o, address r) {
    thirdPartyPremises(e, e3, o);
    requireInvariant totalSupplyIsSumOfBalances();
    requireInvariant totalSupplyEqualsVaultPie();
    requireInvariant vaultVatAuthorisationsPersist();
    requireInvariant vaultDaiAllowanceToDaiJoinIsMax();
    requireMakerReachable(e, r);

    storage init = lastStorage;
    uint256 m0 = maxWithdraw(e, o);
    withdraw(e, m0, r, o);
    mathint chi0 = potChi;

    uint256 dummy = totalSupply() at init;
    makerThirdPartyStep(e3, kind, amt);
    requireMakerReachable(e, r);
    requireDripNoOverflow(e);
    uint256 bal1 = balanceOf(o);
    uint256 m1 = maxWithdraw@withrevert(e, o);
    bool viewReverted = lastReverted;
    withdraw@withrevert(e, m1, r, o);
    bool reverted = lastReverted;

    assert !viewReverted && !reverted, "a third-party Maker action must not make o's withdraw(maxWithdraw(o)) revert";
    assert to_mathint(m1) >= (bal1 * chi0) / RAY(), "a third-party Maker action must not lower the DAI per share o receives";
}

/// @property third_party_cannot_block_or_devalue_exit
rule thirdPartyCannotBlockTransfer(method f, env e, env e3, calldataarg args, address o, address to, uint256 v)
{
    thirdPartyPremises(e, e3, o);
    storage init = lastStorage;
    transfer(e, to, v);

    f(e3, args) at init;
    // the structural invariants hold again in the state after the third party's successful call
    requireInvariant totalSupplyIsSumOfBalances();
    requireInvariant totalSupplyEqualsVaultPie();
    requireInvariant vaultVatAuthorisationsPersist();
    requireInvariant vaultDaiAllowanceToDaiJoinIsMax();
    transfer@withrevert(e, to, v);
    assert !lastReverted, "a third-party action must not make o's transfer revert";
}

/// @property third_party_cannot_block_or_devalue_exit
rule thirdPartyCannotBlockTransferFrom(method f, env e, env e3, calldataarg args, address o, address to, uint256 v)
{
    thirdPartyPremises(e, e3, o);
    storage init = lastStorage;
    transferFrom(e, o, to, v);

    f(e3, args) at init;
    // the structural invariants hold again in the state after the third party's successful call
    requireInvariant totalSupplyIsSumOfBalances();
    requireInvariant totalSupplyEqualsVaultPie();
    requireInvariant vaultVatAuthorisationsPersist();
    requireInvariant vaultDaiAllowanceToDaiJoinIsMax();
    transferFrom@withrevert(e, o, to, v);
    assert !lastReverted, "a third-party action must not make o's transferFrom of its own shares revert";
}

/// @property third_party_cannot_block_or_devalue_exit
rule thirdPartyMakerStepCannotBlockTransfers(env e, env e3, uint8 kind, uint256 amt, uint8 tkind, address o, address to, uint256 v) {
    thirdPartyPremises(e, e3, o);
    storage init = lastStorage;
    bool r0 = ledgerOpMayRevert(e, tkind, o, to, v);
    require !r0, "baseline: o's transfer / transferFrom succeeds without the third-party action";

    uint256 dummy = totalSupply() at init;
    makerThirdPartyStep(e3, kind, amt);
    bool r1 = ledgerOpMayRevert(e, tkind, o, to, v);
    assert !r1, "a third-party Maker action must not make o's transfer / transferFrom revert";
}

/// @property third_party_cannot_block_or_devalue_exit
rule incomingTransferKeepsOwnerAllowancesAndNonces(env e, uint8 kind, address from, address o, uint256 v, address x) {
    require from != o, "incoming: shares come from another holder";
    requireInvariant totalSupplyIsSumOfBalances();
    mathint bal0 = balanceOf(o);
    mathint allow0 = allowance(o, x);
    mathint nonce0 = nonces(o);
    moveShares(e, kind, from, o, v);
    assert to_mathint(balanceOf(o)) == bal0 + v, "incoming shares add exactly to what o holds";
    assert to_mathint(allowance(o, x)) == allow0, "incoming transfers do not change o's allowances";
    assert to_mathint(nonces(o)) == nonce0, "incoming transfers do not change o's nonce";
}

/* =====================================================================================
 * allowance_overwrite_frontrun_double_spend
 * ===================================================================================== */

/// @property allowance_overwrite_frontrun_double_spend
rule frontrunApproveConsumesExactlyAllowanceInForce(env eS1, env eO, env eS2, address o, address s,
        uint8 k1, uint8 k2, address to1, address to2, uint256 x, uint256 y, uint256 B) {
    require eS1.msg.sender == s && eS2.msg.sender == s, "both spends are by the spender";
    require eO.msg.sender == o, "the approve is the owner's";
    require s != o, "delegated spending";
    mathint A = allowance(o, s);
    require A < MAXUINT(), "the scenario starts from a finite allowance A";

    // spender front-runs: spends under A
    mathint sh1 = spendShares(eS1, k1, o, to1, x);
    assert to_mathint(allowance(o, s)) == A - sh1, "the first spend consumes exactly its shares from A";
    // owner's approve replacing A with B lands
    approve(eO, s, B);
    assert to_mathint(allowance(o, s)) == to_mathint(B), "approve never reinstates spent allowance beyond B";
    // spender spends under B
    mathint sh2 = spendShares(eS2, k2, o, to2, y);
    assert B < max_uint256 => to_mathint(allowance(o, s)) == B - sh2, "the second spend consumes exactly its shares from B";
    assert B == max_uint256 => allowance(o, s) == max_uint256, "an infinite B is not consumed";
    assert B < max_uint256 => sh1 + sh2 <= A + B, "total spent is at most A + B";
}

/// @property allowance_overwrite_frontrun_double_spend
rule frontrunPermitConsumesExactlyAllowanceInForce(env eS1, env eP, env eS2, address o, address s,
        uint8 k1, uint8 k2, address to1, address to2, uint256 x, uint256 y, uint256 B, uint256 deadline,
        bool vrs, bytes sigBytes, uint8 v, bytes32 rr, bytes32 ss) {
    require eS1.msg.sender == s && eS2.msg.sender == s, "both spends are by the spender";
    require s != o, "delegated spending";
    mathint A = allowance(o, s);
    require A < MAXUINT(), "the scenario starts from a finite allowance A";

    mathint sh1 = spendShares(eS1, k1, o, to1, x);
    assert to_mathint(allowance(o, s)) == A - sh1, "the first spend consumes exactly its shares from A";
    // the owner's permit replacing A with B lands (submitted by anyone)
    if (vrs) {
        permit(eP, o, s, B, deadline, v, rr, ss);
    } else {
        permit(eP, o, s, B, deadline, sigBytes);
    }
    assert to_mathint(allowance(o, s)) == to_mathint(B), "permit never reinstates spent allowance beyond B";
    mathint sh2 = spendShares(eS2, k2, o, to2, y);
    assert B < max_uint256 => to_mathint(allowance(o, s)) == B - sh2, "the second spend consumes exactly its shares from B";
    assert B == max_uint256 => allowance(o, s) == max_uint256, "an infinite B is not consumed";
    assert B < max_uint256 => sh1 + sh2 <= A + B, "total spent is at most A + B";
}

// decreaseAllowance(spender, A - B) after the spender consumed sh of A: it reverts exactly when
// sh > B (the remaining A - sh is below A - B); otherwise it leaves B - sh, so the spender's total
// is sh + (B - sh) = B. Either way the spender cannot obtain more than max(A, B) in total.
/// @property allowance_overwrite_frontrun_double_spend
rule decreaseAllowanceCannotBeRaced(env eS, env eO, address o, address s, uint8 k, address to, uint256 x, uint256 B) {
    require eS.msg.sender == s && eO.msg.sender == o && s != o, "delegated spending, owner decreases";
    require eO.msg.value == 0, "decreaseAllowance is non-payable; the owner sends no ETH";
    mathint A = allowance(o, s);
    require A < MAXUINT(), "the scenario starts from a finite allowance A";
    require to_mathint(B) <= A, "decreaseAllowance(spender, A - B) replaces A with a smaller B";

    mathint sh = spendShares(eS, k, o, to, x);
    require sh > 0, "the spender has already consumed part of A";
    decreaseAllowance@withrevert(eO, s, assert_uint256(A - B));
    bool reverted = lastReverted;
    assert reverted <=> sh > to_mathint(B), "decrease by A - B reverts exactly when the consumed part exceeds B";
    assert !reverted => to_mathint(allowance(o, s)) == B - sh, "a decrease that lands leaves B - consumed, total B";
    assert reverted => to_mathint(allowance(o, s)) == A - sh, "a reverted decrease leaves the remaining allowance";
    mathint maxAB = A > to_mathint(B) ? A : to_mathint(B);
    assert sh + allowance(o, s) <= maxAB,
        "spent plus still spendable never exceeds max(A, B): the decrease path cannot be raced into A + B";
}

// Literal third sentence of the property: "decreaseAllowance(spender, A - B) reverts if the spender has
// already consumed part of A". Only the property's own premises are assumed. SavingsDai.decreaseAllowance
// reverts only when allowed < subtractedValue, so this is expected to be VIOLATED when 0 < sh <= B
// (recorded as a finding; decreaseAllowanceCannotBeRaced above is the mitigating evidence).
/// @property allowance_overwrite_frontrun_double_spend
rule decreaseAllowanceRevertsAfterPartialSpend(env eS, env eO, address o, address s, uint8 k, address to, uint256 x, uint256 B) {
    require eS.msg.sender == s && eO.msg.sender == o && s != o, "premise: delegated spending by s, owner o decreases";
    require eO.msg.value == 0, "decreaseAllowance is non-payable; the owner sends no ETH";
    mathint A = allowance(o, s);
    require A < MAXUINT(), "premise: the scenario starts from a finite allowance A";
    require to_mathint(B) <= A, "premise: decreaseAllowance(spender, A - B) replaces A with a smaller B";

    mathint sh = spendShares(eS, k, o, to, x);
    require sh > 0, "premise: the spender has already consumed part of A";
    decreaseAllowance@withrevert(eO, s, assert_uint256(A - B));
    assert lastReverted, "decreaseAllowance(spender, A - B) reverts after the spender consumed part of A";
}

/* =====================================================================================
 * delegated_spend_bounded_by_allowance_across_calls
 * ===================================================================================== */

// Induction step for the spender: any single call by s that does not grant (a permit for owner o
// increments nonces[o]) moves at most as many of o's shares as it consumes of allowance[o][s].
// Together with allowanceChangesOnlyByOwnerOrSpending (no one but the owner / a permit for o raises
// allowance[o][s]) this bounds the total moved by s over any sequence by the starting A.
/// @property delegated_spend_bounded_by_allowance_across_calls
rule spenderCallMovesAtMostAllowanceConsumed(method f, env e, calldataarg args, address o)
{
    requireInvariant totalSupplyIsSumOfBalances();
    requireInvariant totalSupplyEqualsVaultPie();
    address s = e.msg.sender;
    require s != o, "delegated: the spender is not the owner";
    mathint a0 = allowance(o, s);
    require a0 < MAXUINT(), "the property starts from a finite allowance";
    mathint b0 = balanceOf(o);
    mathint n0 = nonces(o);
    f(e, args);
    requireSupplyIsSumAfterCall();
    mathint a1 = allowance(o, s);
    mathint b1 = balanceOf(o);
    bool permitForOwner = to_mathint(nonces(o)) != n0;
    assert !permitForOwner => b0 - b1 <= a0 - a1, "the spender moves at most the allowance it consumes";
}

/// @property delegated_spend_bounded_by_allowance_across_calls
rule twoSpendsBoundedByAllowance(env e1, env e2, address o, uint8 k1, uint8 k2, address to1, address to2, uint256 x1, uint256 x2) {
    address s = e1.msg.sender;
    require e2.msg.sender == s && s != o, "both calls by the same spender, not the owner";
    mathint A = allowance(o, s);
    require A < MAXUINT(), "the property starts from a finite allowance";
    mathint b0 = balanceOf(o);
    mathint sh1 = spendShares(e1, k1, o, to1, x1);
    mathint sh2 = spendShares(e2, k2, o, to2, x2);
    assert sh1 + sh2 <= A, "mixing entry points cannot debit more than A";
    assert b0 - balanceOf(o) <= A, "the owner's balance falls by at most A";
    assert to_mathint(allowance(o, s)) == A - sh1 - sh2, "the allowance is consumed by exactly what was debited";
}

/* =====================================================================================
 * received_shares_fully_redeemable
 * ===================================================================================== */

// Redeeming shares received by transfer gives exactly what the original holder would have got from
// the same redeem, with the same Maker effects.
/// @property received_shares_fully_redeemable
rule receivedSharesRedeemLikeOriginalHolder(env eT, env eA, env eB, uint8 kind, address a, address b, address r, uint256 v) {
    require a != b, "shares are received from another holder";
    require eA.msg.sender == a && eB.msg.sender == b, "each redeems its own shares";
    require eA.block.timestamp == eB.block.timestamp,
        "the two redeems are compared at the same time (the transfer may happen at any earlier or later time)";
    require eA.msg.value == eB.msg.value, "same call apart from the caller";
    requireInvariant totalSupplyIsSumOfBalances();

    storage init = lastStorage;
    uint256 assetsA = redeem@withrevert(eA, v, r, a);
    bool revA = lastReverted;
    storage afterA = lastStorage;

    uint256 dummy = totalSupply() at init;
    moveShares(eT, kind, a, b, v);
    uint256 assetsB = redeem@withrevert(eB, v, r, b);
    bool revB = lastReverted;
    storage afterB = lastStorage;

    assert revA <=> revB, "received shares redeem exactly when the original holder's would";
    assert !revA => assetsA == assetsB, "received shares are worth the same assets";
    // The transfer touches no Maker state, so these compare the redeems' Maker effects (also when both
    // reverted: then both sides are the initial Maker state). One comparison per assert: storage
    // comparisons nested in other expressions are experimental (CVL docs, "Comparing storage").
    assert afterA[daiBal] == afterB[daiBal], "the same DAI is paid out";
    assert afterA[vatDai] == afterB[vatDai], "the same Vat DAI moves";
    assert afterA[potPie] == afterB[potPie], "the same pot.pie changes";
    assert afterA[potChi] == afterB[potChi], "the same rate is used";
}

// Liveness: after receiving shares, the recipient can redeem its full balance, subject only to Maker
// liveness (DaiJoin live, Pot.drip not overflowing) and reachable-state Maker facts.
/// @property received_shares_fully_redeemable
rule receivedSharesFullyRedeemable(env eT, env eB, uint8 kind, address a, address b, address r, uint256 v) {
    require a != b, "shares are received from another holder";
    require eB.msg.sender == b, "the recipient redeems its own balance";
    require eB.msg.value == 0, "redeem is non-payable";
    require eT.block.timestamp <= eB.block.timestamp, "time does not go backwards: the redeem is at or after the receipt";
    requireInvariant totalSupplyIsSumOfBalances();
    requireInvariant totalSupplyEqualsVaultPie();
    requireInvariant vaultVatAuthorisationsPersist();
    requireInvariant vaultDaiAllowanceToDaiJoinIsMax();
    requireMakerReachable(eB, r);
    requireDripNoOverflow(eB);
    require daiJoinLive, "Maker liveness: DaiJoin not caged (join.sol exit requires live == 1)";

    moveShares(eT, kind, a, b, v);
    uint256 full = balanceOf(b);
    redeem@withrevert(eB, full, r, b);
    assert !lastReverted, "the recipient can redeem its full balance";
    assert balanceOf(b) == 0, "no shares remain locked at the recipient";
}

/* =====================================================================================
 * owner_can_always_revoke_allowance
 * ===================================================================================== */

/// @property owner_can_always_revoke_allowance
rule revokeNeverReverts(env e, address s) {
    require e.msg.value == 0, "approve is non-payable; a revocation sends no ETH";
    approve@withrevert(e, s, 0);
    assert !lastReverted, "approve(spender, 0) never reverts";
    assert allowance(e.msg.sender, s) == 0, "after revocation the allowance is 0";
}

// After approve(s, 0), whatever happens next without a grant by the owner (approve/increaseAllowance by o
// or a permit for o, which increments nonces[o]), a spend of a positive amount by s against o reverts.
/// @property owner_can_always_revoke_allowance
rule revokedSpenderCannotSpendUntilGrant(method f, env eO, env eX, env eS, calldataarg args,
        address o, address s, uint8 k, address to, uint256 amount)
{
    require eO.msg.sender == o && eS.msg.sender == s && s != o, "owner revokes a different spender";
    require amount > 0, "a spend of a positive amount (a zero-amount transferFrom/redeem/withdraw moves no shares and is allowed by zero_value_transfer_allowed)";
    approve(eO, s, 0);
    mathint n0 = nonces(o);
    f(eX, args);
    bool grant = (eX.msg.sender == o && isGrantByOwnerCall(f)) || to_mathint(nonces(o)) != n0;
    assert !grant => allowance(o, s) == 0,
        "the revocation persists through any call that is not a grant by the owner (induction step over any sequence)";
    bool reverted = spendSharesMayRevert(eS, k, o, to, amount);
    assert !grant => reverted, "a revoked spender cannot spend until the owner grants again";
}

/* =====================================================================================
 * increase_decrease_allowance_exact
 * ===================================================================================== */

/// @property increase_decrease_allowance_exact
rule increaseAllowanceExact(env e, address sp, uint256 x, address p, address q, address u) {
    address o = e.msg.sender;
    require p != o || q != sp, "another allowance slot";
    mathint oldA = allowance(o, sp);
    mathint otherA = allowance(p, q);
    mathint balU = balanceOf(u);
    mathint ts = totalSupply();
    mathint nU = nonces(u);
    storage before = lastStorage;
    bool ret = increaseAllowance@withrevert(e, sp, x);
    bool reverted = lastReverted;
    assert reverted <=> (oldA + x > MAXUINT() || e.msg.value != 0), "reverts exactly on overflow (or ETH sent)";
    assert reverted => lastStorage == before, "a revert changes no state";
    assert !reverted => ret && to_mathint(allowance(o, sp)) == oldA + x, "sets oldA + x";
    assert !reverted => to_mathint(allowance(p, q)) == otherA && to_mathint(balanceOf(u)) == balU
                        && to_mathint(totalSupply()) == ts && to_mathint(nonces(u)) == nU,
        "no other storage changes";
}

/// @property increase_decrease_allowance_exact
rule decreaseAllowanceExact(env e, address sp, uint256 x, address p, address q, address u) {
    address o = e.msg.sender;
    require p != o || q != sp, "another allowance slot";
    mathint oldA = allowance(o, sp);
    mathint otherA = allowance(p, q);
    mathint balU = balanceOf(u);
    mathint ts = totalSupply();
    mathint nU = nonces(u);
    storage before = lastStorage;
    bool ret = decreaseAllowance@withrevert(e, sp, x);
    bool reverted = lastReverted;
    assert reverted <=> (to_mathint(x) > oldA || e.msg.value != 0), "reverts exactly when x > oldA (or ETH sent)";
    assert reverted => lastStorage == before, "a revert changes no state";
    assert !reverted => ret && to_mathint(allowance(o, sp)) == oldA - x, "sets oldA - x";
    assert !reverted => to_mathint(allowance(p, q)) == otherA && to_mathint(balanceOf(u)) == balU
                        && to_mathint(totalSupply()) == ts && to_mathint(nonces(u)) == nU,
        "no other storage changes";
}

/// @property increase_decrease_allowance_exact
rule increaseThenDecreaseRestores(env e1, env e2, address sp, uint256 x) {
    require e2.msg.sender == e1.msg.sender, "same owner";
    require e2.msg.value == 0, "decreaseAllowance is non-payable";
    address o = e1.msg.sender;
    mathint oldA = allowance(o, sp);
    increaseAllowance(e1, sp, x);
    decreaseAllowance@withrevert(e2, sp, x);
    assert !lastReverted, "the decrease of the same x succeeds";
    assert to_mathint(allowance(o, sp)) == oldA, "increase then decrease of x restores the allowance";
}

/// @property increase_decrease_allowance_exact
rule decreaseThenIncreaseRestores(env e1, env e2, address sp, uint256 x) {
    require e2.msg.sender == e1.msg.sender, "same owner";
    require e2.msg.value == 0, "increaseAllowance is non-payable";
    address o = e1.msg.sender;
    mathint oldA = allowance(o, sp);
    decreaseAllowance(e1, sp, x);
    increaseAllowance@withrevert(e2, sp, x);
    assert !lastReverted, "the increase of the same x succeeds";
    assert to_mathint(allowance(o, sp)) == oldA, "a successful decrease then increase of x restores the allowance";
}

/* =====================================================================================
 * split_transfer_additive
 * ===================================================================================== */

/// @property split_transfer_additive
rule splitTransferAdditive(env e, address to, uint256 v1, uint256 v2, address x, address p, address q) {
    address from = e.msg.sender;
    require v1 + v2 <= to_mathint(balanceOf(from)), "premise: v1 + v2 <= balanceOf[from]";
    storage init = lastStorage;

    transfer@withrevert(e, to, v1);
    bool r1 = lastReverted;
    transfer@withrevert(e, to, v2);
    bool r2 = lastReverted;
    mathint balX_split = balanceOf(x);
    mathint ts_split = totalSupply();
    mathint all_split = allowance(p, q);

    transfer@withrevert(e, to, assert_uint256(v1 + v2)) at init;
    bool r = lastReverted;
    assert (!r1 && !r2) <=> !r, "the split succeeds exactly when the single transfer does";
    assert (!r1 && !r2 && !r) => (to_mathint(balanceOf(x)) == balX_split && to_mathint(totalSupply()) == ts_split
                                   && to_mathint(allowance(p, q)) == all_split),
        "same balances, totalSupply and allowances";
}

/// @property split_transfer_additive
rule splitTransferFromAdditive(env e, address from, address to, uint256 v1, uint256 v2, address x, address p, address q) {
    address s = e.msg.sender;
    require v1 + v2 <= to_mathint(balanceOf(from)), "premise: v1 + v2 <= balanceOf[from]";
    mathint A = allowance(from, s);
    storage init = lastStorage;

    transferFrom@withrevert(e, from, to, v1);
    bool r1 = lastReverted;
    transferFrom@withrevert(e, from, to, v2);
    bool r2 = lastReverted;
    mathint balX_split = balanceOf(x);
    mathint ts_split = totalSupply();
    mathint all_split = allowance(p, q);
    mathint A_split = allowance(from, s);

    transferFrom@withrevert(e, from, to, assert_uint256(v1 + v2)) at init;
    bool r = lastReverted;
    assert (!r1 && !r2) <=> !r, "the split succeeds exactly when the single transferFrom does";
    assert (!r1 && !r2 && !r) => (to_mathint(balanceOf(x)) == balX_split && to_mathint(totalSupply()) == ts_split
                                   && to_mathint(allowance(p, q)) == all_split),
        "same balances, totalSupply and allowances";
    assert (!r1 && !r2 && from != s && A < MAXUINT()) => A_split == A - v1 - v2,
        "a finite allowance drops by v1 + v2 in total";
}

/* =====================================================================================
 * independent_transfers_commute
 * ===================================================================================== */

/// @property independent_transfers_commute
rule independentTransfersCommute(env e1, env e2, uint8 k1, uint8 k2, address from1, address to1, uint256 v1,
        address from2, address to2, uint256 v2, address x, address p, address q) {
    require e1.msg.sender != e2.msg.sender, "two different senders (so transferFrom pairs (from, spender) are distinct)";
    storage init = lastStorage;

    bool a1 = ledgerOpMayRevert(e1, k1, from1, to1, v1);
    bool a2 = ledgerOpMayRevert(e2, k2, from2, to2, v2);
    mathint balX_12 = balanceOf(x);
    mathint all_12 = allowance(p, q);
    mathint ts_12 = totalSupply();

    uint256 dummy = totalSupply() at init;
    bool b2 = ledgerOpMayRevert(e2, k2, from2, to2, v2);
    bool b1 = ledgerOpMayRevert(e1, k1, from1, to1, v1);

    assert (!a1 && !a2 && !b1 && !b2) => (to_mathint(balanceOf(x)) == balX_12 && to_mathint(allowance(p, q)) == all_12
                                          && to_mathint(totalSupply()) == ts_12),
        "both orders give the same balances, allowances and totalSupply";
}

/* =====================================================================================
 * exit_limits_follow_own_balance_only
 * ===================================================================================== */

// maxRedeem is declared envfree (so the Prover checks it does not depend on the environment); this rule
// checks the env-dependent views for two callers in the same block.
/// @property exit_limits_follow_own_balance_only
rule viewsIndependentOfSender(env e1, env e2, address o, uint256 s, uint256 a) {
    require e1.block.timestamp == e2.block.timestamp, "same block time (the views read block.timestamp)";
    require e1.msg.sender != e2.msg.sender, "two different callers";
    assert maxWithdraw(e1, o) == maxWithdraw(e2, o), "maxWithdraw does not depend on the caller";
    assert convertToAssets(e1, s) == convertToAssets(e2, s), "convertToAssets does not depend on the caller";
    assert convertToShares(e1, a) == convertToShares(e2, a), "convertToShares does not depend on the caller";
    assert previewDeposit(e1, a) == previewDeposit(e2, a), "previewDeposit does not depend on the caller";
    assert previewMint(e1, s) == previewMint(e2, s), "previewMint does not depend on the caller";
    assert previewWithdraw(e1, a) == previewWithdraw(e2, a), "previewWithdraw does not depend on the caller";
    assert previewRedeem(e1, s) == previewRedeem(e2, s), "previewRedeem does not depend on the caller";
    assert totalAssets(e1) == totalAssets(e2), "totalAssets does not depend on the caller";
    assert maxDeposit(e1, o) == maxDeposit(e2, o) && maxMint(e1, o) == maxMint(e2, o), "maxDeposit/maxMint do not depend on the caller";
    assert DOMAIN_SEPARATOR(e1) == DOMAIN_SEPARATOR(e2), "DOMAIN_SEPARATOR does not depend on the caller";
}

/// @property exit_limits_follow_own_balance_only
rule exitLimitsDependOnlyOnOwnBalance(env e, address o1, address o2) {
    require balanceOf(o1) == balanceOf(o2), "two owners with the same balance";
    assert maxRedeem(o1) == maxRedeem(o2), "maxRedeem depends only on the owner's balance";
    assert maxWithdraw(e, o1) == maxWithdraw(e, o2), "maxWithdraw depends only on the owner's balance and Pot state";
    assert maxRedeem(o1) == balanceOf(o1), "maxRedeem is the owner's balance";
    assert maxWithdraw(e, o1) == convertToAssets(e, balanceOf(o1)), "maxWithdraw is convertToAssets of the balance";
}

/// @property exit_limits_follow_own_balance_only
rule transferUpdatesExitLimitsExactly(env eT, env e, uint8 kind, address a, address b, address c, uint256 v) {
    require a != b, "a transfer between two accounts";
    require c != a && c != b, "an unrelated account";
    requireInvariant totalSupplyIsSumOfBalances();
    require e.block.timestamp == eT.block.timestamp, "views read in the same block as the transfer";
    mathint ra0 = maxRedeem(a);
    mathint rb0 = maxRedeem(b);
    mathint rc0 = maxRedeem(c);
    mathint wc0 = maxWithdraw(e, c);
    moveShares(eT, kind, a, b, v);
    assert to_mathint(maxRedeem(a)) == ra0 - v, "maxRedeem(a) falls by exactly v";
    assert to_mathint(maxRedeem(b)) == rb0 + v, "maxRedeem(b) rises by exactly v";
    assert maxWithdraw(e, a) == convertToAssets(e, balanceOf(a)), "maxWithdraw(a) is convertToAssets of the new balance";
    assert maxWithdraw(e, b) == convertToAssets(e, balanceOf(b)), "maxWithdraw(b) is convertToAssets of the new balance";
    assert to_mathint(maxRedeem(c)) == rc0 && to_mathint(maxWithdraw(e, c)) == wc0, "other accounts are unaffected";
}

/* =====================================================================================
 * infinite_allowance_sentinel_exact (+ the finite/infinite cases of delegated_allowance_consumption_rules)
 * ===================================================================================== */

/// @property infinite_allowance_sentinel_exact
rule decreasedInfiniteAllowanceIsFinite(env eO, env eS, address s, uint256 x, uint8 k, address to, uint256 amount) {
    address o = eO.msg.sender;
    require eS.msg.sender == s && s != o, "delegated spend after the owner's decrease";
    require allowance(o, s) == max_uint256, "starts infinite";
    require x > 0, "decrease by a positive x";
    decreaseAllowance(eO, s, x);
    assert to_mathint(allowance(o, s)) == MAXUINT() - x, "decreasing an infinite allowance gives max - x";
    mathint sh = spendShares(eS, k, o, to, amount);
    assert to_mathint(allowance(o, s)) == MAXUINT() - x - sh, "max - x is consumed exactly like a finite allowance";
}

/// @property infinite_allowance_sentinel_exact
rule increaseToMaxBecomesInfinite(env eO, env eS, address s, uint256 x, uint8 k, address to, uint256 amount) {
    address o = eO.msg.sender;
    require eS.msg.sender == s && s != o, "delegated spend after the owner's increase";
    require allowance(o, s) + x == MAXUINT(), "the increase reaches exactly max";
    increaseAllowance(eO, s, x);
    mathint sh = spendShares(eS, k, o, to, amount);
    assert allowance(o, s) == max_uint256, "an allowance increased to exactly max is infinite: not consumed";
}

/* =====================================================================================
 * delegated_allowance_consumption_rules
 * ===================================================================================== */

/// @property delegated_allowance_consumption_rules, infinite_allowance_sentinel_exact
rule delegatedTransferFromAllowance(env e, address from, address to, uint256 v, address p, address q) {
    address s = e.msg.sender;
    require s != from, "delegated";
    require p != from || q != s, "another allowance slot";
    mathint A = allowance(from, s);
    mathint other = allowance(p, q);
    storage before = lastStorage;
    transferFrom@withrevert(e, from, to, v);
    bool reverted = lastReverted;
    assert (A < MAXUINT() && A < to_mathint(v)) => (reverted && lastStorage == before),
        "a finite allowance below value reverts with no state change";
    assert (!reverted && A < MAXUINT()) => to_mathint(allowance(from, s)) == A - v, "a finite allowance falls by exactly value";
    assert (!reverted && A == MAXUINT()) => allowance(from, s) == max_uint256, "an infinite allowance is unchanged";
    assert !reverted => to_mathint(allowance(p, q)) == other, "no other allowance slot changes";
}

/// @property delegated_allowance_consumption_rules, infinite_allowance_sentinel_exact
rule delegatedWithdrawAllowance(env e, address owner, address r, uint256 assets, address p, address q) {
    address s = e.msg.sender;
    require s != owner, "delegated";
    require p != owner || q != s, "another allowance slot";
    mathint A = allowance(owner, s);
    mathint other = allowance(p, q);
    // the shares withdraw burns: ceil(assets * RAY / chi) at the rate it uses
    mathint chi = chiUsed(e);
    mathint expectedShares = chi > 0 ? (assets * RAY() + chi - 1) / chi : 0;
    storage before = lastStorage;
    uint256 shares = withdraw@withrevert(e, assets, r, owner);
    bool reverted = lastReverted;
    assert (A < MAXUINT() && A < expectedShares) => (reverted && lastStorage == before),
        "a finite allowance below the burned shares reverts with no state change";
    assert (!reverted && A < MAXUINT()) => to_mathint(allowance(owner, s)) == A - shares, "a finite allowance falls by exactly the burned shares";
    assert (!reverted && A == MAXUINT()) => allowance(owner, s) == max_uint256, "an infinite allowance is unchanged";
    assert !reverted => to_mathint(allowance(p, q)) == other, "no other allowance slot changes";
}

/// @property delegated_allowance_consumption_rules, infinite_allowance_sentinel_exact
rule delegatedRedeemAllowance(env e, address owner, address r, uint256 shares, address p, address q) {
    address s = e.msg.sender;
    require s != owner, "delegated";
    require p != owner || q != s, "another allowance slot";
    mathint A = allowance(owner, s);
    mathint other = allowance(p, q);
    storage before = lastStorage;
    redeem@withrevert(e, shares, r, owner);
    bool reverted = lastReverted;
    assert (A < MAXUINT() && A < to_mathint(shares)) => (reverted && lastStorage == before),
        "a finite allowance below the shares reverts with no state change";
    assert (!reverted && A < MAXUINT()) => to_mathint(allowance(owner, s)) == A - shares, "a finite allowance falls by exactly the shares";
    assert (!reverted && A == MAXUINT()) => allowance(owner, s) == max_uint256, "an infinite allowance is unchanged";
    assert !reverted => to_mathint(allowance(p, q)) == other, "no other allowance slot changes";
}

// msg.sender == owner: no allowance changes, and the outcome does not depend on allowance[owner][owner]
// (the owner first resets that slot to an arbitrary value with approve(owner, y), which changes nothing else).
/// @property delegated_allowance_consumption_rules
rule ownerSpendIgnoresAllowance(env e, env eA, uint8 k, address to, uint256 amount, uint256 y, address p, address q) {
    address o = e.msg.sender;
    require eA.msg.sender == o, "the owner sets its own self-allowance";
    mathint other = allowance(p, q);
    storage init = lastStorage;

    bool r1 = spendSharesMayRevert(e, k, o, to, amount);
    mathint bal1 = balanceOf(o);
    mathint balTo1 = balanceOf(to);
    mathint ts1 = totalSupply();
    assert !r1 => to_mathint(allowance(p, q)) == other, "an owner spend changes no allowance";

    approve(eA, o, y) at init;
    bool r2 = spendSharesMayRevert(e, k, o, to, amount);
    assert r1 == r2, "the owner's own spend does not depend on allowance[owner][owner]";
    assert !r1 => (to_mathint(balanceOf(o)) == bal1 && to_mathint(balanceOf(to)) == balTo1 && to_mathint(totalSupply()) == ts1),
        "same effect whatever allowance[owner][owner] is";
}

/// @property delegated_allowance_consumption_rules
rule transferFromAndRedeemAllowanceChecksAgree(env e, env eO, address o, address to, address r, uint256 v) {
    address s = e.msg.sender;
    require s != o, "delegated";
    require eO.msg.sender == o, "the owner sets an infinite allowance in the comparison state";
    storage init = lastStorage;

    transferFrom@withrevert(e, o, to, v);
    bool tA = lastReverted;
    redeem@withrevert(e, v, r, o) at init;
    bool rA = lastReverted;

    approve(eO, s, max_uint256) at init;
    storage withMax = lastStorage;
    transferFrom@withrevert(e, o, to, v);
    bool tM = lastReverted;
    redeem@withrevert(e, v, r, o) at withMax;
    bool rM = lastReverted;

    // With an infinite allowance the allowance check passes; whatever else could fail is unchanged.
    // So, when both calls succeed with infinite allowance, each fails under A exactly when its allowance
    // check fails, and the two checks must agree.
    assert (!tM && !rM) => (tA <=> rA), "transferFrom's allowance check passes exactly when redeem's does";
}

/// @property delegated_allowance_consumption_rules
rule transferFromAndWithdrawAllowanceChecksAgree(env e, env eO, address o, address to, address r, uint256 assets) {
    address s = e.msg.sender;
    require s != o, "delegated";
    require eO.msg.sender == o, "the owner sets an infinite allowance in the comparison state";
    storage init = lastStorage;

    approve(eO, s, max_uint256);
    storage withMax = lastStorage;
    uint256 sh = withdraw@withrevert(e, assets, r, o);
    bool wM = lastReverted;
    // The claim below is about states where the withdraw passes with an infinite allowance (antecedent
    // !wM of the assert); `sh` (the shares that withdraw burns) is only defined when it did not revert.
    require !wM, "same scope as the assert's antecedent; the return value of a reverted call is undefined";
    transferFrom@withrevert(e, o, to, sh) at withMax;
    bool tM = lastReverted;

    withdraw@withrevert(e, assets, r, o) at init;
    bool wA = lastReverted;
    transferFrom@withrevert(e, o, to, sh) at init;
    bool tA = lastReverted;

    assert (!wM && !tM) => (tA <=> wA), "transferFrom's allowance check passes exactly when withdraw's does for the same shares";
}

/* =====================================================================================
 * allowance_changed_only_by_owner_or_spending / balance_decrease_requires_owner_or_allowance
 * ===================================================================================== */

/// @property allowance_changed_only_by_owner_or_spending, balance_decrease_requires_owner_or_allowance, delegated_spend_bounded_by_allowance_across_calls
rule allowanceChangesOnlyByOwnerOrSpending(method f, env e, calldataarg args, address o, address s)
{
    mathint a0 = allowance(o, s);
    mathint n0 = nonces(o);
    f(e, args);
    mathint a1 = allowance(o, s);
    bool ownerCall = e.msg.sender == o && isApproveLike(f);
    // a successful permit for owner o increments nonces[o] (no other function writes nonces)
    bool permitForOwner = isPermit(f) && to_mathint(nonces(o)) != n0;
    bool spendBySpender = e.msg.sender == s && isSpend(f);
    assert a1 > a0 => (ownerCall || permitForOwner), "only the owner or a permit for the owner can raise an allowance";
    assert a1 < a0 => (ownerCall || permitForOwner || spendBySpender), "only the owner, a permit, or the spender's own spending lowers an allowance";
}

/// @property balance_decrease_requires_owner_or_allowance
rule balanceDecreaseRequiresOwnerOrAllowance(method f, env e, calldataarg args, address u)
{
    requireInvariant totalSupplyIsSumOfBalances();
    requireInvariant totalSupplyEqualsVaultPie();
    address s = e.msg.sender;
    mathint b0 = balanceOf(u);
    mathint a0 = allowance(u, s);
    f(e, args);
    requireSupplyIsSumAfterCall();
    mathint b1 = balanceOf(u);
    assert b1 < b0 => isBalanceMover(f), "only transfer, transferFrom, withdraw and redeem lower a balance";
    assert b1 < b0 => (s == u || a0 == MAXUINT() || a0 >= b0 - b1), "only the holder or a spender with enough allowance lowers a balance";
}

/* =====================================================================================
 * exchange_rate_independent_of_user_operations
 * ===================================================================================== */

/// @property exchange_rate_independent_of_user_operations
rule rateViewsUnchangedByAnyOperation(method f, env e, env eF, calldataarg args, uint256 s, uint256 a, address o)
{
    require eF.block.timestamp == e.block.timestamp, "within one block";
    storage init = lastStorage;
    uint256 cA0 = convertToAssets(e, s);
    uint256 cS0 = convertToShares(e, a);
    uint256 pD0 = previewDeposit(e, a);
    uint256 pM0 = previewMint(e, s);
    uint256 pW0 = previewWithdraw(e, a);
    uint256 pR0 = previewRedeem(e, s);

    f(eF, args);

    uint256 cA1 = convertToAssets@withrevert(e, s);   bool x1 = lastReverted;
    uint256 cS1 = convertToShares@withrevert(e, a);   bool x2 = lastReverted;
    uint256 pD1 = previewDeposit@withrevert(e, a);    bool x3 = lastReverted;
    uint256 pM1 = previewMint@withrevert(e, s);       bool x4 = lastReverted;
    uint256 pW1 = previewWithdraw@withrevert(e, a);   bool x5 = lastReverted;
    uint256 pR1 = previewRedeem@withrevert(e, s);     bool x6 = lastReverted;
    uint256 b1 = balanceOf(o);
    uint256 mW1 = maxWithdraw@withrevert(e, o);       bool x7 = lastReverted;

    assert !x1 && cA1 == cA0, "convertToAssets unchanged";
    assert !x2 && cS1 == cS0, "convertToShares unchanged";
    assert !x3 && pD1 == pD0, "previewDeposit unchanged";
    assert !x4 && pM1 == pM0, "previewMint unchanged";
    assert !x5 && pW1 == pW0, "previewWithdraw unchanged";
    assert !x6 && pR1 == pR0, "previewRedeem unchanged";
    // maxWithdraw per share: the value of the (new) balance at the rate in force before the operation
    uint256 mWexp = convertToAssets(e, b1) at init;
    assert !x7 && mW1 == mWexp, "maxWithdraw per share unchanged";
}

/// @property exchange_rate_independent_of_user_operations
rule totalAssetsUnchangedByLedgerOps(method f, env e, env eF, calldataarg args)
    filtered { f -> isLedgerOnly(f) }
{
    require eF.block.timestamp == e.block.timestamp, "within one block";
    uint256 t0 = totalAssets(e);
    f(eF, args);
    uint256 t1 = totalAssets@withrevert(e);
    assert !lastReverted && t1 == t0, "ledger-only operations do not change totalAssets";
}

/* =====================================================================================
 * transfer_and_transferFrom_move_exact_value
 * ===================================================================================== */

/// @property transfer_and_transferFrom_move_exact_value
rule transferExactEffects(env e, address to, uint256 v, address x, address p, address q, address n) {
    address from = e.msg.sender;
    require to != from, "transfer to another account";
    require x != from && x != to, "an unrelated account";
    requireInvariant totalSupplyIsSumOfBalances();
    mathint bF = balanceOf(from); mathint bT = balanceOf(to); mathint bX = balanceOf(x);
    mathint ts = totalSupply(); mathint al = allowance(p, q); mathint nn = nonces(n);
    mathint pie = potPie[currentContract];
    bool ret = transfer(e, to, v);
    requireSupplyIsSumAfterCall();
    assert ret, "returns true";
    assert to_mathint(balanceOf(from)) == bF - v && to_mathint(balanceOf(to)) == bT + v, "moves exactly value";
    assert to_mathint(balanceOf(x)) == bX, "no other balance changes";
    assert to_mathint(totalSupply()) == ts && to_mathint(nonces(n)) == nn && to_mathint(potPie[currentContract]) == pie,
        "totalSupply, nonces and pot.pie(SavingsDai) unchanged";
    assert to_mathint(allowance(p, q)) == al, "transfer changes no allowance";
}

/// @property transfer_and_transferFrom_move_exact_value
rule transferFromExactEffects(env e, address from, address to, uint256 v, address x, address p, address q, address n) {
    address s = e.msg.sender;
    require to != from, "transferFrom between two accounts";
    require x != from && x != to, "an unrelated account";
    require p != from || q != s, "an allowance slot other than allowance[from][msg.sender]";
    requireInvariant totalSupplyIsSumOfBalances();
    mathint bF = balanceOf(from); mathint bT = balanceOf(to); mathint bX = balanceOf(x);
    mathint ts = totalSupply(); mathint al = allowance(p, q); mathint nn = nonces(n);
    mathint pie = potPie[currentContract];
    bool ret = transferFrom(e, from, to, v);
    requireSupplyIsSumAfterCall();
    assert ret, "returns true";
    assert to_mathint(balanceOf(from)) == bF - v && to_mathint(balanceOf(to)) == bT + v, "moves exactly value";
    assert to_mathint(balanceOf(x)) == bX, "no other balance changes";
    assert to_mathint(totalSupply()) == ts && to_mathint(nonces(n)) == nn && to_mathint(potPie[currentContract]) == pie,
        "totalSupply, nonces and pot.pie(SavingsDai) unchanged";
    assert to_mathint(allowance(p, q)) == al, "only allowance[from][msg.sender] may change";
}

/* =====================================================================================
 * self_transfer_neutral
 * ===================================================================================== */

/// @property self_transfer_neutral
rule selfTransferNeutral(env e, uint256 v, address x) {
    address u = e.msg.sender;
    require validRecipient(u),
        "the sender is a valid recipient: address(0) has no key and sends no transactions; SavingsDai never calls its own transfer (its only outgoing calls go to Pot/Vat/DaiJoin/Dai)";
    require e.msg.value == 0, "transfer is non-payable";
    require to_mathint(v) <= to_mathint(balanceOf(u)), "premise: v <= balance";
    mathint bX = balanceOf(x);
    mathint ts = totalSupply();
    transfer@withrevert(e, u, v);
    assert !lastReverted, "a self-transfer within the balance succeeds";
    assert to_mathint(balanceOf(x)) == bX && to_mathint(totalSupply()) == ts, "every balance and totalSupply unchanged";
}

/// @property self_transfer_neutral
rule selfTransferFromNeutral(env e, address from, uint256 v, address x, address p, address q) {
    address s = e.msg.sender;
    require validRecipient(from), "narrower companion: from is a valid recipient (from not in {address(0), SavingsDai}); the full premise set without this require is selfTransferFromNeutralAnyFrom";
    require e.msg.value == 0, "transferFrom is non-payable";
    require to_mathint(v) <= to_mathint(balanceOf(from)), "premise: v <= balance";
    mathint A = allowance(from, s);
    bool allowanceOk = s == from || A == MAXUINT() || A >= to_mathint(v);
    require p != from || q != s, "another allowance slot";
    mathint bX = balanceOf(x);
    mathint ts = totalSupply();
    mathint other = allowance(p, q);
    transferFrom@withrevert(e, from, from, v);
    bool reverted = lastReverted;
    assert s == from => !reverted, "the owner's transferFrom(from, from, v) within the balance succeeds";
    assert reverted <=> !allowanceOk,
        "a delegated from == to transfer succeeds exactly when the allowance covers v, like any other delegated transfer";
    assert to_mathint(balanceOf(x)) == bX && to_mathint(totalSupply()) == ts, "every balance and totalSupply unchanged";
    assert (!reverted && s != from && A < MAXUINT()) => to_mathint(allowance(from, s)) == A - v, "a delegated self-transfer consumes allowance";
    assert (s == from || A == MAXUINT()) => to_mathint(allowance(from, s)) == A, "no allowance consumed by the owner or from an infinite allowance";
    assert to_mathint(allowance(p, q)) == other, "no other allowance changes";
}

// Companion of selfTransferFromNeutral without the validRecipient(from) require: the property's own
// premises only (v <= balance, allowance sufficient or infinite or s == from). noSharesAtZeroOrVault only
// keeps the start state reachable. Expected to be VIOLATED for from in {address(0), SavingsDai}
// (transferFrom reverts on SavingsDai/invalid-address), a conflict with transfer_invalid_recipient_reverts.
/// @property self_transfer_neutral
rule selfTransferFromNeutralAnyFrom(env e, address from, uint256 v, address x) {
    requireInvariant noSharesAtZeroOrVault();
    address s = e.msg.sender;
    require e.msg.value == 0, "transferFrom is non-payable";
    require to_mathint(v) <= to_mathint(balanceOf(from)), "premise: v <= balance";
    mathint A = allowance(from, s);
    require s == from || A == MAXUINT() || A >= to_mathint(v), "premise: allowance sufficient or infinite, or s == from";
    mathint bX = balanceOf(x);
    mathint ts = totalSupply();
    transferFrom@withrevert(e, from, from, v);
    assert !lastReverted, "transferFrom(from, from, v) within the balance and allowance succeeds";
    assert to_mathint(balanceOf(x)) == bX && to_mathint(totalSupply()) == ts, "every balance and totalSupply unchanged";
}

/* =====================================================================================
 * insufficient_balance_reverts_atomically
 * ===================================================================================== */

// Atomicity: `lastStorage == before` compares all contracts' storage AND every ghost, so it also checks
// that the Maker model's state (pot.pie, Vat dai, DAI balances, allowances) is rolled back.
/// @property insufficient_balance_reverts_atomically
rule transferInsufficientBalanceReverts(env e, address to, uint256 v) {
    require to_mathint(v) > to_mathint(balanceOf(e.msg.sender)), "debit exceeds the balance";
    storage before = lastStorage;
    transfer@withrevert(e, to, v);
    assert lastReverted, "reverts";
    assert lastStorage == before, "no state change";
}

/// @property insufficient_balance_reverts_atomically
rule transferFromInsufficientBalanceReverts(env e, address from, address to, uint256 v) {
    require to_mathint(v) > to_mathint(balanceOf(from)), "debit exceeds the balance";
    storage before = lastStorage;
    transferFrom@withrevert(e, from, to, v);
    assert lastReverted, "reverts";
    assert lastStorage == before, "no state change (including allowance[from][msg.sender])";
}

/// @property insufficient_balance_reverts_atomically
rule redeemInsufficientBalanceReverts(env e, uint256 shares, address r, address owner) {
    require to_mathint(shares) > to_mathint(balanceOf(owner)), "debit exceeds the balance";
    storage before = lastStorage;
    redeem@withrevert(e, shares, r, owner);
    assert lastReverted, "reverts";
    assert lastStorage == before, "no state change (balances, supply, allowances, pot.pie, Vat/DAI)";
}

/// @property insufficient_balance_reverts_atomically
rule withdrawInsufficientBalanceReverts(env e, uint256 assets, address r, address owner) {
    mathint bal = balanceOf(owner);
    mathint chi = chiUsed(e);
    // shares withdraw would debit: ceil(assets * RAY / chi) at the rate it uses
    mathint expectedShares = chi > 0 ? (assets * RAY() + chi - 1) / chi : 0;
    require expectedShares > bal, "debit exceeds the balance";
    storage before = lastStorage;
    withdraw@withrevert(e, assets, r, owner);
    assert lastReverted, "reverts";
    assert lastStorage == before, "no state change (balances, supply, allowances, pot.pie, Vat/DAI)";
}

/// @property insufficient_balance_reverts_atomically
rule withdrawNeverDebitsMoreThanBalance(env e, uint256 assets, address r, address owner) {
    mathint bal = balanceOf(owner);
    uint256 sh = withdraw(e, assets, r, owner);
    assert to_mathint(sh) <= bal, "a successful withdraw never debits more shares than the owner holds";
}

/* =====================================================================================
 * approve_sets_exact_value
 * ===================================================================================== */

/// @property approve_sets_exact_value
rule approveSetsExactValue(env e, address sp, uint256 v, address p, address q, address u) {
    address o = e.msg.sender;
    require p != o || q != sp, "another allowance slot";
    mathint other = allowance(p, q);
    mathint bU = balanceOf(u);
    mathint ts = totalSupply();
    bool ret = approve(e, sp, v);
    assert ret, "returns true";
    assert allowance(o, sp) == v, "sets exactly value";
    assert to_mathint(allowance(p, q)) == other && to_mathint(balanceOf(u)) == bU && to_mathint(totalSupply()) == ts,
        "no other allowance, balance or totalSupply changes";
}

/* =====================================================================================
 * share_transfer_liveness  (Maker ghosts are unconstrained: any Pot/Vat/DaiJoin/DAI state,
 * including Maker shutdown, and any state a recipient or third party could have produced)
 * ===================================================================================== */

/// @property share_transfer_liveness
rule transferLiveness(env e, address to, uint256 v) {
    require e.msg.value == 0, "transfer is non-payable";
    require validRecipient(to), "premise: to is not address(0) or SavingsDai";
    require to_mathint(balanceOf(e.msg.sender)) >= to_mathint(v), "premise: balanceOf[u] >= v";
    transfer@withrevert(e, to, v);
    assert !lastReverted, "a holder can always transfer within its balance";
}

/// @property share_transfer_liveness
rule transferFromLiveness(env e, address from, address to, uint256 v) {
    require e.msg.value == 0, "transferFrom is non-payable";
    require validRecipient(to), "premise: to is not address(0) or SavingsDai";
    require to_mathint(balanceOf(from)) >= to_mathint(v), "premise: balanceOf[from] >= v";
    mathint A = allowance(from, e.msg.sender);
    require A >= to_mathint(v) || A == MAXUINT(), "premise: allowance >= v or infinite";
    transferFrom@withrevert(e, from, to, v);
    assert !lastReverted, "a spender can always transferFrom within balance and allowance";
}

/* =====================================================================================
 * transfer_invalid_recipient_reverts
 * ===================================================================================== */

/// @property transfer_invalid_recipient_reverts
rule transferInvalidRecipientReverts(env e, address to, uint256 v) {
    require !validRecipient(to), "to is address(0) or SavingsDai";
    storage before = lastStorage;
    transfer@withrevert(e, to, v);
    assert lastReverted, "reverts";
    assert lastStorage == before, "all state unchanged";
}

/// @property transfer_invalid_recipient_reverts
rule transferFromInvalidRecipientReverts(env e, address from, address to, uint256 v) {
    require !validRecipient(to), "to is address(0) or SavingsDai";
    storage before = lastStorage;
    transferFrom@withrevert(e, from, to, v);
    assert lastReverted, "reverts";
    assert lastStorage == before, "all state unchanged";
}

/* =====================================================================================
 * transferFrom_by_owner_equals_transfer
 * ===================================================================================== */

/// @property transferFrom_by_owner_equals_transfer
rule transferFromByOwnerEqualsTransfer(env e, address to, uint256 v, address x, address p, address q) {
    address u = e.msg.sender;
    mathint al = allowance(p, q);
    bool live = e.msg.value == 0 && validRecipient(to) && to_mathint(balanceOf(u)) >= to_mathint(v);
    storage init = lastStorage;

    transferFrom@withrevert(e, u, to, v);
    bool r1 = lastReverted;
    mathint bX1 = balanceOf(x);
    mathint ts1 = totalSupply();
    mathint al1 = allowance(p, q);

    transfer@withrevert(e, to, v) at init;
    bool r2 = lastReverted;

    assert live => !r1, "succeeds whenever balance >= v and to is valid, whatever allowance[from][from] is";
    assert r1 <=> r2, "same reverts as transfer";
    assert !r1 => (to_mathint(balanceOf(x)) == bX1 && to_mathint(totalSupply()) == ts1), "same balances and totalSupply as transfer";
    assert !r1 => al1 == al, "leaves every allowance unchanged";
}

/* =====================================================================================
 * zero_value_transfer_allowed
 * ===================================================================================== */

/// @property zero_value_transfer_allowed
rule zeroValueTransferAllowed(env e, address to, address x, address p, address q) {
    require e.msg.value == 0, "transfer is non-payable";
    require validRecipient(to), "premise: a valid recipient";
    mathint bX = balanceOf(x);
    mathint al = allowance(p, q);
    transfer@withrevert(e, to, 0);
    assert !lastReverted, "transfer(to, 0) succeeds, even with zero balance";
    assert to_mathint(balanceOf(x)) == bX && to_mathint(allowance(p, q)) == al, "no balance or allowance changes";
}

/// @property zero_value_transfer_allowed
rule zeroValueTransferFromAllowed(env e, address from, address to, address x, address p, address q) {
    require e.msg.value == 0, "transferFrom is non-payable";
    require validRecipient(to), "premise: a valid recipient";
    mathint bX = balanceOf(x);
    mathint al = allowance(p, q);
    transferFrom@withrevert(e, from, to, 0);
    assert !lastReverted, "transferFrom(from, to, 0) succeeds, even with zero balance and zero allowance";
    assert to_mathint(balanceOf(x)) == bX && to_mathint(allowance(p, q)) == al, "no balance or allowance changes";
}
