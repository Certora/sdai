import "summaries/SavingsDai_base_summaries.spec";
import "summaries/SavingsDai_call_resolution.spec";
import "summaries/SavingsDai_external_model.spec";

/// @property permit_success_sets_allowance_and_increments_nonce
rule permit_success_effects(env e, address owner, address spender, uint256 value, uint256 deadline, bytes signature) {
    uint256 nonceBefore = currentContract.nonces[owner];
    // design premise: the nonce does not wrap
    require nonceBefore < max_uint256, "no nonce wrap";
    uint256 ownerBalanceBefore = currentContract.balanceOf[owner];
    uint256 supplyBefore = currentContract.totalSupply;
    permit(e, owner, spender, value, deadline, signature);
    assert currentContract.allowance[owner][spender] == value, "a successful permit must set exactly value";
    assert currentContract.nonces[owner] == nonceBefore + 1, "a successful permit must increment the nonce once";
    assert currentContract.balanceOf[owner] == ownerBalanceBefore, "permit must not move shares";
    assert currentContract.totalSupply == supplyBefore, "permit must not change supply";
}

/// @property permit_failure_atomic
rule permit_failure_atomic(env e, address owner, address spender, uint256 value, uint256 deadline, bytes signature) {
    uint256 nonceBefore = currentContract.nonces[owner];
    uint256 allowanceBefore = currentContract.allowance[owner][spender];
    uint256 ownerBalanceBefore = currentContract.balanceOf[owner];
    uint256 supplyBefore = currentContract.totalSupply;
    permit@withrevert(e, owner, spender, value, deadline, signature);
    assert lastReverted => currentContract.nonces[owner] == nonceBefore, "a reverted permit must not advance the nonce";
    assert lastReverted => currentContract.allowance[owner][spender] == allowanceBefore, "a reverted permit must not set an allowance";
    assert lastReverted => currentContract.balanceOf[owner] == ownerBalanceBefore, "a reverted permit must not move shares";
    assert lastReverted => currentContract.totalSupply == supplyBefore, "a reverted permit must not change supply";
}

/// @property permit_expired_reverts
rule permit_expired_reverts(env e, address owner, address spender, uint256 value, uint256 deadline, bytes signature) {
    uint256 nonceBefore = currentContract.nonces[owner];
    uint256 allowanceBefore = currentContract.allowance[owner][spender];
    // premise: the deadline has passed
    require e.block.timestamp > deadline, "the property is about an expired permit";
    permit@withrevert(e, owner, spender, value, deadline, signature);
    assert lastReverted, "an expired permit must revert";
    assert currentContract.nonces[owner] == nonceBefore, "an expired permit must not advance the nonce";
    assert currentContract.allowance[owner][spender] == allowanceBefore, "an expired permit must not set an allowance";
}

/// @property permit_zero_owner_reverts
rule permit_zero_owner_reverts(env e, address spender, uint256 value, uint256 deadline, bytes signature) {
    uint256 allowanceBefore = currentContract.allowance[0][spender];
    uint256 nonceBefore = currentContract.nonces[0];
    // premise: the deadline has not passed, so the zero-owner check is reached
    require e.block.timestamp <= deadline, "the deadline check does not fire first";
    permit@withrevert(e, 0, spender, value, deadline, signature);
    assert lastReverted, "a permit for the zero owner must revert";
    assert currentContract.allowance[0][spender] == allowanceBefore, "a zero-owner permit must not set an allowance";
    assert currentContract.nonces[0] == nonceBefore, "a zero-owner permit must not advance the nonce";
}

/// @property permit_replay_protection
rule permit_replay_protection(env e, address owner, address spender, uint256 value, uint256 deadline, bytes signature) {
    uint256 nonceBefore = currentContract.nonces[owner];
    require nonceBefore < max_uint256, "no nonce wrap";
    permit(e, owner, spender, value, deadline, signature);
    // the second call uses the same signature and arguments, so its digest differs only in the nonce
    permit@withrevert(e, owner, spender, value, deadline, signature);
    assert lastReverted, "a signature accepted once must not be accepted again";
}
