import "summaries/SavingsDai_base_summaries.spec";
import "summaries/SavingsDai_call_resolution.spec";
import "summaries/SavingsDai_external_model.spec";

/// @property transfer_exact_and_supply_preserved
rule transfer_exact_and_supply_preserved(env e, address to, uint256 value) {
    address sender = e.msg.sender;
    // follows from the design's share-ledger conservation (totalSupply == sum of balances):
    // two nonnegative balances cannot exceed the total. It rules out an infeasible
    // prestate in which the unchecked receiver addition would wrap.
    require to == sender || currentContract.balanceOf[to] + currentContract.balanceOf[sender] <= currentContract.totalSupply, "design share-ledger conservation";
    uint256 senderBefore = currentContract.balanceOf[sender];
    uint256 toBefore = currentContract.balanceOf[to];
    uint256 supplyBefore = currentContract.totalSupply;
    transfer(e, to, value);
    uint256 senderAfter = currentContract.balanceOf[sender];
    uint256 toAfter = currentContract.balanceOf[to];
    if (to == sender) {
        // the code writes sender, then adds to the same slot: net neutral
        assert senderAfter == senderBefore, "self-transfer must not change the balance";
    } else {
        assert senderAfter == senderBefore - value, "sender must lose exactly value";
        assert toAfter == toBefore + value, "receiver must gain exactly value";
    }
    assert currentContract.totalSupply == supplyBefore, "totalSupply must not change";
}

/// @property transfer_rejects_invalid_receiver
rule transfer_rejects_zero_receiver(env e, uint256 value) {
    address sender = e.msg.sender;
    uint256 balanceBefore = currentContract.balanceOf[sender];
    uint256 supplyBefore = currentContract.totalSupply;
    transfer@withrevert(e, 0, value);
    assert lastReverted, "transfer to zero must revert";
    assert currentContract.balanceOf[sender] == balanceBefore, "reverted transfer must not move shares";
    assert currentContract.totalSupply == supplyBefore, "reverted transfer must not change supply";
}

/// @property transfer_rejects_invalid_receiver
rule transfer_rejects_self_receiver(env e, uint256 value) {
    address sender = e.msg.sender;
    uint256 balanceBefore = currentContract.balanceOf[sender];
    uint256 supplyBefore = currentContract.totalSupply;
    transfer@withrevert(e, currentContract, value);
    assert lastReverted, "transfer to the vault itself must revert";
    assert currentContract.balanceOf[sender] == balanceBefore, "reverted transfer must not move shares";
    assert currentContract.totalSupply == supplyBefore, "reverted transfer must not change supply";
}

/// @property transfer_insufficient_balance_reverts_atomically
rule transfer_insufficient_balance_reverts_atomically(env e, address to, uint256 value) {
    address sender = e.msg.sender;
    uint256 balanceBefore = currentContract.balanceOf[sender];
    uint256 toBefore = currentContract.balanceOf[to];
    uint256 supplyBefore = currentContract.totalSupply;
    // premise: a valid receiver and a genuine shortfall, so the revert is the balance check
    require to != 0 && to != currentContract, "valid receiver";
    require balanceBefore < value, "the property is about a real shortfall";
    transfer@withrevert(e, to, value);
    assert lastReverted, "transfer of more than the balance must revert";
    assert currentContract.balanceOf[sender] == balanceBefore, "reverted transfer must not move shares";
    assert currentContract.balanceOf[to] == toBefore, "reverted transfer must not move shares";
    assert currentContract.totalSupply == supplyBefore, "reverted transfer must not change supply";
}

/// @property transfer_to_self_is_accounting_neutral
rule transfer_to_self_is_accounting_neutral(env e, uint256 value) {
    address sender = e.msg.sender;
    // premise: the transfer succeeds (the property is about a successful self-transfer)
    require currentContract.balanceOf[sender] >= value, "successful transfer";
    uint256 balanceBefore = currentContract.balanceOf[sender];
    uint256 supplyBefore = currentContract.totalSupply;
    transfer(e, sender, value);
    assert currentContract.balanceOf[sender] == balanceBefore, "self-transfer must be balance neutral";
    assert currentContract.totalSupply == supplyBefore, "self-transfer must not change supply";
}

/// @property transferFrom_exact_and_supply_preserved
rule transferFrom_exact_and_supply_preserved(env e, address from, address to, uint256 value) {
    address caller = e.msg.sender;
    require to == from || currentContract.balanceOf[to] + currentContract.balanceOf[from] <= currentContract.totalSupply, "design share-ledger conservation";
    uint256 fromBefore = currentContract.balanceOf[from];
    uint256 toBefore = currentContract.balanceOf[to];
    uint256 supplyBefore = currentContract.totalSupply;
    transferFrom(e, from, to, value);
    uint256 fromAfter = currentContract.balanceOf[from];
    uint256 toAfter = currentContract.balanceOf[to];
    if (to == from) {
        assert fromAfter == fromBefore, "self-transfer must not change the balance";
    } else {
        assert fromAfter == fromBefore - value, "from must lose exactly value";
        assert toAfter == toBefore + value, "to must gain exactly value";
    }
    assert currentContract.totalSupply == supplyBefore, "totalSupply must not change";
}

/// @property transferFrom_finite_allowance_consumed_exactly
rule transferFrom_finite_allowance_consumed_exactly(env e, address from, address to, uint256 value) {
    address caller = e.msg.sender;
    uint256 allowed = currentContract.allowance[from][caller];
    uint256 supplyBefore = currentContract.totalSupply;
    // premises: a delegated call that the allowance and balance permit
    require caller != from, "a delegated transfer";
    require allowed != max_uint256 && allowed >= value, "a sufficient finite allowance";
    require currentContract.balanceOf[from] >= value, "a sufficient balance";
    require to != 0 && to != currentContract, "a valid receiver";
    transferFrom(e, from, to, value);
    assert currentContract.allowance[from][caller] == allowed - value, "allowance must drop by exactly value";
    assert currentContract.totalSupply == supplyBefore, "totalSupply must not change";
}

/// @property transferFrom_infinite_allowance_unchanged
rule transferFrom_infinite_allowance_unchanged(env e, address from, address to, uint256 value) {
    address caller = e.msg.sender;
    // premises: a delegated call with an infinite allowance that succeeds
    require caller != from, "a delegated transfer";
    require currentContract.allowance[from][caller] == max_uint256, "an infinite allowance";
    require currentContract.balanceOf[from] >= value, "a sufficient balance";
    require to != 0 && to != currentContract, "a valid receiver";
    transferFrom(e, from, to, value);
    assert currentContract.allowance[from][caller] == max_uint256, "infinite allowance must stay infinite";
}

/// @property transferFrom_self_consumes_no_allowance
rule transferFrom_self_consumes_no_allowance(env e, address to, uint256 value) {
    address caller = e.msg.sender;
    uint256 allowedBefore = currentContract.allowance[caller][caller];
    // premise: the caller transfers its own shares and the balance permits it
    require currentContract.balanceOf[caller] >= value, "a sufficient balance";
    require to != 0 && to != currentContract, "a valid receiver";
    transferFrom(e, caller, to, value);
    assert currentContract.allowance[caller][caller] == allowedBefore, "self transferFrom must not consume allowance";
}

/// @property transferFrom_insufficient_allowance_reverts_atomically
rule transferFrom_insufficient_allowance_reverts_atomically(env e, address from, address to, uint256 value) {
    address caller = e.msg.sender;
    uint256 allowed = currentContract.allowance[from][caller];
    uint256 fromBefore = currentContract.balanceOf[from];
    uint256 toBefore = currentContract.balanceOf[to];
    uint256 supplyBefore = currentContract.totalSupply;
    // premises: a delegated call with enough balance but too little allowance
    require caller != from, "a delegated transfer";
    require allowed != max_uint256 && allowed < value, "an insufficient finite allowance";
    require currentContract.balanceOf[from] >= value, "a sufficient balance";
    require to != 0 && to != currentContract, "a valid receiver";
    transferFrom@withrevert(e, from, to, value);
    assert lastReverted, "transferFrom without enough allowance must revert";
    assert currentContract.allowance[from][caller] == allowed, "reverted transferFrom must not consume allowance";
    assert currentContract.balanceOf[from] == fromBefore, "reverted transferFrom must not move shares";
    assert currentContract.balanceOf[to] == toBefore, "reverted transferFrom must not move shares";
    assert currentContract.totalSupply == supplyBefore, "reverted transferFrom must not change supply";
}

/// @property transfer_unrelated_balances_unchanged
rule transfer_unrelated_balances_unchanged(env e, address to, uint256 value, address other) {
    address sender = e.msg.sender;
    // premise: other is not a party to the transfer
    require other != sender && other != to, "a bystander account";
    uint256 otherBefore = currentContract.balanceOf[other];
    transfer(e, to, value);
    assert currentContract.balanceOf[other] == otherBefore, "a transfer must not move a bystander's shares";
}

/// @property transfer_unrelated_balances_unchanged
rule transferFrom_unrelated_balances_unchanged(env e, address from, address to, uint256 value, address other) {
    // premise: other is not a party to the transfer
    require other != from && other != to, "a bystander account";
    uint256 otherBefore = currentContract.balanceOf[other];
    transferFrom(e, from, to, value);
    assert currentContract.balanceOf[other] == otherBefore, "a transferFrom must not move a bystander's shares";
}

/// @property approve_replaces_only_callers_allowance
rule approve_replaces_only_callers_allowance(env e, address spender, uint256 value, address otherOwner, address otherSpender) {
    address caller = e.msg.sender;
    // premise: the "other" allowance is a different slot from the one approve writes
    require otherOwner != caller || otherSpender != spender, "a different allowance slot";
    uint256 otherBefore = currentContract.allowance[otherOwner][otherSpender];
    uint256 supplyBefore = currentContract.totalSupply;
    uint256 callerBalanceBefore = currentContract.balanceOf[caller];
    approve(e, spender, value);
    assert currentContract.allowance[caller][spender] == value, "approve must set exactly value";
    assert currentContract.allowance[otherOwner][otherSpender] == otherBefore, "approve must not touch another allowance";
    assert currentContract.totalSupply == supplyBefore, "approve must not change supply";
    assert currentContract.balanceOf[caller] == callerBalanceBefore, "approve must not change balances";
}

/// @property increase_allowance_exact
rule increase_allowance_exact(env e, address spender, uint256 addedValue) {
    address caller = e.msg.sender;
    uint256 allowedBefore = currentContract.allowance[caller][spender];
    // premise: the addition does not overflow (otherwise the call reverts)
    require allowedBefore + addedValue <= max_uint256, "no overflow";
    increaseAllowance(e, spender, addedValue);
    assert currentContract.allowance[caller][spender] == allowedBefore + addedValue, "increaseAllowance must add exactly addedValue";
}

/// @property decrease_allowance_exact_and_below_zero_reverts
rule decrease_allowance_exact(env e, address spender, uint256 subtractedValue) {
    address caller = e.msg.sender;
    uint256 allowedBefore = currentContract.allowance[caller][spender];
    // premise: the allowance covers the subtraction (otherwise the call reverts, covered below)
    require allowedBefore >= subtractedValue, "no underflow";
    decreaseAllowance(e, spender, subtractedValue);
    assert currentContract.allowance[caller][spender] == allowedBefore - subtractedValue, "decreaseAllowance must subtract exactly subtractedValue";
}

/// @property decrease_allowance_exact_and_below_zero_reverts
rule decrease_allowance_below_zero_reverts(env e, address spender, uint256 subtractedValue) {
    address caller = e.msg.sender;
    uint256 allowedBefore = currentContract.allowance[caller][spender];
    // premise: the subtraction would go below zero
    require allowedBefore < subtractedValue, "the property is about a real underflow";
    decreaseAllowance@withrevert(e, spender, subtractedValue);
    assert lastReverted, "decreaseAllowance below zero must revert";
    assert currentContract.allowance[caller][spender] == allowedBefore, "reverted decreaseAllowance must not change the allowance";
}
