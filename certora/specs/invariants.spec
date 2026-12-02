/*
 * Structural invariants of SavingsDai (unit `invariants`).
 * Owner: the `invariants` generator. Other specs import this file and `requireInvariant` the five
 * invariants below by name: totalSupplyIsSumOfBalances, totalSupplyEqualsVaultPie,
 * noSharesAtZeroOrVault, vaultDaiAllowanceToDaiJoinIsMax, vaultVatAuthorisationsPersist.
 *
 * Contract state is read by direct storage access (currentContract.totalSupply,
 * currentContract.balanceOf[a]). The methods block holds only the constructor-scoped catch-unresolved
 * entry for the constructor's two vat.hope calls.
 *
 * SCENE REQUIREMENT: this file declares `using VatHopeMock as vatHopeMock`, so every conf whose spec
 * imports it must list certora/mocks/VatHopeMock.sol in `files`. This file is the ONLY place that
 * declares that `using`, the constructor entry and the Sstore hook on vatHopeMock.can: importers must
 * not declare them again.
 */
import "summaries/SavingsDai_base_summaries.spec";
import "summaries/SavingsDai_call_resolution.spec";
import "maker_model.spec";

// Spec-only contract certora/mocks/VatHopeMock.sol: `hope(usr) { can[msg.sender][usr] = 1; }`, body
// identical to dss vat.sol (makerdao/dss @ fa4f663, src/vat.sol) `hope`, plus the same `can` mapping.
using VatHopeMock as vatHopeMock;

methods {
    // Constructor's `vat.hope(address(daiJoin))` and `vat.hope(address(pot))` (SavingsDai.sol:97-98).
    // In round 1 the Prover reported these two calls with callee "[?].[?]" and no selector, so the model's
    // `_.hope` summary (maker_model.spec, vatHopeCVL) did not match them and the default AUTO summary
    // havocked every ghost mid-constructor. This entry applies only to calls in the constructor whose
    // callee/selector the Prover cannot resolve; it dispatches on the call's actual selector at run time to
    // VatHopeMock.hope, whose body is dss vat.sol `hope`: `can[msg.sender][usr] = 1`, nothing else (no
    // callback, no other storage, no return data). The Sstore hook below copies that write into the
    // model's vatCan, so the effect is exactly vatHopeCVL(SavingsDai, usr), the dss behaviour.
    // `default NONDET` covers only an unresolved constructor call whose selector is not hope(address):
    // the constructor source has no such call (daiJoin.vat(), daiJoin.dai() and dai.approve are resolved
    // to the model), so the default is never reached; which mechanism takes effect is recorded from the
    // call-resolution report in the commentary.
    unresolved external in SavingsDai.constructor(address,address) => DISPATCH [vatHopeMock.hope(address)] default NONDET;
}

// VatHopeMock (dss vat.sol hope) storage write -> the model's Vat.can ghost (vatCan[a][b] <=> can[a][b] != 0).
hook Sstore vatHopeMock.can[KEY address a][KEY address b] uint256 v {
    vatCan[a][b] = v != 0;
}

/* ---------------- sum of balances ghost ---------------- */

// Sum of SavingsDai.balanceOf[a] over all addresses a. It mirrors contract storage, so it is NOT
// persistent: it reverts together with storage.
// init_state: before the constructor runs, all of SavingsDai's storage is zero (the constructor does
// not write balanceOf), so the sum is 0.
ghost mathint sumOfBalances {
    init_state axiom sumOfBalances == 0;
}

// Every write to balanceOf[a] changes the sum by (new - old), computed in mathint, so a wrapped
// unchecked addition/subtraction shows up as a +-2^256 jump of the sum.
hook Sstore balanceOf[KEY address a] uint256 newV (uint256 oldV) {
    sumOfBalances = sumOfBalances + newV - oldV;
}

// A single balance is one summand of the sum of all balances, and every summand is a uint256 >= 0,
// so sumOfBalances >= balanceOf[a] for every a. (sumOfBalances is exactly that sum: it starts at the
// sum 0 and every write to balanceOf goes through the Sstore hook above.)
hook Sload uint256 v balanceOf[KEY address a] {
    require sumOfBalances >= to_mathint(v), "each balanceOf[a] is a non-negative summand of sumOfBalances";
}

/* ---------------- invariants ---------------- */

/// @property total_supply_equals_sum_of_balances
invariant totalSupplyIsSumOfBalances()
    to_mathint(currentContract.totalSupply) == sumOfBalances
    {
        preserved with (env e) {
            // _mint's unchecked `totalSupply + shares` cannot wrap because the vault's Pot pie equals
            // totalSupply and Pot.join adds `shares` to it with a checked add (proven separately).
            requireInvariant totalSupplyEqualsVaultPie();
        }
    }

// Consequence stated in the property: no single balance exceeds totalSupply.
/// @property total_supply_equals_sum_of_balances
rule balanceAtMostTotalSupply(env e, address a) {
    requireInvariant totalSupplyIsSumOfBalances();
    uint256 bal = balanceOf@withrevert(e, a);
    bool reverted = lastReverted;
    assert !reverted => bal <= currentContract.totalSupply,
        "a balance can never exceed totalSupply";
}

/// @property total_supply_equals_vault_pie
invariant totalSupplyEqualsVaultPie()
    currentContract.totalSupply == potPie[currentContract]
    {
        preserved constructor() {
            // Trust assumption (Maker state at deployment), dss pot.sol: pie[usr] is written only by
            // Pot.join and Pot.exit, both on usr = msg.sender. No code can run with SavingsDai's address
            // as msg.sender before SavingsDai's constructor (the address has no code and no key), so
            // pie[SavingsDai] == 0 when the constructor starts. The constructor itself never calls the Pot
            // to join/exit.
            require potPie[currentContract] == 0,
                "dss pot.sol: pie[a] only changes via join/exit by msg.sender a; SavingsDai's address cannot have called the Pot before deployment";
        }
    }

/// @property no_shares_at_zero_or_vault_address
invariant noSharesAtZeroOrVault()
    currentContract.balanceOf[0] == 0 && currentContract.balanceOf[currentContract] == 0;

// Consequence stated in the property: transferFrom from address(0) or from SavingsDai with v > 0 always reverts.
/// @property no_shares_at_zero_or_vault_address
rule transferFromZeroOrVaultReverts(env e, address from, address to, uint256 v) {
    requireInvariant noSharesAtZeroOrVault();
    require from == 0 || from == currentContract, "the property is about these two senders";
    require v > 0, "the property is about a positive amount";
    transferFrom@withrevert(e, from, to, v);
    assert lastReverted, "transferFrom from address(0) or SavingsDai with v > 0 must revert";
}

// Base case = the constructor (which calls dai.approve(daiJoin, max) and ignores the bool it returns)
// leaves the allowance at max; induction step = every SavingsDai method keeps it at max.
/// @property daijoin_dai_allowance_max_and_never_lowered
invariant vaultDaiAllowanceToDaiJoinIsMax()
    daiAllow[currentContract][currentContract.daiJoin] == max_uint256;

// Base case = the constructor calls vat.hope(daiJoin) and vat.hope(pot) (dss: can[SavingsDai][usr] = 1);
// induction step = no SavingsDai method ever calls vat.nope (see also vaultVatAuthorisationsNeverRevoked).
/// @property vault_vat_authorisations_persist
invariant vaultVatAuthorisationsPersist()
    vatCan[currentContract][currentContract.daiJoin] && vatCan[currentContract][currentContract.pot];

// Induction step of vaultVatAuthorisationsPersist on its own, for every SavingsDai entry point: once set,
// neither authorisation is ever cleared (no entry point calls vat.nope).
/// @property vault_vat_authorisations_persist
rule vaultVatAuthorisationsNeverRevoked(env e, method f, calldataarg args) {
    bool canJoinBefore = vatCan[currentContract][currentContract.daiJoin];
    bool canPotBefore = vatCan[currentContract][currentContract.pot];
    f(e, args);
    assert canJoinBefore => vatCan[currentContract][currentContract.daiJoin], "vat.can(SavingsDai, daiJoin) was revoked";
    assert canPotBefore => vatCan[currentContract][currentContract.pot], "vat.can(SavingsDai, pot) was revoked";
}
