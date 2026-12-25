import "summaries/SavingsDai_base_summaries.spec";
import "summaries/SavingsDai_call_resolution.spec";
import "summaries/SavingsDai_external_model.spec";

/// Sum of all sDAI balances, maintained by a store hook on balanceOf.
/// Every method that writes a balance (transfer, transferFrom, _mint, _burn)
/// triggers it; no method writes balanceOf outside those paths.
/// The ghost tracks the sum modulo 2^256, matching the unchecked balance
/// arithmetic. It equals the mathematical sum whenever no uint256 overflow
/// occurs, which is the design's stated arithmetic-bound assumption.
ghost uint256 gSumBalances {
    init_state axiom gSumBalances == 0;
}

hook Sstore balanceOf[KEY address a] uint256 newVal (uint256 oldVal) {
    gSumBalances = require_uint256((gSumBalances + newVal - oldVal + 2^256) % (2^256));
}

/// @property share_pot_conservation
invariant share_pot_conservation()
    currentContract.totalSupply == gPotPie;

/// @property share_ledger_conservation
invariant share_ledger_conservation()
    currentContract.totalSupply == gSumBalances;
