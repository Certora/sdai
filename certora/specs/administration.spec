import "summaries/SUsds_base_summaries.spec";
import "summaries/SUsds_call_resolution.spec";
import "erc7201.spec";
import "summaries/SUsds_difficulty_summaries.spec";
// Structural invariants (owned by the invariants unit). Its hooks on SUsds.wards also give the "is a
// ward" mirror invG_isWard used by deny_cannot_remove_last_ward (a second hook on wards would clash).
import "invariants.spec";

// Administration unit: wards / rely / deny / file("ssr") of src/SUsds.sol.
// upgradeToAndCall is DELETEd by summaries/UUPSUpgradeable.spec (imported through the base summaries),
// so it is absent from every parametric rule here; the upgrade-related parts of the properties live in
// certora/specs/administration-upgrade.spec, which does not import the base summaries.
// The overflow-only property accepted_ssr_keeps_drip_live needs the REAL _rpow and lives in
// certora/specs/administration-rpow.spec, which does not import the _rpow summary.


// ---------------------------------------------------------------------------------------------
// Definitions
// ---------------------------------------------------------------------------------------------

// RAY = 10**27 (SUsds.sol L72)
definition RAYU() returns uint256 = 1000000000000000000000000000;
// bytes32("ssr"), the only parameter file() accepts (SUsds.sol L204)
definition SSR_WHAT() returns bytes32 = to_bytes32(0x7373720000000000000000000000000000000000000000000000000000000000);

definition isAdminCall(method f) returns bool =
    f.selector == sig:rely(address).selector ||
    f.selector == sig:deny(address).selector ||
    f.selector == sig:file(bytes32,uint256).selector;

// Every entry point that calls drip() (SUsds.sol L214, L353, L372, L391, L404; the referral overloads
// call the plain ones, L358 and L377).
definition isDrippingEntry(method f) returns bool =
    f.selector == sig:drip().selector ||
    f.selector == sig:deposit(uint256,address).selector ||
    f.selector == sig:deposit(uint256,address,uint16).selector ||
    f.selector == sig:mint(uint256,address).selector ||
    f.selector == sig:mint(uint256,address,uint16).selector ||
    f.selector == sig:withdraw(uint256,address,address).selector ||
    f.selector == sig:redeem(uint256,address,address).selector;

definition isEntry(method f) returns bool =
    f.selector == sig:deposit(uint256,address).selector ||
    f.selector == sig:deposit(uint256,address,uint16).selector ||
    f.selector == sig:mint(uint256,address).selector ||
    f.selector == sig:mint(uint256,address,uint16).selector;

// The user-facing ERC-20 and ERC-4626 mutators (SUsds.sol L233-L280, L352-L406, L439-L482).
definition isTokenOrVaultFlow(method f) returns bool =
    f.selector == sig:transfer(address,uint256).selector ||
    f.selector == sig:transferFrom(address,address,uint256).selector ||
    f.selector == sig:approve(address,uint256).selector ||
    f.selector == sig:permit(address,address,uint256,uint256,bytes).selector ||
    f.selector == sig:permit(address,address,uint256,uint256,uint8,bytes32,bytes32).selector ||
    f.selector == sig:deposit(uint256,address).selector ||
    f.selector == sig:deposit(uint256,address,uint16).selector ||
    f.selector == sig:mint(uint256,address).selector ||
    f.selector == sig:mint(uint256,address,uint16).selector ||
    f.selector == sig:withdraw(uint256,address,address).selector ||
    f.selector == sig:redeem(uint256,address,address).selector;

// ---------------------------------------------------------------------------------------------
// Helpers
// ---------------------------------------------------------------------------------------------

// rho is a uint64 (SUsds.sol L61) and drip/initialize store uint64(block.timestamp) (L125, L224). Real
// block timestamps stay below 2^64 (about 5.8e11 years from 1970), so the truncation never happens.
function timeFitsUint64(env e) {
    require e.block.timestamp <= max_uint64, "block.timestamp < 2^64 (rho is uint64, SUsds.sol L61)";
}

// Reachable rate state: an uninitialized vault (chi == 0) has rho == 0 and has not hoped UsdsJoin, so it
// cannot drip; otherwise chi, ssr >= RAY. Both invariants are proven by the invariants unit.
function reachableRates(env e) {
    requireInvariant inv_uninitialized_or_rates_at_least_ray();
    requireInvariant inv_uninitialized_vault_cannot_drip();
    require e.block.timestamp > 0, "no transaction executes at unix time 0";
}

// The chi every view uses at time e.block.timestamp (SUsds.sol L335/L340/L367/L386):
// rho < now ? _rpow(ssr, now - rho) * chi / RAY : chi. _rpow is the rpowG summary.
function effectiveChi(env e) returns mathint {
    if (e.block.timestamp > currentContract.rho) {
        return rpowG(currentContract.ssr, assert_uint256(e.block.timestamp - currentContract.rho))
               * currentContract.chi / RAYU();
    }
    return currentContract.chi;
}

// _divup(x, y) of SUsds.sol L184-L189
function divup(mathint x, mathint y) returns mathint {
    if (x == 0) {
        return 0;
    }
    return (x - 1) / y + 1;
}

// =============================================================================================
// admin_functions_require_ward
// =============================================================================================

/// @property admin_functions_require_ward
rule admin_calls_by_non_ward_revert(env e, method f, address x) filtered { f -> isAdminCall(f) } {
    uint256 wardsXBefore = currentContract.wards[x];
    uint256 ssrBefore = currentContract.ssr;
    bool senderIsWard = currentContract.wards[e.msg.sender] == 1;

    calldataarg args;
    f@withrevert(e, args);
    bool reverted = lastReverted;

    assert !senderIsWard => reverted, "rely/deny/file by a non-ward must revert";
    // The property's second clause; a revert undoes all writes, so this states the clause, it does
    // not add strength.
    assert reverted => (currentContract.wards[x] == wardsXBefore && currentContract.ssr == ssrBefore),
        "a reverting admin call leaves wards and ssr unchanged";
}

// =============================================================================================
// wards_change_only_via_rely_deny_initialize
// =============================================================================================

/// @property wards_change_only_via_rely_deny_initialize
invariant wards_zero_or_one(address a)
    currentContract.wards[a] == 0 || currentContract.wards[a] == 1;

/// @property wards_change_only_via_rely_deny_initialize
rule wards_change_only_via_rely_deny_initialize(env e, method f, address u) {
    uint256 before = currentContract.wards[u];
    bool callerIsWard = currentContract.wards[e.msg.sender] == 1;

    if (f.selector == sig:rely(address).selector) {
        address usrR;
        rely(e, usrR);
        assert currentContract.wards[u] != before =>
            (u == usrR && currentContract.wards[u] == 1 && callerIsWard),
            "rely changes only wards[usr], to 1, and only when called by a ward";
    } else if (f.selector == sig:deny(address).selector) {
        address usrD;
        deny(e, usrD);
        assert currentContract.wards[u] != before =>
            (u == usrD && currentContract.wards[u] == 0 && callerIsWard),
            "deny changes only wards[usr], to 0, and only when called by a ward";
    } else if (f.selector == sig:initialize().selector) {
        initialize(e);
        assert currentContract.wards[u] != before =>
            (u == e.msg.sender && currentContract.wards[u] == 1),
            "initialize changes only wards[msg.sender], to 1";
    } else {
        calldataarg args;
        f(e, args);
        assert currentContract.wards[u] == before, "no other function changes any wards entry";
    }
}

/// @property wards_change_only_via_rely_deny_initialize
rule initialize_succeeds_at_most_once(env e1, env e2) {
    initialize(e1);
    initialize@withrevert(e2);
    assert lastReverted, "a second initialize() must revert";
}

// Helper invariant (no property): a ward exists only on an initialized proxy. Used, as a proven fact,
// by denied_account_locked_out_until_rely in administration-upgrade.spec (initialize cannot re-run).
invariant ward_implies_initialized(address a)
    currentContract.wards[a] != 0 => currentContract.ext_openzeppelin_storage_Initializable._initialized != 0
    {
        preserved rely(address usr) with (env e) {
            requireInvariant ward_implies_initialized(e.msg.sender);
        }
    }

// =============================================================================================
// rely_deny_exact_and_local
// =============================================================================================

/// @property rely_deny_exact_and_local
rule rely_exact_and_local(env e, address usr, address x, address a, address b) {
    uint256 wardsX = currentContract.wards[x];
    uint256 ssrB = currentContract.ssr;
    uint192 chiB = currentContract.chi;
    uint64 rhoB = currentContract.rho;
    uint256 tsB = currentContract.totalSupply;
    uint256 balB = currentContract.balanceOf[a];
    uint256 allB = currentContract.allowance[a][b];
    uint256 nonceB = currentContract.nonces[a];
    uint256 vaultUsdsB = usdsMock.balanceOf[currentContract];

    rely(e, usr);

    assert currentContract.wards[usr] == 1, "rely sets wards[usr] to 1";
    assert x != usr => currentContract.wards[x] == wardsX, "rely leaves other wards entries";
    assert currentContract.ssr == ssrB && currentContract.chi == chiB && currentContract.rho == rhoB,
        "rely leaves ssr, chi, rho";
    assert currentContract.totalSupply == tsB && currentContract.balanceOf[a] == balB &&
           currentContract.allowance[a][b] == allB && currentContract.nonces[a] == nonceB,
        "rely leaves totalSupply, balances, allowances, nonces";
    assert usdsMock.balanceOf[currentContract] == vaultUsdsB, "rely leaves the vault's USDS balance";
}

/// @property rely_deny_exact_and_local
rule deny_exact_and_local(env e, address usr, address x, address a, address b) {
    uint256 wardsX = currentContract.wards[x];
    uint256 ssrB = currentContract.ssr;
    uint192 chiB = currentContract.chi;
    uint64 rhoB = currentContract.rho;
    uint256 tsB = currentContract.totalSupply;
    uint256 balB = currentContract.balanceOf[a];
    uint256 allB = currentContract.allowance[a][b];
    uint256 nonceB = currentContract.nonces[a];
    uint256 vaultUsdsB = usdsMock.balanceOf[currentContract];

    deny(e, usr);

    assert currentContract.wards[usr] == 0, "deny sets wards[usr] to 0";
    assert x != usr => currentContract.wards[x] == wardsX, "deny leaves other wards entries";
    assert currentContract.ssr == ssrB && currentContract.chi == chiB && currentContract.rho == rhoB,
        "deny leaves ssr, chi, rho";
    assert currentContract.totalSupply == tsB && currentContract.balanceOf[a] == balB &&
           currentContract.allowance[a][b] == allB && currentContract.nonces[a] == nonceB,
        "deny leaves totalSupply, balances, allowances, nonces";
    assert usdsMock.balanceOf[currentContract] == vaultUsdsB, "deny leaves the vault's USDS balance";
}

/// @property rely_deny_exact_and_local
rule rely_deny_repeat_idempotent(env e1, env e2, address usr, bool isRely) {
    if (isRely) {
        rely(e1, usr);
    } else {
        deny(e1, usr);
    }
    storage once = lastStorage;
    if (isRely) {
        rely(e2, usr);
    } else {
        deny(e2, usr);
    }
    assert lastStorage == once, "repeating rely(usr) / deny(usr) leaves the same state";
}

/// @property rely_deny_exact_and_local
rule rely_deny_later_call_decides(env e1, env e2, address usr, bool relyFirst) {
    if (relyFirst) {
        rely(e1, usr);
        deny(e2, usr);
        assert currentContract.wards[usr] == 0, "rely then deny leaves usr denied";
    } else {
        deny(e1, usr);
        rely(e2, usr);
        assert currentContract.wards[usr] == 1, "deny then rely leaves usr relied";
    }
}

// Calls are made without @withrevert: the rule shows equal end states on the paths where both orders
// succeed (e.g. if e1.msg.sender == v and e2 denies v, the v-first order makes the rely revert).
/// @property rely_deny_exact_and_local
rule rely_deny_distinct_users_commute(env e1, env e2, address u, address v, bool relyU, bool relyV) {
    require u != v, "premise: calls on distinct users";
    storage init = lastStorage;

    if (relyU) { rely(e1, u); } else { deny(e1, u); }
    if (relyV) { rely(e2, v); } else { deny(e2, v); }
    storage uThenV = lastStorage;

    if (relyV) { rely(e2, v) at init; } else { deny(e2, v) at init; }
    if (relyU) { rely(e1, u); } else { deny(e1, u); }

    assert lastStorage == uThenV, "admin calls on distinct users commute";
}

// =============================================================================================
// admin_cannot_move_user_funds_without_upgrade
// =============================================================================================

/// @property admin_cannot_move_user_funds_without_upgrade
rule admin_calls_do_not_move_funds(env e, method f, address a, address b) filtered { f -> isAdminCall(f) } {
    uint256 balB = currentContract.balanceOf[a];
    uint256 allB = currentContract.allowance[a][b];
    uint256 tsB = currentContract.totalSupply;
    uint256 vaultUsdsB = usdsMock.balanceOf[currentContract];

    calldataarg args;
    f(e, args);

    assert currentContract.balanceOf[a] == balB, "admin call changed a share balance";
    assert currentContract.allowance[a][b] == allB, "admin call changed an allowance";
    assert currentContract.totalSupply == tsB, "admin call changed totalSupply";
    assert usdsMock.balanceOf[currentContract] == vaultUsdsB, "admin call changed the vault's USDS";
}

// Every SUsds entry point outside the ERC-20 / ERC-4626 mutators (rely, deny, file, initialize, drip,
// views). upgradeToAndCall is the remaining one; it is DELETEd here (see header) and ward-only
// (administration-upgrade.spec: non_ward_upgrade_reverts). drip() is the accrual step of the ERC-4626
// flow: it may only ADD accrued USDS to the vault (it mints via usdsJoin.exit, SUsds.sol L222).
/// @property admin_cannot_move_user_funds_without_upgrade
rule funds_move_only_through_token_and_vault_flows(env e, method f, address a, address b)
    filtered { f -> !isTokenOrVaultFlow(f) }
{
    // A USDS balance never exceeds USDS totalSupply (else Usds.mint's unchecked balance add could wrap).
    requireInvariant inv_usds_supply_covers_balances();
    uint256 balB = currentContract.balanceOf[a];
    uint256 allB = currentContract.allowance[a][b];
    uint256 tsB = currentContract.totalSupply;
    uint256 vaultUsdsB = usdsMock.balanceOf[currentContract];

    calldataarg args;
    f(e, args);

    assert currentContract.balanceOf[a] == balB, "share balance changed outside token/vault flows";
    assert currentContract.allowance[a][b] == allB, "allowance changed outside token/vault flows";
    assert currentContract.totalSupply == tsB, "totalSupply changed outside token/vault flows";
    if (f.selector == sig:drip().selector) {
        assert usdsMock.balanceOf[currentContract] >= vaultUsdsB, "drip must not take USDS from the vault";
    } else {
        assert usdsMock.balanceOf[currentContract] == vaultUsdsB, "vault USDS changed outside token/vault flows";
    }
}

// =============================================================================================
// file_ssr_requires_fresh_chi
// =============================================================================================

/// @property file_ssr_requires_fresh_chi
rule file_ssr_reverts_when_chi_stale(env e, uint256 data) {
    bool stale = currentContract.rho != e.block.timestamp;
    file@withrevert(e, SSR_WHAT(), data);
    assert stale => lastReverted, "file(ssr) must revert when rho != block.timestamp";
}

// =============================================================================================
// file_sets_exactly_ssr
// =============================================================================================

/// @property file_sets_exactly_ssr
rule file_sets_exactly_ssr(env e, uint256 data, address a, address b) {
    storage init = lastStorage;
    uint192 chiB = currentContract.chi;
    uint64 rhoB = currentContract.rho;
    uint256 tsB = currentContract.totalSupply;
    uint256 balB = currentContract.balanceOf[a];
    uint256 allB = currentContract.allowance[a][b];
    uint256 nonceB = currentContract.nonces[a];
    uint256 wardsB = currentContract.wards[a];

    file(e, SSR_WHAT(), data);

    assert currentContract.ssr == data, "file(ssr, data) sets ssr to data";
    assert currentContract.chi == chiB && currentContract.rho == rhoB, "file leaves chi and rho";
    assert currentContract.totalSupply == tsB && currentContract.balanceOf[a] == balB &&
           currentContract.allowance[a][b] == allB && currentContract.nonces[a] == nonceB,
        "file leaves totalSupply, balances, allowances, nonces";
    assert currentContract.wards[a] == wardsB, "file leaves wards";
    // Whole state of the external contracts: USDS (incl. the vault's balance), Vat (incl. dai), UsdsJoin.
    assert lastStorage[usdsMock] == init[usdsMock], "file changed USDS state";
    assert lastStorage[vatMock] == init[vatMock], "file changed Vat state";
    assert lastStorage[usdsJoinMock] == init[usdsJoinMock], "file changed UsdsJoin state";
}

/// @property file_sets_exactly_ssr
rule file_repeat_idempotent_and_replaces(env e1, env e2, uint256 x, uint256 y) {
    require e2.block.timestamp == e1.block.timestamp, "premise: same block";
    storage init = lastStorage;

    file(e1, SSR_WHAT(), x);
    storage afterX = lastStorage;
    file(e1, SSR_WHAT(), x);
    assert lastStorage == afterX, "repeating file(ssr, x) in the same block leaves the same state";

    file(e2, SSR_WHAT(), y) at afterX;
    storage xThenY = lastStorage;
    file(e2, SSR_WHAT(), y) at init;
    assert lastStorage == xThenY, "a later file(ssr, y) fully replaces x";
}

// =============================================================================================
// file_succeeds_when_preconditions_hold
// =============================================================================================

/// @property file_succeeds_when_preconditions_hold
rule file_succeeds_when_preconditions_hold(env e, uint256 data) {
    require currentContract.wards[e.msg.sender] == 1, "premise: caller is a ward";
    require data >= RAYU(), "premise: data >= RAY";
    require currentContract.rho == e.block.timestamp, "premise: rho == block.timestamp";
    require e.msg.value == 0, "premise: msg.value == 0";

    file@withrevert(e, SSR_WHAT(), data);

    assert !lastReverted, "file(ssr) with all preconditions must succeed";
}

// =============================================================================================
// rely_deny_always_succeed_for_ward
// =============================================================================================

/// @property rely_deny_always_succeed_for_ward
rule rely_deny_always_succeed_for_ward(env e, address usr, bool isRely) {
    require currentContract.wards[e.msg.sender] == 1, "premise: caller is a ward";
    require e.msg.value == 0, "premise: msg.value == 0";

    if (isRely) {
        rely@withrevert(e, usr);
    } else {
        deny@withrevert(e, usr);
    }

    assert !lastReverted, "rely/deny by a ward must succeed";
}

// =============================================================================================
// file_unknown_param_reverts
// =============================================================================================

/// @property file_unknown_param_reverts
rule file_unknown_param_reverts(env e, bytes32 what, uint256 data, address a) {
    require what != SSR_WHAT(), "premise: unknown parameter";
    uint256 ssrB = currentContract.ssr;
    uint192 chiB = currentContract.chi;
    uint64 rhoB = currentContract.rho;
    uint256 wardsB = currentContract.wards[a];

    file@withrevert(e, what, data);

    assert lastReverted, "file with an unknown parameter must revert";
    // The property's second clause; a revert undoes all writes.
    assert currentContract.ssr == ssrB && currentContract.chi == chiB && currentContract.rho == rhoB &&
           currentContract.wards[a] == wardsB, "file with an unknown parameter leaves ssr, chi, rho, wards";
}

// =============================================================================================
// deny_cannot_remove_last_ward
// =============================================================================================

/// @property deny_cannot_remove_last_ward
rule deny_cannot_remove_last_ward(env e, address usr) {
    // deny is auth (SUsds.sol L103-L106, L198): the Sload hook of invariants.spec on wards[msg.sender]
    // ties invG_isWard[msg.sender] == 1, so there is at least one ward before the call. Entries the code
    // never reads are unconstrained, which over-approximates the set of other wards; a violation is still
    // a real state (unread storage entries can hold exactly what the mirror says).
    deny(e, usr);
    assert exists address a. invG_isWard[a] == 1, "deny left the vault without any ward";
}

// =============================================================================================
// drip_failure_must_not_lock_rate_changes
// =============================================================================================

// Its counterexample in this spec uses an rpowG value that the real _rpow never returns (a huge ssr);
// on the real code the same state reverts inside _rpow, so the violation stands. The code-faithful
// witness is accepted_ssr_keeps_drip_live (administration-rpow.spec, real _rpow).
/// @property drip_failure_must_not_lock_rate_changes
rule ward_can_always_drip_then_file(env eDrip, env eFile) {
    require eDrip.block.timestamp == eFile.block.timestamp, "premise: one block";
    require eDrip.block.timestamp > currentContract.rho, "premise: block.timestamp > rho";
    require currentContract.wards[eFile.msg.sender] == 1, "premise: a ward files";
    require eDrip.msg.sender == eFile.msg.sender, "premise: the ward also calls drip";
    require eDrip.msg.value == 0 && eFile.msg.value == 0, "premise: no ETH sent to non-payable functions";
    // Reachable-state facts (an initialized proxy, since a ward exists):
    require currentContract.chi >= RAYU() && currentContract.ssr >= RAYU(),
        "invariants.spec inv_uninitialized_or_rates_at_least_ray: an initialized proxy has chi, ssr >= RAY";
    require vatMock.can[currentContract][usdsJoinMock] == 1,
        "initialize() calls vat.hope(usdsJoin) (SUsds.sol L127); SUsds has no call to vat.nope and Vat.can[src][..] is only written by src itself (vat.sol hope/nope)";

    drip@withrevert(eDrip);
    bool dripReverted = lastReverted;
    file@withrevert(eFile, SSR_WHAT(), RAYU());
    bool fileReverted = lastReverted;

    assert !dripReverted, "drip() reverted: rate changes are locked";
    assert !fileReverted, "file(ssr, RAY) after drip reverted";
}

// The variant of this rule with every overflow excluded (which shows the authorization lock-out) is
// ward_can_always_drip_then_file_without_overflow in administration-rpow.spec: it needs the REAL _rpow,
// because the rpowG summary used here hides _rpow's own overflow reverts.

// =============================================================================================
// file_reachable_after_any_dripping_entrypoint
// =============================================================================================

/// @property file_reachable_after_any_dripping_entrypoint
rule dripping_entrypoints_leave_file_reachable(env e, env eFile, method f, uint256 x)
    filtered { f -> isDrippingEntry(f) }
{
    require currentContract.rho <= e.block.timestamp,
        "time is monotone and rho is only ever set to block.timestamp (SUsds.sol L125, L224)";
    timeFitsUint64(e);

    calldataarg args;
    f(e, args);

    assert currentContract.rho == e.block.timestamp, "after a successful dripping call rho == now";

    require eFile.block.timestamp == e.block.timestamp, "premise: same block";
    require currentContract.wards[eFile.msg.sender] == 1, "premise: a ward files";
    require eFile.msg.value == 0, "premise: no ETH sent to non-payable file";
    require x >= RAYU(), "premise: x >= RAY";
    file@withrevert(eFile, SSR_WHAT(), x);
    assert !lastReverted, "a ward's file(ssr, x) succeeds in the same block";
}

/// @property file_reachable_after_any_dripping_entrypoint
rule chi_update_sets_rho_to_now(env e, method f) {
    timeFitsUint64(e);
    uint192 chiB = currentContract.chi;
    calldataarg args;
    f(e, args);
    assert currentContract.chi != chiB => currentContract.rho == e.block.timestamp,
        "chi changed without rho being set to now";
}

// =============================================================================================
// unit_rate_mints_nothing
// =============================================================================================

/// @property unit_rate_mints_nothing
rule unit_rate_drip_mints_nothing(env e) {
    require currentContract.ssr == RAYU(), "premise: ssr == RAY";
    require e.block.timestamp >= currentContract.rho, "premise: drip at a later timestamp";
    timeFitsUint64(e);
    storage init = lastStorage;
    uint192 chiB = currentContract.chi;
    uint256 vaultUsdsB = usdsMock.balanceOf[currentContract];

    uint256 nChi = drip(e);

    assert nChi == chiB && currentContract.chi == chiB, "chi unchanged at unit rate";
    assert currentContract.rho == e.block.timestamp, "rho advances to now";
    assert usdsMock.balanceOf[currentContract] == vaultUsdsB, "vault USDS unchanged at unit rate";
    // diff == 0: vat.suck(vow, vault, 0) and usdsJoin.exit(vault, 0) leave the whole Vat (incl.
    // sin[vow]) and USDS state as they were.
    assert lastStorage[vatMock] == init[vatMock], "Vat state (incl. vow sin) changed at unit rate";
    assert lastStorage[usdsMock] == init[usdsMock], "USDS state changed at unit rate";
}

/// @property unit_rate_mints_nothing
// rely/deny/file are excluded: by a non-ward they always revert (admin_calls_by_non_ward_revert), so
// they cannot change anything here (the prover reports them as vacuous).
rule unit_rate_no_party_creates_sin_or_usds(env e, method f) filtered { f -> !isAdminCall(f) } {
    require currentContract.ssr == RAYU(), "premise: ssr == RAY (before the init spell)";
    require currentContract.wards[e.msg.sender] != 1,
        "premise: any party other than governance (the only ward between initialize and the init spell)";
    address vow = currentContract.vow;
    uint256 sinB = vatMock.sin[vow];
    uint256 viceB = vatMock.vice;
    uint256 usdsSupplyB = usdsMock.totalSupply;

    calldataarg args;
    f(e, args);

    assert currentContract.ssr == RAYU(), "a non-ward changed ssr away from RAY";
    assert vatMock.sin[vow] == sinB && vatMock.vice == viceB, "Vat sin created at unit rate";
    assert usdsMock.totalSupply == usdsSupplyB, "USDS created at unit rate";
}

// =============================================================================================
// rate_change_not_retroactive
// =============================================================================================

/// @property rate_change_not_retroactive
rule file_does_not_change_current_values(env e, env eFile, uint256 x, uint256 s, uint256 a) {
    require eFile.block.timestamp == e.block.timestamp, "premise: the block where file succeeds";

    uint192 chiB = currentContract.chi;
    uint256 c2aB = convertToAssets(e, s);
    uint256 prB = previewRedeem(e, s);
    uint256 pwB = previewWithdraw(e, a);
    uint256 taB = totalAssets(e);

    file(eFile, SSR_WHAT(), x);

    assert currentContract.chi == chiB, "file changed chi";
    assert convertToAssets(e, s) == c2aB, "file changed convertToAssets";
    assert previewRedeem(e, s) == prB, "file changed previewRedeem";
    assert previewWithdraw(e, a) == pwB, "file changed previewWithdraw";
    assert totalAssets(e) == taB, "file changed totalAssets";
}

/// @property rate_change_not_retroactive
rule rate_applies_only_after_change(env eFile, env e, uint256 x, uint256 s, uint256 a) {
    file(eFile, SSR_WHAT(), x);
    mathint chiAtFile = currentContract.chi;
    mathint rhoAtFile = currentContract.rho;

    require e.block.timestamp >= eFile.block.timestamp, "premise: a later time t (no accrual in between)";
    mathint expected = chiAtFile * rpowG(x, assert_uint256(e.block.timestamp - rhoAtFile)) / RAYU();

    assert convertToAssets(e, s) == s * expected / RAYU(), "convertToAssets uses chi_at_file * rpow(x, t - rho_at_file)";
    assert previewRedeem(e, s) == s * expected / RAYU(), "previewRedeem uses chi_at_file * rpow(x, t - rho_at_file)";
    assert previewWithdraw(e, a) == divup(a * RAYU(), expected), "previewWithdraw uses chi_at_file * rpow(x, t - rho_at_file)";
    assert totalAssets(e) == currentContract.totalSupply * expected / RAYU(), "totalAssets uses chi_at_file * rpow(x, t - rho_at_file)";

    uint256 nChi = drip(e);
    assert nChi == expected && currentContract.chi == expected, "drip uses chi_at_file * rpow(x, t - rho_at_file)";
}

// =============================================================================================
// same_block_round_trip_not_profitable
// =============================================================================================

// One step of the same-block sequence. Entries/exits are the caller's own (exits burn the caller's
// shares); drip and file may be called by anyone (file needs a ward, enforced by the code).
/// @property same_block_round_trip_not_profitable
rule same_block_step_never_increases_caller_value(env e, method f, address c)
    filtered { f -> isEntry(f) || f.selector == sig:withdraw(uint256,address,address).selector ||
                    f.selector == sig:redeem(uint256,address,address).selector ||
                    f.selector == sig:drip().selector || f.selector == sig:file(bytes32,uint256).selector }
{
    require c != currentContract, "SUsds never calls its own entry points, so the vault is never the caller";
    require currentContract.rho <= e.block.timestamp,
        "time is monotone and rho is only ever set to block.timestamp (SUsds.sol L125, L224)";
    timeFitsUint64(e);
    reachableRates(e);

    mathint chi0 = effectiveChi(e);
    mathint v0 = usdsMock.balanceOf[c] * RAYU() + currentContract.balanceOf[c] * chi0;

    if (f.selector == sig:withdraw(uint256,address,address).selector) {
        require e.msg.sender == c, "premise: the caller's own exit";
        uint256 assets; address recW;
        withdraw(e, assets, recW, c);
    } else if (f.selector == sig:redeem(uint256,address,address).selector) {
        require e.msg.sender == c, "premise: the caller's own exit";
        uint256 shares; address recR;
        redeem(e, shares, recR, c);
    } else if (isEntry(f)) {
        require e.msg.sender == c, "premise: the caller's own entry";
        calldataarg args;
        f(e, args);
    } else {
        calldataarg args2;
        f(e, args2);
    }

    mathint chi1 = effectiveChi(e);
    mathint v1 = usdsMock.balanceOf[c] * RAYU() + currentContract.balanceOf[c] * chi1;

    assert chi1 == chi0, "the chi in force changed within the block";
    assert v1 <= v0, "caller's USDS plus share value at current chi increased within the block";
}

/// @property same_block_round_trip_not_profitable
rule deposit_drip_file_redeem_same_block(env e, env eW, uint256 assets, uint256 x) {
    require eW.block.timestamp == e.block.timestamp, "premise: one block";
    require e.msg.sender != currentContract, "SUsds never calls its own entry points";
    reachableRates(e);

    uint256 shares = deposit(e, assets, e.msg.sender);
    drip(eW);
    file(eW, SSR_WHAT(), x);
    drip(eW);
    uint256 out = redeem(e, shares, e.msg.sender, e.msg.sender);

    assert out <= assets, "deposit then redeem in one block returned more than deposited";
}

/// @property same_block_round_trip_not_profitable
rule mint_drip_file_withdraw_same_block(env e, env eW, uint256 shares, uint256 x) {
    require eW.block.timestamp == e.block.timestamp, "premise: one block";
    require e.msg.sender != currentContract, "SUsds never calls its own entry points";
    reachableRates(e);

    uint256 paid = mint(e, shares, e.msg.sender);
    drip(eW);
    file(eW, SSR_WHAT(), x);
    drip(eW);
    uint256 burned = withdraw(e, paid, e.msg.sender, e.msg.sender);

    assert burned >= shares, "mint then withdraw of the paid assets burned fewer shares than minted";
}
