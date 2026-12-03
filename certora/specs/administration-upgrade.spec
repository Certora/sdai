// Administration unit, part that must CALL upgradeToAndCall.
// This spec deliberately does NOT import summaries/SUsds_base_summaries.spec: that file only imports
// summaries/UUPSUpgradeable.spec, which summarizes upgradeToAndCall as HAVOC_ALL DELETE, and a DELETEd
// method cannot be called from CVL. Everything else of the setup is imported verbatim.
import "summaries/SUsds_call_resolution.spec";
import "erc7201.spec";
import "summaries/SUsds_difficulty_summaries.spec";

// bytes32("ssr") (SUsds.sol L204)
definition SSR_WHAT() returns bytes32 = to_bytes32(0x7373720000000000000000000000000000000000000000000000000000000000);

// upgradeToAndCall = onlyProxy + _authorizeUpgrade (auth, SUsds.sol L132) + the upgrade itself
// (OZ UUPSUpgradeable v5, L92-L95). A non-ward reverts at the latest in _authorizeUpgrade.
/// @property admin_functions_require_ward
rule non_ward_upgrade_reverts(env e, address newImplementation, bytes data) {
    bool senderIsWard = currentContract.wards[e.msg.sender] == 1;
    upgradeToAndCall@withrevert(e, newImplementation, data);
    assert !senderIsWard => lastReverted, "upgradeToAndCall by a non-ward must revert";
}

// After a successful deny(u) (by any ward, u itself included), then any one further call by anyone
// that is not rely(u), every call by u to rely, deny, file or upgradeToAndCall reverts. Longer
// intermediate sequences follow by induction with wards_change_only_via_rely_deny_initialize
// (administration.spec), which shows that no call other than rely(u) (or initialize, which cannot
// re-run, see below) sets wards[u] back to 1.
/// @property admin_functions_require_ward
rule denied_account_locked_out_until_rely(env eDeny, env eMid, env eU, method f, address u, uint8 which)
    filtered { f -> f.selector != sig:upgradeToAndCall(address,bytes).selector &&
                    f.selector != sig:initialize().selector }
{
    // initialize() is guarded by OZ `initializer`; it can run again only if the Initializable storage
    // says "not initialized". Proven as invariant ward_implies_initialized in administration.spec: the
    // deny caller is a ward, so the proxy is initialized.
    require currentContract.wards[eDeny.msg.sender] != 0 =>
            currentContract.ext_openzeppelin_storage_Initializable._initialized != 0,
        "administration.spec invariant ward_implies_initialized(eDeny.msg.sender)";

    deny(eDeny, u);

    // One intermediate call by anyone, of any function except rely(u). upgradeToAndCall is excluded
    // from this step: it is ward-only (non_ward_upgrade_reverts) and replaces the code, so what runs
    // afterwards is no longer this contract. initialize is excluded because it always reverts in this
    // state (initialize_reverts_once_a_ward_exists below; the prover reports that instance as vacuous).
    if (f.selector == sig:rely(address).selector) {
        address v;
        require v != u, "premise: the intermediate step is not rely(u)";
        rely(eMid, v);
    } else {
        calldataarg args;
        f(eMid, args);
    }

    require eU.msg.sender == u, "premise: the later call is made by u";
    if (which == 0) {
        address r;
        rely@withrevert(eU, r);
    } else if (which == 1) {
        address d;
        deny@withrevert(eU, d);
    } else if (which == 2) {
        bytes32 what; uint256 data;
        file@withrevert(eU, what, data);
    } else {
        address newImplementation; bytes callData;
        upgradeToAndCall@withrevert(eU, newImplementation, callData);
    }
    assert lastReverted, "a denied account could still call rely/deny/file/upgradeToAndCall";
}

// The intermediate step of denied_account_locked_out_until_rely cannot be initialize(): once any ward
// exists the proxy is initialized and initialize() reverts (so it cannot hand wards[u] back to u).
/// @property admin_functions_require_ward
rule initialize_reverts_once_a_ward_exists(env e, address w) {
    require currentContract.wards[w] != 0, "premise: some ward exists";
    require currentContract.wards[w] != 0 =>
            currentContract.ext_openzeppelin_storage_Initializable._initialized != 0,
        "administration.spec invariant ward_implies_initialized(w)";
    initialize@withrevert(e);
    assert lastReverted, "initialize() succeeded although a ward exists";
}
