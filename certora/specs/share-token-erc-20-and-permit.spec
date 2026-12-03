import "summaries/SUsds_base_summaries.spec";
import "summaries/SUsds_call_resolution.spec";
import "erc7201.spec";
import "summaries/SUsds_difficulty_summaries.spec";
import "invariants.spec";

// Unit: share-token-erc-20-and-permit (SUsds ERC-20 surface + ERC-2612 permit with ERC-1271 fallback).
// Focus: the ERC-1271 check that now runs only when the signer has code (SUsds.sol:429), and the domain
// separator computed on every call from block.chainid and address(this) (SUsds.sol:142-156, 455).

using Eip712PermitHelper as eip712;   // certora/harnesses/Eip712PermitHelper.sol (standards-derived reference)
using UsdsMock as stUsds;
using VatMock as stVat;
using UsdsJoinMock as stJoin;

methods {
    function nonces(address) external returns (uint256) envfree;
    function allowance(address, address) external returns (uint256) envfree;
    function balanceOf(address) external returns (uint256) envfree;
    function wards(address) external returns (uint256) envfree;
    function totalSupply() external returns (uint256) envfree;
    function maxRedeem(address) external returns (uint256) envfree;
    function getImplementation() external returns (address) envfree;

    function Eip712PermitHelper.domainSeparator(uint256, address) external returns (bytes32) envfree;
    function Eip712PermitHelper.permitDigestWithDomain(bytes32, address, address, uint256, uint256, uint256) external returns (bytes32) envfree;
    function Eip712PermitHelper.permitDigest(uint256, address, address, address, uint256, uint256, uint256) external returns (bytes32) envfree;
    function Eip712PermitHelper.encodeSig(bytes32, bytes32, uint8) external returns (bytes) envfree;

    // ERC-1271 signer model. The only call site is the low-level `signer.staticcall(abi.encodeCall(
    // IERC1271.isValidSignature, (digest, signature)))` in SUsds._isValidSignature (SUsds.sol:430), whose
    // target is the permit `owner` (any address), so it is unresolved (wildcard, default policy UNRESOLVED).
    // Without this entry it is an AUTO/NONDET havoc whose inputs CVL cannot observe. The model:
    //  * records signer, digest and keccak256(signature) the contract presents (so rules can check them);
    //  * may revert, for any input (ghost erc1271Reverts) -- a reverting signer;
    //  * otherwise returns an ARBITRARY 32-byte word (ghost erc1271Word), i.e. the magic value, a wrong
    //    value, or the magic value with dirty low bytes;
    //  * changes no state: the real call is a STATICCALL (SUsds.sol:430), and the EVM makes every state
    //    change inside a static context revert (EIP-214);
    //  * is deterministic per (signer, digest, signature): the signer "approves every digest it has seen"
    //    again when presented with it again (the adversarial signer of permit_not_replayable_and_sequential).
    // NOT modelled: return data whose length is not 32 bytes (see commentary, model ledger).
    function _.isValidSignature(bytes32 h, bytes signature) external => erc1271Model(calledContract, h, signature) expect bytes32;
}

// ------------------------------------------------------------------------------------------------------
// Definitions
// ------------------------------------------------------------------------------------------------------

// IERC1271.isValidSignature.selector (0x1626ba7e), as the 32-byte word abi.decode(result,(bytes4)) accepts.
definition MAGIC_WORD() returns bytes32 =
    to_bytes32(0x1626ba7e00000000000000000000000000000000000000000000000000000000);

definition approves(address a, bytes32 h, bytes32 k) returns bool =
    !erc1271Reverts(a, h, k) && erc1271Word(a, h, k) == MAGIC_WORD();

// The ecrecover precompile (address 0x01), which permit staticcalls for every 65-byte signature.
definition ECRECOVER_PRECOMPILE() returns address = 0x0000000000000000000000000000000000000001;

// The Vat, UsdsJoin and USDS are deployed contracts, so none of them sits at the ecrecover precompile
// address (precompiles occupy 0x01-0x0a and hold no contract code). The prover gives scene contracts
// symbolic addresses and otherwise may place one at 0x01, making the ecrecover call look like a call to it.
definition depsNotAtPrecompile() returns bool =
    stVat != ECRECOVER_PRECOMPILE() && stJoin != ECRECOVER_PRECOMPILE() && stUsds != ECRECOVER_PRECOMPILE();

definition isPermit(method f) returns bool =
    f.selector == sig:permit(address,address,uint256,uint256,bytes).selector
    || f.selector == sig:permit(address,address,uint256,uint256,uint8,bytes32,bytes32).selector;

definition isErc20Mutation(method f) returns bool =
    f.selector == sig:transfer(address,uint256).selector
    || f.selector == sig:transferFrom(address,address,uint256).selector
    || f.selector == sig:approve(address,uint256).selector;

definition spendsAllowance(method f) returns bool =
    f.selector == sig:transferFrom(address,address,uint256).selector
    || f.selector == sig:withdraw(uint256,address,address).selector
    || f.selector == sig:redeem(uint256,address,address).selector;

// ------------------------------------------------------------------------------------------------------
// ERC-1271 model state and observation ghosts (persistent: they record EVENTS of one call, also on
// reverting paths; rules reset them with resetObservations() before the call they observe)
// ------------------------------------------------------------------------------------------------------

ghost erc1271Reverts(address, bytes32, bytes32) returns bool;
ghost erc1271Word(address, bytes32, bytes32) returns bytes32;

persistent ghost mathint g1271Calls;
persistent ghost address g1271Signer;
persistent ghost bytes32 g1271Digest;
persistent ghost bytes32 g1271SigHash;
// set when an isValidSignature call is made to a signer whose positive code size SUsds did not observe
persistent ghost bool gCallWithoutCode;

persistent ghost bool gExtSeen;
persistent ghost address gExtAddr;
persistent ghost uint256 gExtSize;

persistent ghost bool gChainIdSeen;
persistent ghost uint256 gChainId;

persistent ghost bool gNonStaticCall;   // SUsds executed CALL / DELEGATECALL / CALLCODE
persistent ghost bool gCallToVaultDeps; // SUsds called Vat, UsdsJoin or USDS (any call opcode)
persistent ghost bool gReadRate;
persistent ghost bool gDepsCallNot1271; // SUsds called Vat, UsdsJoin or USDS with a selector other than isValidSignature        // SUsds read chi, rho or ssr (drip / conversions do; permit must not)

function erc1271Model(address signer, bytes32 h, bytes signature) returns bytes32 {
    bytes32 k = keccak256(signature);
    g1271Calls = g1271Calls + 1;
    g1271Signer = signer;
    g1271Digest = h;
    g1271SigHash = k;
    if (!(gExtSeen && gExtAddr == signer && gExtSize > 0)) {
        gCallWithoutCode = true;
    }
    if (erc1271Reverts(signer, h, k)) {
        revert("ERC-1271 signer reverted");
    }
    return erc1271Word(signer, h, k);
}

function resetObservations() {
    g1271Calls = 0;
    gCallWithoutCode = false;
    gExtSeen = false;
    gChainIdSeen = false;
    gNonStaticCall = false;
    gCallToVaultDeps = false;
    gReadRate = false;
    gDepsCallNot1271 = false;
}

hook EXTCODESIZE(address addr) uint v {
    if (executingContract == currentContract) {
        gExtSeen = true;
        gExtAddr = addr;
        gExtSize = v;
    }
}

hook CHAINID uint v {
    if (executingContract == currentContract) {
        gChainIdSeen = true;
        gChainId = v;
    }
}

hook CALL(uint g, address addr, uint value, uint argsOffset, uint argsLength, uint retOffset, uint retLength) uint rc {
    if (executingContract == currentContract) {
        gNonStaticCall = true;
        if (addr == stVat || addr == stJoin || addr == stUsds) {
            gCallToVaultDeps = true;
            if (selector != 0x1626ba7e) { gDepsCallNot1271 = true; }
        }
    }
}

hook DELEGATECALL(uint g, address addr, uint argsOffset, uint argsLength, uint retOffset, uint retLength) uint rc {
    if (executingContract == currentContract) {
        gNonStaticCall = true;
        if (addr == stVat || addr == stJoin || addr == stUsds) {
            gCallToVaultDeps = true;
            if (selector != 0x1626ba7e) { gDepsCallNot1271 = true; }
        }
    }
}

hook CALLCODE(uint g, address addr, uint value, uint argsOffset, uint argsLength, uint retOffset, uint retLength) uint rc {
    if (executingContract == currentContract) {
        gNonStaticCall = true;
        if (addr == stVat || addr == stJoin || addr == stUsds) {
            gCallToVaultDeps = true;
            if (selector != 0x1626ba7e) { gDepsCallNot1271 = true; }
        }
    }
}

hook STATICCALL(uint g, address addr, uint argsOffset, uint argsLength, uint retOffset, uint retLength) uint rc {
    if (executingContract == currentContract) {
        if (addr == stVat || addr == stJoin || addr == stUsds) {
            gCallToVaultDeps = true;
            if (selector != 0x1626ba7e) { gDepsCallNot1271 = true; }
        }
    }
}

hook Sload uint192 c currentContract.chi { gReadRate = true; }
hook Sload uint64 t currentContract.rho { gReadRate = true; }
hook Sload uint256 x currentContract.ssr { gReadRate = true; }

// Digest SUsds must use for a permit, computed by the standards-derived helper from the chain id SUsds
// observed (CHAINID hook) and SUsds's own address (the address storage lives at, i.e. the proxy).
function expectedDigest(address owner, address spender, uint256 value, uint256 nonce, uint256 deadline) returns bytes32 {
    return eip712.permitDigest(gChainId, currentContract, owner, spender, value, nonce, deadline);
}

// The ERC-1271 path accepted digest d for owner: SUsds saw positive code at owner, presented d to owner
// and the signer answered exactly the magic word without reverting.
function erc1271Accepted(address owner, bytes32 d) returns bool {
    return gExtSeen && gExtAddr == owner && gExtSize > 0
        && g1271Calls > 0 && g1271Signer == owner && g1271Digest == d
        && approves(owner, d, g1271SigHash);
}

function nextNonce(uint256 n) returns uint256 {
    // nonces[owner]++ is unchecked (SUsds.sol:450)
    return assert_uint256((n + 1) % 2^256);
}

// ======================================================================================================
// permit_requires_valid_signature
// ======================================================================================================

/// @property permit_requires_valid_signature, allowance_change_authorization
rule permit_vrs_succeeds_only_with_valid_signature(env e, address owner, address spender, uint256 value, uint256 deadline, uint8 v, bytes32 r, bytes32 s) {
    resetObservations();
    uint256 n0 = nonces(owner);
    permit@withrevert(e, owner, spender, value, deadline, v, r, s);
    bool reverted = lastReverted;
    bytes32 d = expectedDigest(owner, spender, value, n0, deadline);
    assert !reverted => gChainIdSeen && (ecrecover(d, v, r, s) == owner || erc1271Accepted(owner, d)),
        "permit(v,r,s) succeeded without an ECDSA signature or ERC-1271 approval of the EIP-712 digest";
}

/// @property permit_requires_valid_signature, allowance_change_authorization
rule permit_bytes65_succeeds_only_with_valid_signature(env e, address owner, address spender, uint256 value, uint256 deadline, uint8 v, bytes32 r, bytes32 s) {
    // Every 65-byte signature is r || s || v for exactly one (r, s, v), so this covers all of them.
    bytes signature = eip712.encodeSig(r, s, v);
    resetObservations();
    uint256 n0 = nonces(owner);
    permit@withrevert(e, owner, spender, value, deadline, signature);
    bool reverted = lastReverted;
    bytes32 d = expectedDigest(owner, spender, value, n0, deadline);
    assert !reverted => gChainIdSeen && (ecrecover(d, v, r, s) == owner || erc1271Accepted(owner, d)),
        "permit(bytes65) succeeded without an ECDSA signature or ERC-1271 approval of the EIP-712 digest";
    assert !reverted && g1271Calls > 0 => g1271SigHash == keccak256(signature),
        "the signature presented to the ERC-1271 signer is not the one submitted";
}

/// @property permit_requires_valid_signature, allowance_change_authorization
rule permit_bytes_non65_succeeds_only_via_erc1271(env e, address owner, address spender, uint256 value, uint256 deadline, bytes signature) {
    require signature.length != 65, "scenario: a signature that is not 65 bytes long (no ECDSA attempt)";
    resetObservations();
    uint256 n0 = nonces(owner);
    permit@withrevert(e, owner, spender, value, deadline, signature);
    bool reverted = lastReverted;
    bytes32 d = expectedDigest(owner, spender, value, n0, deadline);
    assert !reverted => gChainIdSeen && erc1271Accepted(owner, d) && g1271SigHash == keccak256(signature),
        "permit with a non-65-byte signature succeeded without ERC-1271 approval of the digest";
}

// ======================================================================================================
// permit_codeless_owner_never_consults_erc1271
// ======================================================================================================

/// @property permit_codeless_owner_never_consults_erc1271
rule permit_vrs_codeless_owner_never_consults_erc1271(env e, address owner, address spender, uint256 value, uint256 deadline, uint8 v, bytes32 r, bytes32 s) {
    resetObservations();
    uint256 n0 = nonces(owner);
    permit@withrevert(e, owner, spender, value, deadline, v, r, s);
    bool reverted = lastReverted;
    bytes32 d = expectedDigest(owner, spender, value, n0, deadline);
    assert !gCallWithoutCode, "isValidSignature was called on a signer whose code size was not observed positive";
    assert !reverted && ecrecover(d, v, r, s) != owner => gExtSeen && gExtAddr == owner && gExtSize > 0,
        "permit succeeded without ECDSA for an owner without code";
}

/// @property permit_codeless_owner_never_consults_erc1271
rule permit_bytes_codeless_owner_never_consults_erc1271(env e, address owner, address spender, uint256 value, uint256 deadline, bytes signature) {
    resetObservations();
    permit@withrevert(e, owner, spender, value, deadline, signature);
    bool reverted = lastReverted;
    assert !gCallWithoutCode, "isValidSignature was called on a signer whose code size was not observed positive";
    assert !reverted && signature.length != 65 => gExtSeen && gExtAddr == owner && gExtSize > 0,
        "permit with a non-ECDSA signature succeeded for an owner without code";
}

// ======================================================================================================
// Binding of the signature to the signed terms (spender, value, nonce, deadline, chain id, contract)
// ======================================================================================================

/// @property permit_frontrun_grief_harmless, permit_not_replayable_and_sequential, domain_separator_current_chain_and_proxy
rule permit_vrs_rejects_signature_over_other_terms(env e, address owner, address spender, uint256 value, uint256 deadline, uint8 v, bytes32 r, bytes32 s,
        uint256 sChain, address sContract, address sSpender, uint256 sValue, uint256 sNonce, uint256 sDeadline) {
    resetObservations();
    uint256 n0 = nonces(owner);
    // The owner authorized exactly one permit: the EIP-712 digest of the SIGNED terms.
    bytes32 dSigned = eip712.permitDigest(sChain, sContract, owner, sSpender, sValue, sNonce, sDeadline);
    permit@withrevert(e, owner, spender, value, deadline, v, r, s);
    bool reverted = lastReverted;
    bytes32 dCur = expectedDigest(owner, spender, value, n0, deadline);
    // Scenario: the submitted permit differs from the signed one in some term (other spender / value /
    // deadline: a front-runner altering terms; other nonce: a signature for nonce n+1 or an old nonce;
    // other chain id / verifying contract: a signature for another chain, the implementation or the L2 token).
    require sChain != gChainId || sContract != currentContract || sSpender != spender
         || sValue != value || sNonce != n0 || sDeadline != deadline, "scenario: submitted terms differ from signed terms";
    // ECDSA: (v,r,s) was produced by owner's key over dSigned. For fixed (v,r,s) secp256k1 key recovery
    // Q = r^-1 (sR - zG) is injective in z mod n, so the same bytes recover owner for no other digest
    // (another digest z' = z + n would need a keccak output in [n, 2^256) differing from a fixed one by n:
    // a 256-bit second preimage, >= 2^128 work).
    require ecrecover(dCur, v, r, s) == owner => dCur == dSigned, "owner's key signed only dSigned (ECDSA unforgeability: without owner's private key no one can produce (v,r,s) recovering owner for a digest owner did not sign; and for fixed (v,r,s) key recovery is injective in the digest)";
    // ERC-1271: the owner contract approves only the digest it signed.
    require forall bytes32 k. dCur != dSigned => !approves(owner, dCur, k), "ERC-1271 owner approves only the signed digest";
    assert reverted, "a signature over other terms was accepted";
}

/// @property permit_frontrun_grief_harmless, permit_not_replayable_and_sequential, domain_separator_current_chain_and_proxy
rule permit_bytes_rejects_erc1271_approval_of_other_terms(env e, address owner, address spender, uint256 value, uint256 deadline, bytes signature,
        uint256 sChain, address sContract, address sSpender, uint256 sValue, uint256 sNonce, uint256 sDeadline) {
    require signature.length != 65, "scenario: contract-signature bytes that are not an ECDSA signature";
    resetObservations();
    uint256 n0 = nonces(owner);
    bytes32 dSigned = eip712.permitDigest(sChain, sContract, owner, sSpender, sValue, sNonce, sDeadline);
    permit@withrevert(e, owner, spender, value, deadline, signature);
    bool reverted = lastReverted;
    bytes32 dCur = expectedDigest(owner, spender, value, n0, deadline);
    require sChain != gChainId || sContract != currentContract || sSpender != spender
         || sValue != value || sNonce != n0 || sDeadline != deadline, "scenario: submitted terms differ from signed terms";
    require forall bytes32 k. dCur != dSigned => !approves(owner, dCur, k), "ERC-1271 owner approves only the signed digest";
    assert reverted, "an ERC-1271 approval of other terms was accepted";
}

/// @property permit_frontrun_grief_harmless, permit_not_replayable_and_sequential
rule permit_frontrun_yields_signed_state_then_original_reverts(env eAttacker, env eOwner, address owner, address spender, uint256 value, uint256 deadline, uint8 v, bytes32 r, bytes32 s) {
    require eOwner.block.timestamp >= eAttacker.block.timestamp, "the owner's transaction comes after the copied one";
    resetObservations();
    uint256 n0 = nonces(owner);
    // 1. A third party submits the copied pending permit first.
    permit(eAttacker, owner, spender, value, deadline, v, r, s);
    bytes32 d1 = expectedDigest(owner, spender, value, n0, deadline);
    uint256 chain1 = gChainId;
    assert allowance(owner, spender) == value, "front-run permit did not produce the signed allowance";
    assert nonces(owner) == nextNonce(n0), "front-run permit did not raise the nonce by one";
    // 2. The owner's own submission of the same permit.
    resetObservations();
    permit@withrevert(eOwner, owner, spender, value, deadline, v, r, s);
    bool reverted = lastReverted;
    require gChainIdSeen => gChainId == chain1, "both transactions run on the same chain";
    bytes32 d2 = expectedDigest(owner, spender, value, nextNonce(n0), deadline);
    require ecrecover(d2, v, r, s) == owner => d2 == d1, "owner's key signed only d1 (ECDSA unforgeability: without owner's private key no one can produce (v,r,s) recovering owner for a digest owner did not sign; and for fixed (v,r,s) key recovery is injective in the digest)";
    require forall bytes32 k. d2 != d1 => !approves(owner, d2, k), "ERC-1271 owner approves only digests it has seen (d1)";
    assert reverted, "re-submitted permit was accepted again";
}

/// @property permit_not_replayable_and_sequential, permit_frontrun_grief_harmless
rule permit_bytes_resubmission_reverts_for_seen_digest_signer(env e1, env e2, address owner, address spender, uint256 value, uint256 deadline, bytes signature) {
    require signature.length != 65, "scenario: ERC-1271 contract signature (not an ECDSA signature)";
    require e2.block.timestamp >= e1.block.timestamp, "the re-submission comes after the accepted permit";
    resetObservations();
    uint256 n0 = nonces(owner);
    permit(e1, owner, spender, value, deadline, signature);
    bytes32 d1 = expectedDigest(owner, spender, value, n0, deadline);
    uint256 chain1 = gChainId;
    resetObservations();
    permit@withrevert(e2, owner, spender, value, deadline, signature);
    bool reverted = lastReverted;
    require gChainIdSeen => gChainId == chain1, "both transactions run on the same chain";
    bytes32 d2 = expectedDigest(owner, spender, value, nextNonce(n0), deadline);
    // The signer approves every digest it has seen (d1, and by determinism of the model d1 again if asked);
    // it has not seen the nonce-(n+1) digest d2.
    require forall bytes32 k. d2 != d1 => !approves(owner, d2, k), "ERC-1271 owner approves only digests it has seen (d1)";
    assert reverted, "re-submitted ERC-1271 permit was accepted again";
}

/// @property permit_not_replayable_and_sequential
rule permit_two_permits_same_nonce_second_reverts(env e1, env e2, address owner,
        address spender1, uint256 value1, uint256 deadline1, bytes sig1,
        address spender2, uint256 value2, uint256 deadline2, uint8 v2, bytes32 r2, bytes32 s2) {
    require e2.block.timestamp >= e1.block.timestamp, "the second permit comes after the first";
    resetObservations();
    uint256 n0 = nonces(owner);
    // First permit (any signature form) takes effect for nonce n0.
    permit(e1, owner, spender1, value1, deadline1, sig1);
    uint256 chain1 = gChainId;
    // The owner also signed a different permit for the same nonce n0.
    bytes32 d2Signed = eip712.permitDigest(chain1, currentContract, owner, spender2, value2, n0, deadline2);
    resetObservations();
    permit@withrevert(e2, owner, spender2, value2, deadline2, v2, r2, s2);
    bool reverted = lastReverted;
    require gChainIdSeen => gChainId == chain1, "both transactions run on the same chain";
    bytes32 d2Cur = expectedDigest(owner, spender2, value2, nextNonce(n0), deadline2);
    require ecrecover(d2Cur, v2, r2, s2) == owner => d2Cur == d2Signed, "owner's key signed the second permit only for nonce n0 (ECDSA unforgeability: without owner's private key no one can produce (v,r,s) recovering owner for a digest owner did not sign; and for fixed (v,r,s) key recovery is injective in the digest)";
    require forall bytes32 k. d2Cur != d2Signed => !approves(owner, d2Cur, k), "ERC-1271 owner approved the second permit only for nonce n0";
    assert reverted, "two different permits took effect for the same nonce";
}

// ======================================================================================================
// domain_separator_current_chain_and_proxy
// ======================================================================================================

/// @property domain_separator_current_chain_and_proxy
rule domain_separator_matches_eip712_current_chain_and_address(env e) {
    resetObservations();
    bytes32 ds = DOMAIN_SEPARATOR(e);
    assert gChainIdSeen, "DOMAIN_SEPARATOR did not read block.chainid";
    assert ds == eip712.domainSeparator(gChainId, currentContract),
        "DOMAIN_SEPARATOR differs from the EIP-712 domain of (Savings USDS, 1, block.chainid, address(this))";
}

/// @property domain_separator_current_chain_and_proxy
rule permit_digest_uses_same_block_domain_separator(env e, address owner, address spender, uint256 value, uint256 deadline, uint8 v, bytes32 r, bytes32 s) {
    resetObservations();
    bytes32 ds = DOMAIN_SEPARATOR(e);
    uint256 chain0 = gChainId;
    uint256 n0 = nonces(owner);
    resetObservations();
    permit@withrevert(e, owner, spender, value, deadline, v, r, s);
    bool reverted = lastReverted;
    require gChainIdSeen => gChainId == chain0, "same block, same chain id";
    bytes32 d = eip712.permitDigestWithDomain(ds, owner, spender, value, n0, deadline);
    assert !reverted => ecrecover(d, v, r, s) == owner || erc1271Accepted(owner, d),
        "permit authorized a digest not built on DOMAIN_SEPARATOR() of the same block";
}

// ======================================================================================================
// erc1271_call_cannot_mutate_state / permit_independent_of_vault_state: external interaction of permit
// ======================================================================================================

/// @property erc1271_call_cannot_mutate_state, permit_independent_of_vault_state
rule permit_vrs_external_interaction_is_static_and_vault_free(env e, address owner, address spender, uint256 value, uint256 deadline, uint8 v, bytes32 r, bytes32 s) {
    require depsNotAtPrecompile(), "Vat/UsdsJoin/USDS are deployed contracts, not the ecrecover precompile";
    resetObservations();
    permit@withrevert(e, owner, spender, value, deadline, v, r, s);
    assert !gNonStaticCall, "permit executed a CALL/DELEGATECALL/CALLCODE (a state-changing external call)";
    assert !gReadRate, "permit read chi/rho/ssr (drip or a conversion ran)";
    assert !gDepsCallNot1271, "permit called the Vat, UsdsJoin or USDS other than as the ERC-1271 owner";
    assert gCallToVaultDeps => g1271Calls > 0 && g1271Signer == owner,
        "permit contacted the Vat, UsdsJoin or USDS other than through the owner's isValidSignature staticcall";
}

/// @property erc1271_call_cannot_mutate_state, permit_independent_of_vault_state
rule permit_bytes_external_interaction_is_static_and_vault_free(env e, address owner, address spender, uint256 value, uint256 deadline, bytes signature) {
    require depsNotAtPrecompile(), "Vat/UsdsJoin/USDS are deployed contracts, not the ecrecover precompile";
    resetObservations();
    permit@withrevert(e, owner, spender, value, deadline, signature);
    assert !gNonStaticCall, "permit executed a CALL/DELEGATECALL/CALLCODE (a state-changing external call)";
    assert !gReadRate, "permit read chi/rho/ssr (drip or a conversion ran)";
    assert !gDepsCallNot1271, "permit called the Vat, UsdsJoin or USDS other than as the ERC-1271 owner";
    assert gCallToVaultDeps => g1271Calls > 0 && g1271Signer == owner,
        "permit contacted the Vat, UsdsJoin or USDS other than through the owner's isValidSignature staticcall";
}

// Strict wording of permit_independent_of_vault_state ("It makes no call to ... the Vat, UsdsJoin or USDS").
// EXPECTED TO FAIL (finding, informational): with owner == the Vat / UsdsJoin / USDS address the ERC-1271
// fallback staticcalls that contract's isValidSignature (SUsds.sol:429-431).
/// @property permit_independent_of_vault_state
rule permit_makes_no_call_to_vault_dependencies(env e, address owner, address spender, uint256 value, uint256 deadline, bytes signature) {
    require depsNotAtPrecompile(), "Vat/UsdsJoin/USDS are deployed contracts, not the ecrecover precompile";
    resetObservations();
    permit@withrevert(e, owner, spender, value, deadline, signature);
    assert !gCallToVaultDeps, "permit called the Vat, UsdsJoin or USDS";
}

// ======================================================================================================
// Liveness: permit_independent_of_vault_state, permit_deadline_inclusive
// (arbitrary starting state: any Vat status/ward/hope, ssr, stale chi/rho, balances, supply, allowance)
// ======================================================================================================

/// @property permit_independent_of_vault_state, permit_deadline_inclusive
rule permit_vrs_live_with_valid_ecdsa_signature(env e, address owner, address spender, uint256 value, uint256 deadline, uint8 v, bytes32 r, bytes32 s) {
    require e.msg.value == 0, "premise: no ETH sent (permit is non-payable)";
    require owner != 0, "premise: non-zero owner";
    require e.block.timestamp <= deadline, "premise: unexpired deadline (includes timestamp == deadline)";
    resetObservations();
    bytes32 ds = DOMAIN_SEPARATOR(e);   // learn this block's chain id
    uint256 chain0 = gChainId;
    bytes32 d = eip712.permitDigest(chain0, currentContract, owner, spender, value, nonces(owner), deadline);
    require ecrecover(d, v, r, s) == owner, "premise: valid ECDSA signature of owner over the EIP-712 digest";
    resetObservations();
    permit@withrevert(e, owner, spender, value, deadline, v, r, s);
    bool reverted = lastReverted;
    require gChainIdSeen => gChainId == chain0, "same block, same chain id";
    assert !reverted, "permit with a valid ECDSA signature reverted";
}

/// @property permit_independent_of_vault_state, permit_deadline_inclusive
rule permit_bytes65_live_with_valid_ecdsa_signature(env e, address owner, address spender, uint256 value, uint256 deadline, uint8 v, bytes32 r, bytes32 s) {
    bytes signature = eip712.encodeSig(r, s, v);
    require e.msg.value == 0, "premise: no ETH sent (permit is non-payable)";
    require owner != 0, "premise: non-zero owner";
    require e.block.timestamp <= deadline, "premise: unexpired deadline (includes timestamp == deadline)";
    resetObservations();
    bytes32 ds = DOMAIN_SEPARATOR(e);
    uint256 chain0 = gChainId;
    bytes32 d = eip712.permitDigest(chain0, currentContract, owner, spender, value, nonces(owner), deadline);
    require ecrecover(d, v, r, s) == owner, "premise: valid ECDSA signature of owner over the EIP-712 digest";
    resetObservations();
    permit@withrevert(e, owner, spender, value, deadline, signature);
    bool reverted = lastReverted;
    require gChainIdSeen => gChainId == chain0, "same block, same chain id";
    assert !reverted, "permit(bytes) with a valid ECDSA signature reverted";
}

/// @property permit_independent_of_vault_state, permit_deadline_inclusive
rule permit_bytes_live_with_valid_erc1271_approval(env e, address owner, address spender, uint256 value, uint256 deadline, bytes signature) {
    require e.msg.value == 0, "premise: no ETH sent (permit is non-payable)";
    require owner != 0, "premise: non-zero owner";
    require e.block.timestamp <= deadline, "premise: unexpired deadline (includes timestamp == deadline)";
    resetObservations();
    bytes32 ds = DOMAIN_SEPARATOR(e);
    uint256 chain0 = gChainId;
    bytes32 d = eip712.permitDigest(chain0, currentContract, owner, spender, value, nonces(owner), deadline);
    require approves(owner, d, keccak256(signature)), "premise: the owner contract answers the magic value for (digest, signature)";
    resetObservations();
    permit@withrevert(e, owner, spender, value, deadline, signature);
    bool reverted = lastReverted;
    require gChainIdSeen => gChainId == chain0, "same block, same chain id";
    require gExtSeen && gExtAddr == owner => gExtSize > 0, "premise: the owner has code (an ERC-1271 contract)";
    assert !reverted, "permit with a valid ERC-1271 approval reverted";
}

/// @property permit_deadline_inclusive
rule permit_vrs_reverts_after_deadline(env e, address owner, address spender, uint256 value, uint256 deadline, uint8 v, bytes32 r, bytes32 s) {
    require e.block.timestamp > deadline, "scenario: expired deadline";
    permit@withrevert(e, owner, spender, value, deadline, v, r, s);
    assert lastReverted, "permit(v,r,s) succeeded after its deadline";
}

/// @property permit_deadline_inclusive
rule permit_bytes_reverts_after_deadline(env e, address owner, address spender, uint256 value, uint256 deadline, bytes signature) {
    require e.block.timestamp > deadline, "scenario: expired deadline";
    permit@withrevert(e, owner, spender, value, deadline, signature);
    assert lastReverted, "permit(bytes) succeeded after its deadline";
}

// ======================================================================================================
// permit_reverts_for_zero_owner
// ======================================================================================================

/// @property permit_reverts_for_zero_owner
rule permit_vrs_reverts_for_zero_owner(env e, address spender, uint256 value, uint256 deadline, uint8 v, bytes32 r, bytes32 s) {
    permit@withrevert(e, 0, spender, value, deadline, v, r, s);
    assert lastReverted, "permit(v,r,s) succeeded for owner == address(0)";
}

/// @property permit_reverts_for_zero_owner
rule permit_bytes_reverts_for_zero_owner(env e, address spender, uint256 value, uint256 deadline, bytes signature) {
    permit@withrevert(e, 0, spender, value, deadline, signature);
    assert lastReverted, "permit(bytes) succeeded for owner == address(0)";
}

// ======================================================================================================
// permit_caller_independent
// ======================================================================================================

/// @property permit_caller_independent
rule permit_vrs_caller_independent(env e1, env e2, address owner, address spender, uint256 value, uint256 deadline, uint8 v, bytes32 r, bytes32 s) {
    // Two submissions of the same permit in the same block from the same state, differing only in msg.sender.
    require e2.block.timestamp == e1.block.timestamp && e2.block.number == e1.block.number
         && e2.msg.value == e1.msg.value && e2.tx.origin == e1.tx.origin, "scenario: only msg.sender differs";
    resetObservations();
    storage init = lastStorage;
    permit@withrevert(e1, owner, spender, value, deadline, v, r, s);
    bool reverted1 = lastReverted;
    storage after1 = lastStorage;
    bool chainSeen1 = gChainIdSeen; uint256 chain1 = gChainId;
    bool extSeen1 = gExtSeen; address extAddr1 = gExtAddr; uint256 extSize1 = gExtSize;
    resetObservations();
    permit@withrevert(e2, owner, spender, value, deadline, v, r, s) at init;
    bool reverted2 = lastReverted;
    require chainSeen1 && gChainIdSeen => chain1 == gChainId, "same block, same chain id";
    require extSeen1 && gExtSeen && extAddr1 == gExtAddr => extSize1 == gExtSize, "same block, same code at the same address";
    assert reverted1 == reverted2, "whether permit succeeds depends on msg.sender";
    assert !reverted1 => after1[currentContract] == lastStorage[currentContract], "permit's effect depends on msg.sender";
    assert !reverted1 => allowance(owner, spender) == value, "allowance not recorded for the signed owner and spender";
}

/// @property permit_caller_independent
rule permit_bytes_caller_independent(env e1, env e2, address owner, address spender, uint256 value, uint256 deadline, bytes signature) {
    require e2.block.timestamp == e1.block.timestamp && e2.block.number == e1.block.number
         && e2.msg.value == e1.msg.value && e2.tx.origin == e1.tx.origin, "scenario: only msg.sender differs";
    resetObservations();
    storage init = lastStorage;
    permit@withrevert(e1, owner, spender, value, deadline, signature);
    bool reverted1 = lastReverted;
    storage after1 = lastStorage;
    bool chainSeen1 = gChainIdSeen; uint256 chain1 = gChainId;
    bool extSeen1 = gExtSeen; address extAddr1 = gExtAddr; uint256 extSize1 = gExtSize;
    resetObservations();
    permit@withrevert(e2, owner, spender, value, deadline, signature) at init;
    bool reverted2 = lastReverted;
    require chainSeen1 && gChainIdSeen => chain1 == gChainId, "same block, same chain id";
    require extSeen1 && gExtSeen && extAddr1 == gExtAddr => extSize1 == gExtSize, "same block, same code at the same address";
    assert reverted1 == reverted2, "whether permit succeeds depends on msg.sender";
    assert !reverted1 => after1[currentContract] == lastStorage[currentContract], "permit's effect depends on msg.sender";
    assert !reverted1 => allowance(owner, spender) == value, "allowance not recorded for the signed owner and spender";
}

// ======================================================================================================
// permit_sets_exact_allowance_only (+ the permit half of allowance_change_authorization)
// ======================================================================================================

function checkPermitFrame(address owner, address spender, uint256 value, uint256 n0,
        address a, address b, address x,
        uint256 allowanceAB, uint256 nonceX, uint256 balX, uint256 wardX, uint256 supply,
        uint192 chi0, uint64 rho0, uint256 ssr0, mathint init0) {
    assert allowance(owner, spender) == value, "permit did not overwrite allowance[owner][spender] with value";
    assert nonces(owner) == nextNonce(n0), "permit did not raise nonces[owner] by one";
    assert (a != owner || b != spender) => allowance(a, b) == allowanceAB, "permit changed another allowance";
    assert x != owner => nonces(x) == nonceX, "permit changed another nonce";
    assert balanceOf(x) == balX && wards(x) == wardX && totalSupply() == supply, "permit changed balances, wards or supply";
    assert currentContract.chi == chi0 && currentContract.rho == rho0 && currentContract.ssr == ssr0, "permit changed chi/rho/ssr";
    assert currentContract.ext_openzeppelin_storage_Initializable._initialized == init0, "permit changed the initializer state";
    return;
}

/// @property permit_sets_exact_allowance_only, allowance_change_authorization
rule permit_vrs_sets_exact_allowance_only(env e, address owner, address spender, uint256 value, uint256 deadline, uint8 v, bytes32 r, bytes32 s, address a, address b, address x) {
    uint256 n0 = nonces(owner);
    uint256 allowanceAB = allowance(a, b);
    uint256 nonceX = nonces(x);
    uint256 balX = balanceOf(x);
    uint256 wardX = wards(x);
    uint256 supply = totalSupply();
    uint192 chi0 = currentContract.chi;
    uint64 rho0 = currentContract.rho;
    uint256 ssr0 = currentContract.ssr;
    mathint init0 = currentContract.ext_openzeppelin_storage_Initializable._initialized;
    address impl0 = getImplementation();
    permit(e, owner, spender, value, deadline, v, r, s);
    checkPermitFrame(owner, spender, value, n0, a, b, x, allowanceAB, nonceX, balX, wardX, supply, chi0, rho0, ssr0, init0);
    assert getImplementation() == impl0, "permit changed the ERC-1967 implementation slot";
}

/// @property permit_sets_exact_allowance_only, allowance_change_authorization
rule permit_bytes_sets_exact_allowance_only(env e, address owner, address spender, uint256 value, uint256 deadline, bytes signature, address a, address b, address x) {
    uint256 n0 = nonces(owner);
    uint256 allowanceAB = allowance(a, b);
    uint256 nonceX = nonces(x);
    uint256 balX = balanceOf(x);
    uint256 wardX = wards(x);
    uint256 supply = totalSupply();
    uint192 chi0 = currentContract.chi;
    uint64 rho0 = currentContract.rho;
    uint256 ssr0 = currentContract.ssr;
    mathint init0 = currentContract.ext_openzeppelin_storage_Initializable._initialized;
    address impl0 = getImplementation();
    permit(e, owner, spender, value, deadline, signature);
    checkPermitFrame(owner, spender, value, n0, a, b, x, allowanceAB, nonceX, balX, wardX, supply, chi0, rho0, ssr0, init0);
    assert getImplementation() == impl0, "permit changed the ERC-1967 implementation slot";
}

// ======================================================================================================
// vrs_and_bytes_permit_equivalent
// ======================================================================================================

/// @property vrs_and_bytes_permit_equivalent
rule permit_vrs_equivalent_to_packed_bytes(env e, address owner, address spender, uint256 value, uint256 deadline, uint8 v, bytes32 r, bytes32 s) {
    bytes signature = eip712.encodeSig(r, s, v);
    resetObservations();
    storage init = lastStorage;
    permit@withrevert(e, owner, spender, value, deadline, v, r, s);
    bool reverted1 = lastReverted;
    storage after1 = lastStorage;
    mathint calls1 = g1271Calls; address signer1 = g1271Signer; bytes32 digest1 = g1271Digest; bytes32 sigHash1 = g1271SigHash;
    bool chainSeen1 = gChainIdSeen; uint256 chain1 = gChainId;
    bool extSeen1 = gExtSeen; address extAddr1 = gExtAddr; uint256 extSize1 = gExtSize;
    resetObservations();
    permit@withrevert(e, owner, spender, value, deadline, signature) at init;
    bool reverted2 = lastReverted;
    require chainSeen1 && gChainIdSeen => chain1 == gChainId, "same block, same chain id";
    require extSeen1 && gExtSeen && extAddr1 == gExtAddr => extSize1 == gExtSize, "same block, same code at the same address";
    assert reverted1 == reverted2, "permit(v,r,s) and permit(r||s||v) differ in reverting";
    assert !reverted1 => after1[currentContract] == lastStorage[currentContract], "permit(v,r,s) and permit(r||s||v) differ in effect";
    assert calls1 == g1271Calls, "the two forms differ in consulting ERC-1271";
    assert calls1 > 0 => signer1 == g1271Signer && digest1 == g1271Digest && sigHash1 == g1271SigHash,
        "the two forms present different (signer, digest, signature) to ERC-1271";
}

// ======================================================================================================
// nonces_change_only_by_one_via_permit
// ======================================================================================================

/// @property nonces_change_only_by_one_via_permit
rule nonces_unchanged_by_non_permit_methods(method f, env e, calldataarg args, address x) filtered { f -> !isPermit(f) && !f.isView } {
    uint256 before = nonces(x);
    f(e, args);
    assert nonces(x) == before, "a non-permit entry point changed a nonce";
}

/// @property nonces_change_only_by_one_via_permit
rule permit_vrs_raises_only_owner_nonce_by_one(env e, address owner, address spender, uint256 value, uint256 deadline, uint8 v, bytes32 r, bytes32 s, address x) {
    uint256 n0 = nonces(owner);
    uint256 nx = nonces(x);
    // nonces[owner] reaching 2^256-1 needs 2^256-1 successful permits by owner, one per transaction.
    require n0 < max_uint256, "nonce counter cannot reach 2^256-1 (one increment per successful permit transaction)";
    permit(e, owner, spender, value, deadline, v, r, s);
    assert nonces(owner) == n0 + 1, "permit did not raise the owner's nonce by exactly one";
    assert x != owner => nonces(x) == nx, "permit changed another account's nonce";
}

/// @property nonces_change_only_by_one_via_permit
rule permit_bytes_raises_only_owner_nonce_by_one(env e, address owner, address spender, uint256 value, uint256 deadline, bytes signature, address x) {
    uint256 n0 = nonces(owner);
    uint256 nx = nonces(x);
    require n0 < max_uint256, "nonce counter cannot reach 2^256-1 (one increment per successful permit transaction)";
    permit(e, owner, spender, value, deadline, signature);
    assert nonces(owner) == n0 + 1, "permit did not raise the owner's nonce by exactly one";
    assert x != owner => nonces(x) == nx, "permit changed another account's nonce";
}

// ======================================================================================================
// allowance_change_authorization (non-permit entry points; permit half: rules tagged above)
// ======================================================================================================

/// @property allowance_change_authorization
rule allowance_change_authorization_non_permit(method f, env e, calldataarg args, address o, address s) filtered { f -> !isPermit(f) && !f.isView } {
    uint256 before = allowance(o, s);
    f(e, args);
    uint256 after = allowance(o, s);
    assert after > before => f.selector == sig:approve(address,uint256).selector && e.msg.sender == o,
        "allowance increased other than by the owner's approve";
    assert after < before => (f.selector == sig:approve(address,uint256).selector && e.msg.sender == o)
                          || (spendsAllowance(f) && e.msg.sender == s),
        "allowance decreased other than by the owner's approve or the spender's own spend";
}

// ======================================================================================================
// balance_decrease_authorization
// ======================================================================================================

/// @property balance_decrease_authorization
rule balance_decrease_authorization(method f, env e, calldataarg args, address o) filtered { f -> !f.isView } {
    // Unchecked additions in transfer/transferFrom/_mint (SUsds.sol:240, 266, 290-291) cannot wrap: the sum
    // of balances equals totalSupply, and totalSupply + minted shares is bounded by the USDS supply.
    requireInvariant total_supply_equals_sum_of_balances();
    requireInvariant vault_usds_covers_all_shares();
    requireInvariant inv_usds_supply_covers_balances();
    requireInvariant inv_uninitialized_or_rates_at_least_ray();
    requireInvariant inv_no_shares_at_zero_or_vault();
    requireInvariant inv_uninitialized_vault_cannot_drip();
    requireInvariant ssr_never_below_ray();
    invNotFromVault(e);   // invariants.spec: SUsds makes no self-calls, so no transaction has msg.sender == SUsds
    require e.block.timestamp > 0, "no transaction executes at unix time 0 (as in invariants.spec)";
    uint256 balBefore = balanceOf(o);
    uint256 allowanceBefore = allowance(o, e.msg.sender);
    f(e, args);
    uint256 balAfter = balanceOf(o);
    assert balAfter < balBefore => e.msg.sender == o || allowanceBefore >= balBefore - balAfter,
        "balance decreased in a call by neither the holder nor a spender with sufficient allowance";
    assert balAfter < balBefore => f.selector == sig:transfer(address,uint256).selector || spendsAllowance(f),
        "balance decreased through an entry point other than transfer/transferFrom/withdraw/redeem";
}

// ======================================================================================================
// erc20_mutations_leave_vault_state_and_yield_untouched
// ======================================================================================================

/// @property erc20_mutations_leave_vault_state_and_yield_untouched
rule erc20_mutations_leave_vault_state_untouched(method f, env e, calldataarg args, address x) filtered { f -> isErc20Mutation(f) } {
    uint192 chi0 = currentContract.chi;
    uint64 rho0 = currentContract.rho;
    uint256 ssr0 = currentContract.ssr;
    uint256 ward0 = wards(x);
    uint256 nonce0 = nonces(x);
    uint256 supply0 = totalSupply();
    uint256 vaultUsds0 = stUsds.balanceOf[currentContract];
    uint256 vaultDai0 = stVat.dai[currentContract];
    f(e, args);
    assert currentContract.chi == chi0 && currentContract.rho == rho0 && currentContract.ssr == ssr0, "ERC-20 mutation changed chi/rho/ssr";
    assert wards(x) == ward0 && nonces(x) == nonce0 && totalSupply() == supply0, "ERC-20 mutation changed wards/nonces/totalSupply";
    assert stUsds.balanceOf[currentContract] == vaultUsds0 && stVat.dai[currentContract] == vaultDai0, "ERC-20 mutation changed the vault's USDS or Vat dai";
}

// Conversion views are called with @withrevert before and after, so states where a view reverts (chi_ == 0,
// overflow) are kept: the view must revert after exactly when it reverted before, and otherwise return the same.
/// @property erc20_mutations_leave_vault_state_and_yield_untouched
rule erc20_mutations_leave_conversion_views_unchanged(method f, env e, calldataarg args, uint256 amount) filtered { f -> isErc20Mutation(f) } {
    uint256 a0 = convertToAssets@withrevert(e, amount);   bool ra0 = lastReverted;
    uint256 s0 = convertToShares@withrevert(e, amount);   bool rs0 = lastReverted;
    uint256 m0 = previewMint@withrevert(e, amount);       bool rm0 = lastReverted;
    uint256 w0 = previewWithdraw@withrevert(e, amount);   bool rw0 = lastReverted;
    uint256 t0 = totalAssets@withrevert(e);               bool rt0 = lastReverted;
    f(e, args);
    uint256 a1 = convertToAssets@withrevert(e, amount);   bool ra1 = lastReverted;
    uint256 s1 = convertToShares@withrevert(e, amount);   bool rs1 = lastReverted;
    uint256 m1 = previewMint@withrevert(e, amount);       bool rm1 = lastReverted;
    uint256 w1 = previewWithdraw@withrevert(e, amount);   bool rw1 = lastReverted;
    uint256 t1 = totalAssets@withrevert(e);               bool rt1 = lastReverted;
    assert ra0 == ra1 && (!ra0 => a0 == a1), "ERC-20 mutation changed convertToAssets in the same block";
    assert rs0 == rs1 && (!rs0 => s0 == s1), "ERC-20 mutation changed convertToShares in the same block";
    assert rm0 == rm1 && (!rm0 => m0 == m1), "ERC-20 mutation changed previewMint in the same block";
    assert rw0 == rw1 && (!rw0 => w0 == w1), "ERC-20 mutation changed previewWithdraw in the same block";
    assert rt0 == rt1 && (!rt0 => t0 == t1), "ERC-20 mutation changed totalAssets in the same block";
}

/// @property erc20_mutations_leave_vault_state_and_yield_untouched
rule erc20_mutation_does_not_change_next_drip(method f, env e1, env e2, calldataarg args) filtered { f -> isErc20Mutation(f) } {
    require e2.block.timestamp >= e1.block.timestamp, "drip happens after the ERC-20 mutation";
    storage init = lastStorage;
    // Path A: the ERC-20 mutation happens in the interval, then drip.
    f(e1, args);
    drip@withrevert(e2);
    bool revertedA = lastReverted;
    storage afterA = lastStorage;
    uint192 chiA = currentContract.chi;
    uint64 rhoA = currentContract.rho;
    // Path B: no mutation, drip at the same time.
    drip@withrevert(e2) at init;
    bool revertedB = lastReverted;
    assert revertedA == revertedB, "an ERC-20 mutation changed whether drip succeeds";
    assert !revertedA => chiA == currentContract.chi && rhoA == currentContract.rho, "an ERC-20 mutation changed the chi drip produces";
    assert !revertedA => afterA[stVat] == lastStorage[stVat] && afterA[stUsds] == lastStorage[stUsds] && afterA[stJoin] == lastStorage[stJoin],
        "an ERC-20 mutation changed what drip mints (Vat / UsdsJoin / USDS state)";
}

// ======================================================================================================
// transfer_preserves_aggregate_redeemable
// ======================================================================================================

/// @property transfer_preserves_aggregate_redeemable
rule transfer_moves_max_redeem_exactly(env e, address to, uint256 v, address other) {
    requireInvariant total_supply_equals_sum_of_balances();
    requireInvariant ssr_never_below_ray();
    requireInvariant inv_uninitialized_or_rates_at_least_ray();
    requireInvariant inv_no_shares_at_zero_or_vault();
    invNotFromVault(e);   // invariants.spec: SUsds makes no self-calls
    address from = e.msg.sender;
    require from != to, "scenario: from != to";
    mathint fromBefore = maxRedeem(from);
    mathint toBefore = maxRedeem(to);
    uint256 otherRedeem = maxRedeem(other);
    transfer(e, to, v);
    assert maxRedeem(from) == fromBefore - v && maxRedeem(to) == toBefore + v, "maxRedeem did not move by exactly v";
    assert other != from && other != to => maxRedeem(other) == otherRedeem, "transfer changed a third party's maxRedeem";
}

/// @property transfer_preserves_aggregate_redeemable
rule transferFrom_moves_max_redeem_exactly(env e, address from, address to, uint256 v, address other) {
    requireInvariant total_supply_equals_sum_of_balances();
    requireInvariant ssr_never_below_ray();
    requireInvariant inv_uninitialized_or_rates_at_least_ray();
    requireInvariant inv_no_shares_at_zero_or_vault();
    invNotFromVault(e);   // invariants.spec: SUsds makes no self-calls
    require from != to, "scenario: from != to";
    mathint fromBefore = maxRedeem(from);
    mathint toBefore = maxRedeem(to);
    uint256 otherRedeem = maxRedeem(other);
    transferFrom(e, from, to, v);
    assert maxRedeem(from) == fromBefore - v && maxRedeem(to) == toBefore + v, "maxRedeem did not move by exactly v";
    assert other != from && other != to => maxRedeem(other) == otherRedeem, "transferFrom changed a third party's maxRedeem";
}

// maxWithdraw(other) is called with @withrevert before and after (it can revert on rpow*chi overflow), so no
// state is dropped: same revert status, same value.
/// @property transfer_preserves_aggregate_redeemable
rule transfer_keeps_third_party_max_withdraw(env e, address to, uint256 v, address other) {
    requireInvariant total_supply_equals_sum_of_balances();
    address from = e.msg.sender;
    require other != from && other != to, "scenario: a third party";
    uint256 w0 = maxWithdraw@withrevert(e, other); bool r0 = lastReverted;
    transfer(e, to, v);
    uint256 w1 = maxWithdraw@withrevert(e, other); bool r1 = lastReverted;
    assert r0 == r1 && (!r0 => w0 == w1), "transfer changed a third party's maxWithdraw";
}

/// @property transfer_preserves_aggregate_redeemable
rule transferFrom_keeps_third_party_max_withdraw(env e, address from, address to, uint256 v, address other) {
    requireInvariant total_supply_equals_sum_of_balances();
    require other != from && other != to, "scenario: a third party";
    uint256 w0 = maxWithdraw@withrevert(e, other); bool r0 = lastReverted;
    transferFrom(e, from, to, v);
    uint256 w1 = maxWithdraw@withrevert(e, other); bool r1 = lastReverted;
    assert r0 == r1 && (!r0 => w0 == w1), "transferFrom changed a third party's maxWithdraw";
}

// The 1-wei bound is stated by the property itself (transfer_preserves_aggregate_redeemable).
/// @property transfer_preserves_aggregate_redeemable
rule transfer_combined_assets_within_one_wei(env e, address to, uint256 v) {
    requireInvariant total_supply_equals_sum_of_balances();
    requireInvariant ssr_never_below_ray();
    requireInvariant inv_uninitialized_or_rates_at_least_ray();
    requireInvariant inv_no_shares_at_zero_or_vault();
    invNotFromVault(e);   // invariants.spec: SUsds makes no self-calls
    address from = e.msg.sender;
    require from != to, "scenario: from != to";
    mathint before = convertToAssets(e, balanceOf(from)) + convertToAssets(e, balanceOf(to));
    transfer(e, to, v);
    mathint after = convertToAssets(e, balanceOf(from)) + convertToAssets(e, balanceOf(to));
    assert after - before <= 1 && before - after <= 1, "combined convertToAssets moved by more than 1 wei";
}

/// @property transfer_preserves_aggregate_redeemable
rule transferFrom_combined_assets_within_one_wei(env e, address from, address to, uint256 v) {
    requireInvariant total_supply_equals_sum_of_balances();
    requireInvariant ssr_never_below_ray();
    requireInvariant inv_uninitialized_or_rates_at_least_ray();
    requireInvariant inv_no_shares_at_zero_or_vault();
    invNotFromVault(e);   // invariants.spec: SUsds makes no self-calls
    require from != to, "scenario: from != to";
    mathint before = convertToAssets(e, balanceOf(from)) + convertToAssets(e, balanceOf(to));
    transferFrom(e, from, to, v);
    mathint after = convertToAssets(e, balanceOf(from)) + convertToAssets(e, balanceOf(to));
    assert after - before <= 1 && before - after <= 1, "combined convertToAssets moved by more than 1 wei";
}

/// @property transfer_preserves_aggregate_redeemable
rule transfer_combined_assets_never_increase(env e, address to, uint256 v) {
    requireInvariant total_supply_equals_sum_of_balances();
    requireInvariant ssr_never_below_ray();
    requireInvariant inv_uninitialized_or_rates_at_least_ray();
    requireInvariant inv_no_shares_at_zero_or_vault();
    invNotFromVault(e);   // invariants.spec: SUsds makes no self-calls
    address from = e.msg.sender;
    require from != to, "scenario: from != to";
    mathint before = convertToAssets(e, balanceOf(from)) + convertToAssets(e, balanceOf(to));
    transfer(e, to, v);
    mathint after = convertToAssets(e, balanceOf(from)) + convertToAssets(e, balanceOf(to));
    assert after <= before, "a transfer increased the parties' combined convertToAssets";
}

/// @property transfer_preserves_aggregate_redeemable
rule transferFrom_combined_assets_never_increase(env e, address from, address to, uint256 v) {
    requireInvariant total_supply_equals_sum_of_balances();
    requireInvariant ssr_never_below_ray();
    requireInvariant inv_uninitialized_or_rates_at_least_ray();
    requireInvariant inv_no_shares_at_zero_or_vault();
    invNotFromVault(e);   // invariants.spec: SUsds makes no self-calls
    require from != to, "scenario: from != to";
    mathint before = convertToAssets(e, balanceOf(from)) + convertToAssets(e, balanceOf(to));
    transferFrom(e, from, to, v);
    mathint after = convertToAssets(e, balanceOf(from)) + convertToAssets(e, balanceOf(to));
    assert after <= before, "a transferFrom increased the parties' combined convertToAssets";
}

// ======================================================================================================
// Model sanity (no property): the ERC-1271 path is reachable and the model is consulted.
// ======================================================================================================

rule erc1271_model_path_reachable(env e, address owner, address spender, uint256 value, uint256 deadline, bytes signature) {
    resetObservations();
    permit(e, owner, spender, value, deadline, signature);
    satisfy g1271Calls > 0 && g1271Signer == owner;
}
