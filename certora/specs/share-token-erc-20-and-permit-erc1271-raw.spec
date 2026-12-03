import "summaries/SUsds_base_summaries.spec";
import "summaries/SUsds_call_resolution.spec";
import "erc7201.spec";
import "summaries/SUsds_difficulty_summaries.spec";

// Unit share-token-erc-20-and-permit, second spec file (part 4). It covers the "returns data of the wrong length"
// part of permit_requires_valid_signature.
//
// Why a separate file: the main spec summarizes isValidSignature with a CVL function, so that it can record the
// signer and the digest for EVERY owner address. A CVL summary always returns data of the declared size (32 bytes),
// so it cannot exercise the `result.length == 32` check (SUsds.sol:434). Summaries apply to the whole spec, so this
// file replaces the CVL model with a real scene contract, Erc1271SignerHarness. The harness returns data of any
// length and content, or reverts, chosen per digest from its arbitrary storage.

using Erc1271SignerHarness as signerHarness;   // certora/harnesses/Erc1271SignerHarness.sol
using Eip712PermitHelper as eip712raw;         // certora/harnesses/Eip712PermitHelper.sol (standards-derived digest)

methods {
    function nonces(address) external returns (uint256) envfree;
    function Eip712PermitHelper.permitDigest(uint256, address, address, address, uint256, uint256, uint256) external returns (bytes32) envfree;
    function Eip712PermitHelper.encodeSig(bytes32, bytes32, uint8) external returns (bytes) envfree;

    // The staticcall at SUsds.sol:430 targets `owner`, so the prover cannot resolve it statically. Every rule here
    // fixes owner == signerHarness. DISPATCHER(true) then runs the harness's real code, as a real call with real
    // return data, so the harness's arbitrary-length answer reaches SUsds unchanged. The harness is the only scene
    // contract that implements isValidSignature.
    function _.isValidSignature(bytes32, bytes) external => DISPATCHER(true);
}

// IERC1271.isValidSignature.selector as the exact 32-byte word abi.decode(result,(bytes4)) accepts.
definition MAGIC_WORD_RAW() returns bytes32 =
    to_bytes32(0x1626ba7e00000000000000000000000000000000000000000000000000000000);

persistent ghost mathint gHCalls;
persistent ghost bytes32 gHDigest;
persistent ghost bool gRawChainIdSeen;
persistent ghost uint256 gRawChainId;

// The first storage read in every isValidSignature call is revertFor[digest].
hook Sload bool b signerHarness.revertFor[KEY bytes32 h] {
    gHCalls = gHCalls + 1;
    gHDigest = h;
}

hook CHAINID uint v {
    if (executingContract == currentContract) {
        gRawChainIdSeen = true;
        gRawChainId = v;
    }
}

function resetRaw() {
    gHCalls = 0;
    gRawChainIdSeen = false;
}

// The signer was asked about digest d and answered exactly 32 bytes whose word is the exact magic value:
// 0x1626ba7e followed by 28 zero bytes, without reverting.
function harnessAccepted(bytes32 d) returns bool {
    return gHCalls > 0 && gHDigest == d
        && !signerHarness.revertFor[d]
        && signerHarness.lenFor[d] == 32
        && signerHarness.word0For[d] == MAGIC_WORD_RAW();
}

function expectedDigestRaw(address owner, address spender, uint256 value, uint256 nonce, uint256 deadline) returns bytes32 {
    return eip712raw.permitDigest(gRawChainId, currentContract, owner, spender, value, nonce, deadline);
}

/// @property permit_requires_valid_signature
rule permit_vrs_erc1271_raw_answer_must_be_exact(env e, address spender, uint256 value, uint256 deadline, uint8 v, bytes32 r, bytes32 s) {
    address owner = signerHarness;
    resetRaw();
    uint256 n0 = nonces(owner);
    permit@withrevert(e, owner, spender, value, deadline, v, r, s);
    bool reverted = lastReverted;
    bytes32 d = expectedDigestRaw(owner, spender, value, n0, deadline);
    assert !reverted && ecrecover(d, v, r, s) != owner => gRawChainIdSeen && harnessAccepted(d),
        "permit accepted an ERC-1271 answer that is not exactly 32 bytes of the magic word for the expected digest";
}

/// @property permit_requires_valid_signature
rule permit_bytes65_erc1271_raw_answer_must_be_exact(env e, address spender, uint256 value, uint256 deadline, uint8 v, bytes32 r, bytes32 s) {
    address owner = signerHarness;
    // Every 65-byte signature is r || s || v for exactly one (r, s, v).
    bytes signature = eip712raw.encodeSig(r, s, v);
    resetRaw();
    uint256 n0 = nonces(owner);
    permit@withrevert(e, owner, spender, value, deadline, signature);
    bool reverted = lastReverted;
    bytes32 d = expectedDigestRaw(owner, spender, value, n0, deadline);
    assert !reverted && ecrecover(d, v, r, s) != owner => gRawChainIdSeen && harnessAccepted(d),
        "permit accepted an ERC-1271 answer that is not exactly 32 bytes of the magic word for the expected digest";
}

/// @property permit_requires_valid_signature
rule permit_bytes_non65_erc1271_raw_answer_must_be_exact(env e, address spender, uint256 value, uint256 deadline, bytes signature) {
    require signature.length != 65, "scenario: a signature that is not 65 bytes long (no ECDSA attempt)";
    address owner = signerHarness;
    resetRaw();
    uint256 n0 = nonces(owner);
    permit@withrevert(e, owner, spender, value, deadline, signature);
    bool reverted = lastReverted;
    bytes32 d = expectedDigestRaw(owner, spender, value, n0, deadline);
    assert !reverted => gRawChainIdSeen && harnessAccepted(d),
        "permit accepted an ERC-1271 answer that is not exactly 32 bytes of the magic word for the expected digest";
}

// Reachability (no property): the harness path is reached, both for an accepted answer and for one of the wrong length.
rule erc1271_raw_signer_accept_path_reachable(env e, address spender, uint256 value, uint256 deadline, bytes signature) {
    address owner = signerHarness;
    resetRaw();
    permit@withrevert(e, owner, spender, value, deadline, signature);
    satisfy !lastReverted && gHCalls > 0;
}

rule erc1271_raw_signer_wrong_length_path_reachable(env e, address spender, uint256 value, uint256 deadline, bytes signature) {
    address owner = signerHarness;
    resetRaw();
    permit@withrevert(e, owner, spender, value, deadline, signature);
    satisfy gHCalls > 0 && signerHarness.lenFor[gHDigest] != 32 && signerHarness.word0For[gHDigest] == MAGIC_WORD_RAW();
}
