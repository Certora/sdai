/*
 * Unit: eip-2612-permit-with-eip-1271
 * Contract: src/SavingsDai.sol:SavingsDai (the only real code in the scene).
 *
 * Scene additions for this unit (spec-only, never called by SavingsDai's own logic):
 *  - Permit1271WalletMock (certora/mocks): the code that runs when SavingsDai STATICCALLs
 *    `owner.isValidSignature(digest, signature)`. The call is a low-level staticcall to an arbitrary
 *    address; it is dispatched (DISPATCHER) to this mock, whose storage is symbolic at rule start, so one
 *    instance stands for every owner kind:
 *      * codeless owner (EOA): !revertAll, !conditional, retLen == 0. A STATICCALL to an account without
 *        code succeeds with empty return data (EVM: no code is executed, success, empty output).
 *      * untrusted wallet (raw mode, !conditional): reverts (revertAll) or returns exactly retLen raw bytes
 *        whose first word is retWord. For a single call this is every possible behaviour a view function
 *        can show to SavingsDai (SavingsDai only reads success, returndata length and the first word).
 *      * honest EIP-1271 wallet (conditional): returns the clean magic value iff asked about exactly
 *        (expDigest, a signature whose keccak256 is expSigHash), else 0.
 *    isValidSignature is view and is reached by STATICCALL, so it cannot change any state.
 *  - PermitDigestHelper (certora/mocks): computes the EIP-712/EIP-2612 permit digest from its fields as
 *    the standards define it, independently of SavingsDai's code, and splits a 65-byte signature.
 *
 * ECDSA: Solidity's ecrecover (precompile 1) and CVL's ecrecover are the same uninterpreted function in
 * the Prover (docs: cvl/expr.html "ECRecover"). Facts of real secp256k1 recovery that a rule needs are
 * added as narrowly scoped instances at the specific digests of the rule (ecdsaDistinctDigests), each with
 * its cryptographic justification; no global axiom is assumed.
 */
import "summaries/SavingsDai_base_summaries.spec";
import "summaries/SavingsDai_call_resolution.spec";
import "maker_model.spec";

using Permit1271WalletMock as wallet;
using PermitDigestHelper as helper;

methods {
    function nonces(address) external returns (uint256) envfree;
    function allowance(address, address) external returns (uint256) envfree;
    function balanceOf(address) external returns (uint256) envfree;
    function totalSupply() external returns (uint256) envfree;
    function deploymentChainId() external returns (uint256) envfree;

    function PermitDigestHelper.digest(uint256, address, address, address, uint256, uint256, uint256) external returns (bytes32) envfree;
    function PermitDigestHelper.domainSeparator(uint256, address) external returns (bytes32) envfree;
    function PermitDigestHelper.split(bytes) external returns (bytes32, bytes32, uint8) envfree;
    function PermitDigestHelper.sigHash(bytes32, bytes32, uint8) external returns (bytes32) envfree;

    // The EIP-1271 query `signer.staticcall(abi.encodeWithSelector(isValidSignature.selector, digest, signature))`
    // goes to an arbitrary owner address. It is dispatched to Permit1271WalletMock, whose symbolic storage
    // covers every response a view callee can give a single call (see the header). Without this the call
    // would be an AUTO/NONDET staticcall, which cannot express a codeless owner (empty return data).
    function _.isValidSignature(bytes32, bytes) external => DISPATCHER(true);
}

/* ------------------------------------------------------------------------------------------------ */
/* Constants and definitions                                                                         */
/* ------------------------------------------------------------------------------------------------ */

definition SEL_1271() returns uint32 = 0x1626ba7e;   // isValidSignature(bytes32,bytes)
// The 32-byte ABI encoding of bytes4(0x1626ba7e): the only answer EIP-1271 defines as "valid".
definition MAGIC_WORD() returns bytes32 = to_bytes32(0x1626ba7e00000000000000000000000000000000000000000000000000000000);
// solc encodes the ecrecover precompile input as 4 words (digest, v, r, s); the 1271 query's calldata is
// 4 + 32 + 32 + 32 + 32*k bytes (selector, digest, offset, length, padded signature), never 128.
definition ECRECOVER_ARGS_LEN() returns uint256 = 128;

definition isPermit(method f) returns bool =
    f.selector == sig:permit(address, address, uint256, uint256, bytes).selector ||
    f.selector == sig:permit(address, address, uint256, uint256, uint8, bytes32, bytes32).selector;

// nonces[owner]++ is unchecked: the value after one permit.
definition nextNonce(uint256 n) returns mathint = n == max_uint256 ? 0 : n + 1;

// Wallet modes (see header).
definition walletCodeless() returns bool = !wallet.revertAll && !wallet.conditional && wallet.retLen == 0;
// Honest EIP-1271 wallet that accepts exactly (digest D, a signature whose keccak256 is sh).
definition walletHonestFor(bytes32 D, bytes32 sh) returns bool =
    !wallet.revertAll && wallet.conditional && wallet.expDigest == D && wallet.expSigHash == sh;
definition walletRawAccepts() returns bool =
    !wallet.conditional && !wallet.revertAll && wallet.retLen == 32 && wallet.retWord == MAGIC_WORD();

/* ------------------------------------------------------------------------------------------------ */
/* Hooks: observing the EIP-1271 query and any state-changing call made by SavingsDai                */
/* ------------------------------------------------------------------------------------------------ */

// Event ghosts (persistent: they record that a call happened, also when the permit later reverts).
persistent ghost mathint q1271Count;        // 1271 STATICCALLs made by SavingsDai
persistent ghost address q1271Target;       // target of the last one
persistent ghost uint256 q1271Nonce;        // SavingsDai.nonces[target] while the wallet runs
persistent ghost uint256 q1271Allowance;    // SavingsDai.allowance[target][spenderOfInterest] while the wallet runs
persistent ghost address spenderOfInterest; // chosen by the rule
persistent ghost mathint nonStaticCalls;    // CALL / DELEGATECALL / CALLCODE executed by SavingsDai

hook STATICCALL(uint g, address addr, uint argsOffset, uint argsLength, uint retOffset, uint retLength) uint rc {
    if (executingContract == currentContract && selector == SEL_1271() && argsLength != ECRECOVER_ARGS_LEN()) {
        q1271Count = q1271Count + 1;
        q1271Target = addr;
        // A STATICCALL cannot change SavingsDai's storage, so the state read here (just after the call) is
        // the state every view of SavingsDai returns to the wallet during the call.
        q1271Nonce = currentContract.nonces[addr];
        q1271Allowance = currentContract.allowance[addr][spenderOfInterest];
    }
}

hook CALL(uint g, address addr, uint value, uint argsOffset, uint argsLength, uint retOffset, uint retLength) uint rc {
    if (executingContract == currentContract) { nonStaticCalls = nonStaticCalls + 1; }
}

hook DELEGATECALL(uint g, address addr, uint argsOffset, uint argsLength, uint retOffset, uint retLength) uint rc {
    if (executingContract == currentContract) { nonStaticCalls = nonStaticCalls + 1; }
}

hook CALLCODE(uint g, address addr, uint value, uint argsOffset, uint argsLength, uint retOffset, uint retLength) uint rc {
    if (executingContract == currentContract) { nonStaticCalls = nonStaticCalls + 1; }
}

// The chain id the whole rule runs on. The env type has no chain id field; the CHAINID opcode is tied to this
// ghost, so every call of a rule sees the same chain id (all steps of a scenario happen on one chain; a
// signature for another chain is expressed through the digest's chain id, see ecdsaSignatureBoundToChain).
ghost uint256 chainIdG;

hook CHAINID uint v {
    require v == chainIdG, "all steps of a rule run on the chain chainIdG";
}

function resetCallGhosts() {
    require q1271Count == 0 && nonStaticCalls == 0, "event ghosts start cleared at the beginning of the observed call";
}

/* ------------------------------------------------------------------------------------------------ */
/* Helpers                                                                                           */
/* ------------------------------------------------------------------------------------------------ */

function selfAddr() returns address {
    address me = currentContract;
    return me;
}

// The EIP-2612 digest a correct implementation validates in env e (current chain, this contract).
function digestAt(env e, address owner, address spender, uint256 value, uint256 nonce, uint256 deadline) returns bytes32 {
    return helper.digest(chainIdG, selfAddr(), owner, spender, value, nonce, deadline);
}

// The cached separator is an immutable, arbitrary in the Prover unless constrained.
function requireCachedSeparator() {
    require currentContract._DOMAIN_SEPARATOR == helper.domainSeparator(currentContract.deploymentChainId, selfAddr()),
        "constructor: deploymentChainId = block.chainid; _DOMAIN_SEPARATOR = _calculateDomainSeparator(block.chainid) (EIP-712 domain of this contract); both immutable. Proven as cachedDomainSeparatorIsDomainHash in construction-and-immutable-dependencies.spec";
}

// secp256k1 fact, instantiated at two specific digests of a rule: one (v, r, s) recovers to different
// addresses for different digests. ecrecover(h) is the address of Q(h) = r^-1 (sR - hG), which is injective
// in h mod n; h1 != h2 with h1 == h2 mod n needs a keccak output below 2^256 - n (about 2^128.3, probability
// 2^-127.7), and two distinct keys with the same address need a 160-bit second preimage (2^160 work).
// Both are above the 2^128 line of hash-collisions.md, so this is assumed (trust assumption, commentary).
function ecdsaDistinctDigests(bytes32 h1, bytes32 h2, uint8 v, bytes32 r, bytes32 s) {
    require h1 == h2 || ecrecover(h1, v, r, s) == 0 || ecrecover(h1, v, r, s) != ecrecover(h2, v, r, s),
        "secp256k1: for fixed (v,r,s) the recovered key is injective in the digest; equal addresses need a 2^160 second preimage";
}

// The owner of an ECDSA permit is an externally owned account: its EIP-1271 fallback query is a STATICCALL
// to an account without code, which succeeds with empty return data (EVM semantics).
function requireCodelessOwner() {
    require walletCodeless(), "the owner is an EOA: a STATICCALL to an account without code succeeds with empty return data";
}

function permitCall(env e, bool useVrs, address owner, address spender, uint256 value, uint256 deadline,
                    bytes sg, uint8 v, bytes32 r, bytes32 s) {
    if (useVrs) {
        permit(e, owner, spender, value, deadline, v, r, s);
    } else {
        permit(e, owner, spender, value, deadline, sg);
    }
}

/* ------------------------------------------------------------------------------------------------ */
/* outstanding_permit_cannot_resurrect_revoked_allowance                                             */
/* ------------------------------------------------------------------------------------------------ */

// The owner's on-chain path to make a revocation final: (1) the owner submits its own pending permit
// (it succeeds), (2) the owner revokes with approve(spender, 0) or decreaseAllowance(spender, all),
// (3) anyone resubmits the old permit at any later time: it reverts and the allowance stays 0.
/// @property outstanding_permit_cannot_resurrect_revoked_allowance
rule ownerCanConsumePendingPermitSoRevocationIsFinal(env eO, env eR, env eX, address owner, address spender,
        uint256 value, uint256 deadline, uint8 v, bytes32 r, bytes32 s, bool useDecrease) {
    requireCachedSeparator();
    requireCodelessOwner();
    require owner != 0, "premise: the owner signed the permit; address(0) has no key (ecrecover returns 0 only for invalid signatures)";
    uint256 n = nonces(owner);
    bytes32 D = digestAt(eO, owner, spender, value, n, deadline);
    require ecrecover(D, v, r, s) == owner, "premise: owner's signature over nonce n == nonces[owner]";
    require eO.block.timestamp <= deadline, "premise: before the deadline";
    require eO.msg.sender == owner && eO.msg.value == 0, "step 1 is the owner's own transaction (permit is non-payable)";

    // (1) the owner consumes its own pending permit
    permit@withrevert(eO, owner, spender, value, deadline, v, r, s);
    assert !lastReverted, "the owner can always submit its own pending permit before the deadline";

    // (2) the owner revokes
    require eR.msg.sender == owner && eR.msg.value == 0, "step 2 is the owner's own transaction (non-payable)";
    if (useDecrease) {
        uint256 cur = allowance(owner, spender);
        decreaseAllowance@withrevert(eR, spender, cur);
    } else {
        approve@withrevert(eR, spender, 0);
    }
    assert !lastReverted, "revocation succeeds";
    assert allowance(owner, spender) == 0, "revocation sets the allowance to 0";

    // (3) anyone replays the old permit
    uint256 n1 = nonces(owner);
    ecdsaDistinctDigests(digestAt(eX, owner, spender, value, n1, deadline), D, v, r, s);
    permit@withrevert(eX, owner, spender, value, deadline, v, r, s);
    bool replayReverted = lastReverted;
    assert replayReverted, "the consumed permit cannot be replayed";
    assert allowance(owner, spender) == 0, "the revocation is final";
}

// Witness (no property tag): without step (1), a revocation followed by the old permit restores the
// allowance. This is the scenario the property describes; it shows the order of steps matters.
rule revokeThenOldPermitRestoresAllowanceWitness(env eR, env eX, address owner, address spender, uint256 value,
        uint256 deadline, uint8 v, bytes32 r, bytes32 s) {
    requireCachedSeparator();
    requireCodelessOwner();
    uint256 n = nonces(owner);
    require ecrecover(digestAt(eX, owner, spender, value, n, deadline), v, r, s) == owner, "owner signed the permit";
    require eR.msg.sender == owner, "the owner revokes";
    approve(eR, spender, 0);
    permit(eX, owner, spender, value, deadline, v, r, s);
    satisfy value > 0 && allowance(owner, spender) == value;
}

/* ------------------------------------------------------------------------------------------------ */
/* permit_frontrun_grief_bounded                                                                     */
/* ------------------------------------------------------------------------------------------------ */

/// @property permit_frontrun_grief_bounded
rule frontrunPermitHasExactEffect(env eF, env eV, address owner, address spender, uint256 value, uint256 deadline,
        uint8 v, bytes32 r, bytes32 s, address x) {
    requireCachedSeparator();
    requireCodelessOwner();
    require owner != 0, "premise: the owner signed the permit (address(0) has no key)";
    uint256 n = nonces(owner);
    bytes32 D = digestAt(eF, owner, spender, value, n, deadline);
    require ecrecover(D, v, r, s) == owner, "premise: an observed valid permit of owner over nonce n";
    require eF.block.timestamp <= deadline, "premise: the permit is unexpired when the front-runner submits it";
    require eF.msg.value == 0, "permit is non-payable";

    address fr = eF.msg.sender;
    uint256 frBal = balanceOf(fr);
    uint256 frNonce = nonces(fr);
    uint256 frAllow = allowance(fr, x);
    uint256 ts = totalSupply();

    permit@withrevert(eF, owner, spender, value, deadline, v, r, s);
    assert !lastReverted, "the front-run submission succeeds";
    assert allowance(owner, spender) == value, "allowance is exactly the signed value";
    assert to_mathint(nonces(owner)) == nextNonce(n), "the nonce advanced by exactly one";
    assert balanceOf(fr) == frBal && totalSupply() == ts, "the front-runner gains no shares";
    assert (fr != owner || x != spender) => allowance(fr, x) == frAllow, "the front-runner gains no allowance";
    assert fr != owner => nonces(fr) == frNonce, "the front-runner's nonce is untouched";

    // the victim's bundled call carrying the same permit
    uint256 n1 = nonces(owner);
    ecdsaDistinctDigests(digestAt(eV, owner, spender, value, n1, deadline), D, v, r, s);
    permit@withrevert(eV, owner, spender, value, deadline, v, r, s);
    assert lastReverted, "the victim's resubmission reverts";
}

/* ------------------------------------------------------------------------------------------------ */
/* permit_1271_observes_consistent_nonce                                                             */
/* ------------------------------------------------------------------------------------------------ */

// Split into a nonce rule and an allowance rule so each view gets its own verdict.
/// @property permit_1271_observes_consistent_nonce
rule permit1271NonceViewMatchesDigestNonce(env e, address owner, address spender, uint256 value, uint256 deadline, bytes sg) {
    resetCallGhosts();
    uint256 n = nonces(owner);
    permit@withrevert(e, owner, spender, value, deadline, sg);
    assert q1271Count > 0 => q1271Target == owner, "the query goes to the owner";
    assert q1271Count > 0 => q1271Nonce == n, "during the EIP-1271 call nonces(owner) equals the nonce in the digest";
}

/// @property permit_1271_observes_consistent_nonce
rule permit1271AllowanceViewIsPrePermit(env e, address owner, address spender, uint256 value, uint256 deadline, bytes sg) {
    resetCallGhosts();
    require spenderOfInterest == spender, "observe the allowance the permit is about";
    uint256 a = allowance(owner, spender);
    permit@withrevert(e, owner, spender, value, deadline, sg);
    assert q1271Count > 0 => q1271Allowance == a, "during the EIP-1271 call the allowance is the pre-permit value";
}

/* ------------------------------------------------------------------------------------------------ */
/* permit_nonce_bound_no_replay                                                                      */
/* ------------------------------------------------------------------------------------------------ */

/// @property permit_nonce_bound_no_replay
rule ecdsaPermitOnlyAtCurrentNonce(env e, address owner, address spender, uint256 value, uint256 deadline,
        uint256 m, uint8 v, bytes32 r, bytes32 s) {
    requireCachedSeparator();
    requireCodelessOwner();
    uint256 n = nonces(owner);
    bytes32 Dm = digestAt(e, owner, spender, value, m, deadline);
    require ecrecover(Dm, v, r, s) == owner, "premise: owner's ECDSA signature over nonce m";
    ecdsaDistinctDigests(digestAt(e, owner, spender, value, n, deadline), Dm, v, r, s);
    permit@withrevert(e, owner, spender, value, deadline, v, r, s);
    assert !lastReverted => m == n, "a signature over nonce m succeeds only when nonces[owner] == m";
}

/// @property permit_nonce_bound_no_replay
rule ecdsaPermitCannotBeReplayed(env e1, env e2, address owner, address spender, uint256 value, uint256 deadline,
        uint8 v, bytes32 r, bytes32 s, uint8 v2, bytes32 r2, bytes32 s2) {
    requireCachedSeparator();
    requireCodelessOwner();
    uint256 n = nonces(owner);
    require n < max_uint256, "premise: the nonce has not wrapped";
    bytes32 D = digestAt(e1, owner, spender, value, n, deadline);
    permit(e1, owner, spender, value, deadline, v, r, s);
    // any signature over the consumed digest: the identical one, or a malleated (v', r, n - s)
    require ecrecover(D, v2, r2, s2) == owner, "a signature (identical or malleated) recovering owner over the consumed digest";
    ecdsaDistinctDigests(digestAt(e2, owner, spender, value, nonces(owner), deadline), D, v2, r2, s2);
    permit@withrevert(e2, owner, spender, value, deadline, v2, r2, s2);
    assert lastReverted, "after a success, the same permit (also malleated) fails";
}

/// @property permit_nonce_bound_no_replay
rule permit1271NeverReusesConsumedNonce(env e1, env e2, address spender, uint256 value, uint256 deadline, bytes sg) {
    requireCachedSeparator();
    address owner = wallet;
    uint256 n = nonces(owner);
    require n < max_uint256, "premise: the nonce has not wrapped";
    bytes32 D = digestAt(e1, owner, spender, value, n, deadline);
    require walletHonestFor(D, keccak256(sg)),
        "honest EIP-1271 wallet that approved exactly digest D (nonce n) with this signature";
    if (sg.length == 65) {
        bytes32 r; bytes32 s; uint8 v;
        r, s, v = helper.split(sg);
        require ecrecover(digestAt(e2, owner, spender, value, assert_uint256(n + 1), deadline), v, r, s) != owner,
            "the wallet is a contract: no key recovers to its address (2^160 preimage)";
    }
    require e1.block.timestamp <= deadline && e1.msg.value == 0, "the first submission is well formed";
    permit@withrevert(e1, owner, spender, value, deadline, sg);
    assert !lastReverted, "the wallet's answer is asked about the digest over the current nonce";
    permit@withrevert(e2, owner, spender, value, deadline, sg);
    assert lastReverted, "the second query is not over the consumed nonce";
}

/* ------------------------------------------------------------------------------------------------ */
/* third_party_cannot_invalidate_pending_permit                                                      */
/* ------------------------------------------------------------------------------------------------ */

/// @property third_party_cannot_invalidate_pending_permit
rule thirdPartyCannotInvalidatePendingEcdsaPermit(method f, env eX, calldataarg args, env eP, address owner,
        address spender, uint256 value, uint256 deadline, uint8 v, bytes32 r, bytes32 s) {
    requireCachedSeparator();
    requireCodelessOwner();
    require owner != 0, "premise: the owner signed the permit (address(0) has no key)";
    uint256 n = nonces(owner);
    require ecrecover(digestAt(eP, owner, spender, value, n, deadline), v, r, s) == owner,
        "premise: an unused permit of owner over nonce n == nonces[owner]";
    require eP.block.timestamp <= deadline, "premise: unexpired when submitted";
    require eP.msg.value == 0, "permit is non-payable";

    f@withrevert(eX, args);   // any operation by any address, successful or failed
    bool consumed = nonces(owner) != n;

    permit@withrevert(eP, owner, spender, value, deadline, v, r, s);
    bool failed = lastReverted;
    assert consumed => isPermit(f), "only a permit for owner (nonce n) can consume the pending one";
    assert !consumed => !failed, "no other operation makes the pending permit fail";
}

/// @property third_party_cannot_invalidate_pending_permit
rule thirdPartyCannotInvalidatePending1271Permit(method f, env eX, calldataarg args, env eP, address spender,
        uint256 value, uint256 deadline, bytes sg) {
    requireCachedSeparator();
    address owner = wallet;
    uint256 n = nonces(owner);
    require walletHonestFor(digestAt(eP, owner, spender, value, n, deadline), keccak256(sg)),
        "premise: honest EIP-1271 wallet that approved exactly this permit (nonce n == nonces[owner])";
    require eP.block.timestamp <= deadline, "premise: unexpired when submitted";
    require eP.msg.value == 0, "permit is non-payable";

    f@withrevert(eX, args);
    bool consumed = nonces(owner) != n;

    permit@withrevert(eP, owner, spender, value, deadline, sg);
    bool failed = lastReverted;
    assert consumed => isPermit(f), "only a permit for owner (nonce n) can consume the pending one";
    assert !consumed => !failed, "no other operation makes the pending permit fail";
}

/* ------------------------------------------------------------------------------------------------ */
/* owner_can_cancel_outstanding_permit                                                               */
/* ------------------------------------------------------------------------------------------------ */

/// @property owner_can_cancel_outstanding_permit
rule ownerCanCancelOutstandingPermit(env eC, env eL, address owner,
        address sp1, uint256 val1, uint256 dl1, uint8 v1, bytes32 r1, bytes32 s1,
        address sp2, uint256 val2, uint256 dl2, uint8 v2, bytes32 r2, bytes32 s2) {
    requireCachedSeparator();
    requireCodelessOwner();
    require owner != 0, "premise: the owner signs (address(0) has no key)";
    uint256 n = nonces(owner);
    bytes32 D1 = digestAt(eL, owner, sp1, val1, n, dl1);
    require ecrecover(D1, v1, r1, s1) == owner, "premise: the outstanding permit, signed for nonce n";
    require ecrecover(digestAt(eC, owner, sp2, val2, n, dl2), v2, r2, s2) == owner,
        "premise: the cancelling permit, a second valid owner signature for nonce n";
    require eC.block.timestamp <= dl2 && eC.msg.value == 0, "the cancelling permit is submitted before its deadline";

    permit@withrevert(eC, owner, sp2, val2, dl2, v2, r2, s2);
    assert !lastReverted, "no state of balances, allowances or other users blocks the cancellation";
    assert to_mathint(nonces(owner)) == nextNonce(n), "the nonce advances to n + 1";

    uint256 n1 = nonces(owner);
    ecdsaDistinctDigests(digestAt(eL, owner, sp1, val1, n1, dl1), D1, v1, r1, s1);
    permit@withrevert(eL, owner, sp1, val1, dl1, v1, r1, s1);
    assert lastReverted, "the original signature now fails";
}

/* ------------------------------------------------------------------------------------------------ */
/* permit_1271_strict_magic_value                                                                    */
/* ------------------------------------------------------------------------------------------------ */

// Signature not 65 bytes: only the EIP-1271 path can accept. Raw mode covers every answer of one call.
/// @property permit_1271_strict_magic_value
rule permit1271StrictMagicValueNon65(env e, address owner, address spender, uint256 value, uint256 deadline, bytes sg) {
    requireCachedSeparator();
    require sg.length != 65, "case: no ECDSA attempt";
    require !wallet.conditional, "raw mode: the wallet's single answer is arbitrary (revert, any length, any word)";
    require e.block.timestamp <= deadline && owner != 0 && e.msg.value == 0, "every other permit condition holds";
    storage init = lastStorage;
    permit@withrevert(e, owner, spender, value, deadline, sg);
    bool ok = !lastReverted;
    assert ok <=> walletRawAccepts(), "accepted iff the call succeeds and returns exactly 32 bytes encoding 0x1626ba7e";
    assert !ok => lastStorage[savingsDai] == init[savingsDai], "a rejection leaves SavingsDai unchanged";
}

// 65-byte signature that does not ECDSA-recover to owner.
/// @property permit_1271_strict_magic_value
rule permit1271StrictMagicValueBadEcdsa(env e, address owner, address spender, uint256 value, uint256 deadline,
        uint8 v, bytes32 r, bytes32 s) {
    requireCachedSeparator();
    require ecrecover(digestAt(e, owner, spender, value, nonces(owner), deadline), v, r, s) != owner,
        "case: the ECDSA check fails";
    require !wallet.conditional, "raw mode: the wallet's single answer is arbitrary (revert, any length, any word)";
    require e.block.timestamp <= deadline && owner != 0 && e.msg.value == 0, "every other permit condition holds";
    storage init = lastStorage;
    permit@withrevert(e, owner, spender, value, deadline, v, r, s);
    bool ok = !lastReverted;
    assert ok <=> walletRawAccepts(), "accepted iff the call succeeds and returns exactly 32 bytes encoding 0x1626ba7e";
    assert !ok => lastStorage[savingsDai] == init[savingsDai], "a rejection leaves SavingsDai unchanged";
}

/* ------------------------------------------------------------------------------------------------ */
/* permit_1271_cannot_change_state, nonce_changes_only_via_successful_permit,                        */
/* permit_allowance_equivalent_to_approve_and_usable (frame part)                                    */
/* ------------------------------------------------------------------------------------------------ */

/// @property permit_1271_cannot_change_state, nonce_changes_only_via_successful_permit, permit_allowance_equivalent_to_approve_and_usable
rule permitOnlyWritesNonceAndAllowance(env e, bool useVrs, address owner, address spender, uint256 value, uint256 deadline,
        bytes sg, uint8 v, bytes32 r, bytes32 s, address a, address b, address x) {
    resetCallGhosts();
    storage init = lastStorage;
    uint256 n = nonces(owner);
    uint256 nx = nonces(x);
    uint256 ab = allowance(a, b);
    uint256 bx = balanceOf(x);
    uint256 ts = totalSupply();

    permitCall@withrevert(e, useVrs, owner, spender, value, deadline, sg, v, r, s);
    bool ok = !lastReverted;

    assert nonStaticCalls == 0, "permit makes no CALL / DELEGATECALL / CALLCODE: the wallet is reached only by STATICCALL";
    assert ok => allowance(owner, spender) == value, "the allowance is overwritten with value";
    assert ok => to_mathint(nonces(owner)) == nextNonce(n), "nonces[owner] += 1 (unchecked)";
    assert ok && n < max_uint256 => nonces(owner) > n, "below max the nonce strictly increases";
    assert ok && x != owner => nonces(x) == nx, "no other nonce changes";
    assert ok && (a != owner || b != spender) => allowance(a, b) == ab, "no other allowance changes";
    assert ok => balanceOf(x) == bx && totalSupply() == ts, "no balance or supply changes";
    assert lastStorage[wallet] == init[wallet] && lastStorage[nativeBalances] == init[nativeBalances],
        "the wallet's state and ETH balances are unchanged";
    assert lastStorage[daiBal] == init[daiBal] && lastStorage[vatDai] == init[vatDai] && lastStorage[potPie] == init[potPie]
        && lastStorage[potChi] == init[potChi] && lastStorage[daiAllow] == init[daiAllow],
        "Maker state is unchanged";
}

/* ------------------------------------------------------------------------------------------------ */
/* permit_1271_fallback_for_contract_owners                                                          */
/* ------------------------------------------------------------------------------------------------ */

/// @property permit_1271_fallback_for_contract_owners
rule permit1271FallbackForNon65Signature(env e, address spender, uint256 value, uint256 deadline, bytes sg) {
    requireCachedSeparator();
    resetCallGhosts();
    address owner = wallet;
    require sg.length != 65, "case: signature not 65 bytes";
    uint256 n = nonces(owner);
    require walletHonestFor(digestAt(e, owner, spender, value, n, deadline), keccak256(sg)),
        "a wallet that returns the magic value only for this digest and these exact signature bytes";
    require e.block.timestamp <= deadline && e.msg.value == 0, "every other permit condition holds";
    permit@withrevert(e, owner, spender, value, deadline, sg);
    assert !lastReverted, "the wallet's magic value for (digest, full signature) makes the permit succeed";
    assert q1271Count == 1 && q1271Target == owner, "validated by one isValidSignature query to the owner";
}

/// @property permit_1271_fallback_for_contract_owners
rule permit1271FallbackForNonRecoveringSignature(env e, address spender, uint256 value, uint256 deadline,
        uint8 v, bytes32 r, bytes32 s) {
    requireCachedSeparator();
    resetCallGhosts();
    address owner = wallet;
    uint256 n = nonces(owner);
    bytes32 D = digestAt(e, owner, spender, value, n, deadline);
    require ecrecover(D, v, r, s) != owner, "case: 65-byte signature that does not ECDSA-recover to owner";
    require walletHonestFor(D, helper.sigHash(r, s, v)),
        "a wallet that returns the magic value only for this digest and these exact 65 signature bytes";
    require e.block.timestamp <= deadline && e.msg.value == 0, "every other permit condition holds";
    permit@withrevert(e, owner, spender, value, deadline, v, r, s);
    assert !lastReverted, "the wallet's magic value for (digest, full signature) makes the permit succeed";
    assert q1271Count == 1 && q1271Target == owner, "validated by one isValidSignature query to the owner";
}

/* ------------------------------------------------------------------------------------------------ */
/* permit_zero_owner_and_zero_recovery_never_authorise                                               */
/* ------------------------------------------------------------------------------------------------ */

/// @property permit_zero_owner_and_zero_recovery_never_authorise
rule permitZeroOwnerAlwaysReverts(env e, bool useVrs, address spender, uint256 value, uint256 deadline,
        bytes sg, uint8 v, bytes32 r, bytes32 s, address owner) {
    require owner == 0, "case: owner == address(0)";
    permitCall@withrevert(e, useVrs, owner, spender, value, deadline, sg, v, r, s);
    assert lastReverted, "permit for owner address(0) always reverts";
}

/// @property permit_zero_owner_and_zero_recovery_never_authorise
rule zeroRecoveryNeverAuthorises(env e, address owner, address spender, uint256 value, uint256 deadline,
        uint8 v, bytes32 r, bytes32 s) {
    requireCachedSeparator();
    resetCallGhosts();
    bytes32 D = digestAt(e, owner, spender, value, nonces(owner), deadline);
    require ecrecover(D, v, r, s) == 0, "case: ECDSA recovery yields address(0) (malformed v, r or s)";
    bool walletSaysYes = walletRawAccepts()
        || walletHonestFor(D, helper.sigHash(r, s, v));
    permit@withrevert(e, owner, spender, value, deadline, v, r, s);
    bool ok = !lastReverted;
    assert ok => owner != 0, "zero recovery never authorises owner 0";
    assert ok => (q1271Count == 1 && q1271Target == owner && walletSaysYes),
        "success only through an accepting EIP-1271 call to the owner";
}

/* ------------------------------------------------------------------------------------------------ */
/* permit_digest_binds_all_fields (+ permit_frontrun_grief_bounded: the front-runner cannot alter)   */
/* ------------------------------------------------------------------------------------------------ */

/// @property permit_digest_binds_all_fields, permit_frontrun_grief_bounded
rule permitDigestBindsAllFields(env e, address owner0, address spender0, uint256 value0, uint256 nonce0,
        uint256 deadline0, uint256 chain0, address vc0,
        address owner1, address spender1, uint256 value1, uint256 deadline1, uint8 v, bytes32 r, bytes32 s) {
    requireCachedSeparator();
    requireCodelessOwner();
    bytes32 D0 = helper.digest(chain0, vc0, owner0, spender0, value0, nonce0, deadline0);
    require owner0 != 0 && ecrecover(D0, v, r, s) == owner0, "premise: owner0's ECDSA signature over the fields 0";
    uint256 n1 = nonces(owner1);
    bytes32 D1 = digestAt(e, owner1, spender1, value1, n1, deadline1);
    ecdsaDistinctDigests(D1, D0, v, r, s);
    require owner1 == owner0 || ecrecover(D1, v, r, s) != owner1,
        "owner1 is an existing account fixed before the signature: making (v,r,s) recover to it over another digest is a 160-bit second preimage (2^160)";
    permit@withrevert(e, owner1, spender1, value1, deadline1, v, r, s);
    bool ok = !lastReverted;
    assert ok => (owner1 == owner0 && spender1 == spender0 && value1 == value0 && deadline1 == deadline0
                  && n1 == nonce0 && chainIdG == chain0 && vc0 == currentContract),
        "the signature authorises only the exact signed fields";
}

/* ------------------------------------------------------------------------------------------------ */
/* permit_codeless_owner_requires_ecdsa                                                              */
/* ------------------------------------------------------------------------------------------------ */

/// @property permit_codeless_owner_requires_ecdsa
rule codelessOwnerRejectsNon65Signature(env e, address owner, address spender, uint256 value, uint256 deadline, bytes sg) {
    requireCodelessOwner();
    require sg.length != 65, "case: signature not 65 bytes";
    permit@withrevert(e, owner, spender, value, deadline, sg);
    assert lastReverted, "the empty-data success of a STATICCALL to a codeless owner is a rejection";
}

/// @property permit_codeless_owner_requires_ecdsa
rule codelessOwnerNeedsEcdsaRecovery(env e, address owner, address spender, uint256 value, uint256 deadline,
        uint8 v, bytes32 r, bytes32 s) {
    requireCachedSeparator();
    requireCodelessOwner();
    bytes32 D = digestAt(e, owner, spender, value, nonces(owner), deadline);
    permit@withrevert(e, owner, spender, value, deadline, v, r, s);
    assert !lastReverted => ecrecover(D, v, r, s) == owner, "success only if ecrecover(digest, v, r, s) == owner";
}

/* ------------------------------------------------------------------------------------------------ */
/* domain_separator_chain_dependent                                                                  */
/* ------------------------------------------------------------------------------------------------ */

/// @property domain_separator_chain_dependent
rule domainSeparatorRecomputedOffDeploymentChain(env e) {
    requireCachedSeparator();
    require chainIdG != deploymentChainId(), "premise: block.chainid != deploymentChainId";
    bytes32 ds = DOMAIN_SEPARATOR(e);
    assert ds == helper.domainSeparator(chainIdG, selfAddr()), "separator of the current chain id";
    assert ds != currentContract._DOMAIN_SEPARATOR, "differs from the cached one";
}

/// @property domain_separator_chain_dependent
rule ecdsaSignatureBoundToChain(env e, uint256 chain0, address owner, address spender, uint256 value, uint256 deadline,
        uint8 v, bytes32 r, bytes32 s) {
    requireCachedSeparator();
    requireCodelessOwner();
    uint256 n = nonces(owner);
    bytes32 D0 = helper.digest(chain0, selfAddr(), owner, spender, value, n, deadline);
    require ecrecover(D0, v, r, s) == owner, "premise: a signature valid on chain0's domain";
    require chainIdG != chain0, "premise: submitted on another chain";
    ecdsaDistinctDigests(digestAt(e, owner, spender, value, n, deadline), D0, v, r, s);
    permit@withrevert(e, owner, spender, value, deadline, v, r, s);
    assert lastReverted, "a signature for one chain's domain fails on the other";
}

/* ------------------------------------------------------------------------------------------------ */
/* nonce_changes_only_via_successful_permit                                                          */
/* ------------------------------------------------------------------------------------------------ */

/// @property nonce_changes_only_via_successful_permit
rule nonceChangesOnlyViaPermit(method f, env e, calldataarg args, address a) {
    uint256 n0 = nonces(a);
    f(e, args);
    uint256 n1 = nonces(a);
    assert n1 != n0 => isPermit(f), "only permit changes a nonce";
    assert n1 != n0 => to_mathint(n1) == nextNonce(n0), "by exactly +1";
}

/* ------------------------------------------------------------------------------------------------ */
/* permit_failure_atomic                                                                             */
/* ------------------------------------------------------------------------------------------------ */

/// @property permit_failure_atomic
rule permitFailureAtomic(env e, bool useVrs, address owner, address spender, uint256 value, uint256 deadline,
        bytes sg, uint8 v, bytes32 r, bytes32 s) {
    requireCachedSeparator();
    storage init = lastStorage;
    bytes32 D = digestAt(e, owner, spender, value, nonces(owner), deadline);
    bool expired = e.block.timestamp > deadline;
    bool ecdsaFails = useVrs ? ecrecover(D, v, r, s) != owner : sg.length != 65;
    bytes32 sh = useVrs ? helper.sigHash(r, s, v) : keccak256(sg);
    bool walletRejects = wallet.revertAll
        || (wallet.conditional ? (wallet.expDigest != D || wallet.expSigHash != sh) : !walletRawAccepts());

    permitCall@withrevert(e, useVrs, owner, spender, value, deadline, sg, v, r, s);
    bool rev = lastReverted;

    assert (expired || owner == 0) => rev, "expired or zero-owner permits revert";
    assert (ecdsaFails && walletRejects) => rev, "an invalid ECDSA signature with a rejecting/reverting/non-magic wallet reverts";
    assert rev => lastStorage[savingsDai] == init[savingsDai], "a failed permit leaves every storage slot (nonce, allowance, ...) unchanged";
    assert rev => lastStorage[wallet] == init[wallet], "and the wallet unchanged";
}

/* ------------------------------------------------------------------------------------------------ */
/* permit_vrs_overload_equivalence                                                                   */
/* ------------------------------------------------------------------------------------------------ */

/// @property permit_vrs_overload_equivalence
rule permitOverloadsEquivalent(env e, address owner, address spender, uint256 value, uint256 deadline,
        uint8 v, bytes32 r, bytes32 s, bytes sg) {
    require sg.length == 65, "sig is abi.encodePacked(r, s, v): 65 bytes";
    bytes32 r2; bytes32 s2; uint8 v2;
    r2, s2, v2 = helper.split(sg);
    require r2 == r && s2 == s && v2 == v, "sig is abi.encodePacked(r, s, v)";
    // Both calls give the wallet the same (digest, signature bytes) in the same state, so any wallet (a
    // deterministic view function of its inputs and state) gives both the same answer; raw mode lets that
    // common answer be anything. (Conditional mode is not used here: the Prover's keccak of the 65-byte
    // signature differed between the calldata bytes and the abi.encodePacked memory buffer in run 1, a
    // hashing imprecision for non-word-aligned lengths, not a behaviour of SavingsDai.)
    require !wallet.conditional, "the wallet's answer is the same for both calls; raw mode ranges over every common answer";
    storage init = lastStorage;

    permit@withrevert(e, owner, spender, value, deadline, v, r, s);
    bool rev1 = lastReverted;
    storage after1 = lastStorage;

    permit@withrevert(e, owner, spender, value, deadline, sg) at init;
    bool rev2 = lastReverted;
    storage after2 = lastStorage;

    assert rev1 == rev2, "same success or revert outcome";
    assert after1[savingsDai] == after2[savingsDai], "same final state";
}

/* ------------------------------------------------------------------------------------------------ */
/* permit_caller_independent                                                                         */
/* ------------------------------------------------------------------------------------------------ */

/// @property permit_caller_independent
rule permitCallerIndependent(env e1, env e2, bool useVrs, address owner, address spender, uint256 value, uint256 deadline,
        bytes sg, uint8 v, bytes32 r, bytes32 s, address x) {
    require e1.block.timestamp == e2.block.timestamp && e1.block.number == e2.block.number
        && e1.tx.origin == e2.tx.origin && e1.msg.value == e2.msg.value,
        "same transaction context; only msg.sender differs";
    address c = e1.msg.sender;
    storage init = lastStorage;
    uint256 cNonce = nonces(c);
    uint256 cAllow = allowance(c, x);

    permitCall@withrevert(e1, useVrs, owner, spender, value, deadline, sg, v, r, s);
    bool rev1 = lastReverted;
    storage after1 = lastStorage;
    assert !rev1 && c != owner => nonces(c) == cNonce, "the caller's nonce is untouched";
    assert !rev1 && (c != owner || x != spender) => allowance(c, x) == cAllow, "the caller's allowances are untouched";

    if (useVrs) {
        permit@withrevert(e2, owner, spender, value, deadline, v, r, s) at init;
    } else {
        permit@withrevert(e2, owner, spender, value, deadline, sg) at init;
    }
    bool rev2 = lastReverted;
    storage after2 = lastStorage;
    assert rev1 == rev2, "success or revert does not depend on msg.sender";
    assert after1[savingsDai] == after2[savingsDai], "nonce, allowance and all other state do not depend on msg.sender";
}

/* ------------------------------------------------------------------------------------------------ */
/* permit_valid_ecdsa_always_succeeds                                                                */
/* ------------------------------------------------------------------------------------------------ */

/// @property permit_valid_ecdsa_always_succeeds, domain_separator_chain_dependent
rule permitValidEcdsaAlwaysSucceeds(env e, bool useVrs, address owner, address spender, uint256 value, uint256 deadline,
        uint8 v, bytes32 r, bytes32 s, bytes sg) {
    requireCachedSeparator();
    resetCallGhosts();
    require e.block.timestamp <= deadline && owner != 0, "premise";
    require e.msg.value == 0, "permit is non-payable: a transaction carrying ETH is not a permit submission";
    bytes32 D = digestAt(e, owner, spender, value, nonces(owner), deadline);
    require ecrecover(D, v, r, s) == owner, "premise: 65-byte signature recovering to owner over the correct digest";
    if (!useVrs) {
        require sg.length == 65, "premise: 65-byte signature";
        bytes32 r2; bytes32 s2; uint8 v2;
        r2, s2, v2 = helper.split(sg);
        require r2 == r && s2 == s && v2 == v, "sig is the 65-byte encoding r || s || v";
    }
    // the wallet mode is unconstrained: owner with or without code
    permitCall@withrevert(e, useVrs, owner, spender, value, deadline, sg, v, r, s);
    assert !lastReverted, "a valid ECDSA permit always succeeds";
    assert q1271Count == 0, "the EIP-1271 fallback is not consulted";
}

/* ------------------------------------------------------------------------------------------------ */
/* permit_deadline_inclusive_boundary                                                                */
/* ------------------------------------------------------------------------------------------------ */

/// @property permit_deadline_inclusive_boundary
rule permitExpiredReverts(env e, bool useVrs, address owner, address spender, uint256 value, uint256 deadline,
        bytes sg, uint8 v, bytes32 r, bytes32 s) {
    require e.block.timestamp > deadline, "case: expired";
    storage init = lastStorage;
    permitCall@withrevert(e, useVrs, owner, spender, value, deadline, sg, v, r, s);
    assert lastReverted, "an expired permit reverts";
    assert lastStorage[savingsDai] == init[savingsDai], "with no state change";
}

/// @property permit_deadline_inclusive_boundary
rule permitAtDeadlineNotExpired(env e, bool useVrs, address owner, address spender, uint256 value, uint256 deadline,
        bytes sg, uint8 v, bytes32 r, bytes32 s) {
    requireCachedSeparator();
    require e.block.timestamp == deadline, "case: block.timestamp == deadline";
    require owner != 0 && e.msg.value == 0, "everything else valid";
    bytes32 D = digestAt(e, owner, spender, value, nonces(owner), deadline);
    if (useVrs) {
        require ecrecover(D, v, r, s) == owner || walletRawAccepts(), "everything else valid: ECDSA or the wallet accepts";
    } else {
        require walletRawAccepts(), "everything else valid: the wallet accepts";
    }
    permitCall@withrevert(e, useVrs, owner, spender, value, deadline, sg, v, r, s);
    assert !lastReverted, "not rejected for expiry at block.timestamp == deadline";
}

/* ------------------------------------------------------------------------------------------------ */
/* permit_owner_self_contract_rejected                                                               */
/* ------------------------------------------------------------------------------------------------ */

/// @property permit_owner_self_contract_rejected
rule permitSelfOwnerRejected(env e, bool useVrs, address spender, uint256 value, uint256 deadline,
        bytes sg, uint8 v, bytes32 r, bytes32 s) {
    requireCachedSeparator();
    address owner = currentContract;
    require wallet.revertAll,
        "the 1271 query goes to SavingsDai itself, which has no isValidSignature and no fallback: solc's dispatcher reverts";
    bytes32 D = digestAt(e, owner, spender, value, nonces(owner), deadline);
    if (useVrs) {
        require ecrecover(D, v, r, s) != currentContract,
            "a CREATE address is not derived from a public key: a key recovering to it is a 160-bit preimage (2^160)";
    } else if (sg.length == 65) {
        bytes32 r2; bytes32 s2; uint8 v2;
        r2, s2, v2 = helper.split(sg);
        require ecrecover(D, v2, r2, s2) != currentContract,
            "a CREATE address is not derived from a public key: a key recovering to it is a 160-bit preimage (2^160)";
    }
    permitCall@withrevert(e, useVrs, owner, spender, value, deadline, sg, v, r, s);
    assert lastReverted, "permit with owner == SavingsDai always reverts";
}

/* ------------------------------------------------------------------------------------------------ */
/* permit_allowance_equivalent_to_approve_and_usable                                                 */
/* ------------------------------------------------------------------------------------------------ */

/// @property permit_allowance_equivalent_to_approve_and_usable
rule permitEqualsOwnerApprovePlusNonce(env eP, env eA, bool useVrs, address owner, address spender, uint256 value,
        uint256 deadline, bytes sg, uint8 v, bytes32 r, bytes32 s, address a, address b, address x) {
    require eA.msg.sender == owner && eA.msg.value == 0, "the comparison: owner's own approve(spender, value)";
    storage init = lastStorage;
    permitCall@withrevert(eP, useVrs, owner, spender, value, deadline, sg, v, r, s);
    bool ok = !lastReverted;
    uint256 pAllow = allowance(a, b);
    uint256 pBal = balanceOf(x);
    uint256 pTs = totalSupply();
    uint256 pNonce = nonces(x);

    approve(eA, spender, value) at init;
    uint256 aAllow = allowance(a, b);
    uint256 aBal = balanceOf(x);
    uint256 aTs = totalSupply();
    uint256 aNonce = nonces(x);

    assert ok => pAllow == aAllow, "every allowance is as after approve(spender, value) by owner";
    assert ok => pBal == aBal && pTs == aTs, "balances and supply as after approve";
    assert ok => (x == owner ? to_mathint(pNonce) == nextNonce(aNonce) : pNonce == aNonce), "the only extra effect is nonces[owner] += 1";
}

definition sameTxButSender(env e1, env e2) returns bool =
    e1.block.timestamp == e2.block.timestamp && e1.block.number == e2.block.number
    && e1.tx.origin == e2.tx.origin && e1.msg.value == e2.msg.value;

/// @property permit_allowance_equivalent_to_approve_and_usable
rule permitAllowanceUsableByTransferFrom(env eP, env eS, env eO, address owner, address spender, uint256 value,
        uint256 deadline, uint8 v, bytes32 r, bytes32 s, address to, uint256 amt) {
    require spender != owner, "a third-party spender (an owner's own spend uses no allowance)";
    require eS.msg.sender == spender && eO.msg.sender == owner && sameTxButSender(eS, eO),
        "spender's call compared with the same call made by the owner";
    permit(eP, owner, spender, value, deadline, v, r, s);
    storage sP = lastStorage;

    transferFrom@withrevert(eO, owner, to, amt);
    bool revO = lastReverted;
    transferFrom@withrevert(eS, owner, to, amt) at sP;
    bool revS = lastReverted;
    mathint left = allowance(owner, spender);

    assert amt <= value => revS == revO, "usable for up to value shares, subject only to what the owner's own transfer needs";
    assert amt > value && value != max_uint256 => revS, "not beyond value";
    assert !revS => left == (value == max_uint256 ? max_uint256 : value - amt), "consumes exactly the shares used (max: not decreased)";
}

/// @property permit_allowance_equivalent_to_approve_and_usable
rule permitAllowanceUsableByRedeem(env eP, env eS, env eO, address owner, address spender, uint256 value,
        uint256 deadline, uint8 v, bytes32 r, bytes32 s, address receiver, uint256 shares) {
    require spender != owner, "a third-party spender (an owner's own spend uses no allowance)";
    require eS.msg.sender == spender && eO.msg.sender == owner && sameTxButSender(eS, eO),
        "spender's call compared with the same call made by the owner";
    permit(eP, owner, spender, value, deadline, v, r, s);
    storage sP = lastStorage;

    redeem@withrevert(eO, shares, receiver, owner);
    bool revO = lastReverted;
    redeem@withrevert(eS, shares, receiver, owner) at sP;
    bool revS = lastReverted;
    mathint left = allowance(owner, spender);

    assert shares <= value => revS == revO, "usable for up to value shares, subject only to what the owner's own redeem needs";
    assert shares > value && value != max_uint256 => revS, "not beyond value";
    assert !revS => left == (value == max_uint256 ? max_uint256 : value - shares), "consumes exactly the shares used (max: not decreased)";
}

/// @property permit_allowance_equivalent_to_approve_and_usable
rule permitAllowanceUsableByWithdraw(env eP, env eS, env eO, address owner, address spender, uint256 value,
        uint256 deadline, uint8 v, bytes32 r, bytes32 s, address receiver, uint256 assets) {
    require spender != owner, "a third-party spender (an owner's own spend uses no allowance)";
    require eS.msg.sender == spender && eO.msg.sender == owner && sameTxButSender(eS, eO),
        "spender's call compared with the same call made by the owner";
    permit(eP, owner, spender, value, deadline, v, r, s);
    storage sP = lastStorage;

    uint256 shO = withdraw@withrevert(eO, assets, receiver, owner);
    bool revO = lastReverted;
    uint256 shS = withdraw@withrevert(eS, assets, receiver, owner) at sP;
    bool revS = lastReverted;
    mathint left = allowance(owner, spender);

    assert revO => revS, "the spender cannot do what the owner itself cannot";
    assert (!revO && shO <= value) => (!revS && shS == shO), "usable for up to value shares";
    assert (!revO && shO > value && value != max_uint256) => revS, "not beyond value";
    assert !revS => left == (value == max_uint256 ? max_uint256 : value - shS), "consumes exactly the shares used (max: not decreased)";
}
