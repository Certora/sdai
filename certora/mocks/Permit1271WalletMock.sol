// SPDX-License-Identifier: AGPL-3.0-or-later
pragma solidity ^0.8.17;

/// Spec-only stand-in for the owner account of a permit (unit eip-2612-permit-with-eip-1271).
/// Its storage is symbolic at the start of every rule, so one instance stands for a family of owners:
///  - "codeless" (an EOA): revertAll == false, conditional == false, retLen == 0. A STATICCALL to an
///    account without code succeeds with empty return data (EVM yellow paper: calling an account with no
///    code executes no code and returns success with empty output); this mode reproduces exactly that.
///  - "raw response" wallet: conditional == false; the call reverts (revertAll) or returns exactly retLen
///    raw bytes whose first word is retWord (any length, any content, including the magic value with dirty
///    low bytes, empty data, or other lengths).
///  - "honest EIP-1271" wallet: conditional == true; returns the clean ABI encoding of 0x1626ba7e iff it is
///    asked about exactly (expDigest, signature with keccak256 == expSigHash), else the clean encoding of 0.
/// The answer is a deterministic function of (digest, signature) and this storage; isValidSignature is
/// view (it is reached through STATICCALL), so it cannot change any state.
contract Permit1271WalletMock {
    bool    public revertAll;
    bool    public conditional;
    uint256 public retLen;
    bytes32 public retWord;
    bytes32 public expDigest;
    bytes32 public expSigHash;

    function isValidSignature(bytes32 digest, bytes calldata signature) external view returns (bytes4) {
        if (revertAll) revert();
        if (conditional) {
            if (digest == expDigest && keccak256(signature) == expSigHash) {
                return 0x1626ba7e;
            }
            return 0x00000000;
        }
        bytes32 w = retWord;
        uint256 len = retLen;
        assembly {
            mstore(0, w)
            mstore(0x20, 0)
            return(0, len)
        }
    }
}
