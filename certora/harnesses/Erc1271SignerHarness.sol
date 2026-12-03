// SPDX-License-Identifier: AGPL-3.0-or-later
pragma solidity ^0.8.21;

/// ERC-1271 signer with arbitrary behaviour, for the share-token-erc-20-and-permit unit.
///
/// Every answer is taken from storage keyed by the digest it is asked about. The prover starts each rule from
/// arbitrary storage, so for each digest the signer may:
///  - revert;
///  - return data of ANY length (lengths above 64 bytes are capped at 64: SUsds only tests `length == 32`,
///    so every length != 32 behaves the same);
///  - return ANY content (two arbitrary words).
/// It does not write storage, so it is valid inside SUsds's STATICCALL. Rules learn which digest SUsds
/// presented through an Sload hook on `revertFor[digest]`, the first read of every call.
contract Erc1271SignerHarness {
    mapping(bytes32 => bool)    public revertFor;
    mapping(bytes32 => uint256) public lenFor;
    mapping(bytes32 => bytes32) public word0For;
    mapping(bytes32 => bytes32) public word1For;

    function isValidSignature(bytes32 digest, bytes calldata) external view returns (bytes4) {
        if (revertFor[digest]) revert();
        uint256 len = lenFor[digest];
        if (len > 64) len = 64;
        bytes32 w0 = word0For[digest];
        bytes32 w1 = word1For[digest];
        assembly {
            mstore(0, w0)
            mstore(32, w1)
            return(0, len)
        }
    }
}
