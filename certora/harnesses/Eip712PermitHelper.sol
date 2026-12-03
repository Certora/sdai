// SPDX-License-Identifier: AGPL-3.0-or-later
pragma solidity ^0.8.21;

/// Spec-side reference computation for the share-token-erc-20-and-permit unit.
///
/// Written from the standards, NOT from SUsds: EIP-712 (domain separator over
/// EIP712Domain(string name,string version,uint256 chainId,address verifyingContract), digest =
/// keccak256("\x19\x01" || domainSeparator || structHash)) and ERC-2612 (Permit struct type), with the
/// token's documented name "Savings USDS" and version "1" as literals. CVL cannot express the 66-byte
/// packed "\x19\x01" pre-image (its keccak256 built-in only hashes a bytes value or abi.encode-d
/// primitives), so this pure helper is called from CVL. It is not a parametric contract and holds no state.
contract Eip712PermitHelper {
    string private constant EXPECTED_NAME    = "Savings USDS";
    string private constant EXPECTED_VERSION = "1";

    function domainSeparator(uint256 chainId, address verifyingContract) public pure returns (bytes32) {
        return keccak256(
            abi.encode(
                keccak256("EIP712Domain(string name,string version,uint256 chainId,address verifyingContract)"),
                keccak256(bytes(EXPECTED_NAME)),
                keccak256(bytes(EXPECTED_VERSION)),
                chainId,
                verifyingContract
            )
        );
    }

    function permitDigestWithDomain(
        bytes32 domain,
        address owner,
        address spender,
        uint256 value,
        uint256 nonce,
        uint256 deadline
    ) public pure returns (bytes32) {
        bytes32 structHash = keccak256(
            abi.encode(
                keccak256("Permit(address owner,address spender,uint256 value,uint256 nonce,uint256 deadline)"),
                owner,
                spender,
                value,
                nonce,
                deadline
            )
        );
        return keccak256(abi.encodePacked("\x19\x01", domain, structHash));
    }

    function permitDigest(
        uint256 chainId,
        address verifyingContract,
        address owner,
        address spender,
        uint256 value,
        uint256 nonce,
        uint256 deadline
    ) external pure returns (bytes32) {
        return permitDigestWithDomain(domainSeparator(chainId, verifyingContract), owner, spender, value, nonce, deadline);
    }

    /// The 65-byte ECDSA signature layout r || s || v (the encoding the ERC-2612 v,r,s form is packed into).
    function encodeSig(bytes32 r, bytes32 s, uint8 v) external pure returns (bytes memory) {
        return abi.encodePacked(r, s, v);
    }
}
