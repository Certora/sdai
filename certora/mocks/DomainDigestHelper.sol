// SPDX-License-Identifier: AGPL-3.0-or-later
pragma solidity ^0.8.17;

/// Spec-only helper (unit construction-and-immutable-dependencies). Holds no state, is never called by
/// SavingsDai. Computes, as EIP-712 / EIP-2612 define them:
///  - domainSeparator(chainId, verifyingContract): keccak256(abi.encode(EIP712Domain typehash,
///    keccak256("Savings Dai"), keccak256("1"), chainId, verifyingContract));
///  - digestWithSeparator(ds, ...): keccak256("\x19\x01" || ds || keccak256(abi.encode(PERMIT_TYPEHASH,
///    owner, spender, value, nonce, deadline))) for a GIVEN separator ds;
///  - nameHash/versionHash/symbolHash: keccak256 of the literal strings "Savings Dai", "1", "sDAI".
contract DomainDigestHelper {
    bytes32 public constant PERMIT_TYPEHASH =
        keccak256("Permit(address owner,address spender,uint256 value,uint256 nonce,uint256 deadline)");

    function domainSeparator(uint256 chainId, address verifyingContract) external pure returns (bytes32) {
        return keccak256(
            abi.encode(
                keccak256("EIP712Domain(string name,string version,uint256 chainId,address verifyingContract)"),
                keccak256(bytes("Savings Dai")),
                keccak256(bytes("1")),
                chainId,
                verifyingContract
            )
        );
    }

    function digestWithSeparator(
        bytes32 ds,
        address owner,
        address spender,
        uint256 value,
        uint256 nonce,
        uint256 deadline
    ) external pure returns (bytes32) {
        return keccak256(abi.encodePacked(
            "\x19\x01",
            ds,
            keccak256(abi.encode(PERMIT_TYPEHASH, owner, spender, value, nonce, deadline))
        ));
    }

    function hashOf(string memory s) external pure returns (bytes32) {
        return keccak256(bytes(s));
    }

    function nameHash() external pure returns (bytes32) { return keccak256(bytes("Savings Dai")); }
    function versionHash() external pure returns (bytes32) { return keccak256(bytes("1")); }
    function symbolHash() external pure returns (bytes32) { return keccak256(bytes("sDAI")); }
}
