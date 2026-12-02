// SPDX-License-Identifier: AGPL-3.0-or-later
pragma solidity ^0.8.17;

/// Spec-only helper (unit eip-2612-permit-with-eip-1271): computes the EIP-712 / EIP-2612 permit digest
/// from its fields as the standards define it (domain = name "Savings Dai", version "1", chainId,
/// verifyingContract; struct = Permit(owner,spender,value,nonce,deadline); digest = keccak256(0x1901 ||
/// domainSeparator || structHash)), and splits a 65-byte signature laid out as abi.encodePacked(r, s, v).
/// It holds no state and is never called by SavingsDai.
contract PermitDigestHelper {
    string  public constant name    = "Savings Dai";
    string  public constant version = "1";
    bytes32 public constant PERMIT_TYPEHASH =
        keccak256("Permit(address owner,address spender,uint256 value,uint256 nonce,uint256 deadline)");

    function domainSeparator(uint256 chainId, address verifyingContract) public pure returns (bytes32) {
        return keccak256(
            abi.encode(
                keccak256("EIP712Domain(string name,string version,uint256 chainId,address verifyingContract)"),
                keccak256(bytes(name)),
                keccak256(bytes(version)),
                chainId,
                verifyingContract
            )
        );
    }

    function digest(
        uint256 chainId,
        address verifyingContract,
        address owner,
        address spender,
        uint256 value,
        uint256 nonce,
        uint256 deadline
    ) external pure returns (bytes32) {
        return keccak256(abi.encodePacked(
            "\x19\x01",
            domainSeparator(chainId, verifyingContract),
            keccak256(abi.encode(PERMIT_TYPEHASH, owner, spender, value, nonce, deadline))
        ));
    }

    /// keccak256 of the 65-byte signature the (v, r, s) overload of permit builds: abi.encodePacked(r, s, v).
    function sigHash(bytes32 r, bytes32 s, uint8 v) external pure returns (bytes32) {
        return keccak256(abi.encodePacked(r, s, v));
    }

    function split(bytes calldata sig) external pure returns (bytes32 r, bytes32 s, uint8 v) {
        require(sig.length == 65);
        r = bytes32(sig[0:32]);
        s = bytes32(sig[32:64]);
        v = uint8(sig[64]);
    }
}
