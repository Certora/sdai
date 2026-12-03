// SPDX-License-Identifier: AGPL-3.0-or-later
pragma solidity 0.8.21;

/// Storage-extension harness (Certora `storage_extension_harnesses`, see
/// https://docs.certora.com/en/latest/docs/cvl/storage-extension-annotations.html).
/// It adds NO code to SUsds: it only tells the prover that slot
/// keccak256("eip1967.proxy.implementation") - 1 of SUsds holds an address, so CVL can read the
/// ERC-1967 implementation slot that OZ 5.0.2 ERC1967Utils reads/writes through StorageSlot.getAddressSlot
/// (lib/openzeppelin-contracts-upgradeable/lib/openzeppelin-contracts/contracts/proxy/ERC1967/ERC1967Utils.sol:21,42).
contract ERC1967ImplementationSlotExtension {
    /** @custom:certoralink 0x360894a13ba1a3210667c828492db98dca3e2076cc3735a920a3ca505d382bbc */
    address erc1967Implementation;
}
