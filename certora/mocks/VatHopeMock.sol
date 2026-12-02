// SPDX-License-Identifier: AGPL-3.0-or-later
pragma solidity ^0.8.17;

/// Spec-only stand-in (unit construction-and-immutable-dependencies) for Vat.hope of dss vat.sol
/// (makerdao/dss @ fa4f663, src/vat.sol): `function hope(address usr) external { can[msg.sender][usr] = 1; }`.
/// Used only as the dispatch target of the two `vat.hope(...)` calls in SavingsDai's constructor, whose callee
/// and selector the Prover cannot recover statically (call-resolution report: "[?].[?]"). The spec mirrors
/// every write to `can` into the shared model ghost vatCan with an Sstore hook. Body identical to dss.
contract VatHopeMock {
    mapping (address => mapping (address => uint256)) public can;

    function hope(address usr) external {
        can[msg.sender][usr] = 1;
    }
}
