// SPDX-License-Identifier: AGPL-3.0-or-later
pragma solidity 0.8.17;

/// Minimal Vat stand-in for the constructor's permission calls.
/// SavingsDai only calls vat.hope(address); the Vat's `can` mapping is not read
/// by any property in this verification, so hope is a no-op here.
contract VatHarness {
    function hope(address) external {}
}
