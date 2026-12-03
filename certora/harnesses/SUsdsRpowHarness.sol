// SPDX-License-Identifier: AGPL-3.0-or-later
pragma solidity 0.8.21;

import { SUsds } from "../../src/SUsds.sol";

/// Exposes SUsds._rpow for the soundness rules of its CVL summary. Adds no state and changes no behaviour.
contract SUsdsRpowHarness is SUsds {
    constructor(address usdsJoin_, address vow_) SUsds(usdsJoin_, vow_) {}

    function rpowExternal(uint256 x, uint256 n) external pure returns (uint256) {
        return _rpow(x, n);
    }
}
