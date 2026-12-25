/// External-dependency model for SavingsDai.
///
/// The scene is SavingsDai alone. Maker's Vat, Pot, DaiJoin and DAI are trusted
/// dependencies outside the project (docs/savings-dai-design.md, "Components and
/// trust boundaries"). Their calls are replaced by ghost state plus expression
/// summaries below. Every summary follows the real dss sources fetched at
/// certora/.external-src/dss (commit fa4f663), and the design document's stated
/// assumptions:
///   * Pot.join(wad) / Pot.exit(wad) change pie[address(SavingsDai)] by exactly wad
///     (dss/src/pot.sol:154-165).
///   * Pot.drip() sets chi = rpow(dsr, now-rho) * chi / RAY, sets rho = now and
///     returns the new chi (dss/src/pot.sol:144-150).
///   * DaiJoin.join(usr,wad) burns wad DAI from the caller and credits RAD to usr;
///     DaiJoin.exit(usr,wad) mints wad DAI to usr (dss/src/join.sol:164-174).
///   * Dai.transferFrom moves exactly wad, or reverts (dss/src/dai.sol:78-95).
///
/// Direction of the model. The summaries are permissive exactly where the real
/// contract would revert: Pot.join's "now == rho" check, Pot.exit's underflow
/// check, Dai's balance/allowance checks and DaiJoin's Vat-balance check are not
/// modelled. That direction is sound for every rule here, which asserts the
/// effects of an operation *given that it succeeded* (a modelled success set that
/// is a superset of the real one). No rule here proves that an operation must
/// succeed, so the missing reverts cannot hide a liveness failure.
///
/// _rpow is replaced by the uninterpreted lookup gRpow, used identically by the
/// view code and by the drip summary. It is an over-approximation of the real
/// rpow value: every rule that uses it either compares two expressions built from
/// the same value (preview vs drip) or proves an inequality that holds for every
/// non-negative value (rounding), so no rule depends on its numeric result.

definition RAY() returns uint256 = 10 ^ 27;

ghost mathint gPotPie {                 // Pot.pie(address(SavingsDai))
    init_state axiom gPotPie == 0;
}
ghost uint256 gChi;                    // Pot.chi()
ghost uint256 gRho;                    // Pot.rho()
ghost uint256 gDsr;                    // Pot.dsr()
ghost mapping(address => mathint) gDaiBal;              // DAI.balanceOf
ghost mapping(uint256 => mapping(uint256 => uint256)) gRpow;  // uninterpreted rpow(x, n)
ghost address gDaiJoinVatAddr;         // DaiJoin.vat() result
ghost address gDaiJoinDaiAddr;         // DaiJoin.dai() result

function cvlRpow(uint256 x, uint256 n) returns uint256 {
    return gRpow[x][n];
}

function projectedChi(env e) returns mathint {
    mathint res;
    if (e.block.timestamp > gRho) {
        res = cvlRpow(gDsr, assert_uint256(e.block.timestamp - gRho)) * gChi / RAY();
    } else {
        res = gChi;
    }
    return res;
}

function dripImpl(env e) returns uint256 {
    mathint newChi = projectedChi(e);
    // require_uint256 drops only the paths where the real uint256 product would
    // overflow; Pot.drip reverts on those paths, so no successful operation is lost.
    gChi = require_uint256(newChi);
    gRho = e.block.timestamp;
    return gChi;
}

function potJoinImpl(uint256 shares) {
    // Pot.join uses a checked add (_add in dss/src/pot.sol); a path that would
    // overflow reverts there, so dropping it loses no successful operation.
    gPotPie = require_uint256(gPotPie + shares);
}

function potExitImpl(uint256 shares) {
    // Pot.exit uses a checked sub (_sub in dss/src/pot.sol); a path that would
    // underflow reverts there, so dropping it loses no successful operation.
    gPotPie = require_uint256(gPotPie - shares);
}

function daiTransferFromImpl(address from, address to, uint256 value) returns bool {
    gDaiBal[from] = gDaiBal[from] - value;
    gDaiBal[to] = gDaiBal[to] + value;
    return true;
}

function daiApproveImpl(address spender, uint256 value) returns bool {
    // reachable only from the constructor (SavingsDai.sol, constructor approve)
    return true;
}

function daiJoinJoinImpl(address usr, uint256 wad) {
    // DaiJoin.join burns wad DAI from its caller. SavingsDai always calls it as
    // daiJoin.join(address(this), assets), so usr is the vault's own address.
    gDaiBal[usr] = gDaiBal[usr] - wad;
}

function daiJoinExitImpl(address usr, uint256 wad) {
    gDaiBal[usr] = gDaiBal[usr] + wad;
}

function vatHopeImpl(address usr) {
    // permission bookkeeping only; no SavingsDai accounting depends on it
}

/// ceil(x / y) with the Solidity _divup convention (0 when x == 0).
function divup(mathint x, mathint y) returns mathint {
    return x != 0 ? (x - 1) / y + 1 : 0;
}

function chiImpl() returns uint256 { return gChi; }
function rhoImpl() returns uint256 { return gRho; }
function dsrImpl() returns uint256 { return gDsr; }
function daiJoinVatImpl() returns address { return gDaiJoinVatAddr; }
function daiJoinDaiImpl() returns address { return gDaiJoinDaiAddr; }

methods {
    function _.chi() external => chiImpl() expect uint256 ALL;
    function _.rho() external => rhoImpl() expect uint256 ALL;
    function _.dsr() external => dsrImpl() expect uint256 ALL;
    function _.drip() external with(env e) => dripImpl(e) expect uint256 ALL;
    function _.join(uint256 shares) external => potJoinImpl(shares) expect void ALL;
    function _.exit(uint256 shares) external => potExitImpl(shares) expect void ALL;
    function _.transferFrom(address from, address to, uint256 value) external => daiTransferFromImpl(from, to, value) expect bool ALL;
    function _.approve(address spender, uint256 value) external => daiApproveImpl(spender, value) expect bool ALL;
    function _.join(address usr, uint256 wad) external => daiJoinJoinImpl(usr, wad) expect void ALL;
    function _.exit(address usr, uint256 wad) external => daiJoinExitImpl(usr, wad) expect void ALL;
    function _.hope(address usr) external => NONDET;
    function _.vat() external => daiJoinVatImpl() expect address ALL;
    function _.dai() external => daiJoinDaiImpl() expect address ALL;
    function _rpow(uint256 x, uint256 n) internal returns (uint256) => cvlRpow(x, n);
}
