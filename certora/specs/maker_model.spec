/*
 * CVL model of the Maker contracts SavingsDai talks to.
 *
 * Source followed: https://github.com/makerdao/dss @ fa4f6630afb0624d04a003e920b0d71a00331d98
 * (read-only copy in certora/.external-src/dss): src/pot.sol (Pot), src/vat.sol (Vat.move/hope/suck),
 * src/join.sol (DaiJoin), src/dai.sol (Dai). These are the contracts the deploy script wires in
 * (Chainlog MCD_JOIN_DAI and MCD_POT; DaiJoin.vat() is MCD_VAT and DaiJoin.dai() is MCD_DAI).
 *
 * The model is EXACT for the parts SavingsDai reaches, with these documented abstractions:
 *   (A1) rpow: Pot._rpow(dsr, n, ONE) and SavingsDai._rpow(dsr, n) are byte-for-byte the same assembly
 *        (base = RAY). Both are modelled by the SAME uninterpreted function rpowG. This drops the
 *        overflow reverts of rpow (both sides equally) and makes no other assumption about its value.
 *   (A2) Vat.suck in Pot.drip only credits vatDai[pot] (with its overflow check). Its `auth` check
 *        (the Pot is a ward of the Vat in the deployed system) and its checked additions to
 *        sin[vow], vice and debt are NOT modelled: those reverts are dropped. Rules that assert that a
 *        path through drip succeeds must cover them by a premise (Maker live / no overflow).
 *   (A3) Dai.mint by DaiJoin is authorised: DaiJoin is a ward of Dai in the deployed system (deployment
 *        fact: DaiJoin is the only minter of DAI in MCD).
 *   (A4) The Pot's vow and the Vat's ilk/debt state are not modelled; SavingsDai never reads them.
 * Apart from (A1) rpow's own overflow reverts and (A2) suck's auth/sin/vice/debt checks,
 * every require/revert condition of the real functions on the paths SavingsDai uses is kept as a
 * `revert` below (so a rule asserting success sees every real failure), and no extra success
 * condition is added (so a rule checking robustness sees every real behaviour of these functions
 * for the given ghost state).
 *
 * The ghost state starts arbitrary in every rule; rules that need a fact about Maker's own state
 * (e.g. Pot solvency) must require it explicitly, with the justification at the require.
 */

definition RAY() returns mathint = 10^27;
definition MAXU() returns mathint = max_uint256;

// ---------------- Pot (pot.sol) ----------------
ghost uint256 potChi;                          // Pot.chi  [ray]
ghost uint256 potRho;                          // Pot.rho  [unix time]
ghost uint256 potDsr;                          // Pot.dsr  [ray]
ghost mapping(address => uint256) potPie;      // Pot.pie  [wad]
ghost uint256 potPieTotal;                     // Pot.Pie  [wad]

// (A1) the rpow used by both the Pot and SavingsDai.
ghost rpowG(uint256, uint256) returns uint256;

// ---------------- Vat (vat.sol) ----------------
ghost mapping(address => uint256) vatDai;                    // Vat.dai [rad]
ghost mapping(address => mapping(address => bool)) vatCan;   // Vat.can != 0

// ---------------- DaiJoin (join.sol) ----------------
ghost bool daiJoinLive;                        // DaiJoin.live == 1
ghost address daiJoinVatG;                     // DaiJoin.vat
ghost address daiJoinDaiG;                     // DaiJoin.dai

// ---------------- Dai (dai.sol) ----------------
ghost mapping(address => uint256) daiBal;                        // Dai.balanceOf
ghost mapping(address => mapping(address => uint256)) daiAllow;  // Dai.allowance
ghost uint256 daiSupply;                                         // Dai.totalSupply

methods {
    // SavingsDai's own rpow (A1). Internal pure function, so the summary is applied at every call site.
    function SavingsDai._rpow(uint256 x, uint256 n) internal returns (uint256) => rpowG(x, n);

    // Pot. These targets are unresolved in the verification setup (no Pot implementation in it), so
    // the wildcard entries with the default policy apply to exactly those calls.
    function _.chi() external => potChi expect uint256;
    function _.rho() external => potRho expect uint256;
    function _.dsr() external => potDsr expect uint256;
    function _.drip() external with (env e) => potDripCVL(e) expect uint256;
    function _.join(uint256 wad) external with (env e) => potJoinCVL(e, calledContract, wad) expect void;
    function _.exit(uint256 wad) external with (env e) => potExitCVL(e, calledContract, wad) expect void;

    // Vat
    function _.hope(address usr) external with (env e) => vatHopeCVL(e.msg.sender, usr) expect void;

    // DaiJoin
    function _.vat() external => daiJoinVatG expect address;
    function _.dai() external => daiJoinDaiG expect address;
    function _.join(address usr, uint256 wad) external with (env e) => daiJoinJoinCVL(e.msg.sender, calledContract, usr, wad) expect void;
    function _.exit(address usr, uint256 wad) external with (env e) => daiJoinExitCVL(e.msg.sender, calledContract, usr, wad) expect void;

    // Dai. autosetup links SavingsDai.dai to [DummyERC20Impl, SavingsDai]; ALL makes this model replace
    // both resolved targets, so DAI behaves as Maker's dai.sol and not as the generic mock.
    function _.transferFrom(address src, address dst, uint256 wad) external with (env e) => daiTransferFromCVL(e.msg.sender, src, dst, wad) expect bool ALL;
    function _.approve(address usr, uint256 wad) external with (env e) => daiApproveCVL(e.msg.sender, usr, wad) expect bool ALL;
}

// ---- helpers mirroring dss checked arithmetic (revert on overflow/underflow) ----
function addOrRevert(mathint x, mathint y) returns uint256 {
    if (x + y > MAXU()) { revert("dss/add-overflow"); }
    return require_uint256(x + y);
}
function subOrRevert(mathint x, mathint y) returns uint256 {
    if (x < y) { revert("dss/sub-underflow"); }
    return require_uint256(x - y);
}
function mulOrRevert(mathint x, mathint y) returns uint256 {
    if (x * y > MAXU()) { revert("dss/mul-overflow"); }
    return require_uint256(x * y);
}

// Vat.move(src, dst, rad) called by `caller`: require(wish(src, caller)); dai[src] -= rad; dai[dst] += rad.
function vatMoveCVL(address caller, address src, address dst, uint256 rad) {
    if (!(src == caller || vatCan[src][caller])) { revert("Vat/not-allowed"); }
    uint256 newSrc = subOrRevert(vatDai[src], rad);
    vatDai[src] = newSrc;
    uint256 newDst = addOrRevert(vatDai[dst], rad);   // read after the write, as in vat.sol (src == dst case)
    vatDai[dst] = newDst;
}

// Vat.hope(usr): can[msg.sender][usr] = 1.
function vatHopeCVL(address caller, address usr) {
    vatCan[caller][usr] = true;
}

// Pot.drip(): require(now >= rho); tmp = rmul(rpow(dsr, now - rho, ONE), chi); chi_ = sub(tmp, chi);
//             chi = tmp; rho = now; vat.suck(vow, pot, mul(Pie, chi_)); returns tmp.
function potDripCVL(env e) returns uint256 {
    if (e.block.timestamp < potRho) { revert("Pot/invalid-now"); }
    uint256 r = rpowG(potDsr, require_uint256(e.block.timestamp - potRho));
    uint256 prod = mulOrRevert(r, potChi);
    uint256 tmp = require_uint256(prod / RAY());
    uint256 chiDelta = subOrRevert(tmp, potChi);
    potChi = tmp;
    potRho = require_uint256(e.block.timestamp);
    uint256 rad = mulOrRevert(potPieTotal, chiDelta);
    // (A2) Vat.suck(vow, pot, rad): dai[pot] += rad (checked).
    // The pot address is not passed to drip's summary; potAddress() is the one SavingsDai calls.
    vatDai[potAddress()] = addOrRevert(vatDai[potAddress()], rad);
    return tmp;
}

// Pot.join(wad) by msg.sender: require(now == rho); pie[usr] += wad; Pie += wad; vat.move(usr, pot, mul(chi, wad)).
function potJoinCVL(env e, address pot, uint256 wad) {
    if (e.block.timestamp != potRho) { revert("Pot/rho-not-updated"); }
    address usr = e.msg.sender;
    potPie[usr] = addOrRevert(potPie[usr], wad);
    potPieTotal = addOrRevert(potPieTotal, wad);
    vatMoveCVL(pot, usr, pot, mulOrRevert(potChi, wad));
}

// Pot.exit(wad) by msg.sender: pie[usr] -= wad; Pie -= wad; vat.move(pot, usr, mul(chi, wad)).
function potExitCVL(env e, address pot, uint256 wad) {
    address usr = e.msg.sender;
    potPie[usr] = subOrRevert(potPie[usr], wad);
    potPieTotal = subOrRevert(potPieTotal, wad);
    vatMoveCVL(pot, pot, usr, mulOrRevert(potChi, wad));
}

// DaiJoin.join(usr, wad) by caller: vat.move(daiJoin, usr, mul(ONE, wad)); dai.burn(caller, wad).
function daiJoinJoinCVL(address caller, address daiJoin, address usr, uint256 wad) {
    vatMoveCVL(daiJoin, daiJoin, usr, mulOrRevert(RAY(), wad));
    // Dai.burn(caller, wad) with msg.sender = daiJoin
    if (daiBal[caller] < wad) { revert("Dai/insufficient-balance"); }
    if (caller != daiJoin && daiAllow[caller][daiJoin] != max_uint256) {
        if (daiAllow[caller][daiJoin] < wad) { revert("Dai/insufficient-allowance"); }
        daiAllow[caller][daiJoin] = require_uint256(daiAllow[caller][daiJoin] - wad);
    }
    daiBal[caller] = require_uint256(daiBal[caller] - wad);
    daiSupply = subOrRevert(daiSupply, wad);
}

// DaiJoin.exit(usr, wad) by caller: require(live == 1); vat.move(caller, daiJoin, mul(ONE, wad)); dai.mint(usr, wad).
function daiJoinExitCVL(address caller, address daiJoin, address usr, uint256 wad) {
    if (!daiJoinLive) { revert("DaiJoin/not-live"); }
    vatMoveCVL(daiJoin, caller, daiJoin, mulOrRevert(RAY(), wad));
    // Dai.mint(usr, wad), authorised (A3)
    daiBal[usr] = addOrRevert(daiBal[usr], wad);
    daiSupply = addOrRevert(daiSupply, wad);
}

// Dai.transferFrom(src, dst, wad) by caller.
function daiTransferFromCVL(address caller, address src, address dst, uint256 wad) returns bool {
    if (daiBal[src] < wad) { revert("Dai/insufficient-balance"); }
    if (src != caller && daiAllow[src][caller] != max_uint256) {
        if (daiAllow[src][caller] < wad) { revert("Dai/insufficient-allowance"); }
        daiAllow[src][caller] = require_uint256(daiAllow[src][caller] - wad);
    }
    daiBal[src] = require_uint256(daiBal[src] - wad);
    daiBal[dst] = addOrRevert(daiBal[dst], wad);
    return true;
}

// Dai.approve(usr, wad) by caller.
function daiApproveCVL(address caller, address usr, uint256 wad) returns bool {
    daiAllow[caller][usr] = wad;
    return true;
}

// The Pot SavingsDai is wired to.
function potAddress() returns address {
    return currentContract.pot;
}

/* ---------------- helpers for rules ---------------- */

// effectiveChi(t) from the design document, as mathint (no overflow handling: callers that care
// compare against max_uint256 themselves).
function effectiveChiCVL(uint256 t) returns mathint {
    if (t <= potRho) { return potChi; }
    return (rpowG(potDsr, require_uint256(t - potRho)) * potChi) / RAY();
}

// Deployment facts about the dependency addresses (Deploy.s.sol takes MCD_JOIN_DAI and MCD_POT from the
// Maker chainlog; DaiJoin.vat() is MCD_VAT and DaiJoin.dai() is MCD_DAI): they are four distinct
// deployed contracts, none of them SavingsDai and none the zero address. This is NOT checked by the
// constructor; rules that need it must say so (it is a trust assumption on the deployer).
definition depsDistinct() returns bool =
    currentContract.pot != currentContract.daiJoin && currentContract.pot != currentContract.dai &&
    currentContract.pot != currentContract.vat && currentContract.daiJoin != currentContract.dai &&
    currentContract.daiJoin != currentContract.vat && currentContract.dai != currentContract.vat &&
    currentContract.pot != currentContract && currentContract.daiJoin != currentContract &&
    currentContract.dai != currentContract && currentContract.vat != currentContract &&
    currentContract.pot != 0 && currentContract.daiJoin != 0 && currentContract.dai != 0 &&
    currentContract.vat != 0;
