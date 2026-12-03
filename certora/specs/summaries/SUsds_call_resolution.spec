using DummyERC20Impl as dummyERC20Impl;
using SUsds as sUsds;
using UsdsJoinMock as usdsJoinMock;
using UsdsMock as usdsMock;
using VatMock as vatMock;

links {
    sUsds.vat => vatMock;
    sUsds.usdsJoin => usdsJoinMock;
    // Narrowed by hand from [dummyERC20Impl, sUsds, usdsMock]: the SUsds constructor sets
    // usds = UsdsJoinLike(usdsJoin_).usds(), and usdsJoinMock.usds is linked to usdsMock below,
    // so in every deployment the vault's asset is the same token UsdsJoin mints (Usds).
    sUsds.usds => usdsMock;
    usdsJoinMock.vat => vatMock;
    usdsJoinMock.usds => usdsMock;
}
