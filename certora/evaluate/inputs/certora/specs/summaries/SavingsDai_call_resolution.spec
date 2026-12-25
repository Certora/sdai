// Call resolution for SavingsDai.
//
// Autosetup linked SavingsDai.dai to a DummyERC20Impl *and to SavingsDai itself*,
// which is wrong (the deployed DAI token is never the vault). The vault's Maker
// dependencies are modelled in summaries/SavingsDai_external_model.spec.
//
// vat.hope has no resolvable selector in the Prover's call report when vat is an
// unconstrained immutable address, so the constructor's two hope calls were
// havocing all ghosts. The Vat's permission state is not read by any property,
// so vat is linked to a no-op VatHarness to resolve those calls.
using SavingsDai as savingsDai;
using VatHarness as vatHarness;

links {
    savingsDai.vat => vatHarness;
}
