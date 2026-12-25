import "summaries/SavingsDai_base_summaries.spec";
import "summaries/SavingsDai_call_resolution.spec";
import "summaries/SavingsDai_external_model.spec";

/// @property immutable_dependencies
rule immutable_dependencies(env e, method f, calldataarg args) {
    address vatBefore = vat(e);
    address daiJoinBefore = daiJoin(e);
    address daiBefore = dai(e);
    address potBefore = pot(e);
    f(e, args);
    assert vat(e) == vatBefore, "vat must never change";
    assert daiJoin(e) == daiJoinBefore, "daiJoin must never change";
    assert dai(e) == daiBefore, "dai must never change";
    assert pot(e) == potBefore, "pot must never change";
}
