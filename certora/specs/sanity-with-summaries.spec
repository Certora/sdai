import "summaries/SUsds_base_summaries.spec";
import "summaries/SUsds_call_resolution.spec";
import "erc7201.spec";
import "summaries/SUsds_difficulty_summaries.spec";

rule sanity {
    env e;
    calldataarg args;
    method certoraF;
    certoraF(e, args);
    satisfy true, "sanity check failed";
}
