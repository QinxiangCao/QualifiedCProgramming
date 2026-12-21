From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard00 Require Import P008_1537B_bad_boy_goal.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard00 Require Import P008_1537B_bad_boy_c_program.
#[local] Existing Instance P008_1537B_bad_boy_c_program.ProgramCEnv | 0.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard00 Require Import P008_1537B_bad_boy_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P008_1537B_bad_boy_lib.
Local Open Scope sac.

Lemma proof_of_solver_return_wit_1 : solver_return_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists (1, 1) (n, m).
  split_pure_spatial.
  - unfold zpair_fst, zpair_snd.
    simpl.
    rewrite Int64Array.undef_seg_empty.
    rewrite Int64Array.full_unfold.
    rewrite !Int64Array.seg_unfold, Int64Array.seg_empty.
    rewrite ?Z.mul_0_l, ?Z.add_0_r.
    LLM_pre_process ltac:(lia || int_auto).
    split_pure_spatial.
    + change ((out + 24) # Int64 |-> m **
        ((out + 16) # Int64 |-> n ** ((out + 8) # Int64 |-> 1 ** out # Int64 |-> 1)) |--
        out # Int64 |-> 1 ** ((out + 8) # Int64 |-> 1 **
        ((out + 16) # Int64 |-> n ** (out + 24) # Int64 |-> m))).
      cancel.
    + dump_pre_spatial. lia.
  - dump_pre_spatial.
    apply opposite_corners_spec__final_result.
    + lia.
    + lia.
    + unfold InRoom.
      simpl.
      unfold zpair_fst, zpair_snd in *.
      lia.
Qed.
