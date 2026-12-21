From SimpleC.Verification Require Import StrategyPrelude.
From SimpleC.EE.stdlib.musl Require Import strstr_rel_cleanup_strategy_goal.
Import naive_C_Rules64.
Local Open Scope sac.

Lemma strstr_rel_cleanup_strategy1_correctness : strstr_rel_cleanup_strategy1.
Proof.
  pre_process_default.
  apply UInt64Array.mixed_full_to_undef_full.
Qed.

Lemma strstr_rel_cleanup_strategy2_correctness : strstr_rel_cleanup_strategy2.
Proof.
  pre_process_default.
  sep_apply_l_atomic (store_uint64_undef_store_uint64 (p + 0 * sizeof(UINT64)) v).
  rewrite <- (UInt64Array.undef_seg_unfold p 0 n) by lia.
  sep_apply_l_atomic (UInt64Array.undef_seg_to_undef_full p 0 n).
  rewrite Z.mul_0_l, Z.add_0_r, Z.sub_0_r. cancel.
Qed.
