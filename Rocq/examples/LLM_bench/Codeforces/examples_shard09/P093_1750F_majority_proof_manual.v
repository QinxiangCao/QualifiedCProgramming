From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Import P093_1750F_majority_goal.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Import P093_1750F_majority_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_lib.
Local Open Scope sac.



Lemma proof_of_solver_safety_wit_36_split_goal_1 : solver_safety_wit_36_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite (PreH17 (i - 1)) by lia.
  unfold Pow2Mod.
  pose proof (Z.mod_pos_bound (2 ^ (i - 1)) m ltac:(lia)).
  lia.
Qed.

Lemma proof_of_solver_safety_wit_36_split_goal_2 : solver_safety_wit_36_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite (PreH17 (i - 1)) by lia.
  unfold Pow2Mod.
  pose proof (Z.mod_pos_bound (2 ^ (i - 1)) m ltac:(lia)).
  lia.
Qed.

Lemma proof_of_solver_safety_wit_36 : solver_safety_wit_36.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_36_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_36_split_goal_2.
Qed.

Lemma proof_of_solver_safety_wit_51_split_goal_1 : solver_safety_wit_51_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite (quot_div_nonneg_bridge__inner_j_entail (i - j) j ltac:(lia)).
  pose proof (Z.div_pos (i - j + j + 2) 2 ltac:(lia) ltac:(lia)).
  lia.
Qed.

Lemma proof_of_solver_safety_wit_51_split_goal_2 : solver_safety_wit_51_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite (quot_div_nonneg_bridge__inner_j_entail (i - j) j ltac:(lia)).
  pose proof (Z.div_le_upper_bound (i - j + j + 2) 2 2501 ltac:(lia) ltac:(lia)).
  lia.
Qed.

Lemma proof_of_solver_safety_wit_51 : solver_safety_wit_51.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_51_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_51_split_goal_2.
Qed.

Lemma proof_of_solver_safety_wit_54_split_goal_1 : solver_safety_wit_54_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite (PreH36 _ (conj PreH1 PreH2)).
  match goal with
  | |- context [Pow2Mod ?k m] =>
      pose proof (Pow2Mod_bound__w_value_safety k m ltac:(lia))
  end.
  lia.
Qed.

Lemma proof_of_solver_safety_wit_54_split_goal_2 : solver_safety_wit_54_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite (PreH36 _ (conj PreH1 PreH2)).
  match goal with
  | |- context [Pow2Mod ?k m] =>
      pose proof (Pow2Mod_bound__w_value_safety k m ltac:(lia))
  end.
  lia.
Qed.

Lemma proof_of_solver_safety_wit_54 : solver_safety_wit_54.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_54_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_54_split_goal_2.
Qed.

Lemma proof_of_solver_safety_wit_55_split_goal_1 : solver_safety_wit_55_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite (PreH36 _ (conj PreH1 PreH2)).
  match goal with
  | |- context [Pow2Mod ?k m] =>
      pose proof (Pow2Mod_bound__w_value_safety k m ltac:(lia))
  end.
  lia.
Qed.

Lemma proof_of_solver_safety_wit_55_split_goal_2 : solver_safety_wit_55_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite (PreH36 _ (conj PreH1 PreH2)).
  match goal with
  | |- context [Pow2Mod ?k m] =>
      pose proof (Pow2Mod_bound__w_value_safety k m ltac:(lia))
  end.
  lia.
Qed.

Lemma proof_of_solver_safety_wit_55 : solver_safety_wit_55.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_55_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_55_split_goal_2.
Qed.

Lemma proof_of_solver_safety_wit_57_split_goal_1 : solver_safety_wit_57_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite (PreH36 _ (conj PreH1 PreH2)).
  match goal with
  | |- context [Pow2Mod ?k m] =>
      pose proof (Pow2Mod_bound__w_value_safety k m ltac:(lia))
  end.
  pose proof (Z.rem_bound_pos 1 m ltac:(lia) ltac:(lia)).
  pose proof (Z.mod_pos_bound 1 m ltac:(lia)).
  lia.
Qed.

Lemma proof_of_solver_safety_wit_57_split_goal_2 : solver_safety_wit_57_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite (PreH36 _ (conj PreH1 PreH2)).
  match goal with
  | |- context [Pow2Mod ?k m] =>
      pose proof (Pow2Mod_bound__w_value_safety k m ltac:(lia))
  end.
  pose proof (Z.rem_bound_pos 1 m ltac:(lia) ltac:(lia)).
  pose proof (Z.mod_pos_bound 1 m ltac:(lia)).
  lia.
Qed.

Lemma proof_of_solver_safety_wit_57 : solver_safety_wit_57.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_57_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_57_split_goal_2.
Qed.

Lemma proof_of_solver_safety_wit_68_split_goal_1 : solver_safety_wit_68_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite PreH45.
  rewrite (PreH43 _ (conj PreH8 PreH9)).
  match goal with
  | |- context [Pow2Mod ?k m] =>
      pose proof (Pow2Mod_bound__w_value_safety k m ltac:(lia))
  end.
  match goal with
  | |- context [Znth ?d (DPQ m n (i - 1)) 0] =>
      pose proof (DPQ_entry_bound__w_value_safety m n (i - 1) d ltac:(lia))
  end.
  match goal with
  | |- context [Z.rem (?a + m) m] =>
      pose proof (Z.rem_bound_pos (a + m) m ltac:(lia) ltac:(lia))
  | |- context [Z.modulo (?a + m) m] =>
      pose proof (Z.mod_pos_bound (a + m) m ltac:(lia))
  end.
  lia.
Qed.

Lemma proof_of_solver_safety_wit_68_split_goal_2 : solver_safety_wit_68_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite PreH45.
  rewrite (PreH43 _ (conj PreH8 PreH9)).
  match goal with
  | |- context [Pow2Mod ?k m] =>
      pose proof (Pow2Mod_bound__w_value_safety k m ltac:(lia))
  end.
  match goal with
  | |- context [Znth ?d (DPQ m n (i - 1)) 0] =>
      pose proof (DPQ_entry_bound__w_value_safety m n (i - 1) d ltac:(lia))
  end.
  match goal with
  | |- context [Z.rem (?a + m) m] =>
      pose proof (Z.rem_bound_pos (a + m) m ltac:(lia) ltac:(lia))
  | |- context [Z.modulo (?a + m) m] =>
      pose proof (Z.mod_pos_bound (a + m) m ltac:(lia))
  end.
  lia.
Qed.

Lemma proof_of_solver_safety_wit_68 : solver_safety_wit_68.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_68_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_68_split_goal_2.
Qed.

Lemma proof_of_solver_safety_wit_70_split_goal_1 : solver_safety_wit_70_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite PreH41.
  match goal with
  | |- context [Znth ?d (DPQ m n (i - 1)) 0] =>
      pose proof (DPQ_entry_bound__w_value_safety m n (i - 1) d ltac:(lia))
  end.
  pose proof (Z.rem_bound_pos 1 m ltac:(lia) ltac:(lia)).
  pose proof (Z.mod_pos_bound 1 m ltac:(lia)).
  lia.
Qed.

Lemma proof_of_solver_safety_wit_70_split_goal_2 : solver_safety_wit_70_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite PreH41.
  match goal with
  | |- context [Znth ?d (DPQ m n (i - 1)) 0] =>
      pose proof (DPQ_entry_bound__w_value_safety m n (i - 1) d ltac:(lia))
  end.
  pose proof (Z.rem_bound_pos 1 m ltac:(lia) ltac:(lia)).
  pose proof (Z.mod_pos_bound 1 m ltac:(lia)).
  lia.
Qed.

Lemma proof_of_solver_safety_wit_70 : solver_safety_wit_70.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_70_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_70_split_goal_2.
Qed.

Lemma proof_of_solver_safety_wit_72_split_goal_1 : solver_safety_wit_72_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (Ha : 0 <= Znth j lA 0 < m).
  { match goal with H : lA = DPA _ _ _ |- _ => rewrite H end.
    apply DPA_entry_bound__brow_product_safety. lia. }
  match goal with
  | |- context [ Znth j lA 0 * Z.rem ?x m ] =>
      pose proof (mul_mod_fits_int64__brow_product_safety (Znth j lA 0) (Z.rem x m) m
        Ha (rem_abs_bound__brow_product_safety x m ltac:(lia)) ltac:(lia)) as Hfit
  end.
  lia.
Qed.

Lemma proof_of_solver_safety_wit_72_split_goal_2 : solver_safety_wit_72_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (Ha : 0 <= Znth j lA 0 < m).
  { match goal with H : lA = DPA _ _ _ |- _ => rewrite H end.
    apply DPA_entry_bound__brow_product_safety. lia. }
  match goal with
  | |- context [ Znth j lA 0 * Z.rem ?x m ] =>
      pose proof (mul_mod_fits_int64__brow_product_safety (Znth j lA 0) (Z.rem x m) m
        Ha (rem_abs_bound__brow_product_safety x m ltac:(lia)) ltac:(lia)) as Hfit
  end.
  lia.
Qed.

Lemma proof_of_solver_safety_wit_72 : solver_safety_wit_72.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_72_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_72_split_goal_2.
Qed.

Lemma proof_of_solver_safety_wit_74_split_goal_1 : solver_safety_wit_74_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (Ha : 0 <= Znth j lA 0 < m).
  { match goal with H : lA = DPA _ _ _ |- _ => rewrite H end.
    apply DPA_entry_bound__brow_product_safety. lia. }
  match goal with
  | |- context [ Znth j lA 0 * Z.rem ?x m ] =>
      pose proof (mul_mod_fits_int64__brow_product_safety (Znth j lA 0) (Z.rem x m) m
        Ha (rem_abs_bound__brow_product_safety x m ltac:(lia)) ltac:(lia)) as Hfit
  end.
  lia.
Qed.

Lemma proof_of_solver_safety_wit_74_split_goal_2 : solver_safety_wit_74_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (Ha : 0 <= Znth j lA 0 < m).
  { match goal with H : lA = DPA _ _ _ |- _ => rewrite H end.
    apply DPA_entry_bound__brow_product_safety. lia. }
  match goal with
  | |- context [ Znth j lA 0 * Z.rem ?x m ] =>
      pose proof (mul_mod_fits_int64__brow_product_safety (Znth j lA 0) (Z.rem x m) m
        Ha (rem_abs_bound__brow_product_safety x m ltac:(lia)) ltac:(lia)) as Hfit
  end.
  lia.
Qed.

Lemma proof_of_solver_safety_wit_74 : solver_safety_wit_74.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_74_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_74_split_goal_2.
Qed.

Lemma proof_of_solver_safety_wit_76_split_goal_1 : solver_safety_wit_76_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (Ha : 0 <= Znth j lA 0 < m).
  { match goal with H : lA = DPA _ _ _ |- _ => rewrite H end.
    apply DPA_entry_bound__brow_product_safety. lia. }
  match goal with
  | |- context [ Znth j lA 0 * Z.rem ?x m ] =>
      pose proof (mul_mod_fits_int64__brow_product_safety (Znth j lA 0) (Z.rem x m) m
        Ha (rem_abs_bound__brow_product_safety x m ltac:(lia)) ltac:(lia)) as Hfit
  end.
  lia.
Qed.

Lemma proof_of_solver_safety_wit_76_split_goal_2 : solver_safety_wit_76_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (Ha : 0 <= Znth j lA 0 < m).
  { match goal with H : lA = DPA _ _ _ |- _ => rewrite H end.
    apply DPA_entry_bound__brow_product_safety. lia. }
  match goal with
  | |- context [ Znth j lA 0 * Z.rem ?x m ] =>
      pose proof (mul_mod_fits_int64__brow_product_safety (Znth j lA 0) (Z.rem x m) m
        Ha (rem_abs_bound__brow_product_safety x m ltac:(lia)) ltac:(lia)) as Hfit
  end.
  lia.
Qed.

Lemma proof_of_solver_safety_wit_76 : solver_safety_wit_76.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_76_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_76_split_goal_2.
Qed.

Lemma proof_of_solver_safety_wit_78_split_goal_1 : solver_safety_wit_78_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (Ha : 0 <= Znth j lA 0 < m).
  { match goal with H : lA = DPA _ _ _ |- _ => rewrite H end.
    apply DPA_entry_bound__brow_product_safety. lia. }
  match goal with
  | |- context [ Znth j lA 0 * Z.rem ?x m ] =>
      pose proof (mul_mod_fits_int64__brow_product_safety (Znth j lA 0) (Z.rem x m) m
        Ha (rem_abs_bound__brow_product_safety x m ltac:(lia)) ltac:(lia)) as Hfit
  end.
  lia.
Qed.

Lemma proof_of_solver_safety_wit_78_split_goal_2 : solver_safety_wit_78_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (Ha : 0 <= Znth j lA 0 < m).
  { match goal with H : lA = DPA _ _ _ |- _ => rewrite H end.
    apply DPA_entry_bound__brow_product_safety. lia. }
  match goal with
  | |- context [ Znth j lA 0 * Z.rem ?x m ] =>
      pose proof (mul_mod_fits_int64__brow_product_safety (Znth j lA 0) (Z.rem x m) m
        Ha (rem_abs_bound__brow_product_safety x m ltac:(lia)) ltac:(lia)) as Hfit
  end.
  lia.
Qed.

Lemma proof_of_solver_safety_wit_78 : solver_safety_wit_78.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_78_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_78_split_goal_2.
Qed.

Lemma proof_of_solver_safety_wit_80_split_goal_1 : solver_safety_wit_80_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  apply blocked_add_row_max__blocked_acc_safety; lia.
Qed.

Lemma proof_of_solver_safety_wit_80_split_goal_2 : solver_safety_wit_80_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  apply blocked_add_row_min__blocked_acc_safety; lia.
Qed.

Lemma proof_of_solver_safety_wit_80 : solver_safety_wit_80.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_80_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_80_split_goal_2.
Qed.

Lemma proof_of_solver_safety_wit_82_split_goal_1 : solver_safety_wit_82_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  apply blocked_add_row_max__blocked_acc_safety; lia.
Qed.

Lemma proof_of_solver_safety_wit_82_split_goal_2 : solver_safety_wit_82_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  apply blocked_add_row_min__blocked_acc_safety; lia.
Qed.

Lemma proof_of_solver_safety_wit_82 : solver_safety_wit_82.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_82_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_82_split_goal_2.
Qed.

Lemma proof_of_solver_safety_wit_84_split_goal_1 : solver_safety_wit_84_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  apply blocked_add_row_max__blocked_acc_safety; lia.
Qed.

Lemma proof_of_solver_safety_wit_84_split_goal_2 : solver_safety_wit_84_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  apply blocked_add_row_min__blocked_acc_safety; lia.
Qed.

Lemma proof_of_solver_safety_wit_84 : solver_safety_wit_84.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_84_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_84_split_goal_2.
Qed.

Lemma proof_of_solver_safety_wit_86_split_goal_1 : solver_safety_wit_86_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  apply blocked_add_row_max__blocked_acc_safety; lia.
Qed.

Lemma proof_of_solver_safety_wit_86_split_goal_2 : solver_safety_wit_86_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  apply blocked_add_row_min__blocked_acc_safety; lia.
Qed.

Lemma proof_of_solver_safety_wit_86 : solver_safety_wit_86.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_86_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_86_split_goal_2.
Qed.

Lemma proof_of_solver_safety_wit_96_split_goal_1 : solver_safety_wit_96_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (rem_bounds__row_value (Znth (i - 1) lpow2 0 - blocked) m ltac:(lia)).
  lia.
Qed.

Lemma proof_of_solver_safety_wit_96_split_goal_2 : solver_safety_wit_96_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (rem_bounds__row_value (Znth (i - 1) lpow2 0 - blocked) m ltac:(lia)).
  lia.
Qed.

Lemma proof_of_solver_safety_wit_96 : solver_safety_wit_96.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_96_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_96_split_goal_2.
Qed.

Lemma proof_of_solver_safety_wit_98_split_goal_1 : solver_safety_wit_98_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite (PreH17 (i - 1) ltac:(lia)).
  unfold Pow2Mod.
  pose proof (Z.mod_pos_bound (2 ^ (i - 1)) m ltac:(lia)).
  lia.
Qed.

Lemma proof_of_solver_safety_wit_98_split_goal_2 : solver_safety_wit_98_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite (PreH17 (i - 1) ltac:(lia)).
  unfold Pow2Mod.
  pose proof (Z.mod_pos_bound (2 ^ (i - 1)) m ltac:(lia)).
  lia.
Qed.

Lemma proof_of_solver_safety_wit_98 : solver_safety_wit_98.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_98_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_98_split_goal_2.
Qed.

Lemma proof_of_solver_safety_wit_108_split_goal_1 : solver_safety_wit_108_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite (PreH26 q) by lia.
  pose proof (RowBrow_bound__prefix_sum_safety m n i q ltac:(lia)).
  lia.
Qed.

Lemma proof_of_solver_safety_wit_108_split_goal_2 : solver_safety_wit_108_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite (PreH26 q) by lia.
  pose proof (RowBrow_bound__prefix_sum_safety m n i q ltac:(lia)).
  lia.
Qed.

Lemma proof_of_solver_safety_wit_108 : solver_safety_wit_108.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_108_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_108_split_goal_2.
Qed.

Lemma proof_of_solver_safety_wit_110_split_goal_1 : solver_safety_wit_110_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite PreH22.
  pose proof (DPA_entry_bound__prefix_sum_safety m n i i ltac:(lia)).
  lia.
Qed.

Lemma proof_of_solver_safety_wit_110_split_goal_2 : solver_safety_wit_110_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite PreH22.
  pose proof (DPA_entry_bound__prefix_sum_safety m n i i ltac:(lia)).
  lia.
Qed.

Lemma proof_of_solver_safety_wit_110 : solver_safety_wit_110.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_110_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_110_split_goal_2.
Qed.

Lemma proof_of_solver_safety_wit_124_split_goal_1 : solver_safety_wit_124_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (QPartial_entry_bound__q_update m n i t (i + t) ltac:(lia) ltac:(lia)) as HQ.
  pose proof (RowP_bound__q_update m n i t ltac:(lia)) as HP.
  rewrite PreH22.
  rewrite (PreH25 t ltac:(lia)).
  lia.
Qed.

Lemma proof_of_solver_safety_wit_124_split_goal_2 : solver_safety_wit_124_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (QPartial_entry_bound__q_update m n i t (i + t) ltac:(lia) ltac:(lia)) as HQ.
  pose proof (RowP_bound__q_update m n i t ltac:(lia)) as HP.
  rewrite PreH22.
  rewrite (PreH25 t ltac:(lia)).
  lia.
Qed.

Lemma proof_of_solver_safety_wit_124 : solver_safety_wit_124.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_124_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_124_split_goal_2.
Qed.

Lemma proof_of_solver_entail_wit_1_split_goal_1 : solver_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_solver_entail_wit_1_split_goal_2 : solver_entail_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_solver_entail_wit_1_split_goal_3 : solver_entail_wit_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_solver_entail_wit_1_split_goal_4 : solver_entail_wit_1_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_solver_entail_wit_1_split_goal_5 : solver_entail_wit_1_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_solver_entail_wit_1_split_goal_6 : solver_entail_wit_1_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_solver_entail_wit_1 : solver_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_1_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_1_split_goal_2.
  - Goal_apply proof_of_solver_entail_wit_1_split_goal_3.
  - Goal_apply proof_of_solver_entail_wit_1_split_goal_4.
  - Goal_apply proof_of_solver_entail_wit_1_split_goal_5.
  - Goal_apply proof_of_solver_entail_wit_1_split_goal_6.
Qed.

Lemma proof_of_solver_entail_wit_2_split_goal_1 : solver_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply Zlength_Zeros__init_fill. lia.
Qed.

Lemma proof_of_solver_entail_wit_2_split_goal_2 : solver_entail_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply Zlength_Zeros__init_fill. lia.
Qed.

Lemma proof_of_solver_entail_wit_2_split_goal_3 : solver_entail_wit_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply Zlength_Zeros__init_fill. lia.
Qed.

Lemma proof_of_solver_entail_wit_2_split_goal_4 : solver_entail_wit_2_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite PreH13.
  apply Zeros_snoc__init_fill. lia.
Qed.

Lemma proof_of_solver_entail_wit_2_split_goal_5 : solver_entail_wit_2_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite PreH12.
  apply Zeros_snoc__init_fill. lia.
Qed.

Lemma proof_of_solver_entail_wit_2_split_goal_6 : solver_entail_wit_2_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite PreH11.
  apply Zeros_snoc__init_fill. lia.
Qed.

Lemma proof_of_solver_entail_wit_2 : solver_entail_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_2_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_2_split_goal_2.
  - Goal_apply proof_of_solver_entail_wit_2_split_goal_3.
  - Goal_apply proof_of_solver_entail_wit_2_split_goal_4.
  - Goal_apply proof_of_solver_entail_wit_2_split_goal_5.
  - Goal_apply proof_of_solver_entail_wit_2_split_goal_6.
Qed.

Lemma proof_of_solver_entail_wit_3_split_goal_1 : solver_entail_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_solver_entail_wit_3_split_goal_2 : solver_entail_wit_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  apply Zlength_Zeros__init_fill. lia.
Qed.

Lemma proof_of_solver_entail_wit_3_split_goal_3 : solver_entail_wit_3_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  apply Zlength_Zeros__init_fill. lia.
Qed.

Lemma proof_of_solver_entail_wit_3_split_goal_4 : solver_entail_wit_3_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  apply Zlength_Zeros__init_fill. lia.
Qed.

Lemma proof_of_solver_entail_wit_3_split_goal_5 : solver_entail_wit_3_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_solver_entail_wit_3_split_goal_spatial : solver_entail_wit_3_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hi : i = n + 2) by lia.
  rewrite Hi in PreH11, PreH12, PreH13.
  rewrite PreH11, PreH12, PreH13.
  rewrite Hi.
  cancel.
Qed.

Lemma proof_of_solver_entail_wit_3 : solver_entail_wit_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_3_split_goal_spatial.
  - Goal_apply proof_of_solver_entail_wit_3_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_3_split_goal_2.
  - Goal_apply proof_of_solver_entail_wit_3_split_goal_3.
  - Goal_apply proof_of_solver_entail_wit_3_split_goal_4.
  - Goal_apply proof_of_solver_entail_wit_3_split_goal_5.
Qed.

Lemma proof_of_solver_entail_wit_4_split_goal_1 : solver_entail_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply Zlength_Zeros__init_fill. lia.
Qed.

Lemma proof_of_solver_entail_wit_4_split_goal_2 : solver_entail_wit_4_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_solver_entail_wit_4_split_goal_3 : solver_entail_wit_4_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_solver_entail_wit_4_split_goal_4 : solver_entail_wit_4_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_solver_entail_wit_4_split_goal_5 : solver_entail_wit_4_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite PreH15.
  apply Zeros_snoc__init_fill. lia.
Qed.

Lemma proof_of_solver_entail_wit_4 : solver_entail_wit_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_4_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_4_split_goal_2.
  - Goal_apply proof_of_solver_entail_wit_4_split_goal_3.
  - Goal_apply proof_of_solver_entail_wit_4_split_goal_4.
  - Goal_apply proof_of_solver_entail_wit_4_split_goal_5.
Qed.

Lemma proof_of_solver_entail_wit_5 : solver_entail_wit_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hi : i = 2 * n + 4) by lia.
  rewrite Hi in PreH14, PreH15 |- *.
  Exists lA lBrow lP lQ (cons (Z.rem 1 m) (@nil Z)).
  rewrite Int64Array.full_unfold.
  rewrite Int64Array.seg_empty.
  rewrite ?Z.mul_0_l, ?Z.add_0_r.
  split_pure_spatial.
  - repeat cancel.
  - split_pures.
    all: dump_pre_spatial.
    all: try lia.
    all: try assumption.
    + rewrite Zlength_cons, Zlength_nil. lia.
    + intros k [Hk1 Hk2].
      assert (Hk : k = 0) by lia.
      subst k.
      change (Znth 0 (cons (Z.rem 1 m) (@nil Z)) 0) with (Z.rem 1 m).
      unfold Pow2Mod.
      rewrite Z.pow_0_r.
      rewrite Z.rem_small by lia.
      rewrite Z.mod_small by lia.
      reflexivity.
Qed.

Lemma proof_of_solver_entail_wit_6_split_goal_1 : solver_entail_wit_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct (Z_lt_ge_dec k i).
  - rewrite app_Znth1 by lia. apply PreH17. lia.
  - assert (k=i) by lia. subst k. rewrite app_Znth2 by lia.
    rewrite PreH16, Z.sub_diag, Znth0_cons.
    rewrite PreH17 by lia. unfold Pow2Mod.
    pose proof (Z.mod_pos_bound (2 ^ (i-1)) m ltac:(lia)) as Hmod.
    rewrite Z.rem_mod_nonneg by nia.
    rewrite Z.mul_mod_idemp_l by lia.
    replace i with (Z.succ (i-1)) at 2 by lia.
    rewrite Z.pow_succ_r by lia. f_equal. ring.
Qed.

Lemma proof_of_solver_entail_wit_6_split_goal_2 : solver_entail_wit_6_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_app, Zlength_cons, Zlength_nil.
  lia.
Qed.

Lemma proof_of_solver_entail_wit_6_split_goal_3 : solver_entail_wit_6_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_solver_entail_wit_6_split_goal_4 : solver_entail_wit_6_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_solver_entail_wit_6_split_goal_5 : solver_entail_wit_6_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_solver_entail_wit_6_split_goal_6 : solver_entail_wit_6_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.









Lemma proof_of_solver_entail_wit_6 : solver_entail_wit_6.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_6_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_6_split_goal_2.
  - Goal_apply proof_of_solver_entail_wit_6_split_goal_3.
  - Goal_apply proof_of_solver_entail_wit_6_split_goal_4.
  - Goal_apply proof_of_solver_entail_wit_6_split_goal_5.
  - Goal_apply proof_of_solver_entail_wit_6_split_goal_6.
Qed.

Lemma proof_of_solver_entail_wit_7 : solver_entail_wit_7.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hi : i = n + 1) by lia.
  rewrite Hi in PreH17 |- *.
  Exists lA lpow2 lQ lBrow lP.
  split_pure_spatial.
  - repeat cancel.
  - split_pures.
    all: dump_pre_spatial.
    1-11: lia.
    + exact PreH17.
    + rewrite PreH11. replace (1 - 1) with 0 by lia.
      symmetry. apply (proj1 (DP_init_state__pow2_table m n)).
    + rewrite PreH15. replace (1 - 1) with 0 by lia.
      symmetry. apply (proj2 (DP_init_state__pow2_table m n)).
Qed.

Lemma proof_of_solver_entail_wit_8_split_goal_1 : solver_entail_wit_8_split_goal_1.
Proof. LLM_pre_process ltac:(lia || int_auto). Qed.

Lemma proof_of_solver_entail_wit_8_split_goal_2 : solver_entail_wit_8_split_goal_2.
Proof. LLM_pre_process ltac:(lia || int_auto). Qed.

Lemma proof_of_solver_entail_wit_8_split_goal_3 : solver_entail_wit_8_split_goal_3.
Proof. LLM_pre_process ltac:(lia || int_auto). Qed.

Lemma proof_of_solver_entail_wit_8_split_goal_4 : solver_entail_wit_8_split_goal_4.
Proof. LLM_pre_process ltac:(lia || int_auto). Qed.









Lemma proof_of_solver_entail_wit_8 : solver_entail_wit_8.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_8_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_8_split_goal_2.
  - Goal_apply proof_of_solver_entail_wit_8_split_goal_3.
  - Goal_apply proof_of_solver_entail_wit_8_split_goal_4.
Qed.

Lemma proof_of_solver_entail_wit_9_split_goal_1 : solver_entail_wit_9_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite (quot_div_nonneg__inner_j_entail (i - j + j + 2) 2 ltac:(lia) ltac:(lia)).
  pose proof (Z.div_mod (i - j + j + 2) 2 ltac:(lia)).
  pose proof (Z.mod_pos_bound (i - j + j + 2) 2 ltac:(lia)).
  lia.
Qed.

Lemma proof_of_solver_entail_wit_9 : solver_entail_wit_9.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_solver_entail_wit_9_split_goal_1.
Qed.

Lemma proof_of_solver_entail_wit_11_1_split_goal_1 : solver_entail_wit_11_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct (Z.eq_dec jj j) as [Heq|Hneq].
  - subst jj. rewrite Znth_replace_Znth_Same by lia.
    unfold RowBrow. rewrite <- PreH44, <- PreH45.
    apply BrowEntry_bridge__inner_j_entail.
    + lia.
    + rewrite PreH44. pose proof (DPA_entry_bound__inner_j_entail m n (i-1) j ltac:(lia)). lia.
    + rewrite PreH45.
    pose proof (DPQ_entry_bound__inner_j_entail m n (i - 1) (i - j - j - 1) ltac:(lia)).
    rewrite (PreH43 (i - j - (i - j + j + 2) ÷ 2) ltac:(lia)).
    pose proof (Pow2Mod_nonneg__inner_j_entail (i - j - (i - j + j + 2) ÷ 2) m ltac:(lia)).
    pose proof (rem_nonneg__inner_j_entail
                  (Z.rem 1 m + Pow2Mod (i - j - (i - j + j + 2) ÷ 2) m
                   - Z.rem 1 m + m) m ltac:(lia) ltac:(lia)).
    lia.
    + apply (Wfun_case1__inner_j_entail lQ lpow2 m n i j); try lia; try assumption.
  - rewrite Znth_replace_Znth_Diff by lia. apply PreH47. lia.
Qed.

Lemma proof_of_solver_entail_wit_11_1_split_goal_2 : solver_entail_wit_11_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply blocked_step_eq__inner_j_entail with (lQ := lQ); try lia; try assumption.
  - rewrite PreH45.
    pose proof (DPQ_entry_bound__inner_j_entail m n (i - 1) (i - j - j - 1) ltac:(lia)).
    rewrite (PreH43 (i - j - (i - j + j + 2) ÷ 2) ltac:(lia)).
    pose proof (Pow2Mod_nonneg__inner_j_entail (i - j - (i - j + j + 2) ÷ 2) m ltac:(lia)).
    pose proof (rem_nonneg__inner_j_entail
                  (Z.rem 1 m + Pow2Mod (i - j - (i - j + j + 2) ÷ 2) m
                   - Z.rem 1 m + m) m ltac:(lia) ltac:(lia)).
    lia.
  - apply (Wfun_case1__inner_j_entail lQ lpow2 m n i j); try lia; try assumption.
Qed.

Lemma proof_of_solver_entail_wit_11_1_split_goal_3 : solver_entail_wit_11_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_replace_Znth__inner_j_entail. lia.
Qed.

Lemma proof_of_solver_entail_wit_11_1_split_goal_4 : solver_entail_wit_11_1_split_goal_4.
Proof. LLM_pre_process ltac:(lia || int_auto). Qed.

Lemma proof_of_solver_entail_wit_11_1_split_goal_5 : solver_entail_wit_11_1_split_goal_5.
Proof. LLM_pre_process ltac:(lia || int_auto). Qed.

Lemma proof_of_solver_entail_wit_11_1_split_goal_6 : solver_entail_wit_11_1_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply rem_lt__inner_j_entail. lia.
Qed.

Lemma proof_of_solver_entail_wit_11_1_split_goal_7 : solver_entail_wit_11_1_split_goal_7.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply blocked_step_nonneg__inner_j_entail; try lia.
  - rewrite PreH44.
    pose proof (DPA_entry_bound__inner_j_entail m n (i - 1) j ltac:(lia)). lia.
  - rewrite PreH45.
    pose proof (DPQ_entry_bound__inner_j_entail m n (i - 1) (i - j - j - 1) ltac:(lia)).
    rewrite (PreH43 (i - j - (i - j + j + 2) ÷ 2) ltac:(lia)).
    pose proof (Pow2Mod_nonneg__inner_j_entail (i - j - (i - j + j + 2) ÷ 2) m ltac:(lia)).
    pose proof (rem_nonneg__inner_j_entail
                  (Z.rem 1 m + Pow2Mod (i - j - (i - j + j + 2) ÷ 2) m
                   - Z.rem 1 m + m) m ltac:(lia) ltac:(lia)).
    lia.
Qed.











Lemma proof_of_solver_entail_wit_11_1 : solver_entail_wit_11_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_11_1_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_11_1_split_goal_2.
  - Goal_apply proof_of_solver_entail_wit_11_1_split_goal_3.
  - Goal_apply proof_of_solver_entail_wit_11_1_split_goal_4.
  - Goal_apply proof_of_solver_entail_wit_11_1_split_goal_5.
  - Goal_apply proof_of_solver_entail_wit_11_1_split_goal_6.
  - Goal_apply proof_of_solver_entail_wit_11_1_split_goal_7.
Qed.

Lemma proof_of_solver_entail_wit_11_2_split_goal_1 : solver_entail_wit_11_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct (Z.eq_dec jj j) as [Heq|Hneq].
  - subst jj. rewrite Znth_replace_Znth_Same by lia.
    unfold RowBrow. rewrite <- PreH40, <- PreH41.
    apply BrowEntry_bridge__inner_j_entail.
    + lia.
    + rewrite PreH40. pose proof (DPA_entry_bound__inner_j_entail m n (i-1) j ltac:(lia)). lia.
    + rewrite PreH41.
    pose proof (DPQ_entry_bound__inner_j_entail m n (i - 1) (i - j - j - 1) ltac:(lia)).
    pose proof (rem_nonneg__inner_j_entail 1 m ltac:(lia) ltac:(lia)).
    lia.
    + apply (Wfun_case2__inner_j_entail lQ m i j); try lia.
  - rewrite Znth_replace_Znth_Diff by lia. apply PreH43. lia.
Qed.

Lemma proof_of_solver_entail_wit_11_2_split_goal_2 : solver_entail_wit_11_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply blocked_step_eq__inner_j_entail with (lQ := lQ); try lia; try assumption.
  - rewrite PreH41.
    pose proof (DPQ_entry_bound__inner_j_entail m n (i - 1) (i - j - j - 1) ltac:(lia)).
    pose proof (rem_nonneg__inner_j_entail 1 m ltac:(lia) ltac:(lia)).
    lia.
  - apply (Wfun_case2__inner_j_entail lQ m i j); try lia.
Qed.

Lemma proof_of_solver_entail_wit_11_2_split_goal_3 : solver_entail_wit_11_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_replace_Znth__inner_j_entail. lia.
Qed.

Lemma proof_of_solver_entail_wit_11_2_split_goal_4 : solver_entail_wit_11_2_split_goal_4.
Proof. LLM_pre_process ltac:(lia || int_auto). Qed.

Lemma proof_of_solver_entail_wit_11_2_split_goal_5 : solver_entail_wit_11_2_split_goal_5.
Proof. LLM_pre_process ltac:(lia || int_auto). Qed.

Lemma proof_of_solver_entail_wit_11_2_split_goal_6 : solver_entail_wit_11_2_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply rem_lt__inner_j_entail. lia.
Qed.

Lemma proof_of_solver_entail_wit_11_2_split_goal_7 : solver_entail_wit_11_2_split_goal_7.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply blocked_step_nonneg__inner_j_entail; try lia.
  - rewrite PreH40.
    pose proof (DPA_entry_bound__inner_j_entail m n (i - 1) j ltac:(lia)). lia.
  - rewrite PreH41.
    pose proof (DPQ_entry_bound__inner_j_entail m n (i - 1) (i - j - j - 1) ltac:(lia)).
    pose proof (rem_nonneg__inner_j_entail 1 m ltac:(lia) ltac:(lia)).
    lia.
Qed.











Lemma proof_of_solver_entail_wit_11_2 : solver_entail_wit_11_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_11_2_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_11_2_split_goal_2.
  - Goal_apply proof_of_solver_entail_wit_11_2_split_goal_3.
  - Goal_apply proof_of_solver_entail_wit_11_2_split_goal_4.
  - Goal_apply proof_of_solver_entail_wit_11_2_split_goal_5.
  - Goal_apply proof_of_solver_entail_wit_11_2_split_goal_6.
  - Goal_apply proof_of_solver_entail_wit_11_2_split_goal_7.
Qed.

Lemma proof_of_solver_entail_wit_11_3_split_goal_1 : solver_entail_wit_11_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct (Z.eq_dec jj j) as [Heq|Hneq].
  - subst jj. rewrite Znth_replace_Znth_Same by lia.
    unfold RowBrow. rewrite <- PreH38, <- PreH39.
    apply BrowEntry_bridge__inner_j_entail.
    + lia.
    + rewrite PreH38. pose proof (DPA_entry_bound__inner_j_entail m n (i-1) j ltac:(lia)). lia.
    + rewrite (PreH37 (i - j - (i - j + j + 2) ÷ 2) ltac:(lia)).
    pose proof (Pow2Mod_nonneg__inner_j_entail (i - j - (i - j + j + 2) ÷ 2) m ltac:(lia)).
    lia.
    + apply (Wfun_case3__inner_j_entail lQ lpow2 m n i j); try lia; try assumption.
  - rewrite Znth_replace_Znth_Diff by lia. apply PreH41. lia.
Qed.

Lemma proof_of_solver_entail_wit_11_3_split_goal_2 : solver_entail_wit_11_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply blocked_step_eq__inner_j_entail with (lQ := lQ); try lia; try assumption.
  - rewrite (PreH37 (i - j - (i - j + j + 2) ÷ 2) ltac:(lia)).
    pose proof (Pow2Mod_nonneg__inner_j_entail (i - j - (i - j + j + 2) ÷ 2) m ltac:(lia)).
    lia.
  - apply (Wfun_case3__inner_j_entail lQ lpow2 m n i j); try lia; try assumption.
Qed.

Lemma proof_of_solver_entail_wit_11_3_split_goal_3 : solver_entail_wit_11_3_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_replace_Znth__inner_j_entail. lia.
Qed.

Lemma proof_of_solver_entail_wit_11_3_split_goal_4 : solver_entail_wit_11_3_split_goal_4.
Proof. LLM_pre_process ltac:(lia || int_auto). Qed.

Lemma proof_of_solver_entail_wit_11_3_split_goal_5 : solver_entail_wit_11_3_split_goal_5.
Proof. LLM_pre_process ltac:(lia || int_auto). Qed.

Lemma proof_of_solver_entail_wit_11_3_split_goal_6 : solver_entail_wit_11_3_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply rem_lt__inner_j_entail. lia.
Qed.

Lemma proof_of_solver_entail_wit_11_3_split_goal_7 : solver_entail_wit_11_3_split_goal_7.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply blocked_step_nonneg__inner_j_entail; try lia.
  - rewrite PreH38.
    pose proof (DPA_entry_bound__inner_j_entail m n (i - 1) j ltac:(lia)). lia.
  - rewrite (PreH37 (i - j - (i - j + j + 2) ÷ 2) ltac:(lia)).
    pose proof (Pow2Mod_nonneg__inner_j_entail (i - j - (i - j + j + 2) ÷ 2) m ltac:(lia)).
    lia.
Qed.











Lemma proof_of_solver_entail_wit_11_3 : solver_entail_wit_11_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_11_3_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_11_3_split_goal_2.
  - Goal_apply proof_of_solver_entail_wit_11_3_split_goal_3.
  - Goal_apply proof_of_solver_entail_wit_11_3_split_goal_4.
  - Goal_apply proof_of_solver_entail_wit_11_3_split_goal_5.
  - Goal_apply proof_of_solver_entail_wit_11_3_split_goal_6.
  - Goal_apply proof_of_solver_entail_wit_11_3_split_goal_7.
Qed.

Lemma proof_of_solver_entail_wit_11_4_split_goal_1 : solver_entail_wit_11_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct (Z.eq_dec jj j) as [Heq|Hneq].
  - subst jj. rewrite Znth_replace_Znth_Same by lia.
    unfold RowBrow. rewrite <- PreH20, <- PreH21.
    apply BrowEntry_bridge__inner_j_entail.
    + lia.
    + rewrite PreH20. pose proof (DPA_entry_bound__inner_j_entail m n (i-1) j ltac:(lia)). lia.
    + lia.
    + apply (Wfun_case4__inner_j_entail lQ m i j); try lia.
  - rewrite Znth_replace_Znth_Diff by lia. apply PreH23. lia.
Qed.

Lemma proof_of_solver_entail_wit_11_4_split_goal_2 : solver_entail_wit_11_4_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply blocked_step_eq__inner_j_entail with (lQ := lQ); try lia; try assumption.
  apply (Wfun_case4__inner_j_entail lQ m i j); try lia.
Qed.

Lemma proof_of_solver_entail_wit_11_4_split_goal_3 : solver_entail_wit_11_4_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_replace_Znth__inner_j_entail. lia.
Qed.

Lemma proof_of_solver_entail_wit_11_4_split_goal_4 : solver_entail_wit_11_4_split_goal_4.
Proof. LLM_pre_process ltac:(lia || int_auto). Qed.

Lemma proof_of_solver_entail_wit_11_4_split_goal_5 : solver_entail_wit_11_4_split_goal_5.
Proof. LLM_pre_process ltac:(lia || int_auto). Qed.

Lemma proof_of_solver_entail_wit_11_4_split_goal_6 : solver_entail_wit_11_4_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply rem_lt__inner_j_entail. lia.
Qed.

Lemma proof_of_solver_entail_wit_11_4_split_goal_7 : solver_entail_wit_11_4_split_goal_7.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply blocked_step_nonneg__inner_j_entail; try lia.
  rewrite PreH20.
  pose proof (DPA_entry_bound__inner_j_entail m n (i - 1) j ltac:(lia)). lia.
Qed.











Lemma proof_of_solver_entail_wit_11_4 : solver_entail_wit_11_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_11_4_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_11_4_split_goal_2.
  - Goal_apply proof_of_solver_entail_wit_11_4_split_goal_3.
  - Goal_apply proof_of_solver_entail_wit_11_4_split_goal_4.
  - Goal_apply proof_of_solver_entail_wit_11_4_split_goal_5.
  - Goal_apply proof_of_solver_entail_wit_11_4_split_goal_6.
  - Goal_apply proof_of_solver_entail_wit_11_4_split_goal_7.
Qed.

Lemma proof_of_solver_entail_wit_12_split_goal_1 : solver_entail_wit_12_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hj : j = i) by lia.
  rewrite Hj in PreH21.
  apply PreH21. lia.
Qed.

Lemma proof_of_solver_entail_wit_12_split_goal_2 : solver_entail_wit_12_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hj : j = i) by lia.
  rewrite Hj in PreH20.
  exact PreH20.
Qed.

Lemma proof_of_solver_entail_wit_12_split_goal_3 : solver_entail_wit_12_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_solver_entail_wit_12_split_goal_4 : solver_entail_wit_12_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply DPA_length__row_value. lia.
Qed.

Lemma proof_of_solver_entail_wit_12_split_goal_5 : solver_entail_wit_12_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hj : j = i) by lia.
  rewrite Hj in PreH20.
  unfold RowBlocked in PreH20.
  rewrite (DPA_step__row_value m n i ltac:(lia)).
  rewrite PreH18.
  f_equal.
  rewrite (PreH17 (i - 1) ltac:(lia)).
  unfold ARowVal.
  rewrite <- PreH20.
  apply rem_mod_shift__row_value; [lia |].
  unfold Pow2Mod.
  pose proof (Z.mod_pos_bound (2 ^ (i - 1)) m ltac:(lia)).
  lia.
Qed.











Lemma proof_of_solver_entail_wit_12 : solver_entail_wit_12.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_12_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_12_split_goal_2.
  - Goal_apply proof_of_solver_entail_wit_12_split_goal_3.
  - Goal_apply proof_of_solver_entail_wit_12_split_goal_4.
  - Goal_apply proof_of_solver_entail_wit_12_split_goal_5.
Qed.

Lemma proof_of_solver_entail_wit_13_split_goal_1 : solver_entail_wit_13_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_solver_entail_wit_13_split_goal_2 : solver_entail_wit_13_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_solver_entail_wit_13_split_goal_3 : solver_entail_wit_13_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_solver_entail_wit_13_split_goal_4 : solver_entail_wit_13_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.











Lemma proof_of_solver_entail_wit_13 : solver_entail_wit_13.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_13_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_13_split_goal_2.
  - Goal_apply proof_of_solver_entail_wit_13_split_goal_3.
  - Goal_apply proof_of_solver_entail_wit_13_split_goal_4.
Qed.

Lemma proof_of_solver_entail_wit_14_1_split_goal_1 : solver_entail_wit_14_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct (Z.eq_dec qq q) as [Heq|Hneq].
  - subst qq. rewrite Znth_replace_Znth_Same by lia.
    unfold RowP.
  rewrite PreH24, PreH1.
  reflexivity.
  - rewrite Znth_replace_Znth_Diff by lia. apply PreH26. lia.
Qed.

Lemma proof_of_solver_entail_wit_14_1_split_goal_2 : solver_entail_wit_14_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite PreH24, PreH1.
  reflexivity.
Qed.

Lemma proof_of_solver_entail_wit_14_1_split_goal_3 : solver_entail_wit_14_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_replace_Znth__prefix_sum_entail.
  exact PreH19.
Qed.

Lemma proof_of_solver_entail_wit_14_1_split_goal_4 : solver_entail_wit_14_1_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_solver_entail_wit_14_1_split_goal_5 : solver_entail_wit_14_1_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_solver_entail_wit_14_1_split_goal_6 : solver_entail_wit_14_1_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zrem_mod_nonneg__prefix_sum_entail by lia.
  pose proof (Z.mod_pos_bound (run + 0) m ltac:(lia)).
  lia.
Qed.

Lemma proof_of_solver_entail_wit_14_1_split_goal_7 : solver_entail_wit_14_1_split_goal_7.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zrem_mod_nonneg__prefix_sum_entail by lia.
  pose proof (Z.mod_pos_bound (run + 0) m ltac:(lia)).
  lia.
Qed.











Lemma proof_of_solver_entail_wit_14_1 : solver_entail_wit_14_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_14_1_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_14_1_split_goal_2.
  - Goal_apply proof_of_solver_entail_wit_14_1_split_goal_3.
  - Goal_apply proof_of_solver_entail_wit_14_1_split_goal_4.
  - Goal_apply proof_of_solver_entail_wit_14_1_split_goal_5.
  - Goal_apply proof_of_solver_entail_wit_14_1_split_goal_6.
  - Goal_apply proof_of_solver_entail_wit_14_1_split_goal_7.
Qed.

Lemma proof_of_solver_entail_wit_14_2_split_goal_1 : solver_entail_wit_14_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct (Z.eq_dec qq q) as [Heq|Hneq].
  - subst qq. rewrite Znth_replace_Znth_Same by lia.
    change (RowP m n i q) with (RowRun m n i (q+1)).
  pose proof (PreH26 q ltac:(lia)) as HB.
  pose proof (RowBrow_bound__prefix_sum_entail m n i q ltac:(lia)) as HBb.
  rewrite Zrem_mod_nonneg__prefix_sum_entail by lia.
  rewrite HB.
  rewrite RowRun_step__prefix_sum_entail by lia.
  rewrite <- PreH25.
  unfold RowC, RowBrow.
  rewrite (proj2 (Z.eqb_neq q 0)) by lia.
  rewrite (proj2 (Z.ltb_lt q i)) by lia.
  reflexivity.
  - rewrite Znth_replace_Znth_Diff by lia. apply PreH27. lia.
Qed.

Lemma proof_of_solver_entail_wit_14_2_split_goal_2 : solver_entail_wit_14_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH26 q ltac:(lia)) as HB.
  pose proof (RowBrow_bound__prefix_sum_entail m n i q ltac:(lia)) as HBb.
  rewrite Zrem_mod_nonneg__prefix_sum_entail by lia.
  rewrite HB.
  rewrite RowRun_step__prefix_sum_entail by lia.
  rewrite <- PreH25.
  unfold RowC, RowBrow.
  rewrite (proj2 (Z.eqb_neq q 0)) by lia.
  rewrite (proj2 (Z.ltb_lt q i)) by lia.
  reflexivity.
Qed.

Lemma proof_of_solver_entail_wit_14_2_split_goal_3 : solver_entail_wit_14_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_replace_Znth__prefix_sum_entail.
  exact PreH20.
Qed.

Lemma proof_of_solver_entail_wit_14_2_split_goal_4 : solver_entail_wit_14_2_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_solver_entail_wit_14_2_split_goal_5 : solver_entail_wit_14_2_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_solver_entail_wit_14_2_split_goal_6 : solver_entail_wit_14_2_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH26 q ltac:(lia)) as HB.
  pose proof (RowBrow_bound__prefix_sum_entail m n i q ltac:(lia)) as HBb.
  rewrite Zrem_mod_nonneg__prefix_sum_entail by lia.
  pose proof (Z.mod_pos_bound (run + Znth q lBrow 0) m ltac:(lia)).
  lia.
Qed.

Lemma proof_of_solver_entail_wit_14_2_split_goal_7 : solver_entail_wit_14_2_split_goal_7.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH26 q ltac:(lia)) as HB.
  pose proof (RowBrow_bound__prefix_sum_entail m n i q ltac:(lia)) as HBb.
  rewrite Zrem_mod_nonneg__prefix_sum_entail by lia.
  pose proof (Z.mod_pos_bound (run + Znth q lBrow 0) m ltac:(lia)).
  lia.
Qed.











Lemma proof_of_solver_entail_wit_14_2 : solver_entail_wit_14_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_14_2_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_14_2_split_goal_2.
  - Goal_apply proof_of_solver_entail_wit_14_2_split_goal_3.
  - Goal_apply proof_of_solver_entail_wit_14_2_split_goal_4.
  - Goal_apply proof_of_solver_entail_wit_14_2_split_goal_5.
  - Goal_apply proof_of_solver_entail_wit_14_2_split_goal_6.
  - Goal_apply proof_of_solver_entail_wit_14_2_split_goal_7.
Qed.

Lemma proof_of_solver_entail_wit_14_3_split_goal_1 : solver_entail_wit_14_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct (Z.eq_dec qq q) as [Heq|Hneq].
  - subst qq. rewrite Znth_replace_Znth_Same by lia.
    change (RowP m n i q) with (RowRun m n i (q+1)).
  rewrite PreH22.
  rewrite (DPA_step_Znth__prefix_sum_entail m n i ltac:(lia) ltac:(lia) ltac:(lia)).
  pose proof (ARowVal_bound__prefix_sum_entail (DPA m n (i - 1))
                (DPQ m n (i - 1)) i m ltac:(lia)) as HA.
  rewrite Zrem_mod_nonneg__prefix_sum_entail by lia.
  rewrite RowRun_step__prefix_sum_entail by lia.
  rewrite <- PreH25.
  unfold RowC.
  rewrite (proj2 (Z.eqb_neq q 0)) by lia.
  rewrite (proj2 (Z.ltb_ge q i)) by lia.
  reflexivity.
  - rewrite Znth_replace_Znth_Diff by lia. apply PreH27. lia.
Qed.

Lemma proof_of_solver_entail_wit_14_3_split_goal_2 : solver_entail_wit_14_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite PreH22.
  rewrite (DPA_step_Znth__prefix_sum_entail m n i ltac:(lia) ltac:(lia) ltac:(lia)).
  pose proof (ARowVal_bound__prefix_sum_entail (DPA m n (i - 1))
                (DPQ m n (i - 1)) i m ltac:(lia)) as HA.
  rewrite Zrem_mod_nonneg__prefix_sum_entail by lia.
  rewrite RowRun_step__prefix_sum_entail by lia.
  rewrite <- PreH25.
  unfold RowC.
  rewrite (proj2 (Z.eqb_neq q 0)) by lia.
  rewrite (proj2 (Z.ltb_ge q i)) by lia.
  reflexivity.
Qed.

Lemma proof_of_solver_entail_wit_14_3_split_goal_3 : solver_entail_wit_14_3_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_replace_Znth__prefix_sum_entail.
  exact PreH20.
Qed.

Lemma proof_of_solver_entail_wit_14_3_split_goal_4 : solver_entail_wit_14_3_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_solver_entail_wit_14_3_split_goal_5 : solver_entail_wit_14_3_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_solver_entail_wit_14_3_split_goal_6 : solver_entail_wit_14_3_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite PreH22.
  rewrite (DPA_step_Znth__prefix_sum_entail m n i ltac:(lia) ltac:(lia) ltac:(lia)).
  pose proof (ARowVal_bound__prefix_sum_entail (DPA m n (i - 1))
                (DPQ m n (i - 1)) i m ltac:(lia)) as HA.
  rewrite Zrem_mod_nonneg__prefix_sum_entail by lia.
  pose proof (Z.mod_pos_bound
                (run + ARowVal (DPA m n (i - 1)) (DPQ m n (i - 1)) i m)
                m ltac:(lia)).
  lia.
Qed.

Lemma proof_of_solver_entail_wit_14_3_split_goal_7 : solver_entail_wit_14_3_split_goal_7.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite PreH22.
  rewrite (DPA_step_Znth__prefix_sum_entail m n i ltac:(lia) ltac:(lia) ltac:(lia)).
  pose proof (ARowVal_bound__prefix_sum_entail (DPA m n (i - 1))
                (DPQ m n (i - 1)) i m ltac:(lia)) as HA.
  rewrite Zrem_mod_nonneg__prefix_sum_entail by lia.
  pose proof (Z.mod_pos_bound
                (run + ARowVal (DPA m n (i - 1)) (DPQ m n (i - 1)) i m)
                m ltac:(lia)).
  lia.
Qed.











Lemma proof_of_solver_entail_wit_14_3 : solver_entail_wit_14_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_14_3_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_14_3_split_goal_2.
  - Goal_apply proof_of_solver_entail_wit_14_3_split_goal_3.
  - Goal_apply proof_of_solver_entail_wit_14_3_split_goal_4.
  - Goal_apply proof_of_solver_entail_wit_14_3_split_goal_5.
  - Goal_apply proof_of_solver_entail_wit_14_3_split_goal_6.
  - Goal_apply proof_of_solver_entail_wit_14_3_split_goal_7.
Qed.

Lemma proof_of_solver_entail_wit_15_split_goal_1 : solver_entail_wit_15_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply PreH25. lia.
Qed.

Lemma proof_of_solver_entail_wit_15_split_goal_2 : solver_entail_wit_15_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace (i + 1) with q by lia.
  exact PreH23.
Qed.

Lemma proof_of_solver_entail_wit_15_split_goal_3 : solver_entail_wit_15_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite QPartial_zero__prefix_sum_entail.
  rewrite <- PreH21.
  exact PreH16.
Qed.

Lemma proof_of_solver_entail_wit_15_split_goal_4 : solver_entail_wit_15_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_solver_entail_wit_15_split_goal_5 : solver_entail_wit_15_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.











Lemma proof_of_solver_entail_wit_15 : solver_entail_wit_15.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_15_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_15_split_goal_2.
  - Goal_apply proof_of_solver_entail_wit_15_split_goal_3.
  - Goal_apply proof_of_solver_entail_wit_15_split_goal_4.
  - Goal_apply proof_of_solver_entail_wit_15_split_goal_5.
Qed.

Lemma proof_of_solver_entail_wit_16_split_goal_1 : solver_entail_wit_16_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply DPQ_length__q_update; lia.
Qed.

Lemma proof_of_solver_entail_wit_16_split_goal_2 : solver_entail_wit_16_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_solver_entail_wit_16_split_goal_3 : solver_entail_wit_16_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite PreH21.
  replace t with i by lia.
  apply QPartial_full__q_update; lia.
Qed.







Lemma proof_of_solver_entail_wit_16 : solver_entail_wit_16.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_16_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_16_split_goal_2.
  - Goal_apply proof_of_solver_entail_wit_16_split_goal_3.
Qed.

Lemma proof_of_solver_entail_wit_17_split_goal_1 : solver_entail_wit_17_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (QPartial_length_bound__q_update m n i (t + 1) ltac:(lia) ltac:(lia)) as [HL _].
  exact HL.
Qed.

Lemma proof_of_solver_entail_wit_17_split_goal_2 : solver_entail_wit_17_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_solver_entail_wit_17_split_goal_3 : solver_entail_wit_17_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite (QAfterNat_step__q_update m n i t ltac:(lia)).
  assert (Hle : Z.leb (i + t) (2 * n) = true) by (apply Z.leb_le; lia).
  rewrite Hle.
  rewrite PreH22.
  rewrite (PreH25 t ltac:(lia)).
  unfold RowP.
  f_equal.
  apply Z.rem_mod_nonneg.
  - pose proof (QPartial_entry_bound__q_update m n i t (i + t) ltac:(lia) ltac:(lia)) as HQ.
    pose proof (PEntry_bound__q_update (DPA m n (i - 1)) (DPQ m n (i - 1)) i m t ltac:(lia)) as HP.
    lia.
  - lia.
Qed.

Lemma proof_of_solver_entail_wit_17 : solver_entail_wit_17.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_17_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_17_split_goal_2.
  - Goal_apply proof_of_solver_entail_wit_17_split_goal_3.
Qed.

Lemma proof_of_solver_entail_wit_18_split_goal_1 : solver_entail_wit_18_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply DPQ_length__q_update; lia.
Qed.

Lemma proof_of_solver_entail_wit_18_split_goal_2 : solver_entail_wit_18_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply DPA_length__row_value; lia.
Qed.

Lemma proof_of_solver_entail_wit_18_split_goal_3 : solver_entail_wit_18_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace (i + 1 - 1) with i by lia.
  exact PreH17.
Qed.

Lemma proof_of_solver_entail_wit_18_split_goal_4 : solver_entail_wit_18_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace (i + 1 - 1) with i by lia.
  exact PreH18.
Qed.









Lemma proof_of_solver_entail_wit_18 : solver_entail_wit_18.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_18_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_18_split_goal_2.
  - Goal_apply proof_of_solver_entail_wit_18_split_goal_3.
  - Goal_apply proof_of_solver_entail_wit_18_split_goal_4.
Qed.

Lemma proof_of_solver_entail_wit_19 : solver_entail_wit_19.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hi : i = n + 1) by lia.
  subst i.
  replace (n + 1 - 1) with n in PreH14 by lia.
  Exists lA lQ lpow2 lBrow lP (SomeList lA) (SomeList lQ) (SomeListUndefTail lpow2) (SomeList lBrow) (SomeList lP).
  assert (HcA : Zlength (SomeList lA) = n + 2)
    by (unfold SomeList; rewrite Zlength_map_L2; lia).
  assert (HcQ : Zlength (SomeList lQ) = 2 * n + 4)
    by (unfold SomeList; rewrite Zlength_map_L2; lia).
  assert (HcB : Zlength (SomeList lBrow) = n + 2)
    by (unfold SomeList; rewrite Zlength_map_L2; lia).
  assert (HcP : Zlength (SomeList lP) = n + 2)
    by (unfold SomeList; rewrite Zlength_map_L2; lia).
  assert (Hcpow2 : Zlength (SomeListUndefTail lpow2) = n + 2)
    by (unfold SomeListUndefTail, SomeList;
        rewrite Zlength_app, Zlength_map_L2, Zlength_cons, Zlength_nil; lia).
  rewrite HcA, HcQ, HcB, HcP, Hcpow2.
  unfold SomeListUndefTail, SomeList.
  split_pure_spatial.
  - sep_apply_l_atomic (Int64Array.full_to_mixed_full A (n + 2) lA).
    sep_apply_l_atomic (Int64Array.full_to_mixed_full Q (2 * n + 4) lQ).
    sep_apply_l_atomic (Int64Array.full_to_mixed_full Brow (n + 2) lBrow).
    sep_apply_l_atomic (Int64Array.full_to_mixed_full P (n + 2) lP).
    sep_apply_l_atomic (Int64Array.full_to_mixed_full pow2 (n + 1) lpow2).
    sep_apply_l_atomic (Int64Array.undef_seg_to_mixed_seg pow2 (n + 1) (n + 2)).
    replace (Z.to_nat (n + 2 - (n + 1))) with 1%nat by lia.
    cbn [repeat].
    sep_apply_l_atomic
      (Int64Array.mixed_seg_to_mixed_full pow2 (n + 1) (n + 2) (@None Z :: nil)).
    sep_apply_l_atomic
      (Int64Array.mixed_full_merge_to_mixed_full pow2 (n + 1) (n + 2)
         (map Some lpow2) (@None Z :: nil)).
    + dump_pre_spatial. lia.
    + cancel (Int64Array.mixed_full A (n + 2) (map Some lA)).
      cancel (Int64Array.mixed_full Q (2 * n + 4) (map Some lQ)).
      cancel (Int64Array.mixed_full pow2 (n + 2) (map Some lpow2 +:: None)).
      cancel (Int64Array.mixed_full Brow (n + 2) (map Some lBrow)).
      cancel (Int64Array.mixed_full P (n + 2) (map Some lP)).
  - split_pures.
    all: dump_pre_spatial.
    all: try lia.
    all: try reflexivity.
    all: try exact PreH14.
    rewrite PreH14. apply DPA_spec; lia.
Qed.

