Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.stdlib.glibc Require Import two_way_rel_c_program two_way_rel_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
From SimpleC.EE.stdlib.glibc Require Import two_way_rel_lib.
From SimpleC.EE.stdlib.glibc Require Import two_way_critical_factorization_theorem.
From SimpleC.EE.stdlib.glibc Require Import two_way_match.
From SimpleC.EE.stdlib.glibc Require Import two_way_match_long_needle.
From SimpleC.EE.stdlib.glibc Require Import two_way_match_generic.
Local Open Scope monad.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap relations.
From FP Require Import PartialOrder_Setoid BourbakiWitt.
Local Open Scope sac.



Lemma proof_of_critical_factorization_entail_wit_1_split_goal_1 : critical_factorization_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
Qed.

Lemma proof_of_critical_factorization_entail_wit_1 : critical_factorization_entail_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_critical_factorization_entail_wit_1_split_goal_1.
Qed.

Lemma proof_of_critical_factorization_entail_wit_2_1 : critical_factorization_entail_wit_2_1.
Proof.
  LLM_pre_process ltac:(lia).
  prop_apply_p (UCharArray.full_Zlength needle needle_len needle0). Intros_p Hn.
  sep_apply_l_atomic (store_uchar_undef_store_uchar (&("a")) (Znth (j + k) needle0 0)).
  sep_apply_l_atomic (store_uchar_undef_store_uchar (&("b")) (Znth (max_suffix + k) needle0 0)).
  split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto; try lia].
  unfold first_loop_bind in *.
  unfold maxsuf_fwd_from_state in *.
  unfold maxsuf_cal in *.
  unfold_loop in PreH3.
  prog_nf in PreH3.
  unfold maxsuf_cal_body in PreH3 at 1.
  safe_choice_r PreH3; try lia.
  destruct (Z.compare (Znth (j + k) needle0 0) (Znth (max_suffix + k) needle0 0)) eqn:Hcmp.
  + apply Z.compare_eq in Hcmp. lia.
  + unfold continue in PreH3. prog_nf in PreH3. exact PreH3.
  + rewrite Z.compare_gt_iff in Hcmp. lia.
Qed.

Lemma proof_of_critical_factorization_entail_wit_2_2 : critical_factorization_entail_wit_2_2.
Proof.
  LLM_pre_process ltac:(lia).
  prop_apply_p (UCharArray.full_Zlength needle needle_len needle0). Intros_p Hn.
  sep_apply_l_atomic (store_uchar_undef_store_uchar (&("a")) (Znth (j + k) needle0 0)).
  sep_apply_l_atomic (store_uchar_undef_store_uchar (&("b")) (Znth (max_suffix + k) needle0 0)).
  split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto; try lia].
  unfold first_loop_bind in *.
  unfold maxsuf_fwd_from_state in *.
  unfold maxsuf_cal in *.
  unfold_loop in PreH5.
  prog_nf in PreH5.
  unfold maxsuf_cal_body in PreH5 at 1.
  safe_choice_r PreH5; try lia.
  destruct (Z.compare (Znth (j + k) needle0 0) (Znth (max_suffix + k) needle0 0)) eqn:Hcmp.
  + safe_choice_r PreH5; try lia.
    unfold continue in PreH5. prog_nf in PreH5. exact PreH5.
  + rewrite Z.compare_lt_iff in Hcmp. lia.
  + rewrite Z.compare_gt_iff in Hcmp. lia.
Qed.

Lemma proof_of_critical_factorization_entail_wit_2_3 : critical_factorization_entail_wit_2_3.
Proof.
  LLM_pre_process ltac:(lia).
  prop_apply_p (UCharArray.full_Zlength needle needle_len needle0). Intros_p Hn.
  sep_apply_l_atomic (store_uchar_undef_store_uchar (&("a")) (Znth (j + k) needle0 0)).
  sep_apply_l_atomic (store_uchar_undef_store_uchar (&("b")) (Znth (max_suffix + k) needle0 0)).
  split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto; try lia].
  unfold first_loop_bind in *.
  unfold maxsuf_fwd_from_state in *.
  unfold maxsuf_cal in *.
  unfold_loop in PreH5.
  prog_nf in PreH5.
  unfold maxsuf_cal_body in PreH5 at 1.
  safe_choice_r PreH5; try lia.
  destruct (Z.compare (Znth (j + k) needle0 0) (Znth (max_suffix + k) needle0 0)) eqn:Hcmp.
  + safe_choice_l PreH5; try lia.
    unfold continue in PreH5. prog_nf in PreH5. exact PreH5.
  + rewrite Z.compare_lt_iff in Hcmp. lia.
  + rewrite Z.compare_gt_iff in Hcmp. lia.
Qed.

Lemma proof_of_critical_factorization_entail_wit_2_4 : critical_factorization_entail_wit_2_4.
Proof.
  LLM_pre_process ltac:(lia).
  prop_apply_p (UCharArray.full_Zlength needle needle_len needle0). Intros_p Hn.
  sep_apply_l_atomic (store_uchar_undef_store_uchar (&("a")) (Znth (j + k) needle0 0)).
  sep_apply_l_atomic (store_uchar_undef_store_uchar (&("b")) (Znth (max_suffix + k) needle0 0)).
  split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto; try lia].
  unfold first_loop_bind in *.
  unfold maxsuf_fwd_from_state in *.
  unfold maxsuf_cal in *.
  unfold_loop in PreH4.
  prog_nf in PreH4.
  unfold maxsuf_cal_body in PreH4 at 1.
  safe_choice_r PreH4; try lia.
  destruct (Z.compare (Znth (j + k) needle0 0) (Znth (max_suffix + k) needle0 0)) eqn:Hcmp.
  + apply Z.compare_eq in Hcmp. lia.
  + rewrite Z.compare_lt_iff in Hcmp. lia.
  + unfold continue in PreH4. prog_nf in PreH4. exact PreH4.
Qed.

Lemma proof_of_critical_factorization_entail_wit_3 : critical_factorization_entail_wit_3.
Proof.
  LLM_pre_process ltac:(lia).
  prop_apply_p (UCharArray.full_Zlength needle needle_len needle0). Intros_p Hn.
  Exists p.
  split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto; try lia].
  unfold first_loop_bind in PreH2.
  unfold maxsuf_fwd_from_state in PreH2.
  unfold maxsuf_rev_from in PreH2.
  unfold maxsuf_rev in PreH2.
  unfold second_loop_bind.
  unfold maxsuf_rev_from_state.
  unfold maxsuf_cal in PreH2 at 1.
  unfold_loop in PreH2.
  unfold maxsuf_cal_body in PreH2 at 1.
  safe_choice_l PreH2; try lia.
  unfold break in PreH2. prog_nf in PreH2. exact PreH2.
Qed.

Lemma proof_of_critical_factorization_entail_wit_4_1 : critical_factorization_entail_wit_4_1.
Proof.
  LLM_pre_process ltac:(lia).
  prop_apply_p (UCharArray.full_Zlength needle needle_len needle0). Intros_p Hn.
  Exists mp.
  sep_apply_l_atomic (store_uchar_undef_store_uchar (&("a")) (Znth (j + k) needle0 0)).
  sep_apply_l_atomic (store_uchar_undef_store_uchar (&("b")) (Znth (max_suffix_rev + k) needle0 0)).
  split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto; try lia].
  unfold second_loop_bind in *.
  unfold maxsuf_rev_from_state in *.
  unfold maxsuf_cal in *.
  unfold_loop in PreH3.
  prog_nf in PreH3.
  unfold maxsuf_cal_body in PreH3 at 1.
  safe_choice_r PreH3; try lia.
  destruct (Z.compare (Znth (max_suffix_rev + k) needle0 0) (Znth (j + k) needle0 0)) eqn:Hcmp.
  + apply Z.compare_eq in Hcmp. lia.
  + unfold continue in PreH3. prog_nf in PreH3. exact PreH3.
  + rewrite Z.compare_gt_iff in Hcmp. lia.
Qed.

Lemma proof_of_critical_factorization_entail_wit_4_2 : critical_factorization_entail_wit_4_2.
Proof.
  LLM_pre_process ltac:(lia).
  prop_apply_p (UCharArray.full_Zlength needle needle_len needle0). Intros_p Hn.
  Exists mp.
  sep_apply_l_atomic (store_uchar_undef_store_uchar (&("a")) (Znth (j + k) needle0 0)).
  sep_apply_l_atomic (store_uchar_undef_store_uchar (&("b")) (Znth (max_suffix_rev + k) needle0 0)).
  split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto; try lia].
  unfold second_loop_bind in *.
  unfold maxsuf_rev_from_state in *.
  unfold maxsuf_cal in *.
  unfold_loop in PreH5.
  prog_nf in PreH5.
  unfold maxsuf_cal_body in PreH5 at 1.
  safe_choice_r PreH5; try lia.
  destruct (Z.compare (Znth (max_suffix_rev + k) needle0 0) (Znth (j + k) needle0 0)) eqn:Hcmp.
  + safe_choice_r PreH5; try lia.
    unfold continue in PreH5. prog_nf in PreH5. exact PreH5.
  + rewrite Z.compare_lt_iff in Hcmp. lia.
  + rewrite Z.compare_gt_iff in Hcmp. lia.
Qed.

Lemma proof_of_critical_factorization_entail_wit_4_3 : critical_factorization_entail_wit_4_3.
Proof.
  LLM_pre_process ltac:(lia).
  prop_apply_p (UCharArray.full_Zlength needle needle_len needle0). Intros_p Hn.
  Exists mp.
  sep_apply_l_atomic (store_uchar_undef_store_uchar (&("a")) (Znth (j + k) needle0 0)).
  sep_apply_l_atomic (store_uchar_undef_store_uchar (&("b")) (Znth (max_suffix_rev + k) needle0 0)).
  split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto; try lia].
  unfold second_loop_bind in *.
  unfold maxsuf_rev_from_state in *.
  unfold maxsuf_cal in *.
  unfold_loop in PreH5.
  prog_nf in PreH5.
  unfold maxsuf_cal_body in PreH5 at 1.
  safe_choice_r PreH5; try lia.
  destruct (Z.compare (Znth (max_suffix_rev + k) needle0 0) (Znth (j + k) needle0 0)) eqn:Hcmp.
  + safe_choice_l PreH5; try lia.
    unfold continue in PreH5. prog_nf in PreH5. exact PreH5.
  + rewrite Z.compare_lt_iff in Hcmp. lia.
  + rewrite Z.compare_gt_iff in Hcmp. lia.
Qed.

Lemma proof_of_critical_factorization_entail_wit_4_4 : critical_factorization_entail_wit_4_4.
Proof.
  LLM_pre_process ltac:(lia).
  prop_apply_p (UCharArray.full_Zlength needle needle_len needle0). Intros_p Hn.
  Exists mp.
  sep_apply_l_atomic (store_uchar_undef_store_uchar (&("a")) (Znth (j + k) needle0 0)).
  sep_apply_l_atomic (store_uchar_undef_store_uchar (&("b")) (Znth (max_suffix_rev + k) needle0 0)).
  split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto; try lia].
  unfold second_loop_bind in *.
  unfold maxsuf_rev_from_state in *.
  unfold maxsuf_cal in *.
  unfold_loop in PreH4.
  prog_nf in PreH4.
  unfold maxsuf_cal_body in PreH4 at 1.
  safe_choice_r PreH4; try lia.
  destruct (Z.compare (Znth (max_suffix_rev + k) needle0 0) (Znth (j + k) needle0 0)) eqn:Hcmp.
  + apply Z.compare_eq in Hcmp. lia.
  + rewrite Z.compare_lt_iff in Hcmp. lia.
  + unfold continue in PreH4. prog_nf in PreH4. exact PreH4.
Qed.

Lemma proof_of_critical_factorization_return_wit_1 : critical_factorization_return_wit_1.
Proof.
  LLM_pre_process ltac:(lia).
  prop_apply_p (UCharArray.full_Zlength needle needle_len needle0). Intros_p Hn.
  Exists p.
  split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto; try lia].
  unfold second_loop_bind in PreH3.
  unfold maxsuf_choose_with_ms in PreH3.
  unfold maxsuf_rev_from_state in PreH3.
  unfold maxsuf_cal in PreH3.
  unfold_loop in PreH3.
  unfold maxsuf_cal_body in PreH3 at 1.
  safe_choice_l PreH3; try lia.
  unfold break in PreH3. prog_nf in PreH3.
  safe_choice_r PreH3; try lia.
  exact PreH3.
Qed.

Lemma proof_of_critical_factorization_return_wit_2 : critical_factorization_return_wit_2.
Proof.
  LLM_pre_process ltac:(lia).
  prop_apply_p (UCharArray.full_Zlength needle needle_len needle0). Intros_p Hn.
  Exists mp.
  split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto; try lia].
  unfold second_loop_bind in PreH3.
  unfold maxsuf_choose_with_ms in PreH3.
  unfold maxsuf_rev_from_state in PreH3.
  unfold maxsuf_cal in PreH3.
  unfold_loop in PreH3.
  unfold maxsuf_cal_body in PreH3 at 1.
  safe_choice_l PreH3; try lia.
  unfold break in PreH3. prog_nf in PreH3.
  safe_choice_l PreH3; try lia.
  exact PreH3.
Qed.

Lemma proof_of_two_way_short_needle_entail_wit_1_split_goal_1 : two_way_short_needle_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  unfold two_way_generic_after_factorization in PreH5.
  unfold applyf in PreH5. simpl in PreH5.
  unfold generic_match_phase in PreH5.
  safe_choice_l PreH5.
  - prog_nf in PreH5.
    exact PreH5.
  - unfold memcmp_result in PreH2.
    unfold memcmp_eq in PreH2.
    unfold repetitive_split.
    replace (0 + retval) with retval in PreH2 by lia.
    replace (mp + retval) with (retval + mp) in PreH2 by lia.
    apply PreH2 in PreH1. exact PreH1.
Qed.

Lemma proof_of_two_way_short_needle_entail_wit_1 : two_way_short_needle_entail_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_two_way_short_needle_entail_wit_1_split_goal_1.
Qed.

Lemma proof_of_two_way_short_needle_entail_wit_2_1 : two_way_short_needle_entail_wit_2_1.
Proof.
  LLM_pre_process ltac:(lia).
  prop_apply_p (UCharArray.full_Zlength needle needle_len needle0). Intros_p Hn.
  prop_apply_p (UCharArray.full_Zlength haystack haystack_len hay0). Intros_p Hh.
  split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto; try lia].
  unfold generic_match_periodic_from in PreH3 at 1.
  unfold_loop in PreH3.
  prog_nf in PreH3.
  unfold generic_match_periodic_loop_body in PreH3 at 1.
  safe_choice_r PreH3.
  unfold match_periodic_loop_body in PreH3 at 1.
  prog_nf in PreH3.
  safe_choice_l PreH3; try lia.
  unfold generic_match_periodic_from_right.
  rewrite Z.max_l in PreH3 by lia.
  unfold generic_match_periodic_from.
  eapply safeExec_proequiv; [| exact PreH3].
  apply common_step_equiv.
  intros [[pos' memory'] | res]; reflexivity.
Qed.

Lemma proof_of_two_way_short_needle_entail_wit_2_2 : two_way_short_needle_entail_wit_2_2.
Proof.
  LLM_pre_process ltac:(lia).
  prop_apply_p (UCharArray.full_Zlength needle needle_len needle0). Intros_p Hn.
  prop_apply_p (UCharArray.full_Zlength haystack haystack_len hay0). Intros_p Hh.
  split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto; try lia].
  unfold generic_match_periodic_from in PreH3 at 1.
  unfold_loop in PreH3.
  prog_nf in PreH3.
  unfold generic_match_periodic_loop_body in PreH3 at 1.
  safe_choice_r PreH3.
  unfold match_periodic_loop_body in PreH3 at 1.
  prog_nf in PreH3.
  safe_choice_l PreH3; try lia.
  unfold generic_match_periodic_from_right.
  rewrite Z.max_r in PreH3 by lia.
  unfold generic_match_periodic_from.
  eapply safeExec_proequiv; [| exact PreH3].
  apply common_step_equiv.
  intros [[pos' memory'] | res]; reflexivity.
Qed.

Lemma proof_of_two_way_short_needle_entail_wit_3 : two_way_short_needle_entail_wit_3.
Proof.
  LLM_pre_process ltac:(lia).
  prop_apply_p (UCharArray.full_Zlength haystack haystack_len hay0). Intros_p Hh.
  prop_apply_p (UCharArray.full_Zlength needle needle_len needle0). Intros_p Hn.
  replace (needle + i * sizeof(UCHAR) + 1 * sizeof(UCHAR)) with (needle + (i + 1) * sizeof(UCHAR)) by lia.
  replace (haystack + (i + j) * sizeof(UCHAR) + 1 * sizeof(UCHAR)) with (haystack + (i + 1 + j) * sizeof(UCHAR)) by lia.
  replace (i + j + 1) with (i + 1 + j) by lia.
  split_pure_spatial; [try cancel | split_pures; dump_pre_spatial; auto; try lia].
  match goal with Hex : safeExec _ (generic_match_periodic_from_right _ _ _ _ _ _ _) _ |- _ => rename Hex into Hexec end.
  unfold generic_match_periodic_from_right in Hexec at 1.
  prog_nf in Hexec.
  unfold match_periodic_from_right in Hexec at 1.
  unfold match_right in Hexec at 1.
  unfold_loop in Hexec.
  prog_nf in Hexec.
  unfold match_right_f in Hexec at 1.
  prog_nf in Hexec.
  safe_choice_l Hexec; try lia.
  - unfold continue in Hexec.
    prog_nf in Hexec.
    unfold generic_match_periodic_from_right.
    unfold match_periodic_from_right.
    unfold match_right.
    prog_nf.
    exact Hexec.
  - split; [lia|].
    unfold match_cond.
    replace (j + i) with (i + j) by lia.
    exact PreH1.
Qed.

Lemma proof_of_two_way_short_needle_entail_wit_4 : two_way_short_needle_entail_wit_4.
Proof.
  LLM_pre_process ltac:(lia).
  prop_apply_p (UCharArray.full_Zlength haystack haystack_len hay0). Intros_p Hh.
  prop_apply_p (UCharArray.full_Zlength needle needle_len needle0). Intros_p Hn.
  split_pure_spatial; [try cancel | split_pures; dump_pre_spatial; auto; try lia].
  match goal with Hex : safeExec _ (generic_match_periodic_from_right _ _ _ _ _ _ _) _ |- _ => rename Hex into Hexec end.
  unfold generic_match_periodic_from_right in Hexec at 1.
  prog_nf in Hexec.
  unfold match_periodic_from_right in Hexec at 1.
  unfold match_right in Hexec at 1.
  unfold_loop in Hexec.
  prog_nf in Hexec.
  unfold match_right_f in Hexec at 1.
  prog_nf in Hexec.
  safe_choice_r Hexec; try lia.
  unfold break in Hexec.
  prog_nf in Hexec.
  unfold match_periodic_after_right in Hexec at 1.
  prog_nf in Hexec.
  safe_choice_l Hexec; try lia.
  unfold generic_match_periodic_from_left.
  exact Hexec.
Qed.

Lemma proof_of_two_way_short_needle_entail_wit_5 : two_way_short_needle_entail_wit_5.
Proof.
  LLM_pre_process ltac:(lia).
  prop_apply_p (UCharArray.full_Zlength haystack haystack_len hay0). Intros_p Hh.
  prop_apply_p (UCharArray.full_Zlength needle needle_len needle0). Intros_p Hn.
  replace (i + -1) with (i - 1) by lia.
  replace (i + j + -1) with (i - 1 + j) by lia.
  split_pure_spatial; [try cancel | split_pures; dump_pre_spatial; auto; try lia].
  match goal with Hex : safeExec _ (generic_match_periodic_from_left _ _ _ _ _ _ _) _ |- _ => rename Hex into Hexec end.
  unfold generic_match_periodic_from_left in Hexec at 1.
  prog_nf in Hexec.
  unfold match_periodic_from_left in Hexec at 1.
  unfold match_left in Hexec at 1.
  unfold_loop in Hexec.
  prog_nf in Hexec.
  unfold match_left_f in Hexec at 1.
  prog_nf in Hexec.
  safe_choice_l Hexec; try lia.
  - unfold continue in Hexec.
    prog_nf in Hexec.
    unfold generic_match_periodic_from_left.
    unfold match_periodic_from_left.
    unfold match_left.
    prog_nf.
    exact Hexec.
  - split; [lia|].
    unfold match_cond.
    replace (j + i) with (i + j) by lia.
    exact PreH1.
Qed.

Lemma proof_of_two_way_short_needle_entail_wit_6_1 : two_way_short_needle_entail_wit_6_1.
Proof.
  LLM_pre_process ltac:(lia).
  prop_apply_p (UCharArray.full_Zlength haystack haystack_len hay0). Intros_p Hh.
  prop_apply_p (UCharArray.full_Zlength needle needle_len needle0). Intros_p Hn.
  (first [split_pure_spatial; [try cancel | split_pures; dump_pre_spatial; auto; try lia] | cancel]); try lia.
  - sep_apply_l_atomic (store_int_undef_store_int (&("i")) i).
    cancel.
  - match goal with Hex : safeExec _ (generic_match_periodic_from_left _ _ _ _ _ _ _) _ |- _ => rename Hex into Hexec end.
  unfold generic_match_periodic_from_left in Hexec at 1.
    prog_nf in Hexec.
    unfold match_periodic_from_left in Hexec at 1.
    unfold match_left in Hexec at 1.
    unfold_loop in Hexec.
    prog_nf in Hexec.
    unfold match_left_f in Hexec at 1.
    prog_nf in Hexec.
    safe_choice_r Hexec; [|right; unfold match_cond; intro Hcontra; apply PreH2; replace (j + i) with (i + j) in Hcontra by lia; exact Hcontra].
    unfold break in Hexec.
    prog_nf in Hexec.
    unfold match_periodic_after_left in Hexec at 1.
    prog_nf in Hexec.
    safe_choice_r Hexec; [| lia].
    unfold continue in Hexec.
    prog_nf in Hexec.
    match goal with Hlen : Zlength needle0 = needle_len |- _ => rewrite Hlen in Hexec end.
    exact Hexec.
Qed.

Lemma proof_of_two_way_short_needle_entail_wit_6_2 : two_way_short_needle_entail_wit_6_2.
Proof.
  LLM_pre_process ltac:(lia).
  prop_apply_p (UCharArray.full_Zlength haystack haystack_len hay0). Intros_p Hh.
  prop_apply_p (UCharArray.full_Zlength needle needle_len needle0). Intros_p Hn.
  (first [split_pure_spatial; [try cancel | split_pures; dump_pre_spatial; auto; try lia] | cancel]); try lia.
  - sep_apply_l_atomic (store_int_undef_store_int (&("i")) i).
    cancel.
  - match goal with Hex : safeExec _ (generic_match_periodic_from_right _ _ _ _ _ _ _) _ |- _ => rename Hex into Hexec end.
  unfold generic_match_periodic_from_right in Hexec at 1.
    prog_nf in Hexec.
    unfold match_periodic_from_right in Hexec at 1.
    unfold match_right in Hexec at 1.
    unfold_loop in Hexec.
    prog_nf in Hexec.
    unfold match_right_f in Hexec at 1.
    prog_nf in Hexec.
    safe_choice_r Hexec; [|right; unfold match_cond; intro Hcontra; apply PreH2; replace (j + i) with (i + j) in Hcontra by lia; exact Hcontra].
    unfold break in Hexec.
    prog_nf in Hexec.
    unfold match_periodic_after_right in Hexec at 1.
    prog_nf in Hexec.
    safe_choice_r Hexec; [|lia].
    unfold continue in Hexec.
    prog_nf in Hexec.
    replace (j + (i - suffix + 1)) with (j + i - suffix + 1) by lia.
    exact Hexec.
Qed.

Lemma proof_of_two_way_short_needle_entail_wit_7_1 : two_way_short_needle_entail_wit_7_1.
Proof.
  LLM_pre_process ltac:(lia).
  prop_apply_p (UCharArray.full_Zlength haystack haystack_len hay0). Intros_p Hh.
  prop_apply_p (UCharArray.full_Zlength needle needle_len needle0). Intros_p Hn.
  (first [split_pure_spatial; [try cancel | split_pures; dump_pre_spatial; auto; try lia] | cancel]); try lia.
  match goal with Hex : safeExec _ (applyf (two_way_generic_after_factorization _ _) _) _ |- _ => rename Hex into Hexec end.
  unfold two_way_generic_after_factorization in Hexec.
  unfold applyf in Hexec. simpl in Hexec.
  unfold generic_match_phase in Hexec.
  unfold memcmp_result in PreH3.
  assert (Hnot_split : ~ repetitive_split needle0 retval mp).
  {
    intro Hsplit.
    unfold repetitive_split in Hsplit.
    apply PreH2.
    apply (proj2 PreH3).
    unfold memcmp_eq.
    replace (0 + retval) with retval by lia.
    replace (mp + retval) with (retval + mp) by lia.
    exact Hsplit.
  }
  safe_choice_r Hexec.
  replace (Z.max retval (Zlength needle0 - retval) + 1) with (retval + 1) in Hexec by lia.
  prog_nf in Hexec.
  exact Hexec.
Qed.

Lemma proof_of_two_way_short_needle_entail_wit_7_2 : two_way_short_needle_entail_wit_7_2.
Proof.
  LLM_pre_process ltac:(lia).
  prop_apply_p (UCharArray.full_Zlength haystack haystack_len hay0). Intros_p Hh.
  prop_apply_p (UCharArray.full_Zlength needle needle_len needle0). Intros_p Hn.
  assert (Hretval_pos : 0 < retval).
  {
    destruct (Z.eq_dec retval 0) as [Hzero | Hnz_ret].
    - subst retval.
    exfalso.
    apply PreH2.
    unfold memcmp_result in PreH3.
    apply (proj2 PreH3).
    unfold memcmp_eq.
    repeat rewrite Zsublist_nil; try lia.
    reflexivity.
    - lia.
  }
  (first [split_pure_spatial; [try cancel | split_pures; dump_pre_spatial; auto; try lia] | cancel]); try lia.
  match goal with Hex : safeExec _ (applyf (two_way_generic_after_factorization _ _) _) _ |- _ => rename Hex into Hexec end.
  unfold two_way_generic_after_factorization in Hexec.
  unfold applyf in Hexec. simpl in Hexec.
  unfold generic_match_phase in Hexec.
  unfold memcmp_result in PreH3.
  assert (Hnot_split : ~ repetitive_split needle0 retval mp).
  {
    intro Hsplit.
    unfold repetitive_split in Hsplit.
    apply PreH2.
    apply (proj2 PreH3).
    unfold memcmp_eq.
    replace (0 + retval) with retval by lia.
    replace (mp + retval) with (retval + mp) by lia.
    exact Hsplit.
  }
  safe_choice_r Hexec.
  replace (Z.max retval (Zlength needle0 - retval) + 1) with ((needle_len - retval) + 1) in Hexec by lia.
  prog_nf in Hexec.
  exact Hexec.
Qed.

Lemma proof_of_two_way_short_needle_entail_wit_9 : two_way_short_needle_entail_wit_9.
Proof.
  LLM_pre_process ltac:(lia).
  prop_apply_p (UCharArray.full_Zlength haystack haystack_len hay0). Intros_p Hh.
  prop_apply_p (UCharArray.full_Zlength needle needle_len needle0). Intros_p Hn.
  split_pure_spatial; [try cancel | split_pures; dump_pre_spatial; auto; try lia].
  - replace (haystack + (suffix + j + 1) * sizeof(UCHAR) + 1 * sizeof(UCHAR))
      with (haystack + (suffix + (j + 1) + 1) * sizeof(UCHAR)) by lia.
    replace (suffix + j + 1 + 1) with (suffix + (j + 1) + 1) by lia.
    cancel.
  - match goal with Hex : safeExec _ (generic_match_from _ _ _ _ _) _ |- _ => rename Hex into Hexec end.
  unfold generic_match_from in Hexec at 1. 
    unfold_loop in Hexec.
    prog_nf in Hexec.
    unfold generic_match_loop_body in Hexec at 1.
  safe_choice_r Hexec.
  unfold match_loop_body in Hexec at 1.
    prog_nf in Hexec.
    safe_choice_l Hexec; [|lia].
    unfold match_right in Hexec at 1.
    unfold_loop in Hexec.
    prog_nf in Hexec.
    unfold match_right_f in Hexec at 1.
    prog_nf in Hexec.
    safe_choice_r Hexec.
    + unfold break in Hexec.
    prog_nf in Hexec.
    safe_choice_r Hexec; [|lia].
    replace (j + suffix - suffix + 1) with (j + 1) in Hexec by lia. 
    unfold continue in Hexec.
    prog_nf in Hexec.
    exact Hexec.
    + right.
    unfold match_cond.
    intro Hcontra.
    apply PreH2.
    match goal with Heq : phay_ch = Znth (suffix + j) hay0 0 |- _ => rewrite Heq end.
    replace (suffix + j) with (j + suffix) by lia.
    exact Hcontra.
  - f_equal; lia.
Qed.

Lemma proof_of_two_way_short_needle_entail_wit_10 : two_way_short_needle_entail_wit_10.
Proof.
  LLM_pre_process ltac:(lia).
  prop_apply_p (UCharArray.full_Zlength haystack haystack_len hay0). Intros_p Hh.
  prop_apply_p (UCharArray.full_Zlength needle needle_len needle0). Intros_p Hn. split_pure_spatial; [try cancel | split_pures; dump_pre_spatial; auto; try lia].
  match goal with Hex : safeExec _ (generic_match_from _ _ _ _ _) _ |- _ => rename Hex into Hexec end.
  unfold generic_match_from in Hexec.
  unfold_loop in Hexec.
  unfold generic_match_loop_body in Hexec at 1.
  safe_choice_r Hexec.
  unfold match_loop_body in Hexec at 1.
  safe_choice_l Hexec; [|lia]. prog_nf in Hexec.
  unfold match_right in Hexec at 1.
  unfold_loop in Hexec.
  prog_nf in Hexec.
  unfold match_right_f in Hexec at 1.
  prog_nf in Hexec.
  safe_choice_l Hexec; try lia.
  - unfold continue in Hexec.
    prog_nf in Hexec.
    eapply safeExec_proequiv; [| exact Hexec].
    unfold generic_match_from_right.
    unfold match_right.
    prog_nf.
    apply common_step_equiv.
    intro a.
    unfold generic_match_after_right.
    rewrite bind_choice_equiv.
    apply choice_case_equiv;
    [unfold generic_match_from_left, generic_match_after_left, generic_match_from
    | unfold generic_match_from].
    + prog_nf.
    apply common_step_equiv.
    intros _.
    rewrite bind_assoc.
    apply common_step_equiv.
    intro b.
    rewrite bind_choice_equiv.
    apply choice_case_equiv; unfold break, continue; prog_nf; reflexivity.
    + prog_nf; reflexivity.
  - split; [lia|].
    unfold match_cond.
    replace (j + suffix) with (suffix + j) by lia.
    rewrite <- PreH17.
    exact PreH1.
Qed.

Lemma proof_of_two_way_short_needle_entail_wit_11 : two_way_short_needle_entail_wit_11.
Proof.
  LLM_pre_process ltac:(lia).
  prop_apply_p (UCharArray.full_Zlength haystack haystack_len hay0). Intros_p Hh.
  prop_apply_p (UCharArray.full_Zlength needle needle_len needle0). Intros_p Hn.
  replace (i + j + 1) with (i + 1 + j) by lia.
  split_pure_spatial; [try cancel | split_pures; dump_pre_spatial; auto; try lia].
  match goal with Hex : safeExec _ (generic_match_from_right _ _ _ _ _ _) _ |- _ => rename Hex into Hexec end.
  unfold generic_match_from_right in Hexec at 1.
  prog_nf in Hexec.
  unfold match_right in Hexec at 1.
  unfold_loop in Hexec.
  prog_nf in Hexec.
  unfold match_right_f in Hexec at 1.
  prog_nf in Hexec.
  safe_choice_l Hexec; try lia.
  - unfold continue in Hexec.
    prog_nf in Hexec.
    unfold generic_match_from_right.
    unfold match_right.
    prog_nf.
    exact Hexec.
  - split; [lia|].
    unfold match_cond.
    replace (j + i) with (i + j) by lia.
    exact PreH1.
Qed.

Lemma proof_of_two_way_short_needle_entail_wit_12 : two_way_short_needle_entail_wit_12.
Proof.
  LLM_pre_process ltac:(lia).
  prop_apply_p (UCharArray.full_Zlength haystack haystack_len hay0). Intros_p Hh.
  prop_apply_p (UCharArray.full_Zlength needle needle_len needle0). Intros_p Hn.
  split_pure_spatial; [try cancel | split_pures; dump_pre_spatial; auto; try lia].
  match goal with Hex : safeExec _ (generic_match_from_right _ _ _ _ _ _) _ |- _ => rename Hex into Hexec end.
  unfold generic_match_from_right in Hexec at 1.
  prog_nf in Hexec.
  unfold match_right in Hexec at 1.
  unfold_loop in Hexec.
  prog_nf in Hexec.
  unfold match_right_f in Hexec at 1.
  prog_nf in Hexec.
  safe_choice_r Hexec; try lia.
  unfold break in Hexec.
  prog_nf in Hexec.
  unfold generic_match_after_right in Hexec at 1.
  prog_nf in Hexec.
  safe_choice_l Hexec; try lia.
  unfold generic_match_from_left.
  exact Hexec.
Qed.

Lemma proof_of_two_way_short_needle_entail_wit_13 : two_way_short_needle_entail_wit_13.
Proof.
  LLM_pre_process ltac:(lia).
  prop_apply_p (UCharArray.full_Zlength haystack haystack_len hay0). Intros_p Hh.
  prop_apply_p (UCharArray.full_Zlength needle needle_len needle0). Intros_p Hn.
  replace (i + -1) with (i - 1) by lia.
  replace (i + j + -1) with (i - 1 + j) by lia.
  split_pure_spatial; [try cancel | split_pures; dump_pre_spatial; auto; try lia].
  match goal with Hex : safeExec _ (generic_match_from_left _ _ _ _ _ _ _) _ |- _ => rename Hex into Hexec end.
  unfold generic_match_from_left in Hexec at 1.
  prog_nf in Hexec.
  unfold match_left in Hexec at 1.
  unfold_loop in Hexec.
  prog_nf in Hexec.
  unfold match_left_f in Hexec at 1.
  prog_nf in Hexec.
  safe_choice_l Hexec; try lia.
  - unfold continue in Hexec.
    prog_nf in Hexec.
    unfold generic_match_from_left.
    unfold match_left.
    prog_nf.
    exact Hexec.
  - split; [lia|].
    unfold match_cond.
    replace (j + i) with (i + j) by lia.
    exact PreH1.
Qed.

Lemma proof_of_two_way_short_needle_entail_wit_14_1 : two_way_short_needle_entail_wit_14_1.
Proof.
  LLM_pre_process ltac:(lia).
  prop_apply_p (UCharArray.full_Zlength haystack haystack_len hay0). Intros_p Hh.
  prop_apply_p (UCharArray.full_Zlength needle needle_len needle0). Intros_p Hn.
  (first [split_pure_spatial; [try cancel | split_pures; dump_pre_spatial; auto; try lia] | cancel]); try lia.
  - sep_apply_l_atomic (store_int_undef_store_int (&("i")) i).
    sep_apply_l_atomic (store_ptr_undef_store_ptr (&("phaystack")) (haystack + (i + j) * sizeof(UCHAR))).
    cancel.
  - match goal with Hex : safeExec _ (generic_match_from_left _ _ _ _ _ _ _) _ |- _ => rename Hex into Hexec end.
  unfold generic_match_from_left in Hexec at 1.
    prog_nf in Hexec.
    unfold match_left in Hexec at 1.
    unfold_loop in Hexec.
    prog_nf in Hexec.
    unfold match_left_f in Hexec at 1.
    prog_nf in Hexec.
    safe_choice_r Hexec; [|right; unfold match_cond; intro Hcontra; apply PreH2; replace (j + i) with (i + j) in Hcontra by lia; exact Hcontra].
    unfold break in Hexec.
    prog_nf in Hexec.
    unfold generic_match_after_left in Hexec at 1.
    prog_nf in Hexec.
    safe_choice_r Hexec; [| lia].
    exact Hexec.
Qed.

Lemma proof_of_two_way_short_needle_entail_wit_14_2 : two_way_short_needle_entail_wit_14_2.
Proof.
  LLM_pre_process ltac:(lia).
  prop_apply_p (UCharArray.full_Zlength haystack haystack_len hay0). Intros_p Hh.
  prop_apply_p (UCharArray.full_Zlength needle needle_len needle0). Intros_p Hn.
  (first [split_pure_spatial; [try cancel | split_pures; dump_pre_spatial; auto; try lia] | cancel]); try lia.
  - sep_apply_l_atomic (store_int_undef_store_int (&("i")) i).
    sep_apply_l_atomic (store_ptr_undef_store_ptr (&("phaystack")) (haystack + (i + j) * sizeof(UCHAR))).
    cancel.
  - match goal with Hex : safeExec _ (generic_match_from_right _ _ _ _ _ _) _ |- _ => rename Hex into Hexec end.
  unfold generic_match_from_right in Hexec at 1.
    prog_nf in Hexec.
    unfold match_right in Hexec at 1.
    unfold_loop in Hexec.
    prog_nf in Hexec.
    unfold match_right_f in Hexec at 1.
    prog_nf in Hexec.
    safe_choice_r Hexec; [|right; unfold match_cond; intro Hcontra; apply PreH2; replace (j + i) with (i + j) in Hcontra by lia; exact Hcontra].
    unfold break in Hexec.
    prog_nf in Hexec.
    unfold generic_match_after_right in Hexec at 1.
    prog_nf in Hexec.
    safe_choice_r Hexec; [|lia].
    replace (j + (i - suffix + 1)) with (j + i - suffix + 1) by lia.
    exact Hexec.
Qed.

Lemma proof_of_two_way_short_needle_return_wit_1 : two_way_short_needle_return_wit_1.
Proof.
  LLM_pre_process ltac:(lia).
  prop_apply_p (UCharArray.full_Zlength haystack haystack_len hay0). Intros_p Hh.
  prop_apply_p (UCharArray.full_Zlength needle needle_len needle0). Intros_p Hn.
  split_pure_spatial; [try cancel | split_pures; dump_pre_spatial; auto; try lia].
  match goal with Hex : safeExec _ (generic_match_periodic_from _ _ _ _ _ _) _ |- _ => rename Hex into Hexec end.
  unfold generic_match_periodic_from in Hexec at 1.
  unfold_loop in Hexec.
  prog_nf in Hexec.
  unfold generic_match_periodic_loop_body in Hexec at 1.
  safe_choice_r Hexec.
  unfold match_periodic_loop_body in Hexec at 1.
  prog_nf in Hexec.
  safe_choice_r Hexec; try lia.
  unfold break in Hexec.
  prog_nf in Hexec.
  unfold uchar_ptr_option_repr.
  unfold NULL.
  destruct (Z.eq_dec 0 0).
  - exact Hexec.
  - lia.
Qed.

Lemma proof_of_two_way_short_needle_return_wit_2 : two_way_short_needle_return_wit_2.
Proof.
  LLM_pre_process ltac:(lia).
  prop_apply_p (UCharArray.full_Zlength haystack haystack_len hay0). Intros_p Hh.
  prop_apply_p (UCharArray.full_Zlength needle needle_len needle0). Intros_p Hn.
  split_pure_spatial; [try cancel | split_pures; dump_pre_spatial; auto; try lia].
  match goal with Hex : safeExec _ (generic_match_from _ _ _ _ _) _ |- _ => rename Hex into Hexec end.
  unfold generic_match_from in Hexec at 1.
  unfold_loop in Hexec.
  prog_nf in Hexec.
  unfold generic_match_loop_body in Hexec at 1.
  safe_choice_r Hexec.
  unfold match_loop_body in Hexec at 1.
  prog_nf in Hexec.
  safe_choice_r Hexec; try lia.
  unfold break in Hexec.
  prog_nf in Hexec.
  unfold uchar_ptr_option_repr.
  unfold NULL.
  destruct (Z.eq_dec 0 0); [exact Hexec|lia].
Qed.

Lemma proof_of_two_way_short_needle_return_wit_3 : two_way_short_needle_return_wit_3.
Proof.
  LLM_pre_process ltac:(lia).
  prop_apply_p (UCharArray.full_Zlength haystack haystack_len hay0). Intros_p Hh.
  prop_apply_p (UCharArray.full_Zlength needle needle_len needle0). Intros_p Hn. split_pure_spatial; [try cancel | split_pures; dump_pre_spatial; auto; try lia].
  match goal with Hex : safeExec _ (generic_match_from_left _ _ _ _ _ _ _) _ |- _ => rename Hex into Hexec end.
  unfold generic_match_from_left in Hexec.
  subst i.
  unfold match_left in Hexec.
  unfold_loop in Hexec. prog_nf in Hexec.
  unfold match_left_f in Hexec.
  safe_choice_r Hexec; [|left; lia].
  unfold generic_match_after_left in Hexec.
  unfold break in Hexec. prog_nf in Hexec.
  safe_choice_l Hexec; [| lia].
  unfold uchar_ptr_option_repr.
  unfold NULL.
  destruct (Z.eq_dec (haystack + j * sizeof(UCHAR)) 0) as [Hnull | Hnonnull].
  - lia.
  - replace (haystack + j * sizeof(UCHAR) - haystack) with j by lia.
    rewrite Z.div_1_r.
    exact Hexec.
Qed.

Lemma proof_of_two_way_short_needle_return_wit_4 : two_way_short_needle_return_wit_4.
Proof.
  LLM_pre_process ltac:(lia).
  prop_apply_p (UCharArray.full_Zlength haystack haystack_len hay0). Intros_p Hh.
  prop_apply_p (UCharArray.full_Zlength needle needle_len needle0). Intros_p Hn.
  split_pure_spatial; [try cancel | split_pures; dump_pre_spatial; auto; try lia].
  match goal with Hex : safeExec _ (generic_match_from _ _ _ _ _) _ |- _ => rename Hex into Hexec end.
  unfold generic_match_from in Hexec at 1.
  unfold_loop in Hexec.
  prog_nf in Hexec.
  unfold generic_match_loop_body in Hexec at 1.
  safe_choice_r Hexec.
  unfold match_loop_body in Hexec at 1.
  prog_nf in Hexec.
  safe_choice_l Hexec; try lia.
  unfold match_right in Hexec at 1.
  unfold_loop in Hexec.
  prog_nf in Hexec.
  unfold match_right_f in Hexec at 1.
  prog_nf in Hexec.
  safe_choice_r Hexec.
  - unfold break in Hexec.
    prog_nf in Hexec.
    safe_choice_r Hexec; [|lia].
    unfold continue in Hexec.
    prog_nf in Hexec.
    replace (j + suffix - suffix + 1) with (j + 1) in Hexec by lia.
    unfold_loop in Hexec.
    prog_nf in Hexec.
    unfold generic_match_loop_body in Hexec at 1.
  safe_choice_r Hexec.
  unfold match_loop_body in Hexec at 1.
    prog_nf in Hexec.
    safe_choice_r Hexec; try lia.
    unfold break in Hexec.
    prog_nf in Hexec.
    unfold uchar_ptr_option_repr.
    unfold NULL.
    destruct (Z.eq_dec 0 0); [exact Hexec|lia].
  - right.
    unfold match_cond.
    intro Hcontra.
    apply PreH2.
    rewrite PreH18.
    replace (suffix + j) with (j + suffix) by lia.
    exact Hcontra.
Qed.

Lemma proof_of_two_way_short_needle_return_wit_5 : two_way_short_needle_return_wit_5.
Proof.
  LLM_pre_process ltac:(lia).
  prop_apply_p (UCharArray.full_Zlength haystack haystack_len hay0). Intros_p Hh.
  prop_apply_p (UCharArray.full_Zlength needle needle_len needle0). Intros_p Hn. split_pure_spatial; [try cancel | split_pures; dump_pre_spatial; auto; try lia].
  match goal with Hex : safeExec _ (generic_match_periodic_from_left _ _ _ _ _ _ _) _ |- _ => rename Hex into Hexec end.
  unfold generic_match_periodic_from_left in Hexec.
  prog_nf in Hexec.
  unfold match_periodic_from_left in Hexec.
  unfold match_left in Hexec.
  unfold_loop in Hexec.
  prog_nf in Hexec.
  unfold match_left_f in Hexec.
  prog_nf in Hexec.
  safe_choice_r Hexec; [|left; lia].
  unfold break in Hexec.
  prog_nf in Hexec.
  unfold match_periodic_after_left in Hexec.
  prog_nf in Hexec.
  safe_choice_l Hexec; [|lia].
  unfold break in Hexec.
  prog_nf in Hexec.
  unfold uchar_ptr_option_repr.
  unfold NULL.
  destruct (Z.eq_dec (haystack + j * sizeof(UCHAR)) 0) as [Hnull | Hnonnull].
  - lia.
  - replace (haystack + j * sizeof(UCHAR) - haystack) with j by lia.
    rewrite Z.div_1_r.
    exact Hexec.
Qed.

Lemma proof_of_two_way_short_needle_partial_solve_wit_1_pure : two_way_short_needle_partial_solve_wit_1_pure.
Proof.
  LLM_pre_process ltac:(lia).
Qed.

(* Provided by proof_auto.
Lemma proof_of_two_way_long_needle_safety_wit_20 : two_way_long_needle_safety_wit_20.
Proof.
unfold two_way_long_needle_safety_wit_20; try left; intros.
  pose proof (two_way_rel_legacy_proof.proof_of_two_way_long_needle_safety_wit_20 needle_len_pre needle_pre haystack_len_pre haystack_pre X_low_level_spec needle0_low_level_spec hay0_low_level_spec mp table memory j suffix shift) as Hlegacy;
      unfold two_way_rel_legacy_goal.two_way_long_needle_safety_wit_20 in Hlegacy; repeat rewrite sizeof_uchar in *; repeat rewrite Z.mul_1_r in *;
      match goal with |- ?CurrentPre |-- _ =>
        repeat multimatch type of Hlegacy with
        | context [(?a # Ptr |-> ?v)] =>
          multimatch CurrentPre with context [(a # Ptr |-> ?w)] =>
            tryif constr_eq v w then fail else replace v with w in Hlegacy by ring
          end
        end
      end;
      repeat match type of Hlegacy with context [unsigned_last_nbits ?x 64] =>
        let E := fresh in assert (E : unsigned_last_nbits x 64 = x) by
          (unfold unsigned_last_nbits; apply Z.mod_small; cbn; lia);
        rewrite E in Hlegacy; clear E end;
      first [solve [eapply derivable1_trans;
        [|eapply derivable1_trans; [exact Hlegacy |]];
        [(first [solve [split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto; try lia; try ring]] | entailer!]) | repeat match goal with |- (exp _) |-- (exp _) =>
           let w := fresh "migration_witness" in Intros w; Exists w end;
           (first [solve [split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto; try lia; try ring]] | entailer!])]]
      |       let T := type of Hlegacy in
      let rec spatial P := lazymatch P with
        | ?B && ?Q => spatial Q | _ => constr:(P) end in
      lazymatch T with ?P |-- ?Q =>
        let S := spatial P in
        assert (Hcore : S |-- Q) by
          (eapply derivable1_trans; [|exact Hlegacy]; (first [solve [split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto; try lia; try ring]] | entailer!]));
        sep_apply Hcore
      end;
      Intros ;
      (first [solve [split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto; try lia; try ring]] | entailer!])].
Qed.
*)

Lemma proof_of_two_way_long_needle_safety_wit_22 : two_way_long_needle_safety_wit_22.
Proof.
  LLM_pre_process ltac:(lia).
  prop_apply_p (UCharArray.full_Zlength haystack haystack_len hay0).
  Intros_p Hlen.
  match goal with H : valid_skip _ _ j shift |- _ => unfold valid_skip in H end.
  split_pures; dump_pre_spatial; lia.
Qed.

(* Provided by proof_auto.
Lemma proof_of_two_way_long_needle_safety_wit_64 : two_way_long_needle_safety_wit_64.
Proof.
unfold two_way_long_needle_safety_wit_64; try left; intros.
  pose proof (two_way_rel_legacy_proof.proof_of_two_way_long_needle_safety_wit_64 needle_len_pre needle_pre haystack_len_pre haystack_pre X_low_level_spec needle0_low_level_spec hay0_low_level_spec mp table suffix retval) as Hlegacy;
      unfold two_way_rel_legacy_goal.two_way_long_needle_safety_wit_64 in Hlegacy; repeat rewrite sizeof_uchar in *; repeat rewrite Z.mul_1_r in *;
      match goal with |- ?CurrentPre |-- _ =>
        repeat multimatch type of Hlegacy with
        | context [(?a # Ptr |-> ?v)] =>
          multimatch CurrentPre with context [(a # Ptr |-> ?w)] =>
            tryif constr_eq v w then fail else replace v with w in Hlegacy by ring
          end
        end
      end;
      repeat match type of Hlegacy with context [unsigned_last_nbits ?x 64] =>
        let E := fresh in assert (E : unsigned_last_nbits x 64 = x) by
          (unfold unsigned_last_nbits; apply Z.mod_small; cbn; lia);
        rewrite E in Hlegacy; clear E end;
      first [solve [eapply derivable1_trans;
        [|eapply derivable1_trans; [exact Hlegacy |]];
        [(first [solve [split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto; try lia; try ring]] | entailer!]) | repeat match goal with |- (exp _) |-- (exp _) =>
           let w := fresh "migration_witness" in Intros w; Exists w end;
           (first [solve [split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto; try lia; try ring]] | entailer!])]]
      |       let T := type of Hlegacy in
      let rec spatial P := lazymatch P with
        | ?B && ?Q => spatial Q | _ => constr:(P) end in
      lazymatch T with ?P |-- ?Q =>
        let S := spatial P in
        assert (Hcore : S |-- Q) by
          (eapply derivable1_trans; [|exact Hlegacy]; (first [solve [split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto; try lia; try ring]] | entailer!]));
        sep_apply Hcore
      end;
      Intros ;
      (first [solve [split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto; try lia; try ring]] | entailer!])].
Qed.
*)

Lemma proof_of_two_way_long_needle_safety_wit_66 : two_way_long_needle_safety_wit_66.
Proof.
  LLM_pre_process ltac:(lia).
  assert (0 < suffix).
  { destruct (Z_lt_le_dec 0 suffix); [assumption|].
    assert (suffix = 0) by lia. subst suffix.
    exfalso. apply PreH2.
    unfold memcmp_result, memcmp_eq in PreH3. apply PreH3.
    repeat rewrite Zsublist_nil by lia. reflexivity. }
  split_pures; dump_pre_spatial; lia.
Qed.

(* Provided by proof_auto.
Lemma proof_of_two_way_long_needle_safety_wit_74 : two_way_long_needle_safety_wit_74.
Proof.
unfold two_way_long_needle_safety_wit_74; try left; intros.
  pose proof (two_way_rel_legacy_proof.proof_of_two_way_long_needle_safety_wit_74 needle_len_pre needle_pre haystack_len_pre haystack_pre X_low_level_spec needle0_low_level_spec hay0_low_level_spec table j period suffix shift) as Hlegacy;
      unfold two_way_rel_legacy_goal.two_way_long_needle_safety_wit_74 in Hlegacy; repeat rewrite sizeof_uchar in *; repeat rewrite Z.mul_1_r in *;
      match goal with |- ?CurrentPre |-- _ =>
        repeat multimatch type of Hlegacy with
        | context [(?a # Ptr |-> ?v)] =>
          multimatch CurrentPre with context [(a # Ptr |-> ?w)] =>
            tryif constr_eq v w then fail else replace v with w in Hlegacy by ring
          end
        end
      end;
      repeat match type of Hlegacy with context [unsigned_last_nbits ?x 64] =>
        let E := fresh in assert (E : unsigned_last_nbits x 64 = x) by
          (unfold unsigned_last_nbits; apply Z.mod_small; cbn; lia);
        rewrite E in Hlegacy; clear E end;
      first [solve [eapply derivable1_trans;
        [|eapply derivable1_trans; [exact Hlegacy |]];
        [(first [solve [split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto; try lia; try ring]] | entailer!]) | repeat match goal with |- (exp _) |-- (exp _) =>
           let w := fresh "migration_witness" in Intros w; Exists w end;
           (first [solve [split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto; try lia; try ring]] | entailer!])]]
      |       let T := type of Hlegacy in
      let rec spatial P := lazymatch P with
        | ?B && ?Q => spatial Q | _ => constr:(P) end in
      lazymatch T with ?P |-- ?Q =>
        let S := spatial P in
        assert (Hcore : S |-- Q) by
          (eapply derivable1_trans; [|exact Hlegacy]; (first [solve [split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto; try lia; try ring]] | entailer!]));
        sep_apply Hcore
      end;
      Intros ;
      (first [solve [split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto; try lia; try ring]] | entailer!])].
Qed.
*)

Lemma proof_of_two_way_long_needle_safety_wit_76 : two_way_long_needle_safety_wit_76.
Proof.
  LLM_pre_process ltac:(lia).
  prop_apply_p (UCharArray.full_Zlength haystack haystack_len hay0).
  Intros_p Hlen.
  match goal with H : valid_skip _ _ j shift |- _ => unfold valid_skip in H end.
  split_pures; dump_pre_spatial; lia.
Qed.

Lemma proof_of_two_way_long_needle_entail_wit_1 : two_way_long_needle_entail_wit_1.
Proof.
  LLM_pre_process ltac:(lia).
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg (&("shift_table")) 256).
  try split_pure_spatial; try cancel; try split_pures; try dump_pre_spatial; try assumption; try reflexivity; try lia.
  rewrite IntArray.seg_empty.
  try split_pure_spatial; try cancel; try split_pures; try dump_pre_spatial; try assumption; try reflexivity; try lia.
Qed.

Lemma proof_of_two_way_long_needle_entail_wit_2 : two_way_long_needle_entail_wit_2.
Proof.
  LLM_pre_process ltac:(lia).
  change (Z.shiftl 1 8) with 256 in *.
  rewrite repeat_Z_tail; try lia.
  try split_pure_spatial; try cancel; try split_pures; try dump_pre_spatial; try assumption; try reflexivity; try lia.
Qed.

Lemma proof_of_two_way_long_needle_entail_wit_3 : two_way_long_needle_entail_wit_3.
Proof.
  LLM_pre_process ltac:(lia).
  change (Z.shiftl 1 8) with 256 in PreH1.
  assert (i = 256) by lia.
  subst i.
  Exists (repeat_Z needle_len 256).
  sep_apply_l_atomic (store_int_undef_store_int (&("i")) 256).
  rewrite IntArray.undef_seg_empty.
  prop_apply_p (UCharArray.full_Zlength needle needle_len needle0). Intros_p Hn.
  split_pure_spatial.
  - sep_apply_l_atomic (IntArray.seg_to_full (&("shift_table")) 0 256 (repeat_Z needle_len 256)).
    rewrite Z.mul_0_l, Z.add_0_r, Z.sub_0_r. cancel.
  - split_pures; dump_pre_spatial; try assumption; try reflexivity; try lia.
  unfold shift_table_build_prefix.
  repeat split; try lia; try apply Zlength_nonneg;
    try (unfold repeat_Z; rewrite Zlength_correct, repeat_length; lia).
  intros c Hc.
  right; split;
    [ intros idx Hidx; lia
    | unfold repeat_Z;
      rewrite Znth_repeat_lt; try lia;
      match goal with
      | Hlen : Zlength needle0 = needle_len |- _ =>
          rewrite Hlen
      end;
      reflexivity ].
Qed.

Lemma proof_of_two_way_long_needle_entail_wit_4 : two_way_long_needle_entail_wit_4.
Proof.
  LLM_pre_process ltac:(lia).
  prop_apply_p (UCharArray_full_Znth_range needle needle_len needle0 0 ltac:(lia)). Intros_p Hrng.
  Exists table.
  try split_pure_spatial; try cancel; try split_pures; try dump_pre_spatial; try assumption; try reflexivity; try lia.
Qed.

Lemma proof_of_two_way_long_needle_entail_wit_6 : two_way_long_needle_entail_wit_6.
Proof.
  LLM_pre_process ltac:(lia).
  Exists (replace_Znth (Znth i needle0 0) (needle_len - i - 1) table).
  try rewrite replace_Znth_Znth by tauto.
  prop_apply_p (UCharArray.full_Zlength needle needle_len needle0). Intros_p Hn.
  prop_apply_p (UCharArray_full_Znth_range_le needle needle_len needle0 (i + 1) ltac:(lia)). Intros_p Hrng.
  try split_pure_spatial; try cancel; try split_pures; try dump_pre_spatial; try assumption; try reflexivity; try lia.
  replace (needle_len - i - 1) with (Zlength needle0 - i - 1) by lia.
  apply shift_table_build_prefix_step; try lia; assumption.
Qed.

Lemma proof_of_two_way_long_needle_entail_wit_7 : two_way_long_needle_entail_wit_7.
Proof.
  LLM_pre_process ltac:(lia).
  assert (i = needle_len) by lia.
  subst i.
  prop_apply_p (UCharArray.full_Zlength needle needle_len needle0). Intros_p Hn.
  prop_apply_p (UCharArray_full_all_Znth_range
       haystack haystack_len hay0). Intros_p Hrng.
  assert (Hhay_range :
    forall q, 0 <= q < Zlength hay0 ->
      0 <= Znth q hay0 0 < 256) by assumption.
  Exists table.
  sep_apply_l_atomic (store_int_undef_store_int (&("i")) needle_len).
  try split_pure_spatial; try cancel; try split_pures; try dump_pre_spatial; try assumption; try reflexivity; try lia.
  eapply shift_table_build_prefix_sound.
  - lia.
  - exact Hhay_range.
  - replace (Zlength needle0) with needle_len by lia.
    exact PreH4.
Qed.

Lemma proof_of_two_way_long_needle_entail_wit_8 : two_way_long_needle_entail_wit_8.
Proof.
  LLM_pre_process ltac:(lia).
  Exists table.
  split_pure_spatial; [cancel |].
  assert (Hrep : repetitive_split needle0 suffix mp).
  { unfold repetitive_split, memcmp_result, memcmp_eq in *.
    pose proof (proj1 PreH2 PreH1) as Htmp.
    rewrite Z.add_0_l in Htmp.
    replace (suffix + mp) with (mp + suffix) by lia.
    exact Htmp. }
  split_pures; dump_pre_spatial; try assumption; try reflexivity; try lia.
  - match goal with Hsafe : safeExec _ _ _ |- _ =>
      unfold applyf, maketuple, two_way_generic_after_factorization, generic_match_phase in Hsafe;
      prog_nf in Hsafe; safe_choice_l Hsafe; exact Hsafe end.
  - unfold periodic_memory_match.
    split; [exact (proj1 (PreH6 Hrep)) | split; [left; reflexivity | reflexivity]].
Qed.

Lemma proof_of_two_way_long_needle_entail_wit_9 : two_way_long_needle_entail_wit_9.
Proof.
  LLM_pre_process ltac:(lia).
  prop_apply_p (UCharArray_full_Znth_range haystack haystack_len hay0 (j + needle_len - 1) ltac:(lia)). Intros_p Hrng.
  Exists table.
  sep_apply_l_atomic (UCharArray.full_split_to_missing_i haystack (j + needle_len - 1) haystack_len hay0 0 ltac:(lia)).
  try split_pure_spatial; try cancel; try split_pures; try dump_pre_spatial; try assumption; try reflexivity; try lia.
Qed.

Lemma proof_of_two_way_long_needle_entail_wit_10_1 : two_way_long_needle_entail_wit_10_1.
Proof.
  LLM_pre_process ltac:(lia).
  try rewrite replace_Znth_Znth by lia.
  prop_apply_p (UCharArray.full_Zlength haystack haystack_len hay0). Intros_p Hh.
  prop_apply_p (UCharArray.full_Zlength needle needle_len needle0). Intros_p Hn.
  assert (Hskip : valid_skip hay0 needle0 j (needle_len - mp)).
  {
    replace (needle_len - mp) with (Zlength needle0 - mp) by lia.
    eapply (long_needle_periodic_memory_skip_valid
              hay0 needle0 j 0 mp memory table);
      try eassumption; try lia.
    - unfold repetitive_split.
      rewrite !Zsublist_nil by lia.
      reflexivity.
    - match goal with Hlen : Zlength needle0 = needle_len |- _ => rewrite Hlen; lia end.
  }
  Exists table.
  try split_pure_spatial; try cancel; try split_pures; try dump_pre_spatial; try assumption; try reflexivity; try lia.
  unfold valid_skip in Hskip.
  lia.
Qed.

Lemma proof_of_two_way_long_needle_entail_wit_10_2 : two_way_long_needle_entail_wit_10_2.
Proof.
  LLM_pre_process ltac:(lia).
  try rewrite replace_Znth_Znth by lia.
  prop_apply_p (UCharArray.full_Zlength haystack haystack_len hay0). Intros_p Hh.
  prop_apply_p (UCharArray.full_Zlength needle needle_len needle0). Intros_p Hn.
  Exists table.
  try split_pure_spatial; try cancel; try split_pures; try dump_pre_spatial; try assumption; try reflexivity; try lia.
  match goal with Htable : shift_table_sound _ _ _ |- _ => destruct Htable as [_ Hsound] end.
  specialize (Hsound j (Znth (Znth (j + needle_len - 1) hay0 0) table 0)).
  specialize (Hsound ltac:(split; try lia)).
  specialize (Hsound ltac:(replace (Zlength needle0) with needle_len by lia; reflexivity)).
  destruct Hsound as [[Hz _] | Hskip].
  - lia.
  - exact Hskip.
Qed.

Lemma proof_of_two_way_long_needle_entail_wit_10_3 : two_way_long_needle_entail_wit_10_3.
Proof.
  LLM_pre_process ltac:(lia).
  try rewrite replace_Znth_Znth by lia.
  prop_apply_p (UCharArray.full_Zlength haystack haystack_len hay0). Intros_p Hh.
  prop_apply_p (UCharArray.full_Zlength needle needle_len needle0). Intros_p Hn.
  Exists table.
  try split_pure_spatial; try cancel; try split_pures; try dump_pre_spatial; try assumption; try reflexivity; try lia.
  match goal with Htable : shift_table_sound _ _ _ |- _ => destruct Htable as [_ Hsound] end.
  specialize (Hsound j (Znth (Znth (j + needle_len - 1) hay0 0) table 0)).
  specialize (Hsound ltac:(split; try lia)).
  specialize (Hsound ltac:(replace (Zlength needle0) with needle_len by lia; reflexivity)).
  destruct Hsound as [[Hz _] | Hskip].
  - exfalso; lia.
  - exact Hskip.
Qed.

Lemma proof_of_two_way_long_needle_entail_wit_11 : two_way_long_needle_entail_wit_11.
Proof.
  LLM_pre_process ltac:(lia).
  try rewrite replace_Znth_Znth by lia.
  prop_apply_p (UCharArray.full_Zlength haystack haystack_len hay0). Intros_p Hh.
  prop_apply_p (UCharArray.full_Zlength needle needle_len needle0). Intros_p Hn.
  assert (Hhay_len : Zlength hay0 = haystack_len).
  {
    match goal with
    | Hlen : Zlength hay0 = haystack_len |- _ => exact Hlen
    end.
  }
  assert (Hneedle_len : Zlength needle0 = needle_len).
  {
    match goal with
    | Hlen : Zlength needle0 = needle_len |- _ => exact Hlen
    end.
  }
  match goal with
  | Htable : shift_table_sound hay0 needle0 ?tbl |- _ =>
      assert (Hshift_match :
        Znth (Znth (j + needle_len - 1) hay0 0) tbl 0 = 0 /\
        match_cond hay0 needle0 j (needle_len - 1));
      [ destruct Htable as [_ Hsound];
        specialize (Hsound j (Znth (Znth (j + needle_len - 1) hay0 0) tbl 0));
        specialize (Hsound ltac:(rewrite Hneedle_len, Hhay_len; split; try lia));
        specialize (Hsound ltac:(rewrite Hneedle_len; reflexivity));
        destruct Hsound as [Hzm | Hskip];
        [ destruct Hzm as [Hz Hmatch];
          split; [exact Hz |];
          rewrite Hneedle_len in Hmatch;
          exact Hmatch
        | unfold valid_skip in Hskip;
          lia ]
      | Exists tbl ]
  end.
  try split_pure_spatial; try cancel; try split_pures; try dump_pre_spatial; try assumption; try reflexivity; try lia.
  exact (proj2 Hshift_match).
Qed.

Lemma proof_of_two_way_long_needle_entail_wit_12_1 : two_way_long_needle_entail_wit_12_1.
Proof.
  LLM_pre_process ltac:(lia).
  prop_apply_p (UCharArray.full_Zlength haystack haystack_len hay0). Intros_p Hh.
  prop_apply_p (UCharArray.full_Zlength needle needle_len needle0). Intros_p Hn.
  Exists table.
  split_pure_spatial.
  - sep_apply_l_atomic (store_int_undef_store_int (&("shift")) shift); cancel.
  - split_pures; dump_pre_spatial; try assumption; try reflexivity; try lia.
    + match goal with HH : safeExec _ _ _ |- _ => rename HH into Hsafe end.
        unfold generic_match_periodic_from in Hsafe at 1;
        unfold_loop in Hsafe; prog_nf in Hsafe;
        unfold generic_match_periodic_loop_body in Hsafe at 1; prog_nf in Hsafe;
        safe_choice_r Hsafe;
        unfold match_periodic_loop_body in Hsafe at 1; prog_nf in Hsafe;
        safe_choice_l Hsafe;
        try (match goal with Hn : Zlength needle0 = needle_len,
                             Hh : Zlength hay0 = haystack_len |- _ => rewrite Hn, Hh; lia end);
        replace (Z.max suffix memory) with suffix in Hsafe by lia;
        unfold generic_match_periodic_from_right, generic_match_periodic_from;
        prog_nf; eapply safeExec_proequiv; [| exact Hsafe];
        apply common_step_equiv; intros [[pos2 mem2] | res]; simpl; reflexivity
      .
    + unfold matched_range; intros k Hk; lia.
Qed.

Lemma proof_of_two_way_long_needle_entail_wit_12_2 : two_way_long_needle_entail_wit_12_2.
Proof.
  LLM_pre_process ltac:(lia).
  prop_apply_p (UCharArray.full_Zlength haystack haystack_len hay0). Intros_p Hh.
  prop_apply_p (UCharArray.full_Zlength needle needle_len needle0). Intros_p Hn.
  Exists table.
  split_pure_spatial.
  - sep_apply_l_atomic (store_int_undef_store_int (&("shift")) shift); cancel.
  - split_pures; dump_pre_spatial; try assumption; try reflexivity; try lia.
    + match goal with HH : safeExec _ _ _ |- _ => rename HH into Hsafe end.
        unfold generic_match_periodic_from in Hsafe at 1;
        unfold_loop in Hsafe; prog_nf in Hsafe;
        unfold generic_match_periodic_loop_body in Hsafe at 1; prog_nf in Hsafe;
        safe_choice_r Hsafe;
        unfold match_periodic_loop_body in Hsafe at 1; prog_nf in Hsafe;
        safe_choice_l Hsafe;
        try (match goal with Hn : Zlength needle0 = needle_len,
                             Hh : Zlength hay0 = haystack_len |- _ => rewrite Hn, Hh; lia end);
        replace (Z.max suffix memory) with memory in Hsafe by lia;
        unfold generic_match_periodic_from_right, generic_match_periodic_from;
        prog_nf; eapply safeExec_proequiv; [| exact Hsafe];
        apply common_step_equiv; intros [[pos2 mem2] | res]; simpl; reflexivity
      .
    + unfold matched_range, match_cond; intros k Hk.
      match goal with Hmem : periodic_memory_match _ _ _ _ _ |- _ =>
        destruct Hmem as [_ [_ Hmem]];
        apply (f_equal (fun xs => Znth k xs 0)) in Hmem;
        rewrite Znth_sublist0 in Hmem by lia;
        rewrite Znth_sublist in Hmem by lia;
        replace (k + j) with (j + k) in Hmem by lia; exact Hmem
      end.
Qed.

Lemma proof_of_two_way_long_needle_entail_wit_13 : two_way_long_needle_entail_wit_13.
Proof.
  LLM_pre_process ltac:(lia).
  prop_apply_p (UCharArray.full_Zlength needle needle_len needle0). Intros_p Hn.
  Exists table.
  split_pure_spatial.
  - replace (i + j + 1) with (i + 1 + j) by lia.
    cancel (IntArray.full (&("shift_table")) 256 table).
    cancel (UCharArray.full haystack haystack_len hay0).
    cancel (UCharArray.full needle needle_len needle0).
    cancel.
  - split_pures; dump_pre_spatial; try assumption; try reflexivity; try lia.
    + match goal with HH : safeExec _ _ _ |- _ => rename HH into Hsafe end.
        unfold generic_match_periodic_from_right, match_periodic_from_right in Hsafe;
        prog_nf in Hsafe; unfold match_right in Hsafe at 1;
        unfold_loop in Hsafe; prog_nf in Hsafe;
        unfold match_right_f in Hsafe at 1; prog_nf in Hsafe;
        safe_choice_l Hsafe;
        [ unfold continue in Hsafe; prog_nf in Hsafe;
          unfold generic_match_periodic_from_right, match_periodic_from_right, match_right;
          prog_nf; exact Hsafe
        | split; [match goal with Hn : Zlength needle0 = needle_len |- _ => rewrite Hn; lia end | unfold match_cond; replace (j+i) with (i+j) by lia; assumption] ]
      .
    + unfold matched_range in *; intros k Hk.
      destruct (Z.eq_dec k i) as [Heq | Hneq].
      * subst k; unfold match_cond; replace (j+i) with (i+j) by lia; assumption.
      * match goal with Hr : forall k : Z, _ -> match_cond _ _ _ k |- _ => apply Hr; lia end.
Qed.

Lemma proof_of_two_way_long_needle_entail_wit_14 : two_way_long_needle_entail_wit_14.
Proof.
  LLM_pre_process ltac:(lia).
  prop_apply_p (UCharArray.full_Zlength needle needle_len needle0). Intros_p Hn.
  assert (Hlen : Zlength needle0 = needle_len) by assumption.
  assert (i = needle_len - 1) by lia; subst i.
  Exists table.
  split_pure_spatial.
  { cancel (IntArray.full (&("shift_table")) 256 table).
    cancel (UCharArray.full haystack haystack_len hay0).
    cancel (UCharArray.full needle needle_len needle0).
    cancel. }
  split_pures; dump_pre_spatial; try assumption; try lia.
  - match goal with HH : safeExec _ _ _ |- _ => rename HH into Hsafe end.
    unfold generic_match_periodic_from_right, match_periodic_from_right in Hsafe;
    prog_nf in Hsafe; unfold match_right in Hsafe at 1;
    unfold_loop in Hsafe; prog_nf in Hsafe;
    unfold match_right_f in Hsafe at 1; prog_nf in Hsafe;
    safe_choice_l Hsafe.
    2: { split; [lia | assumption]. }
    unfold continue in Hsafe; prog_nf in Hsafe.
    replace (needle_len - 1 + 1) with needle_len in Hsafe by lia.
    unfold_loop in Hsafe; prog_nf in Hsafe;
    unfold match_right_f in Hsafe at 1; prog_nf in Hsafe;
    safe_choice_r Hsafe.
    2: { left; lia. }
    unfold break in Hsafe; prog_nf in Hsafe;
    unfold match_periodic_after_right in Hsafe at 1; prog_nf in Hsafe;
    safe_choice_l Hsafe; try (rewrite Hlen; reflexivity).
    unfold generic_match_periodic_from_left; exact Hsafe.
  - unfold matched_range in *; intros k Hk.
    destruct (Z.eq_dec k (needle_len-1)).
    + subst k; assumption.
    + match goal with Hr : forall k : Z, _ -> match_cond _ _ _ k |- _ => apply Hr; lia end.
Qed.

Lemma proof_of_two_way_long_needle_entail_wit_15 : two_way_long_needle_entail_wit_15.
Proof.
  LLM_pre_process ltac:(lia).
  prop_apply_p (UCharArray.full_Zlength needle needle_len needle0). Intros_p Hn.
  Exists table.
  split_pure_spatial.
  - replace (i + -1) with (i - 1) by lia.
    replace (i + j + -1) with (i - 1 + j) by lia.
    cancel (IntArray.full (&("shift_table")) 256 table).
    cancel (UCharArray.full haystack haystack_len hay0).
    cancel (UCharArray.full needle needle_len needle0).
    cancel.
  - split_pures; dump_pre_spatial; try assumption; try reflexivity; try lia.
    + match goal with HH : safeExec _ _ _ |- _ => rename HH into Hsafe end.
        unfold generic_match_periodic_from_left, match_periodic_from_left in Hsafe;
        prog_nf in Hsafe; unfold match_left in Hsafe at 1;
        unfold_loop in Hsafe; prog_nf in Hsafe;
        unfold match_left_f in Hsafe at 1; prog_nf in Hsafe;
        safe_choice_l Hsafe;
        [ unfold continue in Hsafe; prog_nf in Hsafe;
          unfold generic_match_periodic_from_left, match_periodic_from_left, match_left;
          prog_nf; exact Hsafe
        | split; [lia | unfold match_cond; replace (j+i) with (i+j) by lia; assumption] ]
      .
    + unfold matched_range in *; intros k Hk.
      destruct (Z.eq_dec k i) as [Heq | Hneq].
      * subst k; unfold match_cond; replace (j+i) with (i+j) by lia; assumption.
      * match goal with Hr : forall k : Z, _ -> match_cond _ _ _ k |- _ => apply Hr; lia end.
Qed.

(* Provided by proof_auto.
Lemma proof_of_two_way_long_needle_entail_wit_16 : two_way_long_needle_entail_wit_16.
Proof.
pre_process.
    try replace (i + j + 1) with (i + 1 + j) by lia.
    try replace (i + j + -1) with (i - 1 + j) by lia.
    try replace (i + -1) with (i - 1) by lia.
  Exists table_2.
  sep_apply (store_ptr_undef_store_ptr (&("pneedle"))
    (needle_pre + i * sizeof(UCHAR))).
  sep_apply (store_ptr_undef_store_ptr (&("phaystack"))
    (haystack_pre + (i + j) * sizeof(UCHAR))).
  sep_apply (IntArray.full_to_undef_full (&("shift_table")) 256 table_2).
  try split_pure_spatial; try cancel; try split_pures; try dump_pre_spatial; try assumption; try reflexivity; try lia.
Qed.
*)

Lemma proof_of_two_way_long_needle_entail_wit_17_1 : two_way_long_needle_entail_wit_17_1.
Proof.
  LLM_pre_process ltac:(lia).
  prop_apply_p (UCharArray.full_Zlength haystack haystack_len hay0). Intros_p Hh.
  prop_apply_p (UCharArray.full_Zlength needle needle_len needle0). Intros_p Hn.
  Exists table.
  sep_apply_l_atomic (store_int_undef_store_int (&("i")) i).
  first [split_pure_spatial; [try cancel | split_pures; dump_pre_spatial; try assumption; try reflexivity; try lia; revgoals] | cancel].
  {
    unfold periodic_memory_match.
    split.
    - exact (proj1 (PreH5 PreH6)).
    - split.
      + right. lia.
      + apply (proj2 (list_eq_ext _ _ 0)).
        split.
        * rewrite !Zlength_sublist by (split; lia). lia.
        * intros q Hq.
          assert (Hqlen : q < needle_len - mp).
          { rewrite Zlength_sublist in Hq by (split; lia). lia. }
          rewrite Znth_sublist0 by lia.
          rewrite Znth_sublist by lia.
          pose proof (proj1 (PreH5 PreH6)) as Hperiod.
          destruct Hperiod as [_ Hperiod].
          rewrite (Hperiod q ltac:(lia) ltac:(lia)).
          unfold matched_range, match_cond in PreH8.
          pose proof (proj2 (PreH5 PreH6)) as Hcut.
          specialize (PreH8 (q + mp) ltac:(lia)).
          replace (q + (j + mp)) with (j + (q + mp)) by lia.
          exact PreH8.
  }
  match goal with Hs : safeExec _ _ _ |- _ => rename Hs into Hexec end.
  unfold generic_match_periodic_from_left in Hexec. prog_nf in Hexec.
  unfold match_periodic_from_left in Hexec. prog_nf in Hexec.
  unfold match_left in Hexec. prog_nf in Hexec.
  unfold_loop in Hexec. prog_nf in Hexec.
  unfold match_left_f in Hexec at 1.
  prog_nf in Hexec.
  safe_choice_r Hexec.
  - prog_nf in Hexec.
    unfold match_periodic_after_left in Hexec. prog_nf in Hexec.
    unfold break in Hexec. prog_nf in Hexec.
    safe_choice_r Hexec; try lia.
    unfold continue in Hexec.
    prog_nf in Hexec.
    replace ((Zlength needle0 - mp)) with ((needle_len - mp)) in Hexec by lia.
    exact Hexec.
  - right. unfold match_cond.
    replace (j + i) with (i + j) by lia.
    exact PreH2.
Qed.

Lemma proof_of_two_way_long_needle_entail_wit_17_2 : two_way_long_needle_entail_wit_17_2.
Proof.
  LLM_pre_process ltac:(lia).
  prop_apply_p (UCharArray.full_Zlength haystack haystack_len hay0). Intros_p Hh.
  prop_apply_p (UCharArray.full_Zlength needle needle_len needle0). Intros_p Hn.
  Exists table.
  sep_apply_l_atomic (store_int_undef_store_int (&("i")) i).
  first [split_pure_spatial; [try cancel | split_pures; dump_pre_spatial; try assumption; try reflexivity; try lia; revgoals] | cancel].
  - unfold periodic_memory_match.
    split; [exact (proj1 (PreH5 PreH6)) |].
    split; [left; reflexivity |].
    rewrite !Zsublist_nil by lia.
    reflexivity.
  - match goal with Hs : safeExec _ _ _ |- _ => rename Hs into Hexec end.
  unfold generic_match_periodic_from_right in Hexec. prog_nf in Hexec.
    unfold match_periodic_from_right in Hexec. prog_nf in Hexec.
    unfold match_right in Hexec. prog_nf in Hexec.
    unfold_loop in Hexec. prog_nf in Hexec.
    unfold match_right_f in Hexec at 1.
    prog_nf in Hexec.
    safe_choice_r Hexec.
    + prog_nf in Hexec.
      unfold break in Hexec.
      prog_nf in Hexec.
      unfold match_periodic_after_right in Hexec. prog_nf in Hexec.
      safe_choice_r Hexec; try lia.
      unfold continue in Hexec.
      prog_nf in Hexec.
      replace (j + (i - suffix + 1)) with (j + i - suffix + 1) by lia.
      exact Hexec.
    + right. unfold match_cond.
      replace (j + i) with (i + j) by lia.
      exact PreH2.
Qed.

Lemma proof_of_two_way_long_needle_entail_wit_17_3 : two_way_long_needle_entail_wit_17_3.
Proof.
  LLM_pre_process ltac:(lia).
  prop_apply_p (UCharArray.full_Zlength haystack haystack_len hay0). Intros_p Hh.
  prop_apply_p (UCharArray.full_Zlength needle needle_len needle0). Intros_p Hn.
  assert (Hskip_bound_len : j + shift <= haystack_len).
  {
    pose proof PreH5 as Hskip.
    unfold valid_skip in Hskip.
    destruct Hskip as [_ [Hbound _]].
    rewrite Hh in Hbound.
    exact Hbound.
  }
  assert (Hloop_bound_len :
    j + Zlength needle0 <= Zlength hay0).
  {
    rewrite Hh, Hn.
    lia.
  }
  Exists table.
  sep_apply_l_atomic (store_int_undef_store_int (&("shift")) shift).
  first [split_pure_spatial; [try cancel | split_pures; dump_pre_spatial; try assumption; try reflexivity; try lia; revgoals] | cancel].
  - unfold periodic_memory_match.
    split; [exact (proj1 (PreH2 PreH3)) |].
    split; [left; reflexivity |].
    rewrite !Zsublist_nil by lia.
    reflexivity.
  - match goal with Hs : safeExec _ _ _ |- _ => rename Hs into Hexec end.
  unfold generic_match_periodic_from in Hexec. prog_nf in Hexec.
    unfold_loop in Hexec. prog_nf in Hexec.
    unfold generic_match_periodic_loop_body in Hexec at 1.
    prog_nf in Hexec.
    safe_choice_l Hexec.
    + prog_nf in Hexec. eapply (@safeExec_any_bind _ _ Z _ _ _ shift) in Hexec.
        safe_step Hexec.
        unfold continue in Hexec.
        prog_nf in Hexec.
        unfold generic_match_periodic_from.
        exact Hexec.
Qed.

Lemma proof_of_two_way_long_needle_entail_wit_18_1 : two_way_long_needle_entail_wit_18_1.
Proof.
  LLM_pre_process ltac:(lia).
  prop_apply_p (UCharArray.full_Zlength haystack haystack_len hay0). Intros_p Hh.
  prop_apply_p (UCharArray.full_Zlength needle needle_len needle0). Intros_p Hn.
  assert (Hneedle_len : Zlength needle0 = needle_len).
  {
    match goal with
    | Hlen : Zlength needle0 = needle_len |- _ => exact Hlen
    end.
  }
  Exists table.
  first [split_pure_spatial; [try cancel | split_pures; dump_pre_spatial; try assumption; try reflexivity; try lia; revgoals] | cancel].
  match goal with Hs : safeExec _ _ _ |- _ => rename Hs into Hexec end.
  unfold applyf, maketuple in Hexec. prog_nf in Hexec.
  simpl in Hexec.
  unfold generic_match_phase in Hexec.
  prog_nf in Hexec.
  safe_choice_r Hexec.
  - replace (Z.max suffix (Zlength needle0 - suffix) + 1)
      with (suffix + 1) in Hexec by (rewrite Hneedle_len; lia).
    exact Hexec.
  - unfold repetitive_split, memcmp_result, memcmp_eq in *.
    intro Hr.
    apply PreH2.
    apply PreH3.
    replace (0 + suffix) with suffix by lia.
    replace (mp + suffix) with (suffix + mp) by lia.
    exact Hr.
Qed.

Lemma proof_of_two_way_long_needle_entail_wit_18_2 : two_way_long_needle_entail_wit_18_2.
Proof.
  LLM_pre_process ltac:(lia).
  prop_apply_p (UCharArray.full_Zlength needle needle_len needle0). Intros_p Hn.
  assert (Hneedle_len : Zlength needle0 = needle_len).
  {
    match goal with
    | Hlen : Zlength needle0 = needle_len |- _ => exact Hlen
    end.
  }
  Exists table.
  first [split_pure_spatial; [try cancel | split_pures; dump_pre_spatial; try assumption; try reflexivity; try lia; revgoals] | cancel].
  - assert (1 <= suffix) by (
      unfold memcmp_result, memcmp_eq in PreH3;
      destruct (Z.eq_dec suffix 0); subst;
      [ exfalso; apply PreH2; apply PreH3; rewrite !Zsublist_nil by lia; reflexivity
      | lia ]).
    lia.
  - assert (1 <= suffix) by (
      unfold memcmp_result, memcmp_eq in PreH3;
      destruct (Z.eq_dec suffix 0); subst;
      [ exfalso; apply PreH2; apply PreH3; rewrite !Zsublist_nil by lia; reflexivity
      | lia ]).
    lia.
  - match goal with Hs : safeExec _ _ _ |- _ => rename Hs into Hexec end.
  unfold applyf, maketuple in Hexec. prog_nf in Hexec.
    simpl in Hexec.
    unfold generic_match_phase in Hexec.
    prog_nf in Hexec.
    safe_choice_r Hexec.
    + replace (Z.max suffix (Zlength needle0 - suffix) + 1)
        with (needle_len - suffix + 1) in Hexec by (rewrite Hneedle_len; lia).
      exact Hexec.
    + unfold repetitive_split, memcmp_result, memcmp_eq in *.
      intro Hr.
      apply PreH2.
      apply PreH3.
      replace (0 + suffix) with suffix by lia.
      replace (mp + suffix) with (suffix + mp) by lia.
      exact Hr.
Qed.

Lemma proof_of_two_way_long_needle_entail_wit_19 : two_way_long_needle_entail_wit_19.
Proof.
  LLM_pre_process ltac:(lia).
  prop_apply_p (UCharArray_full_Znth_range haystack haystack_len hay0 (j + needle_len - 1) ltac:(lia)). Intros_p Hrng.
  Exists table.
  sep_apply_l_atomic (UCharArray.full_split_to_missing_i haystack (j + needle_len - 1) haystack_len hay0 0 ltac:(lia)).
  first [split_pure_spatial; [try cancel | split_pures; dump_pre_spatial; try assumption; try reflexivity; try lia; revgoals] | cancel].
Qed.

Lemma proof_of_two_way_long_needle_entail_wit_20 : two_way_long_needle_entail_wit_20.
Proof.
  LLM_pre_process ltac:(lia).
  try rewrite replace_Znth_Znth by lia.
  prop_apply_p (UCharArray.full_Zlength haystack haystack_len hay0). Intros_p Hh.
  prop_apply_p (UCharArray.full_Zlength needle needle_len needle0). Intros_p Hn.
  assert (Hhay_len : Zlength hay0 = haystack_len).
  {
    match goal with
    | Hlen : Zlength hay0 = haystack_len |- _ => exact Hlen
    end.
  }
  assert (Hneedle_len : Zlength needle0 = needle_len).
  {
    match goal with
    | Hlen : Zlength needle0 = needle_len |- _ => exact Hlen
    end.
  }
  Exists table.
  first [split_pure_spatial; [try cancel | split_pures; dump_pre_spatial; try assumption; try reflexivity; try lia; revgoals] | cancel].
  match goal with Htab : shift_table_sound _ _ _ |- _ => destruct Htab as [_ Hsound] end.
  specialize (Hsound j (Znth (Znth (j + needle_len - 1) hay0 0) table 0)).
  specialize (Hsound ltac:(split; [lia | rewrite Hhay_len, Hneedle_len; lia])
    ltac:(rewrite Hneedle_len; reflexivity)).
  destruct Hsound as [[Hz _] | Hskip].
  - rewrite Hz in PreH1. lia.
  - exact Hskip.
Qed.

Lemma proof_of_two_way_long_needle_entail_wit_21 : two_way_long_needle_entail_wit_21.
Proof.
  LLM_pre_process ltac:(lia).
  try rewrite replace_Znth_Znth by lia.
  prop_apply_p (UCharArray.full_Zlength haystack haystack_len hay0). Intros_p Hh.
  prop_apply_p (UCharArray.full_Zlength needle needle_len needle0). Intros_p Hn.
  assert (Hhay_len : Zlength hay0 = haystack_len).
  {
    match goal with
    | Hlen : Zlength hay0 = haystack_len |- _ => exact Hlen
    end.
  }
  assert (Hneedle_len : Zlength needle0 = needle_len).
  {
    match goal with
    | Hlen : Zlength needle0 = needle_len |- _ => exact Hlen
    end.
  }
  Exists table.
  first [split_pure_spatial; [try cancel | split_pures; dump_pre_spatial; try assumption; try reflexivity; try lia; revgoals] | cancel].
  - match goal with Htab : shift_table_sound _ _ _ |- _ => destruct Htab as [_ Hsound] end.
    specialize (Hsound j (Znth (Znth (j + needle_len - 1) hay0 0) table 0)).
    specialize (Hsound ltac:(split; [lia | rewrite Hhay_len, Hneedle_len; lia])
      ltac:(rewrite Hneedle_len; reflexivity)).
    destruct Hsound as [[_ Hmatch] | Hskip].
    + rewrite Hneedle_len in Hmatch. exact Hmatch.
    + unfold valid_skip in Hskip. lia.
  - match goal with Htab : shift_table_sound _ _ _ |- _ => destruct Htab as [_ Hsound] end.
    specialize (Hsound j (Znth (Znth (j + needle_len - 1) hay0 0) table 0)).
    specialize (Hsound ltac:(split; [lia | rewrite Hhay_len, Hneedle_len; lia])
      ltac:(rewrite Hneedle_len; reflexivity)).
    destruct Hsound as [[Hz _] | Hskip].
    + exact Hz.
    + unfold valid_skip in Hskip. lia.
Qed.

Lemma proof_of_two_way_long_needle_entail_wit_22 : two_way_long_needle_entail_wit_22.
Proof.
  LLM_pre_process ltac:(lia).
  prop_apply_p (UCharArray.full_Zlength haystack haystack_len hay0). Intros_p Hh.
  prop_apply_p (UCharArray.full_Zlength needle needle_len needle0). Intros_p Hn.
  assert (Hhay_len : Zlength hay0 = haystack_len).
  {
    match goal with
    | Hlen : Zlength hay0 = haystack_len |- _ => exact Hlen
    end.
  }
  assert (Hneedle_len : Zlength needle0 = needle_len).
  {
    match goal with
    | Hlen : Zlength needle0 = needle_len |- _ => exact Hlen
    end.
  }
  Exists table.
  sep_apply_l_atomic (store_int_undef_store_int (&("shift")) shift).
  first [split_pure_spatial; [try cancel | split_pures; dump_pre_spatial; try assumption; try reflexivity; try lia; revgoals] | cancel].
  match goal with Hs : safeExec _ _ _ |- _ => rename Hs into Hexec end.
  unfold generic_match_from in Hexec. prog_nf in Hexec.
  unfold_loop in Hexec. prog_nf in Hexec.
  unfold generic_match_loop_body in Hexec at 1.
  prog_nf in Hexec.
  apply safeExec_choice_r in Hexec.
  unfold match_loop_body in Hexec at 1; prog_nf in Hexec.
  safe_choice_l Hexec; [|rewrite Hneedle_len,Hhay_len;lia].
  unfold generic_match_from_right.
  prog_nf in Hexec.
  eapply safeExec_proequiv; [|exact Hexec].
  unfold generic_match_after_right, generic_match_from_left,
    generic_match_after_left, generic_match_from, continue, break.
  repeat first [reflexivity | progress prog_nf | apply common_step_equiv; intro | apply choice_case_equiv].
Qed.

Lemma proof_of_two_way_long_needle_entail_wit_23 : two_way_long_needle_entail_wit_23.
Proof.
  LLM_pre_process ltac:(lia).
  prop_apply_p (UCharArray.full_Zlength needle needle_len needle0). Intros_p Hn.
  assert (Hneedle_len : Zlength needle0 = needle_len).
  {
    match goal with
    | Hlen : Zlength needle0 = needle_len |- _ => exact Hlen
    end.
  }
  Exists table.
  split_pure_spatial; [ | split_pures; dump_pre_spatial; try assumption; try reflexivity; try lia; revgoals].
  - replace (i + j + 1) with (i + 1 + j) by lia.
    cancel (IntArray.full (&("shift_table")) 256 table).
    cancel (UCharArray.full haystack haystack_len hay0).
    cancel (UCharArray.full needle needle_len needle0).
    cancel.
  - match goal with Hs : safeExec _ _ _ |- _ => rename Hs into Hexec end.
    unfold generic_match_from_right in Hexec at 1; prog_nf in Hexec.
    unfold match_right in Hexec at 1; prog_nf in Hexec.
    unfold_loop in Hexec; prog_nf in Hexec.
    unfold match_right_f in Hexec at 1; prog_nf in Hexec.
    safe_choice_l Hexec.
    + unfold continue in Hexec at 1; prog_nf in Hexec.
      unfold generic_match_from_right.
      unfold match_right.
      exact Hexec.
    + split.
      * rewrite Hneedle_len; lia.
      * unfold match_cond.
        replace (j + i) with (i + j) by lia.
        exact PreH1.
Qed.

Lemma proof_of_two_way_long_needle_entail_wit_24 : two_way_long_needle_entail_wit_24.
Proof.
  LLM_pre_process ltac:(lia).
  prop_apply_p (UCharArray.full_Zlength needle needle_len needle0). Intros_p Hn.
  assert (Hneedle_len : Zlength needle0 = needle_len).
  {
    match goal with
    | Hlen : Zlength needle0 = needle_len |- _ => exact Hlen
    end.
  }
  assert (i = needle_len - 1) by lia.
  subst i.
  Exists table.
  first [split_pure_spatial; [try cancel | split_pures; dump_pre_spatial; try assumption; try reflexivity; try lia; revgoals] | cancel].
  { cancel (&("pneedle") # Ptr |-> (needle + (suffix - 1) * sizeof(UCHAR))).
    cancel (&("phaystack") # Ptr |-> (haystack + (suffix - 1 + j) * sizeof(UCHAR))).
    cancel. }
  match goal with Hs : safeExec _ _ _ |- _ => rename Hs into Hexec end.
  unfold generic_match_from_right in Hexec. prog_nf in Hexec.
  unfold match_right in Hexec. prog_nf in Hexec.
  unfold_loop in Hexec. prog_nf in Hexec.
  unfold match_right_f in Hexec at 1.
  prog_nf in Hexec.
  safe_choice_l Hexec.
  2: { split; [rewrite Hneedle_len; lia |].
       match goal with Hlast : match_cond _ _ _ (needle_len - 1) |- _ => exact Hlast end. }
  unfold continue in Hexec at 1; prog_nf in Hexec.
  replace (needle_len - 1 + 1) with needle_len in Hexec by lia.
  unfold_loop in Hexec; prog_nf in Hexec.
  unfold match_right_f in Hexec at 1; prog_nf in Hexec.
  safe_choice_r Hexec; [|left; rewrite Hneedle_len;lia].
  unfold break in Hexec at 1; prog_nf in Hexec.
  unfold generic_match_after_right in Hexec at 1; prog_nf in Hexec.
  safe_choice_l Hexec; try lia.
  exact Hexec.
Qed.

Lemma proof_of_two_way_long_needle_entail_wit_25 : two_way_long_needle_entail_wit_25.
Proof.
  LLM_pre_process ltac:(lia).
  Exists table.
  split_pure_spatial; [ | split_pures; dump_pre_spatial; try assumption; try reflexivity; try lia; revgoals].
  - replace (i + -1) with (i - 1) by lia.
    replace (i + j + -1) with (i - 1 + j) by lia.
    cancel (IntArray.full (&("shift_table")) 256 table).
    cancel (UCharArray.full haystack haystack_len hay0).
    cancel (UCharArray.full needle needle_len needle0).
    cancel.
  - match goal with Hs : safeExec _ _ _ |- _ => rename Hs into Hexec end.
    unfold generic_match_from_left in Hexec at 1.
    prog_nf in Hexec.
    unfold match_left in Hexec at 1.
    prog_nf in Hexec.
    unfold_loop in Hexec.
    prog_nf in Hexec.
    unfold match_left_f in Hexec at 1.
    prog_nf in Hexec.
    safe_choice_l Hexec.
    + unfold continue in Hexec at 1.
      prog_nf in Hexec.
      unfold generic_match_from_left.
      prog_nf.
      unfold match_left.
      exact Hexec.
    + split.
      * lia.
      * unfold match_cond.
        replace (j + i) with (i + j) by lia.
        exact PreH1.
Qed.

Lemma proof_of_two_way_long_needle_entail_wit_26_1 : two_way_long_needle_entail_wit_26_1.
Proof.
  LLM_pre_process ltac:(lia).
  Exists table.
  sep_apply_l_atomic (store_int_undef_store_int (&("i")) i).
  first [split_pure_spatial; [try cancel | split_pures; dump_pre_spatial; try assumption; try reflexivity; try lia; revgoals] | cancel].
  match goal with Hs : safeExec _ _ _ |- _ => rename Hs into Hexec end.
  unfold generic_match_from_left in Hexec at 1.
  prog_nf in Hexec.
  unfold match_left in Hexec at 1.
  prog_nf in Hexec.
  unfold_loop in Hexec.
  prog_nf in Hexec.
  unfold match_left_f in Hexec at 1.
  prog_nf in Hexec.
  safe_choice_r Hexec.
  - unfold break in Hexec at 1.
    prog_nf in Hexec.
    unfold generic_match_after_left in Hexec at 1.
    prog_nf in Hexec.
    safe_choice_r Hexec; try lia.
    exact Hexec.
  - right.
    unfold match_cond.
    replace (j + i) with (i + j) by lia.
    exact PreH2.
Qed.

Lemma proof_of_two_way_long_needle_entail_wit_26_2 : two_way_long_needle_entail_wit_26_2.
Proof.
  LLM_pre_process ltac:(lia).
  prop_apply_p (UCharArray.full_Zlength needle needle_len needle0). Intros_p Hn.
  Exists table.
  sep_apply_l_atomic (store_int_undef_store_int (&("i")) i).
  first [split_pure_spatial; [try cancel | split_pures; dump_pre_spatial; try assumption; try reflexivity; try lia; revgoals] | cancel].
  - match goal with Hs : safeExec _ _ _ |- _ => rename Hs into Hexec end.
  unfold generic_match_from_right in Hexec. prog_nf in Hexec.
    unfold match_right in Hexec. prog_nf in Hexec.
    unfold_loop in Hexec. prog_nf in Hexec.
    unfold match_right_f in Hexec at 1.
    prog_nf in Hexec.
    safe_choice_r Hexec.
    + prog_nf in Hexec.
      unfold break in Hexec.
      prog_nf in Hexec.
      unfold generic_match_after_right in Hexec. prog_nf in Hexec.
      safe_choice_r Hexec; try lia.
      unfold continue in Hexec.
      prog_nf in Hexec.
      replace (j + (i - suffix + 1)) with (j + i - suffix + 1) by lia.
      exact Hexec.
      all: try lia.
      all: try (match goal with
        | Hlen : Zlength ?xs = ?n |- _ =>
            rewrite Hlen; lia
        end).
    + right. unfold match_cond.
      replace (j + i) with (i + j) by lia.
      exact PreH2.
Qed.

Lemma proof_of_two_way_long_needle_entail_wit_26_3 : two_way_long_needle_entail_wit_26_3.
Proof.
  LLM_pre_process ltac:(lia).
  prop_apply_p (UCharArray.full_Zlength haystack haystack_len hay0). Intros_p Hh.
  prop_apply_p (UCharArray.full_Zlength needle needle_len needle0). Intros_p Hn.
  assert (Hskip_bound_len : j + shift <= haystack_len).
  {
    pose proof PreH2 as Hskip.
    unfold valid_skip in Hskip.
    destruct Hskip as [_ [Hbound _]].
    match goal with
    | Hlen : Zlength hay0 = haystack_len |- _ =>
        rewrite <- Hlen; exact Hbound
    end.
  }
  assert (Hloop_bound_len :
    j + Zlength needle0 <= Zlength hay0).
  {
    match goal with
    | Hhay : Zlength hay0 = haystack_len,
      Hneedle : Zlength needle0 = needle_len |- _ =>
        rewrite Hhay, Hneedle; lia
    end.
  }
  Exists table.
  sep_apply_l_atomic (store_int_undef_store_int (&("shift")) shift).
  first [split_pure_spatial; [try cancel | split_pures; dump_pre_spatial; try assumption; try reflexivity; try lia; revgoals] | cancel].
  - match goal with Hs : safeExec _ _ _ |- _ => rename Hs into Hexec end.
  unfold generic_match_from in Hexec. prog_nf in Hexec.
    unfold_loop in Hexec. prog_nf in Hexec.
    unfold generic_match_loop_body in Hexec at 1.
    prog_nf in Hexec.
    safe_choice_l Hexec.
    + prog_nf in Hexec. eapply (@safeExec_any_bind _ _ Z _ _ _ shift) in Hexec.
        safe_step Hexec.
        unfold continue in Hexec.
        prog_nf in Hexec.
        unfold generic_match_from.
        exact Hexec.
Qed.

Lemma proof_of_two_way_long_needle_return_wit_1 : two_way_long_needle_return_wit_1.
Proof.
  LLM_pre_process ltac:(lia).
  prop_apply_p (UCharArray.full_Zlength haystack haystack_len hay0). Intros_p Hh.
  prop_apply_p (UCharArray.full_Zlength needle needle_len needle0). Intros_p Hn.
  assert (Hhay_len : Zlength hay0 = haystack_len) by
    (match goal with Hlen : Zlength hay0 = haystack_len |- _ => exact Hlen end).
  assert (Hneedle_len : Zlength needle0 = needle_len) by
    (match goal with Hlen : Zlength needle0 = needle_len |- _ => exact Hlen end).
  try split_pure_spatial; try cancel; try split_pures; try dump_pre_spatial; try assumption; try reflexivity; try lia.
  unfold generic_match_periodic_from in PreH2.
  unfold_loop in PreH2.
  unfold generic_match_periodic_loop_body in PreH2 at 1.
  prog_nf in PreH2.
  safe_choice_r PreH2.
  unfold match_periodic_loop_body in PreH2 at 1; prog_nf in PreH2.
  safe_choice_r PreH2; try (rewrite Hneedle_len, Hhay_len; lia).
  unfold break in PreH2.
  prog_nf in PreH2.
  unfold uchar_ptr_option_repr.
  simpl.
  exact PreH2.
Qed.

Lemma proof_of_two_way_long_needle_return_wit_2 : two_way_long_needle_return_wit_2.
Proof.
  LLM_pre_process ltac:(lia).
  prop_apply_p (UCharArray.full_Zlength haystack haystack_len hay0). Intros_p Hh.
  prop_apply_p (UCharArray.full_Zlength needle needle_len needle0). Intros_p Hn.
  assert (Hhay_len : Zlength hay0 = haystack_len) by
    (match goal with Hlen : Zlength hay0 = haystack_len |- _ => exact Hlen end).
  assert (Hneedle_len : Zlength needle0 = needle_len) by
    (match goal with Hlen : Zlength needle0 = needle_len |- _ => exact Hlen end).
  try split_pure_spatial; try cancel; try split_pures; try dump_pre_spatial; try assumption; try reflexivity; try lia.
  unfold generic_match_from in PreH2.
  unfold_loop in PreH2.
  unfold generic_match_loop_body in PreH2 at 1.
  prog_nf in PreH2.
  safe_choice_r PreH2.
  unfold match_loop_body in PreH2 at 1; prog_nf in PreH2.
  safe_choice_r PreH2; try (rewrite Hneedle_len, Hhay_len; lia).
  unfold break in PreH2.
  prog_nf in PreH2.
  unfold uchar_ptr_option_repr.
  simpl.
  exact PreH2.
Qed.

Lemma proof_of_two_way_long_needle_return_wit_3 : two_way_long_needle_return_wit_3.
Proof.
  LLM_pre_process ltac:(lia).
  subst i.
  first [split_pure_spatial; [try cancel | split_pures; dump_pre_spatial; try assumption; try reflexivity; try lia; revgoals] | cancel].
  match goal with Hs : safeExec _ _ _ |- _ => rename Hs into Hexec end.
  unfold generic_match_from_left in Hexec. prog_nf in Hexec.
  unfold match_left in Hexec. prog_nf in Hexec.
  unfold_loop in Hexec. prog_nf in Hexec.
  unfold match_left_f in Hexec at 1.
  prog_nf in Hexec.
  safe_choice_r Hexec; try lia.
  unfold break in Hexec.
  prog_nf in Hexec.
  unfold generic_match_after_left in Hexec. prog_nf in Hexec.
  safe_choice_l Hexec; try lia.
  unfold break in Hexec.
  prog_nf in Hexec.
  unfold uchar_ptr_option_repr.
  destruct (Z.eq_dec (haystack + j * 1) NULL) as [Heq | Hneq].
  - change (haystack + j * 1 = 0) in Heq.
    lia.
  - rewrite Z.div_1_r.
    replace (haystack + j * 1 - haystack) with j by lia.
    exact Hexec.
Qed.

Lemma proof_of_two_way_long_needle_return_wit_4 : two_way_long_needle_return_wit_4.
Proof.
  LLM_pre_process ltac:(lia).
  first [split_pure_spatial; [try cancel | split_pures; dump_pre_spatial; try assumption; try reflexivity; try lia; revgoals] | cancel].
  match goal with Hs : safeExec _ _ _ |- _ => rename Hs into Hexec end.
  unfold generic_match_periodic_from_left in Hexec. prog_nf in Hexec.
  unfold match_periodic_from_left in Hexec. prog_nf in Hexec.
  unfold match_left in Hexec. prog_nf in Hexec.
  unfold_loop in Hexec. prog_nf in Hexec.
  unfold match_left_f in Hexec at 1.
  prog_nf in Hexec.
  safe_choice_r Hexec; try lia.
  unfold break in Hexec.
  prog_nf in Hexec.
  unfold match_periodic_after_left in Hexec. prog_nf in Hexec.
  safe_choice_l Hexec; try lia.
  unfold break in Hexec.
  prog_nf in Hexec.
  unfold uchar_ptr_option_repr.
  destruct (Z.eq_dec (haystack + j * 1) NULL) as [Heq | Hneq].
  - change (haystack + j * 1 = 0) in Heq.
    lia.
  - rewrite Z.div_1_r.
    replace (haystack + j * 1 - haystack) with j by lia.
    exact Hexec.
Qed.

Lemma proof_of_two_way_long_needle_partial_solve_wit_1_pure : two_way_long_needle_partial_solve_wit_1_pure.
Proof.
  LLM_pre_process ltac:(lia).
Qed.

Lemma proof_of_two_way_long_needle_low_level_spec_entail_high_level_spec : two_way_long_needle_low_level_spec_entail_high_level_spec.
Proof.
  LLM_pre_process ltac:(lia).
  prop_apply_p (UCharArray.full_Zlength needle needle_len needle0). Intros_p Hlen.
  assert (Hnonempty : needle0 <> nil).
  { intro E; subst needle0; rewrite Zlength_nil in *; lia. }
  pose proof (two_way_generic_prog_sound hay0 needle0) as Hsound.
  Exists hay0 needle0 hn nn.
  Exists (MonadErr.nrm (two_way_generic_prog hay0 needle0) tt).
  split_pure_spatial.
  - cancel (UCharArray.full haystack haystack_len hay0).
    cancel (UCharArray.full needle needle_len needle0).
    Intros_r retval. apply_sepcon_adjoint. Intros_p Hhay. Intros_p Hneedle. Intros_p Hret.
    Exists (uchar_ptr_option_repr haystack retval (sizeof (UCHAR))).
    split_pure_spatial; [cancel | split_pures; dump_pre_spatial; try reflexivity].
    match goal with Hret : safeExec ATrue _ _ |- _ =>
      pose proof (Hoare_safeexec_compose _ _ _ Hsound _ _ _ Hret Hnonempty)
        as [st [Hpost _]]; exact Hpost
    end.
  - split_pures; dump_pre_spatial; auto.
    apply safeExec_monad_Atrue_finnal.
    exact (proj2 Hsound tt Hnonempty).
Qed.

Lemma proof_of_two_way_short_needle_low_level_spec_entail_high_level_spec : two_way_short_needle_low_level_spec_entail_high_level_spec.
Proof.
  LLM_pre_process ltac:(lia).
  prop_apply_p (UCharArray.full_Zlength needle needle_len needle0). Intros_p Hlen.
  assert (Hnonempty : needle0 <> nil).
  { intro E; subst needle0; rewrite Zlength_nil in *; lia. }
  pose proof (two_way_generic_prog_sound hay0 needle0) as Hsound.
  Exists hay0 needle0 hn nn.
  Exists (MonadErr.nrm (two_way_generic_prog hay0 needle0) tt).
  split_pure_spatial.
  - cancel (UCharArray.full haystack haystack_len hay0).
    cancel (UCharArray.full needle needle_len needle0).
    Intros_r retval. apply_sepcon_adjoint. Intros_p Hhay. Intros_p Hneedle. Intros_p Hret.
    Exists (uchar_ptr_option_repr haystack retval (sizeof (UCHAR))).
    split_pure_spatial; [cancel | split_pures; dump_pre_spatial; try reflexivity].
    match goal with Hret : safeExec ATrue _ _ |- _ =>
      pose proof (Hoare_safeexec_compose _ _ _ Hsound _ _ _ Hret Hnonempty)
        as [st [Hpost _]]; exact Hpost
    end.
  - split_pures; dump_pre_spatial; auto.
    apply safeExec_monad_Atrue_finnal.
    exact (proj2 Hsound tt Hnonempty).
Qed.

Lemma proof_of_critical_factorization_low_level_spec_entail_bind_spec : critical_factorization_low_level_spec_entail_bind_spec.
Proof.
  LLM_pre_process ltac:(lia).
  Exists needle0 n0 (fun r => weakestpre (f r) X).
  split_pure_spatial.
  - cancel (UCharArray.full needle needle_len needle0).
    cancel (period # Int |->_). Intros_r retval. apply_sepcon_adjoint.
    Intros mp. Exists mp.
    split_pure_spatial; [cancel | split_pures; dump_pre_spatial; try assumption].
    match goal with Hret : safeExec _ (ret _) _ |- _ =>
      destruct Hret as [st [Hpre Hwp]]; unfold safe in Hwp;
      rewrite wp_ret in Hwp; exists st; split; assumption
    end.
  - split_pures; dump_pre_spatial; try assumption.
    match goal with Hbind : safeExec _ (bind _ _) _ |- _ =>
      destruct Hbind as [st [Hpre Hwp]]; unfold safe in Hwp;
      rewrite wp_bind in Hwp; exists st; split; assumption
    end.
Qed.

Lemma proof_of_critical_factorization_low_level_spec_entail_long_needle_bind_spec : critical_factorization_low_level_spec_entail_long_needle_bind_spec.
Proof.
  LLM_pre_process ltac:(lia).
  prop_apply_p (UCharArray.full_Zlength needle needle_len needle0). Intros_p Hlen.
  Exists needle0 n0 (fun r x => weakestpre (f r) X x /\
    (critical_factorization_prog needle0).(MonadErr.nrm) tt r x).
  split_pure_spatial.
  2: { split_pures; dump_pre_spatial; try assumption.
    match goal with Hbind : safeExec _ (bind _ _) _ |- _ =>
      destruct Hbind as [[] [_ Hwp]]; unfold safe in Hwp; rewrite wp_bind in Hwp;
      destruct Hwp as [Herr Hrun]
    end.
    exists tt. split; [exact I|]. split; [exact Herr|].
    intros r st Hr. split; [apply Hrun|]; exact Hr. }
  cancel (UCharArray.full needle needle_len needle0).
    cancel (period # Int |->_). Intros_r retval. apply_sepcon_adjoint. Intros mp.
  match goal with Hret : safeExec _ (ret _) _ |- _ =>
    destruct Hret as [[] [_ Hwp]]; unfold safe in Hwp; rewrite wp_ret in Hwp;
    destruct Hwp as [Hnext Hrun]
  end.
  assert (Hneedle_nonempty : needle0 <> nil).
  {
    intro Hnil.
    subst needle0.
    rewrite Zlength_nil in Hlen.
    lia.
  }
  pose proof
    (critical_factorization_prog_sound
       needle0 Hneedle_nonempty) as Hsound.
  unfold Hoare in Hsound.
  destruct Hsound as [Hsound _].
  specialize (Hsound (maketuple retval mp) tt tt I Hrun).
  assert (Hspec :
    critical_factorization_spec needle0
      (maketuple retval mp)).
  {
    unfold critical_factorization_spec.
    simpl.
    intros Hrep.
    split.
    - unfold pattern_period.
      exact
        (repetitive_split_period needle0 Hneedle_nonempty
           retval mp Hsound Hrep).
    - pose proof Hsound as Hbounds.
      destruct Hbounds as [[minp [Hmin [Hl Hrest]]]].
      split.
      + lia.
      + eapply
          (repetitive_split_l_lt_p needle0
             Hneedle_nonempty retval mp); eauto.
  }
  Exists mp. split_pure_spatial; [cancel | split_pures; dump_pre_spatial; try assumption].
  exists tt. split; [exact I | exact Hnext].
Qed.

(* Provided by the generated auto proof.
Lemma proof_of_two_way_long_needle_entail_wit_16 : two_way_long_needle_entail_wit_16.
Proof.
pre_process.
    try replace (i + j + 1) with (i + 1 + j) by lia.
    try replace (i + j + -1) with (i - 1 + j) by lia.
    try replace (i + -1) with (i - 1) by lia.
  Exists table.
  sep_apply (store_ptr_undef_store_ptr (&("pneedle"))
    (needle + i * sizeof(UCHAR))).
  sep_apply (store_ptr_undef_store_ptr (&("phaystack"))
    (haystack + (i + j) * sizeof(UCHAR))).
  sep_apply (IntArray.full_to_undef_full (&("shift_table")) 256 table).
  try split_pure_spatial; try cancel; try split_pures; try dump_pre_spatial; try assumption; try reflexivity; try lia.
Qed.
*)
