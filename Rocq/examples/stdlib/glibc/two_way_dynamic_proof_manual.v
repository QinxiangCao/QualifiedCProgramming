(* Dynamic-frontier refinement; the high-level algorithm proofs are unchanged. *)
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
From SimpleC.EE.stdlib.glibc Require Import two_way_dynamic_c_program two_way_dynamic_goal.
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



Require SimpleC.EE.stdlib.glibc.two_way_rel_proof_manual.
From SimpleC.EE.stdlib.glibc Require Import two_way_dynamic_lib.
Ltac tw_pose_shift_bound :=
  match goal with
  | Htable : shift_table_sound ?text ?pat ?tbl,
    Hlo : 0 <= Znth ?idx ?text 0,
    Hhi : Znth ?idx ?text 0 < 256 |- _ =>
      pose proof (tw_shift_table_bound pat tbl (Znth idx text 0)
        (proj1 Htable) (conj Hlo Hhi)) as Hprobe_shift_bound
  end.
Lemma proof_of_critical_factorization_entail_wit_1 : critical_factorization_entail_wit_1.
Proof.
exact two_way_rel_proof_manual.proof_of_critical_factorization_entail_wit_1.
all: try entailer!.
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
exact two_way_rel_proof_manual.proof_of_critical_factorization_entail_wit_3.
all: try entailer!.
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
exact two_way_rel_proof_manual.proof_of_critical_factorization_return_wit_1.
all: try entailer!.
Qed.

Lemma proof_of_critical_factorization_return_wit_2 : critical_factorization_return_wit_2.
Proof.
exact two_way_rel_proof_manual.proof_of_critical_factorization_return_wit_2.
all: try entailer!.
Qed.

(* Provided by proof_auto.
Lemma proof_of_two_way_long_needle_safety_wit_65 : two_way_long_needle_safety_wit_65.
Proof.
  LLM_pre_process ltac:(lia).
  assert (0 < suffix).
  { destruct (Z_lt_le_dec 0 suffix); [assumption|].
    assert (suffix = 0) by lia; subst suffix.
    exfalso; apply PreH2.
    unfold memcmp_result, memcmp_eq in PreH3; apply PreH3.
    repeat rewrite Zsublist_nil by lia; reflexivity. }
  cancel.
Qed.
*)

Lemma proof_of_two_way_long_needle_safety_wit_67 : two_way_long_needle_safety_wit_67.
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

Lemma proof_of_two_way_long_needle_entail_wit_1 : two_way_long_needle_entail_wit_1.
Proof.
  LLM_pre_process ltac:(lia).
  try tw_pose_shift_bound.
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg (&("shift_table")) 256).
  try split_pure_spatial; try cancel; try split_pures; try dump_pre_spatial; try assumption; try reflexivity; try lia.
  rewrite IntArray.seg_empty.
  try split_pure_spatial; try cancel; try split_pures; try dump_pre_spatial; try assumption; try reflexivity; try lia.
Qed.

Lemma proof_of_two_way_long_needle_entail_wit_2 : two_way_long_needle_entail_wit_2.
Proof.
  LLM_pre_process ltac:(lia).
  try tw_pose_shift_bound.
  change (Z.shiftl 1 8) with 256 in *.
  rewrite repeat_Z_tail; try lia.
  try split_pure_spatial; try cancel; try split_pures; try dump_pre_spatial; try assumption; try reflexivity; try lia.
Qed.

Lemma proof_of_two_way_long_needle_entail_wit_3 : two_way_long_needle_entail_wit_3.
Proof.
  LLM_pre_process ltac:(lia).
  try tw_pose_shift_bound.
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
  try tw_pose_shift_bound.
  prop_apply_p (UCharArray_full_Znth_range needle needle_len needle0 0 ltac:(lia)). Intros_p Hrng.
  Exists table.
  split_pure_spatial; [cancel (tw_terminator haystack hn); cancel | split_pures; dump_pre_spatial; auto; try lia].
Qed.

Lemma proof_of_two_way_long_needle_entail_wit_6 : two_way_long_needle_entail_wit_6.
Proof.
  LLM_pre_process ltac:(lia).
  try tw_pose_shift_bound.
  Exists (replace_Znth (Znth i needle0 0) (needle_len - i - 1) table).
  try rewrite replace_Znth_Znth by tauto.
  prop_apply_p (UCharArray.full_Zlength needle needle_len needle0). Intros_p Hn.
  prop_apply_p (UCharArray_full_Znth_range_le needle needle_len needle0 (i + 1) ltac:(lia)). Intros_p Hrng.
  split_pure_spatial; [cancel (tw_terminator haystack hn); cancel | split_pures; dump_pre_spatial; auto; try lia].
  replace (needle_len - i - 1) with (Zlength needle0 - i - 1) by lia.
  apply shift_table_build_prefix_step; try lia; assumption.
Qed.

Lemma proof_of_two_way_long_needle_entail_wit_7 : two_way_long_needle_entail_wit_7.
Proof.
  LLM_pre_process ltac:(lia).
  try tw_pose_shift_bound.
  assert (i = needle_len) by lia.
  subst i.
  prop_apply_p (UCharArray.full_Zlength needle needle_len needle0). Intros_p Hn.
  prop_apply_p (UCharArray_full_all_Znth_range
       haystack hn hay0). Intros_p Hrng.
  assert (Hhay_range :
    forall q, 0 <= q < Zlength hay0 ->
      0 <= Znth q hay0 0 < 256) by assumption.
  Exists table.
  sep_apply_l_atomic (store_int_undef_store_int (&("i")) needle_len).
  split_pure_spatial; [cancel (tw_terminator haystack hn); cancel | split_pures; dump_pre_spatial; auto; try lia].
  eapply shift_table_build_prefix_sound.
  - lia.
  - exact Hhay_range.
  - replace (Zlength needle0) with needle_len by lia.
    exact PreH7.
Qed.

Lemma proof_of_two_way_long_needle_entail_wit_8 : two_way_long_needle_entail_wit_8.
Proof.
  LLM_pre_process ltac:(lia).
  try tw_pose_shift_bound.
  Exists table.
  split_pure_spatial; [cancel (tw_terminator haystack hn); cancel |].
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
    split; [exact (proj1 (PreH9 Hrep)) | split; [left; reflexivity | reflexivity]].
Qed.

Lemma proof_of_two_way_long_needle_entail_wit_11 : two_way_long_needle_entail_wit_11.
Proof.
  LLM_pre_process ltac:(lia).
  try tw_pose_shift_bound.
  prop_apply_p (UCharArray_full_Znth_range haystack hn hay0 (j + needle_len - 1) ltac:(lia)). Intros_p Hrng.
  Exists table.
  sep_apply_l_atomic (UCharArray.full_split_to_missing_i haystack (j + needle_len - 1) hn hay0 0 ltac:(lia)).
  split_pure_spatial; [cancel (tw_terminator haystack hn); cancel | split_pures; dump_pre_spatial; auto; try lia].
Qed.

Lemma proof_of_two_way_long_needle_entail_wit_12_1 : two_way_long_needle_entail_wit_12_1.
Proof.
  LLM_pre_process ltac:(lia).
  try tw_pose_shift_bound.
  try rewrite replace_Znth_Znth by lia.
  prop_apply_p (UCharArray.full_Zlength haystack hn hay0). Intros_p Hh.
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
  split_pure_spatial; [cancel (tw_terminator haystack hn); cancel | split_pures; dump_pre_spatial; auto; try lia].
  unfold valid_skip in Hskip.
  lia.
Qed.

Lemma proof_of_two_way_long_needle_entail_wit_12_2 : two_way_long_needle_entail_wit_12_2.
Proof.
  LLM_pre_process ltac:(lia).
  try tw_pose_shift_bound.
  try rewrite replace_Znth_Znth by lia.
  prop_apply_p (UCharArray.full_Zlength haystack hn hay0). Intros_p Hh.
  prop_apply_p (UCharArray.full_Zlength needle needle_len needle0). Intros_p Hn.
  Exists table.
  split_pure_spatial; [cancel (tw_terminator haystack hn); cancel | split_pures; dump_pre_spatial; auto; try lia].
  match goal with Htable : shift_table_sound _ _ _ |- _ => destruct Htable as [_ Hsound] end.
  specialize (Hsound j (Znth (Znth (j + needle_len - 1) hay0 0) table 0)).
  specialize (Hsound ltac:(split; try lia)).
  specialize (Hsound ltac:(replace (Zlength needle0) with needle_len by lia; reflexivity)).
  destruct Hsound as [[Hz _] | Hskip].
  - lia.
  - exact Hskip.
Qed.

Lemma proof_of_two_way_long_needle_entail_wit_12_3 : two_way_long_needle_entail_wit_12_3.
Proof.
  LLM_pre_process ltac:(lia).
  try tw_pose_shift_bound.
  try rewrite replace_Znth_Znth by lia.
  prop_apply_p (UCharArray.full_Zlength haystack hn hay0). Intros_p Hh.
  prop_apply_p (UCharArray.full_Zlength needle needle_len needle0). Intros_p Hn.
  Exists table.
  split_pure_spatial; [cancel (tw_terminator haystack hn); cancel | split_pures; dump_pre_spatial; auto; try lia].
  match goal with Htable : shift_table_sound _ _ _ |- _ => destruct Htable as [_ Hsound] end.
  specialize (Hsound j (Znth (Znth (j + needle_len - 1) hay0 0) table 0)).
  specialize (Hsound ltac:(split; try lia)).
  specialize (Hsound ltac:(replace (Zlength needle0) with needle_len by lia; reflexivity)).
  destruct Hsound as [[Hz _] | Hskip].
  - exfalso; lia.
  - exact Hskip.
Qed.

Lemma proof_of_two_way_long_needle_entail_wit_13 : two_way_long_needle_entail_wit_13.
Proof.
  LLM_pre_process ltac:(lia).
  try tw_pose_shift_bound.
  try rewrite replace_Znth_Znth by lia.
  prop_apply_p (UCharArray.full_Zlength haystack hn hay0). Intros_p Hh.
  prop_apply_p (UCharArray.full_Zlength needle needle_len needle0). Intros_p Hn.
  assert (Hhay_len : Zlength hay0 = hn).
  {
    match goal with
    | Hlen : Zlength hay0 = hn |- _ => exact Hlen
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
  split_pure_spatial; [cancel (tw_terminator haystack hn); cancel | split_pures; dump_pre_spatial; auto; try lia].
  exact (proj2 Hshift_match).
Qed.

Lemma proof_of_two_way_long_needle_entail_wit_14_1 : two_way_long_needle_entail_wit_14_1.
Proof.
  LLM_pre_process ltac:(lia).
  try tw_pose_shift_bound.
  prop_apply_p (UCharArray.full_Zlength haystack hn hay0). Intros_p Hh.
  prop_apply_p (UCharArray.full_Zlength needle needle_len needle0). Intros_p Hn.
  Exists table.
  split_pure_spatial.
  - sep_apply_l_atomic (store_int_undef_store_int (&("shift")) shift); cancel (tw_terminator haystack hn); cancel.
  - split_pures; dump_pre_spatial; try assumption; try reflexivity; try lia.
    + match goal with HH : safeExec _ _ _ |- _ => rename HH into Hsafe end.
        unfold generic_match_periodic_from in Hsafe at 1;
        unfold_loop in Hsafe; prog_nf in Hsafe;
        unfold generic_match_periodic_loop_body in Hsafe at 1; prog_nf in Hsafe;
        safe_choice_r Hsafe;
        unfold match_periodic_loop_body in Hsafe at 1; prog_nf in Hsafe;
        safe_choice_l Hsafe;
        try (match goal with Hn : Zlength needle0 = needle_len,
                             Hh : Zlength hay0 = hn |- _ => rewrite Hn, Hh; lia end);
        replace (Z.max suffix memory) with suffix in Hsafe by lia;
        unfold generic_match_periodic_from_right, generic_match_periodic_from;
        prog_nf; eapply safeExec_proequiv; [| exact Hsafe];
        apply common_step_equiv; intros [[pos2 mem2] | res]; simpl; reflexivity
      .
    + unfold matched_range; intros k Hk; lia.
Qed.

Lemma proof_of_two_way_long_needle_entail_wit_14_2 : two_way_long_needle_entail_wit_14_2.
Proof.
  LLM_pre_process ltac:(lia).
  try tw_pose_shift_bound.
  prop_apply_p (UCharArray.full_Zlength haystack hn hay0). Intros_p Hh.
  prop_apply_p (UCharArray.full_Zlength needle needle_len needle0). Intros_p Hn.
  Exists table.
  split_pure_spatial.
  - sep_apply_l_atomic (store_int_undef_store_int (&("shift")) shift); cancel (tw_terminator haystack hn); cancel.
  - split_pures; dump_pre_spatial; try assumption; try reflexivity; try lia.
    + match goal with HH : safeExec _ _ _ |- _ => rename HH into Hsafe end.
        unfold generic_match_periodic_from in Hsafe at 1;
        unfold_loop in Hsafe; prog_nf in Hsafe;
        unfold generic_match_periodic_loop_body in Hsafe at 1; prog_nf in Hsafe;
        safe_choice_r Hsafe;
        unfold match_periodic_loop_body in Hsafe at 1; prog_nf in Hsafe;
        safe_choice_l Hsafe;
        try (match goal with Hn : Zlength needle0 = needle_len,
                             Hh : Zlength hay0 = hn |- _ => rewrite Hn, Hh; lia end);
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

Lemma proof_of_two_way_long_needle_entail_wit_15 : two_way_long_needle_entail_wit_15.
Proof.
  LLM_pre_process ltac:(lia).
  try tw_pose_shift_bound.
  prop_apply_p (UCharArray.full_Zlength needle needle_len needle0). Intros_p Hn.
  Exists table.
  split_pure_spatial.
  - replace (i + j + 1) with (i + 1 + j) by lia.
    cancel (tw_terminator haystack hn).
    cancel (IntArray.full (&("shift_table")) 256 table).
    cancel (UCharArray.full haystack hn hay0).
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

Lemma proof_of_two_way_long_needle_entail_wit_16 : two_way_long_needle_entail_wit_16.
Proof.
  LLM_pre_process ltac:(lia).
  try tw_pose_shift_bound.
  prop_apply_p (UCharArray.full_Zlength needle needle_len needle0). Intros_p Hn.
  assert (Hlen : Zlength needle0 = needle_len) by assumption.
  assert (i = needle_len - 1) by lia; subst i.
  Exists table.
  split_pure_spatial; [cancel (tw_terminator haystack hn); cancel |].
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

Lemma proof_of_two_way_long_needle_entail_wit_17 : two_way_long_needle_entail_wit_17.
Proof.
  LLM_pre_process ltac:(lia).
  try tw_pose_shift_bound.
  prop_apply_p (UCharArray.full_Zlength needle needle_len needle0). Intros_p Hn.
  Exists table.
  split_pure_spatial.
  - replace (i + -1) with (i - 1) by lia.
    replace (i + j + -1) with (i - 1 + j) by lia.
    cancel (tw_terminator haystack hn).
    cancel (IntArray.full (&("shift_table")) 256 table).
    cancel (UCharArray.full haystack hn hay0).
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

(* Provided by the generated auto proof.
Lemma proof_of_two_way_long_needle_entail_wit_18 : two_way_long_needle_entail_wit_18.
Proof.
  LLM_pre_process ltac:(lia).
  try tw_pose_shift_bound.
  Exists table.
  sep_apply_l_atomic (store_ptr_undef_store_ptr (&("pneedle"))
    (needle + i * sizeof(UCHAR))).
  sep_apply_l_atomic (store_ptr_undef_store_ptr (&("phaystack"))
    (haystack + (i + j) * sizeof(UCHAR))).
  sep_apply_l_atomic (IntArray.full_to_undef_full (&("shift_table")) 256 table).
  split_pure_spatial; [cancel (tw_terminator haystack hn); cancel | split_pures; dump_pre_spatial; auto; try lia].
Qed.
*)

Lemma proof_of_two_way_long_needle_entail_wit_19_1 : two_way_long_needle_entail_wit_19_1.
Proof.
  LLM_pre_process ltac:(lia).
  try tw_pose_shift_bound.
  prop_apply_p (UCharArray.full_Zlength haystack hn hay0). Intros_p Hh.
  prop_apply_p (UCharArray.full_Zlength needle needle_len needle0). Intros_p Hn.
  Exists table.
  sep_apply_l_atomic (store_int_undef_store_int (&("i")) i).
  split_pure_spatial; [cancel (tw_terminator haystack hn); cancel | split_pures; dump_pre_spatial; auto; try lia; revgoals].
  {
    unfold periodic_memory_match.
    split.
    - exact (proj1 (PreH8 PreH9)).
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
          pose proof (proj1 (PreH8 PreH9)) as Hperiod.
          destruct Hperiod as [_ Hperiod].
          rewrite (Hperiod q ltac:(lia) ltac:(lia)).
          unfold matched_range, match_cond in PreH11.
          pose proof (proj2 (PreH8 PreH9)) as Hcut.
          specialize (PreH11 (q + mp) ltac:(lia)).
          replace (q + (j + mp)) with (j + (q + mp)) by lia.
          exact PreH11.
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

Lemma proof_of_two_way_long_needle_entail_wit_19_2 : two_way_long_needle_entail_wit_19_2.
Proof.
  LLM_pre_process ltac:(lia).
  try tw_pose_shift_bound.
  prop_apply_p (UCharArray.full_Zlength haystack hn hay0). Intros_p Hh.
  prop_apply_p (UCharArray.full_Zlength needle needle_len needle0). Intros_p Hn.
  Exists table.
  sep_apply_l_atomic (store_int_undef_store_int (&("i")) i).
  split_pure_spatial; [cancel (tw_terminator haystack hn); cancel | split_pures; dump_pre_spatial; auto; try lia; revgoals].
  - unfold periodic_memory_match.
    split; [exact (proj1 (PreH8 PreH9)) |].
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

Lemma proof_of_two_way_long_needle_entail_wit_19_3 : two_way_long_needle_entail_wit_19_3.
Proof.
  LLM_pre_process ltac:(lia).
  try tw_pose_shift_bound.
  prop_apply_p (UCharArray.full_Zlength haystack hn hay0). Intros_p Hh.
  prop_apply_p (UCharArray.full_Zlength needle needle_len needle0). Intros_p Hn.
  assert (Hskip_bound_len : j + shift <= hn).
  {
    pose proof PreH8 as Hskip.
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
  split_pure_spatial; [cancel (tw_terminator haystack hn); cancel | split_pures; dump_pre_spatial; auto; try lia; revgoals].
  - unfold periodic_memory_match.
    split; [exact (proj1 (PreH5 PreH6)) |].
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

Lemma proof_of_two_way_long_needle_entail_wit_20_1 : two_way_long_needle_entail_wit_20_1.
Proof.
  LLM_pre_process ltac:(lia).
  try tw_pose_shift_bound.
  prop_apply_p (UCharArray.full_Zlength haystack hn hay0). Intros_p Hh.
  prop_apply_p (UCharArray.full_Zlength needle needle_len needle0). Intros_p Hn.
  assert (Hneedle_len : Zlength needle0 = needle_len).
  {
    match goal with
    | Hlen : Zlength needle0 = needle_len |- _ => exact Hlen
    end.
  }
  Exists table.
  split_pure_spatial; [cancel (tw_terminator haystack hn); cancel | split_pures; dump_pre_spatial; auto; try lia; revgoals].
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

Lemma proof_of_two_way_long_needle_entail_wit_20_2 : two_way_long_needle_entail_wit_20_2.
Proof.
  LLM_pre_process ltac:(lia).
  try tw_pose_shift_bound.
  prop_apply_p (UCharArray.full_Zlength needle needle_len needle0). Intros_p Hn.
  assert (Hneedle_len : Zlength needle0 = needle_len).
  {
    match goal with
    | Hlen : Zlength needle0 = needle_len |- _ => exact Hlen
    end.
  }
  Exists table.
  split_pure_spatial; [cancel (tw_terminator haystack hn); cancel | split_pures; dump_pre_spatial; auto; try lia; revgoals].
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

Lemma proof_of_two_way_long_needle_entail_wit_23 : two_way_long_needle_entail_wit_23.
Proof.
  LLM_pre_process ltac:(lia).
  try tw_pose_shift_bound.
  prop_apply_p (UCharArray_full_Znth_range haystack hn hay0 (j + needle_len - 1) ltac:(lia)). Intros_p Hrng.
  Exists table.
  sep_apply_l_atomic (UCharArray.full_split_to_missing_i haystack (j + needle_len - 1) hn hay0 0 ltac:(lia)).
  split_pure_spatial; [cancel (tw_terminator haystack hn); cancel | split_pures; dump_pre_spatial; auto; try lia; revgoals].
Qed.

Lemma proof_of_two_way_long_needle_entail_wit_24 : two_way_long_needle_entail_wit_24.
Proof.
  LLM_pre_process ltac:(lia).
  try tw_pose_shift_bound.
  try rewrite replace_Znth_Znth by lia.
  prop_apply_p (UCharArray.full_Zlength haystack hn hay0). Intros_p Hh.
  prop_apply_p (UCharArray.full_Zlength needle needle_len needle0). Intros_p Hn.
  assert (Hhay_len : Zlength hay0 = hn).
  {
    match goal with
    | Hlen : Zlength hay0 = hn |- _ => exact Hlen
    end.
  }
  assert (Hneedle_len : Zlength needle0 = needle_len).
  {
    match goal with
    | Hlen : Zlength needle0 = needle_len |- _ => exact Hlen
    end.
  }
  Exists table.
  split_pure_spatial; [cancel (tw_terminator haystack hn); cancel | split_pures; dump_pre_spatial; auto; try lia; revgoals].
  match goal with Htab : shift_table_sound _ _ _ |- _ => destruct Htab as [_ Hsound] end.
  specialize (Hsound j (Znth (Znth (j + needle_len - 1) hay0 0) table 0)).
  specialize (Hsound ltac:(split; [lia | rewrite Hhay_len, Hneedle_len; lia])
    ltac:(rewrite Hneedle_len; reflexivity)).
  destruct Hsound as [[Hz _] | Hskip].
  - rewrite Hz in PreH1. lia.
  - exact Hskip.
Qed.

Lemma proof_of_two_way_long_needle_entail_wit_25 : two_way_long_needle_entail_wit_25.
Proof.
  LLM_pre_process ltac:(lia).
  try tw_pose_shift_bound.
  try rewrite replace_Znth_Znth by lia.
  prop_apply_p (UCharArray.full_Zlength haystack hn hay0). Intros_p Hh.
  prop_apply_p (UCharArray.full_Zlength needle needle_len needle0). Intros_p Hn.
  assert (Hhay_len : Zlength hay0 = hn).
  {
    match goal with
    | Hlen : Zlength hay0 = hn |- _ => exact Hlen
    end.
  }
  assert (Hneedle_len : Zlength needle0 = needle_len).
  {
    match goal with
    | Hlen : Zlength needle0 = needle_len |- _ => exact Hlen
    end.
  }
  Exists table.
  split_pure_spatial; [cancel (tw_terminator haystack hn); cancel | split_pures; dump_pre_spatial; auto; try lia; revgoals].
  - match goal with Htab : shift_table_sound _ _ _ |- _ => destruct Htab as [_ Hsound] end.
    specialize (Hsound j (Znth (Znth (j + needle_len - 1) hay0 0) table 0)).
    specialize (Hsound ltac:(split; [lia | rewrite Hhay_len, Hneedle_len; lia])
      ltac:(rewrite Hneedle_len; reflexivity)).
    destruct Hsound as [[_ Hmatch] | Hskip].
    + rewrite Hneedle_len in Hmatch. exact Hmatch.
    + unfold valid_skip in Hskip. lia.
Qed.

Lemma proof_of_two_way_long_needle_entail_wit_26 : two_way_long_needle_entail_wit_26.
Proof.
  LLM_pre_process ltac:(lia).
  try tw_pose_shift_bound.
  prop_apply_p (UCharArray.full_Zlength haystack hn hay0). Intros_p Hh.
  prop_apply_p (UCharArray.full_Zlength needle needle_len needle0). Intros_p Hn.
  assert (Hhay_len : Zlength hay0 = hn).
  {
    match goal with
    | Hlen : Zlength hay0 = hn |- _ => exact Hlen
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
  split_pure_spatial; [cancel (tw_terminator haystack hn); cancel | split_pures; dump_pre_spatial; auto; try lia; revgoals].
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

Lemma proof_of_two_way_long_needle_entail_wit_27 : two_way_long_needle_entail_wit_27.
Proof.
  LLM_pre_process ltac:(lia).
  try tw_pose_shift_bound.
  prop_apply_p (UCharArray.full_Zlength needle needle_len needle0). Intros_p Hn.
  assert (Hneedle_len : Zlength needle0 = needle_len).
  {
    match goal with
    | Hlen : Zlength needle0 = needle_len |- _ => exact Hlen
    end.
  }
  replace (i + j + 1) with (i + 1 + j) by lia.
  Exists table.
  split_pure_spatial; [cancel (tw_terminator haystack hn); cancel | split_pures; dump_pre_spatial; auto; try lia; revgoals].
  match goal with Hs : safeExec _ _ _ |- _ => rename Hs into Hexec end.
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

Lemma proof_of_two_way_long_needle_entail_wit_28 : two_way_long_needle_entail_wit_28.
Proof.
  LLM_pre_process ltac:(lia).
  try tw_pose_shift_bound.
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
  split_pure_spatial; [cancel (tw_terminator haystack hn); cancel | split_pures; dump_pre_spatial; auto; try lia; revgoals].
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

Lemma proof_of_two_way_long_needle_entail_wit_29 : two_way_long_needle_entail_wit_29.
Proof.
  LLM_pre_process ltac:(lia).
  try tw_pose_shift_bound.
  replace (i + -1) with (i - 1) by lia.
  replace (i + j + -1) with (i - 1 + j) by lia.
  Exists table.
  split_pure_spatial; [cancel (tw_terminator haystack hn); cancel | split_pures; dump_pre_spatial; auto; try lia; revgoals].
  match goal with Hs : safeExec _ _ _ |- _ => rename Hs into Hexec end.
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

Lemma proof_of_two_way_long_needle_entail_wit_30_1 : two_way_long_needle_entail_wit_30_1.
Proof.
  LLM_pre_process ltac:(lia).
  try tw_pose_shift_bound.
  Exists table.
  sep_apply_l_atomic (store_int_undef_store_int (&("i")) i).
  split_pure_spatial; [cancel (tw_terminator haystack hn); cancel | split_pures; dump_pre_spatial; auto; try lia; revgoals].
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

Lemma proof_of_two_way_long_needle_entail_wit_30_2 : two_way_long_needle_entail_wit_30_2.
Proof.
  LLM_pre_process ltac:(lia).
  try tw_pose_shift_bound.
  prop_apply_p (UCharArray.full_Zlength needle needle_len needle0). Intros_p Hn.
  Exists table.
  sep_apply_l_atomic (store_int_undef_store_int (&("i")) i).
  split_pure_spatial; [cancel (tw_terminator haystack hn); cancel | split_pures; dump_pre_spatial; auto; try lia; revgoals].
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

Lemma proof_of_two_way_long_needle_entail_wit_30_3 : two_way_long_needle_entail_wit_30_3.
Proof.
  LLM_pre_process ltac:(lia).
  try tw_pose_shift_bound.
  prop_apply_p (UCharArray.full_Zlength haystack hn hay0). Intros_p Hh.
  prop_apply_p (UCharArray.full_Zlength needle needle_len needle0). Intros_p Hn.
  assert (Hskip_bound_len : j + shift <= hn).
  {
    pose proof PreH5 as Hskip.
    unfold valid_skip in Hskip.
    destruct Hskip as [_ [Hbound _]].
    match goal with
    | Hlen : Zlength hay0 = hn |- _ =>
        rewrite <- Hlen; exact Hbound
    end.
  }
  assert (Hloop_bound_len :
    j + Zlength needle0 <= Zlength hay0).
  {
    match goal with
    | Hhay : Zlength hay0 = hn,
      Hneedle : Zlength needle0 = needle_len |- _ =>
        rewrite Hhay, Hneedle; lia
    end.
  }
  Exists table.
  sep_apply_l_atomic (store_int_undef_store_int (&("shift")) shift).
  split_pure_spatial; [cancel (tw_terminator haystack hn); cancel | split_pures; dump_pre_spatial; auto; try lia; revgoals].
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
  prop_apply_p (UCharArray.full_Zlength haystack hn hay0). Intros_p Hh.
  prop_apply_p (UCharArray.full_Zlength needle needle_len needle0). Intros_p Hn.
  assert (Hhay_len : Zlength hay0 = hn) by
    (match goal with Hlen : Zlength hay0 = hn |- _ => exact Hlen end).
  assert (Hneedle_len : Zlength needle0 = needle_len) by
    (match goal with Hlen : Zlength needle0 = needle_len |- _ => exact Hlen end).
  split_pure_spatial; [cancel (tw_terminator haystack hn); cancel | split_pures; dump_pre_spatial; auto; try lia].
  match goal with Hs : safeExec _ _ _ |- _ => rename Hs into H0 end.
  unfold generic_match_periodic_from in H0.
  unfold_loop in H0.
  unfold generic_match_periodic_loop_body in H0 at 1.
  prog_nf in H0.
  safe_choice_r H0.
  unfold match_periodic_loop_body in H0 at 1; prog_nf in H0.
  safe_choice_r H0; try (rewrite Hneedle_len, Hhay_len; lia).
  unfold break in H0.
  prog_nf in H0.
  unfold uchar_ptr_option_repr.
  simpl.
  exact H0.
Qed.

Lemma proof_of_two_way_long_needle_return_wit_2 : two_way_long_needle_return_wit_2.
Proof.
  LLM_pre_process ltac:(lia).
  prop_apply_p (UCharArray.full_Zlength haystack hn hay0). Intros_p Hh.
  prop_apply_p (UCharArray.full_Zlength needle needle_len needle0). Intros_p Hn.
  assert (Hhay_len : Zlength hay0 = hn) by
    (match goal with Hlen : Zlength hay0 = hn |- _ => exact Hlen end).
  assert (Hneedle_len : Zlength needle0 = needle_len) by
    (match goal with Hlen : Zlength needle0 = needle_len |- _ => exact Hlen end).
  split_pure_spatial; [cancel (tw_terminator haystack hn); cancel | split_pures; dump_pre_spatial; auto; try lia].
  match goal with Hs : safeExec _ _ _ |- _ => rename Hs into H0 end.
  unfold generic_match_from in H0.
  unfold_loop in H0.
  unfold generic_match_loop_body in H0 at 1.
  prog_nf in H0.
  safe_choice_r H0.
  unfold match_loop_body in H0 at 1; prog_nf in H0.
  safe_choice_r H0; try (rewrite Hneedle_len, Hhay_len; lia).
  unfold break in H0.
  prog_nf in H0.
  unfold uchar_ptr_option_repr.
  simpl.
  exact H0.
Qed.

Lemma proof_of_two_way_long_needle_return_wit_3 : two_way_long_needle_return_wit_3.
Proof.
  LLM_pre_process ltac:(lia).
  subst i.
  split_pure_spatial; [cancel (tw_terminator haystack hn); cancel | split_pures; dump_pre_spatial; auto; try lia; revgoals].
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
  split_pure_spatial; [cancel (tw_terminator haystack hn); cancel | split_pures; dump_pre_spatial; auto; try lia; revgoals].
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
pre_process.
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
  - cancel (UCharArray.full haystack hn hay0).
    cancel (UCharArray.full needle needle_len needle0).
    cancel (tw_terminator haystack hn).
    Intros_r retval. apply_sepcon_adjoint. Intros_p Hhay. Intros_p Hneedle. Intros_p Hret.
    Exists (uchar_ptr_option_repr haystack retval (sizeof (UCHAR))).
    split_pure_spatial; [cancel (tw_terminator haystack hn); cancel | split_pures; dump_pre_spatial; try reflexivity].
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
exact two_way_rel_proof_manual.proof_of_critical_factorization_low_level_spec_entail_bind_spec.
all: try entailer!.
Qed.

Lemma proof_of_critical_factorization_low_level_spec_entail_long_needle_bind_spec : critical_factorization_low_level_spec_entail_long_needle_bind_spec.
Proof.
exact two_way_rel_proof_manual.proof_of_critical_factorization_low_level_spec_entail_long_needle_bind_spec.
all: try entailer!.
Qed.

