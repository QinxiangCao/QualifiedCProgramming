From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.Applications_human.fme Require Import fme_goal.
Import naive_C_Rules.
From SimpleC.EE.Applications_human.fme Require Import fme_lib.
Import naive_C_Rules.
Local Open Scope sac.
From SimpleC.EE.Applications_human.fme Require Import fme_c_program.


Lemma proof_of_gcd_return_wit_2 : gcd_return_wit_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    rewrite <- Z.gcd_comm in PreH1.
    rewrite Z.gcd_rem in PreH1.
    + rewrite Z.gcd_comm. auto.
    + auto.
Qed.

Lemma proof_of_gcd_return_wit_1 : gcd_return_wit_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    rewrite PreH1.
    rewrite Z.gcd_0_r_nonneg.
    + reflexivity.
    + lia.
Qed.

Lemma proof_of_gcd_partial_solve_wit_1_pure : gcd_partial_solve_wit_1_pure.
Proof.
  LLM_pre_process ltac:(int_auto).
  repeat progress (split_pure_spatial || split_pures).
  all: dump_pre_spatial.
  all: try lia.
  - apply Z.le_trans with a.
    + apply Z.rem_le; lia.
    + lia.
  - apply Z.rem_nonneg; lia.
Qed.

Lemma proof_of_free_InequList_return_wit_1_split_goal_spatial :
  free_InequList_return_wit_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(int_auto). subst.
  sep_apply inequlist_0_implies_nil.
  Intros_p Hl.
  normalize.
  cancel.
Qed.

Lemma proof_of_free_InequList_return_wit_1 : free_InequList_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_free_InequList_return_wit_1_split_goal_spatial.
Qed.

Lemma proof_of_free_InequList_return_wit_3 : free_InequList_return_wit_3.
Proof.
  LLM_pre_process ltac:(int_auto).
  subst y.
  sep_apply inequlist_0_implies_nil.
  Intros_p Hl.
  normalize.
  cancel.
Qed.

Lemma proof_of_eliminate_entail_wit_2 : eliminate_entail_wit_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  Exists nil l nil nil nil {| upper := nil; lower := nil; remain := nil |}.
  split_pure_spatial; simpl.
  - normalize.
    repeat split_pure_spatial.
    + repeat cancel.
    + repeat split_pures; dump_pre_spatial; reflexivity.
  - repeat split_pures; dump_pre_spatial;
      try assumption; try reflexivity; try lia.
    + constructor; intros; simpl; tauto.
    + split; intros; simpl; tauto.
Qed.

Lemma proof_of_eliminate_entail_wit_3_3 : eliminate_entail_wit_3_3.
Proof.
  LLM_pre_process ltac:(int_auto).
  set (re_after := x::re) in *.
  set (l1_after := l1 ++ x::nil).
  Exists l1_after l3 up lo re_after {| upper := up; lower := lo; remain := re_after |}.
  split_pure_spatial; [cbn [re_after InequList] | simpl].
  - Exists cur_coef remain.
    split_pure_spatial.
    + sep_apply (store_ptr_undef_store_ptr (&( "cur_next")) cur_next).
      cancel.
    + repeat split_pures; dump_pre_spatial; assumption.
  - repeat split_pures; dump_pre_spatial;
      try assumption; try reflexivity; try lia.
    + subst l.
      subst l2.
      unfold l1_after.
      apply list_split_adjust.
    + pose proof eliminate_xn_step_re l1 l1_after up lo re bp num x as Hstep.
      apply Hstep; try tauto.
      lia.
    + unfold form_BP. tauto.
Qed.

(* similar to wit_3_1 *)
Lemma proof_of_eliminate_entail_wit_3_2 : eliminate_entail_wit_3_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  set (lo_after := x::lo) in *.
  set (l1_after := l1 ++ x::nil).
  Exists l1_after l3 up lo_after re {| upper := up; lower := lo_after; remain := re |}.
  split_pure_spatial; [cbn [lo_after InequList] | simpl].
  - Exists cur_coef lower.
    split_pure_spatial.
    + sep_apply (store_ptr_undef_store_ptr (&( "cur_next")) cur_next).
      cancel.
    + repeat split_pures; dump_pre_spatial; assumption.
  - repeat split_pures; dump_pre_spatial;
      try assumption; try reflexivity; try lia.
    + subst l.
      subst l2.
      unfold l1_after.
      apply list_split_adjust.
    + pose proof eliminate_xn_step_lo l1 l1_after up lo re bp num x as Hstep.
      apply Hstep; try tauto; try lia.
    + unfold form_BP. tauto.
Qed.

Lemma proof_of_eliminate_entail_wit_3_1 : eliminate_entail_wit_3_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  set (up_after := x::up) in *.
  set (l1_after := l1 ++ x::nil).
  Exists l1_after l3 up_after lo re {| upper := up_after; lower := lo; remain := re |}.
  split_pure_spatial; [cbn [up_after InequList] | simpl].
  - Exists cur_coef upper.
    split_pure_spatial.
    + sep_apply (store_ptr_undef_store_ptr (&( "cur_next")) cur_next).
      cancel.
    + repeat split_pures; dump_pre_spatial; assumption.
  - repeat split_pures; dump_pre_spatial;
      try assumption; try reflexivity; try lia.
    + rewrite PreH6, PreH3.
      unfold l1_after.
      apply list_split_adjust.
    + pose proof eliminate_xn_step_up l1 l1_after up lo re bp num x as Helim_step.
      apply Helim_step; try tauto; try lia.
    + unfold form_BP. tauto.
Qed.

(* Split goals are no longer generated for eliminate_return_wit_1.
Lemma proof_of_eliminate_return_wit_1_split_goal_1 :
  eliminate_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  rewrite PreH1.
  sep_apply inequlist_0_implies_nil.
  Intros.
  rewrite H in PreH2; clear H.
  rewrite app_nil_r in PreH2.
  rewrite PreH2 in *; clear PreH2.
  dump_pre_spatial.
  induction PreH3.
  destruct PreH4 as [BP1 [BP2 BP3]].
  rewrite <- BP1 in elim_upper.
  rewrite <- BP2 in elim_lower.
  rewrite <- BP3 in elim_remain.
  clear BP1 BP2 BP3.
  unfold LP_abs_in_int_range in *.
  intros.
  apply PreH14.
  specialize elim_remain with c.
  tauto.
Qed.

Lemma proof_of_eliminate_return_wit_1_split_goal_2 :
  eliminate_return_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  rewrite PreH1.
  sep_apply inequlist_0_implies_nil.
  Intros.
  rewrite H in PreH2; clear H.
  rewrite app_nil_r in PreH2.
  rewrite PreH2 in *; clear PreH2.
  dump_pre_spatial.
  induction PreH3.
  destruct PreH4 as [BP1 [BP2 BP3]].
  rewrite <- BP1 in elim_upper.
  rewrite <- BP2 in elim_lower.
  rewrite <- BP3 in elim_remain.
  clear BP1 BP2 BP3.
  unfold LP_abs_in_int_range in *.
  intros.
  apply PreH14.
  specialize elim_lower with c.
  tauto.
Qed.

Lemma proof_of_eliminate_return_wit_1_split_goal_3 :
  eliminate_return_wit_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(int_auto).
  rewrite PreH1.
  sep_apply inequlist_0_implies_nil.
  Intros.
  rewrite H in PreH2; clear H.
  rewrite app_nil_r in PreH2.
  rewrite PreH2 in *; clear PreH2.
  dump_pre_spatial.
  induction PreH3.
  destruct PreH4 as [BP1 [BP2 BP3]].
  rewrite <- BP1 in elim_upper.
  rewrite <- BP2 in elim_lower.
  rewrite <- BP3 in elim_remain.
  clear BP1 BP2 BP3.
  unfold LP_abs_in_int_range in *.
  intros.
  apply PreH14.
  specialize elim_upper with c.
  tauto.
Qed.

Lemma proof_of_eliminate_return_wit_1_split_goal_4 :
  eliminate_return_wit_1_split_goal_4.
Proof.
  LLM_pre_process ltac:(int_auto).
  rewrite PreH1.
  sep_apply inequlist_0_implies_nil.
  Intros.
  rewrite H in PreH2; clear H.
  rewrite app_nil_r in PreH2.
  rewrite PreH2 in *; clear PreH2.
  dump_pre_spatial.
  induction PreH3.
  destruct PreH4 as [BP1 [BP2 BP3]].
  rewrite <- BP1 in elim_upper.
  rewrite <- BP2 in elim_lower.
  rewrite <- BP3 in elim_remain.
  clear BP1 BP2 BP3.
  unfold InequList_nth_neg.
  intros.
  rewrite elim_lower in H.
  destruct H.
  rewrite coef_Znth_nth; try lia.
  split; try lia.
  unfold LP_abs_in_int_range in PreH14.
  specialize PreH14 with c.
  apply PreH14 in H.
  unfold abs_in_int_range in H.
  specialize H with num_pre.
  rewrite coef_Znth_nth in H; lia.
Qed.

Lemma proof_of_eliminate_return_wit_1_split_goal_5 :
  eliminate_return_wit_1_split_goal_5.
Proof.
  LLM_pre_process ltac:(int_auto).
  rewrite PreH1.
  sep_apply inequlist_0_implies_nil.
  Intros.
  rewrite H in PreH2; clear H.
  rewrite app_nil_r in PreH2.
  rewrite PreH2 in *; clear PreH2.
  dump_pre_spatial.
  induction PreH3.
  destruct PreH4 as [BP1 [BP2 BP3]].
  rewrite <- BP1 in elim_upper.
  rewrite <- BP2 in elim_lower.
  rewrite <- BP3 in elim_remain.
  clear BP1 BP2 BP3.
  unfold InequList_nth_pos.
  intros.
  rewrite elim_upper in H.
  destruct H.
  rewrite coef_Znth_nth; try lia.
  split; try lia.
  unfold LP_abs_in_int_range in PreH14.
  specialize PreH14 with c.
  apply PreH14 in H.
  unfold abs_in_int_range in H.
  specialize H with num_pre.
  rewrite coef_Znth_nth in H; lia.
Qed.

Lemma proof_of_eliminate_return_wit_1_split_goal_6 :
  eliminate_return_wit_1_split_goal_6.
Proof.
  LLM_pre_process ltac:(int_auto).
  rewrite PreH1.
  sep_apply inequlist_0_implies_nil.
  Intros_p Hl2.
  subst l2.
  normalize.
  dump_pre_spatial.
  rewrite app_nil_r.
  exact PreH3.
Qed.

Lemma proof_of_eliminate_return_wit_1_split_goal_spatial :
  eliminate_return_wit_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(int_auto).
  rewrite PreH1.
  sep_apply inequlist_0_implies_nil.
  Intros_p Hl2.
  subst l2.
  normalize.
  cancel.
Qed.
*)

Lemma proof_of_eliminate_return_wit_1 : eliminate_return_wit_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  rewrite PreH1.
  sep_apply inequlist_0_implies_nil.
  Intros_p Hl2.
  subst l2.
  normalize.
  Exists bp up lo re upper lower remain.
  split_pure_spatial.
  - sepcon_assoc_change; cancel.
  - rewrite app_nil_r in PreH2.
    rewrite PreH2 in *; clear PreH2.
    split_pures; dump_pre_spatial; try assumption; try reflexivity; try lia.
    + pose proof PreH3 as Helim.
      pose proof PreH4 as Hform.
      induction Helim.
      destruct Hform as [BP1 [BP2 BP3]].
      rewrite <- BP1 in elim_upper.
      clear BP1 BP2 BP3.
      unfold InequList_nth_pos.
      intros c Hc.
      rewrite elim_upper in Hc.
      destruct Hc.
      rewrite coef_Znth_nth; try lia.
      split; try lia.
      unfold LP_abs_in_int_range in PreH14.
      specialize PreH14 with c.
      apply PreH14 in H.
      unfold abs_in_int_range in H.
      specialize H with num.
      rewrite coef_Znth_nth in H; lia.
    + pose proof PreH3 as Helim.
      pose proof PreH4 as Hform.
      induction Helim.
      destruct Hform as [BP1 [BP2 BP3]].
      rewrite <- BP2 in elim_lower.
      clear BP1 BP2 BP3.
      unfold InequList_nth_neg.
      intros c Hc.
      rewrite elim_lower in Hc.
      destruct Hc.
      rewrite coef_Znth_nth; try lia.
      split; try lia.
      unfold LP_abs_in_int_range in PreH14.
      specialize PreH14 with c.
      apply PreH14 in H.
      unfold abs_in_int_range in H.
      specialize H with num.
      rewrite coef_Znth_nth in H; lia.
    + pose proof PreH3 as Helim.
      pose proof PreH4 as Hform.
      induction Helim.
      destruct Hform as [BP1 [BP2 BP3]].
      rewrite <- BP1 in elim_upper.
      clear BP1 BP2 BP3.
      unfold LP_abs_in_int_range in *.
      intros c Hc.
      apply PreH14.
      specialize elim_upper with c.
      tauto.
    + pose proof PreH3 as Helim.
      pose proof PreH4 as Hform.
      induction Helim.
      destruct Hform as [BP1 [BP2 BP3]].
      rewrite <- BP2 in elim_lower.
      clear BP1 BP2 BP3.
      unfold LP_abs_in_int_range in *.
      intros c Hc.
      apply PreH14.
      specialize elim_lower with c.
      tauto.
    + pose proof PreH3 as Helim.
      pose proof PreH4 as Hform.
      induction Helim.
      destruct Hform as [BP1 [BP2 BP3]].
      rewrite <- BP3 in elim_remain.
      clear BP1 BP2 BP3.
      unfold LP_abs_in_int_range in *.
      intros c Hc.
      apply PreH14.
      specialize elim_remain with c.
      tauto.
Qed.
