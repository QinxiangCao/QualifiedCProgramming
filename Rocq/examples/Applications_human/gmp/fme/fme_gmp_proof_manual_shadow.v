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
From SimpleC.EE.Applications_human.gmp.fme Require Import fme_gmp_goal.
From SimpleC.EE.Applications_human.gmp.fme Require Import fme_gmp_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Require Import SimpleC.EE.Applications_human.gmp.fme.fme_gmp_lib.
Local Open Scope monad.
Local Open Scope sac.
Set Default Goal Selector "!".

Lemma proof_of_real_shadow_entail_wit_1_split_goal_1 : real_shadow_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_real_shadow_entail_wit_1 : real_shadow_entail_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply (proof_of_real_shadow_entail_wit_1_split_goal_1
    l1 BP0 pr n BP0_upper BP0_lower BP0_remain
    PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8).
Qed. 

Lemma proof_of_real_shadow_entail_wit_2_1_split_goal_1 : real_shadow_entail_wit_2_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_real_shadow_entail_wit_2_1 : real_shadow_entail_wit_2_1.
Proof.
  aggressive_pre_process.
  Goal_apply (proof_of_real_shadow_entail_wit_2_1_split_goal_1
    BP0 pr n l cnt b up lo re BP0_remain l3 l4 PreH1 PreH2 PreH3 PreH4
    PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14).
Qed. 

Lemma proof_of_real_shadow_entail_wit_2_2_split_goal_1 : real_shadow_entail_wit_2_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_real_shadow_entail_wit_2_2 : real_shadow_entail_wit_2_2.
Proof.
  aggressive_pre_process.
  Goal_apply (proof_of_real_shadow_entail_wit_2_2_split_goal_1
    BP0 pr n l cnt b up lo re BP0_upper BP0_lower BP0_remain l3 l4 PreH1
    PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12
    PreH13 PreH14 PreH15 PreH16).
Qed. 

Lemma proof_of_real_shadow_return_wit_1_split_goal_1 : real_shadow_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  subst BP0_lower; subst BP0_remain.
  sep_apply_l_atomic (inequlist_0_implies_nil lo (n + 1)).
  Intros_p Hnil.
  sep_apply_l_atomic (inequlist_0_implies_nil re (n + 1)).
  Intros_p Hre0.
  subst lo; subst re.
  dump_pre_spatial.
  unfold form_BP in PreH6.
  destruct PreH6 as [Hup [Hlo Hre]].
  unfold applyf, real_shadow_after_eliminate.
  rewrite <- Hlo, <- Hre.
  unfold generate_new_constraint_list_prog.
  rewrite generate_new_constraint_list_loop_nil_lower.
  prog_nf.
  unfold real_shadow_after_generate.
  apply real_shadow_loop_nil_equiv__real_empty_returns; lia.
Qed.

Lemma proof_of_real_shadow_return_wit_1_split_goal_spatial : real_shadow_return_wit_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(int_auto).
  subst BP0_lower; subst BP0_remain.
  sep_apply_l_atomic (inequlist_0_implies_nil lo (n + 1)).
  Intros_p Hnil.
  sep_apply_l_atomic (inequlist_0_implies_nil re (n + 1)).
  Intros_p Hre0.
  subst lo; subst re.
  normalize; cancel.
Qed.

Lemma proof_of_real_shadow_return_wit_1 : real_shadow_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply (proof_of_real_shadow_return_wit_1_split_goal_spatial
      BP0 pr n l cnt b up lo re BP0_upper BP0_lower BP0_remain PreH1 PreH2
      PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13
      PreH14).
  - Goal_apply (proof_of_real_shadow_return_wit_1_split_goal_1
      BP0 pr n l cnt b up lo re BP0_upper BP0_lower BP0_remain PreH1 PreH2
      PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13
      PreH14).
Qed. 

Lemma proof_of_real_shadow_return_wit_2_split_goal_1 : real_shadow_return_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  subst BP0_upper; subst BP0_remain.
  sep_apply_l_atomic (inequlist_0_implies_nil up (n + 1)).
  Intros_p Hnil.
  sep_apply_l_atomic (inequlist_0_implies_nil re (n + 1)).
  Intros_p Hre0.
  subst up; subst re.
  dump_pre_spatial.
  unfold form_BP in PreH4.
  destruct PreH4 as [Hup [Hlo Hre]].
  unfold applyf, real_shadow_after_eliminate.
  rewrite <- Hup, <- Hre.
  unfold generate_new_constraint_list_prog.
  simpl.
  prog_nf.
  unfold real_shadow_after_generate.
  apply real_shadow_loop_nil_equiv__real_empty_returns; lia.
Qed.

Lemma proof_of_real_shadow_return_wit_2_split_goal_spatial : real_shadow_return_wit_2_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(int_auto).
  subst BP0_upper; subst BP0_remain.
  sep_apply_l_atomic (inequlist_0_implies_nil up (n + 1)).
  Intros_p Hnil.
  sep_apply_l_atomic (inequlist_0_implies_nil re (n + 1)).
  Intros_p Hre0.
  subst up; subst re.
  normalize; cancel.
Qed.

Lemma proof_of_real_shadow_return_wit_2 : real_shadow_return_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply (proof_of_real_shadow_return_wit_2_split_goal_spatial
      BP0 pr n l cnt b up lo re BP0_upper BP0_remain PreH1 PreH2 PreH3 PreH4
      PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12).
  - Goal_apply (proof_of_real_shadow_return_wit_2_split_goal_1
      BP0 pr n l cnt b up lo re BP0_upper BP0_remain PreH1 PreH2 PreH3 PreH4
      PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12).
Qed. 

Lemma proof_of_real_shadow_return_wit_3_split_goal_1 : real_shadow_return_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold real_shadow_loop_prog.
  unfold_loop.
  unfold real_shadow_loop_body at 1.
  rewrite (assume_false_equiv (1 <= cnt) _ ltac:(lia)).
  rewrite (assume_equiv (cnt < 1) _ ltac:(lia)).
  rewrite choice_r_equiv by reflexivity.
  unfold break.
  prog_nf.
  reflexivity.
Qed.

Lemma proof_of_real_shadow_return_wit_3 : real_shadow_return_wit_3.
Proof.
  aggressive_pre_process.
  Goal_apply (proof_of_real_shadow_return_wit_3_split_goal_1
    BP0 pr n l cnt PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8).
Qed. 

Lemma proof_of_real_shadow_partial_solve_wit_1_pure_split_goal_1 : real_shadow_partial_solve_wit_1_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  apply real_shadow_loop_step_equiv; lia.
Qed.

Lemma proof_of_real_shadow_partial_solve_wit_1_pure : real_shadow_partial_solve_wit_1_pure.
Proof.
  aggressive_pre_process.
  Goal_apply (proof_of_real_shadow_partial_solve_wit_1_pure_split_goal_1
    p1 X BP0 pr n l cnt r PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8
    PreH9 PreH10 PreH11 PreH12).
Qed. 

Lemma proof_of_real_shadow_partial_solve_wit_4_pure_split_goal_1 : real_shadow_partial_solve_wit_4_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  destruct PreH8 as [Hup_form [Hlo_form Hre_form]].
  subst up lo re.
  unfold applyf, real_shadow_after_eliminate.
  reflexivity.
Qed.

Lemma proof_of_real_shadow_partial_solve_wit_4_pure_split_goal_2 : real_shadow_partial_solve_wit_4_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  unfold InequList_nth_pos.
  exact (proj1 (eliminate_pos_neg l b cnt PreH7 ltac:(lia) up lo re PreH8)).
Qed.

Lemma proof_of_real_shadow_partial_solve_wit_4_pure_split_goal_3 : real_shadow_partial_solve_wit_4_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  unfold InequList_nth_neg.
  exact (proj2 (eliminate_pos_neg l b cnt PreH7 ltac:(lia) up lo re PreH8)).
Qed.

Lemma proof_of_real_shadow_partial_solve_wit_4_pure : real_shadow_partial_solve_wit_4_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply (proof_of_real_shadow_partial_solve_wit_4_pure_split_goal_1
      p1 X BP0 pr n l cnt r b up lo re BP0_upper BP0_lower BP0_remain PreH1
      PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12
      PreH13 PreH14 PreH15 PreH16).
  - Goal_apply (proof_of_real_shadow_partial_solve_wit_4_pure_split_goal_2
      p1 X BP0 pr n l cnt r b up lo re BP0_upper BP0_lower BP0_remain PreH1
      PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12
      PreH13 PreH14 PreH15 PreH16).
  - Goal_apply (proof_of_real_shadow_partial_solve_wit_4_pure_split_goal_3
      p1 X BP0 pr n l cnt r b up lo re BP0_upper BP0_lower BP0_remain PreH1
      PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12
      PreH13 PreH14 PreH15 PreH16).
Qed. 

Lemma proof_of_real_shadow_partial_solve_wit_5_pure_split_goal_1 : real_shadow_partial_solve_wit_5_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  destruct PreH10 as [Hup_form [Hlo_form Hre_form]].
  subst up lo re.
  unfold applyf, real_shadow_after_eliminate.
  reflexivity.
Qed.

Lemma proof_of_real_shadow_partial_solve_wit_5_pure_split_goal_2 : real_shadow_partial_solve_wit_5_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  exact (proj1 (eliminate_pos_neg l b cnt PreH9 ltac:(lia) up lo re PreH10)).
Qed.

Lemma proof_of_real_shadow_partial_solve_wit_5_pure_split_goal_3 : real_shadow_partial_solve_wit_5_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  exact (proj2 (eliminate_pos_neg l b cnt PreH9 ltac:(lia) up lo re PreH10)).
Qed.

Lemma proof_of_real_shadow_partial_solve_wit_5_pure : real_shadow_partial_solve_wit_5_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply (proof_of_real_shadow_partial_solve_wit_5_pure_split_goal_1
      p1 X BP0 pr n l cnt r b up lo re BP0_upper BP0_lower BP0_remain PreH1
      PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12
      PreH13 PreH14 PreH15 PreH16 PreH17 PreH18).
  - Goal_apply (proof_of_real_shadow_partial_solve_wit_5_pure_split_goal_2
      p1 X BP0 pr n l cnt r b up lo re BP0_upper BP0_lower BP0_remain PreH1
      PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12
      PreH13 PreH14 PreH15 PreH16 PreH17 PreH18).
  - Goal_apply (proof_of_real_shadow_partial_solve_wit_5_pure_split_goal_3
      p1 X BP0 pr n l cnt r b up lo re BP0_upper BP0_lower BP0_remain PreH1
      PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12
      PreH13 PreH14 PreH15 PreH16 PreH17 PreH18).
Qed. 

Lemma proof_of_lia_deduction_entail_wit_1 : lia_deduction_entail_wit_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  Exists (@nil Constraint) l2 l2 p2.
  split_pure_spatial.
  - LLM_pre_process ltac:(lia || int_auto).
    simpl; LLM_pre_process ltac:(lia || int_auto).
  - repeat split_pures; dump_pre_spatial; auto.
Qed. 

Lemma proof_of_lia_deduction_entail_wit_2 : lia_deduction_entail_wit_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  Exists l2 p2.
  split_pure_spatial.
  - sep_apply (InequList_seg_append_list l_done l0 x (n + 1) p2 p y h PreH6 PreH4).
    rewrite PreH8, PreH5.
    LLM_pre_process ltac:(lia || int_auto).
  - split_pures.
    all: try solve [dump_pre_spatial; assumption || lia].
    dump_pre_spatial.
    assert (Hscan_true :
      forall todo,
        safeExec ATrue
          (found' <- list_iter lia_deduction_check_body todo true;;
           lia_deduction_after_check l2 found') X ->
        safeExec ATrue (return (makepair 1 l2)) X).
    {
      intro todo.
      induction todo as [| c todo IH]; intro Hscan.
      - simpl in Hscan.
        prog_nf in Hscan.
        unfold lia_deduction_after_check in Hscan at 1.
        prog_nf in Hscan.
        safe_choice_l Hscan.
        exact Hscan.
      - simpl in Hscan.
        unfold lia_deduction_check_body in Hscan at 1.
        prog_nf in Hscan.
        safe_choice_l Hscan.
        eapply IH.
        exact Hscan.
    }
    rewrite PreH5 in PreH7.
    unfold lia_deduction_scan_from_false in PreH7 at 1.
    unfold lia_deduction_scan_from in PreH7 at 1.
    simpl in PreH7.
    unfold lia_deduction_check_body in PreH7 at 1.
    prog_nf in PreH7.
    safe_choice_r PreH7.
    safe_choice_l PreH7.
    eapply Hscan_true.
    exact PreH7.
Qed. 

Lemma proof_of_lia_deduction_entail_wit_3_1 : lia_deduction_entail_wit_3_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  Exists (l_done ++ x :: nil) l0 l2 p2.
  split_pure_spatial.
  - sep_apply (InequList_seg_append l_done x (n + 1) p2 p y h PreH6 PreH4).
    cancel.
  - repeat split_pures; try solve [dump_pre_spatial; auto; try lia].
    + dump_pre_spatial.
      rewrite PreH5 in PreH7.
      unfold lia_deduction_scan_from_false in PreH7 at 1.
      unfold lia_deduction_scan_from in PreH7 at 1.
      simpl in PreH7.
      prog_nf in PreH7.
      unfold lia_deduction_check_body in PreH7 at 1.
      prog_nf in PreH7.
      safe_choice_r PreH7.
      safe_choice_r PreH7.
      all: try solve [
        unfold lia_deduction_scan_from_false;
        unfold lia_deduction_scan_from;
        exact PreH7
      ].
      all: try solve [lia].
      all: try solve [reflexivity].
    + dump_pre_spatial.
      rewrite PreH8, PreH5.
      rewrite <- app_assoc.
      reflexivity.
Qed. 

Lemma proof_of_lia_deduction_entail_wit_3_2 : lia_deduction_entail_wit_3_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  Exists (l_done ++ x :: nil) l0 l2 p2.
  split_pure_spatial.
  - sep_apply (InequList_seg_append l_done x (n + 1) p2 p y h PreH6 PreH4).
    cancel.
  - repeat split_pures; try solve [dump_pre_spatial; auto; try lia].
    + dump_pre_spatial.
      rewrite PreH5 in PreH7.
      unfold lia_deduction_scan_from_false in PreH7 at 1.
      unfold lia_deduction_scan_from in PreH7 at 1.
      simpl in PreH7.
      prog_nf in PreH7.
      unfold lia_deduction_check_body in PreH7 at 1.
      prog_nf in PreH7.
      safe_choice_r PreH7.
      safe_choice_r PreH7.
      all: try solve [
        unfold lia_deduction_scan_from_false;
        unfold lia_deduction_scan_from;
        exact PreH7
      ].
      all: try solve [lia].
      all: try solve [reflexivity].
    + dump_pre_spatial.
      rewrite PreH8, PreH5.
      rewrite <- app_assoc.
      reflexivity.
Qed. 

Lemma proof_of_lia_deduction_return_wit_1 : lia_deduction_return_wit_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  Exists p2. Exists l2.
  split_pure_spatial.
  - sep_apply (InequList_seg_app l_done l_todo (n + 1) p2 p).
    rewrite PreH3.
    LLM_pre_process ltac:(lia || int_auto).
  - repeat split_pures.
    + dump_pre_spatial; auto.
    + rewrite PreH1.
      sep_apply (inequlist_0_implies_nil l_todo (n + 1)).
      Intros.
      dump_pre_spatial.
      match goal with
      | Hnil : l_todo = nil |- _ => rewrite Hnil in PreH2
      | Hnil : nil = l_todo |- _ => rewrite <- Hnil in PreH2
      end.
      unfold lia_deduction_scan_from_false in PreH2 at 1.
      unfold lia_deduction_scan_from in PreH2 at 1.
      simpl in PreH2.
      prog_nf in PreH2.
      unfold lia_deduction_after_check in PreH2 at 1.
      prog_nf in PreH2.
      safe_choice_r PreH2.
      exact PreH2.
Qed. 

Lemma proof_of_lia_deduction_return_wit_2 : lia_deduction_return_wit_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  Exists p2 l2.
  split_pure_spatial.
  - LLM_pre_process ltac:(lia || int_auto).
  - split_pures; dump_pre_spatial; auto.
Qed. 

Lemma proof_of_lia_deduction_partial_solve_wit_1_pure_split_goal_1 : lia_deduction_partial_solve_wit_1_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
Qed.

Lemma proof_of_lia_deduction_partial_solve_wit_1_pure : lia_deduction_partial_solve_wit_1_pure.
Proof.
  aggressive_pre_process.
  Goal_apply (proof_of_lia_deduction_partial_solve_wit_1_pure_split_goal_1
    p1 l1 X BP0 pr n BP0_upper BP0_lower BP0_remain PreH1 PreH2 PreH3 PreH4
    PreH5 PreH6 PreH7 PreH8 PreH9 PreH10).
Qed. 

