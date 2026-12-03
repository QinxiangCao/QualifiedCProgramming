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

Lemma proof_of_free_InequList_return_wit_1_split_goal_spatial : free_InequList_return_wit_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(int_auto).
  subst.
  sep_apply (inequlist_0_implies_nil l n).
  Intros.
  cancel.
Qed.

Lemma proof_of_free_InequList_return_wit_1 : free_InequList_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply (proof_of_free_InequList_return_wit_1_split_goal_spatial n l p PreH1).
Qed. 

Lemma proof_of_free_InequList_return_wit_3_split_goal_spatial : free_InequList_return_wit_3_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(int_auto).
  subst.
  sep_apply (inequlist_0_implies_nil l0 n).
  Intros.
  cancel.
Qed.

Lemma proof_of_free_InequList_return_wit_3 : free_InequList_return_wit_3.
Proof.
  aggressive_pre_process.
  Goal_apply (proof_of_free_InequList_return_wit_3_split_goal_spatial
    n l p x l0 y h PreH1 PreH2 PreH3 PreH4 PreH5).
Qed. 

Lemma proof_of_eliminate_entail_wit_1 : eliminate_entail_wit_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  subst retval retval_2 retval_3.
  Exists nil nil nil l empty_bp.
  split_pure_spatial.
  - cancel (&( "BP0") # Ptr |-> BP0).
    cancel (&( BP0 # "BoundPair" ->ₛ "upper") # Ptr |->_).
    cancel (&( BP0 # "BoundPair" ->ₛ "lower") # Ptr |->_).
    cancel (&( BP0 # "BoundPair" ->ₛ "remain") # Ptr |->_).
    cancel (InequList r n l).
    simpl; unfold NULL.
    repeat split_pure_spatial; try cancel; auto.
    repeat split_pures; dump_pre_spatial; reflexivity.
  - repeat split_pures.
    + unfold eliminate_prog, empty_bp in PreH4 |- *.
      dump_pre_spatial; exact PreH4.
    + dump_pre_spatial; unfold form_BP, empty_bp; simpl; auto.
    + dump_pre_spatial; exact PreH5.
    + dump_pre_spatial; exact PreH6.
Qed. 

Lemma proof_of_eliminate_entail_wit_2_1 : eliminate_entail_wit_2_1.
Proof.
  LLM_pre_process ltac:(int_auto). subst todo.
  Exists (x :: up). Exists lo. Exists re. Exists l0.
  Exists (add_upper x b).
  split_pure_spatial.
  - simpl; Exists h; Exists upper; split_pure_spatial.
    + cancel (mpz_coef_array h n x).
      cancel (&( cur # "InequList" ->ₛ "coef") # Ptr |-> h).
      cancel (&( cur # "InequList" ->ₛ "next") # Ptr |-> upper).
      cancel (InequList upper n up).
      cancel (InequList y n l0).
      cancel (InequList lower n lo).
      cancel (InequList remain n re).
      cancel (&( "BP0") # Ptr |-> BP0).
      cancel (&( BP0 # "BoundPair" ->ₛ "upper") # Ptr |->_).
      cancel (&( BP0 # "BoundPair" ->ₛ "lower") # Ptr |->_).
      cancel (&( BP0 # "BoundPair" ->ₛ "remain") # Ptr |->_).
      apply store_ptr_undef_store_ptr.
    + split_pures; dump_pre_spatial; auto.
  - split_pures; try solve [dump_pre_spatial; auto; lia].
    + match goal with
      | Hsafe : safeExec ATrue (eliminate_from num _ _) _ |- _ =>
          unfold eliminate_from in Hsafe at 1; prog_nf in Hsafe; simpl in Hsafe;
          unfold eliminate_body in Hsafe at 1; prog_nf in Hsafe;
          safe_choice_l Hsafe;
          [dump_pre_spatial; exact Hsafe | rewrite <- coef_Znth_nth by lia; auto]
      end.
    + dump_pre_spatial.
      match goal with
      | Hform : form_BP up lo re b |- _ =>
          unfold form_BP, add_upper in *; destruct Hform as [? [? ?]];
          subst; simpl; auto
      end.
Qed. 

Lemma proof_of_eliminate_entail_wit_2_2 : eliminate_entail_wit_2_2.
Proof.
  LLM_pre_process ltac:(int_auto). subst todo.
  Exists up. Exists (x :: lo). Exists re. Exists l0.
  Exists (add_lower x b).
  split_pure_spatial.
  - simpl; Exists h; Exists lower; split_pure_spatial.
    + cancel (mpz_coef_array h n x).
      cancel (&( cur # "InequList" ->ₛ "coef") # Ptr |-> h).
      cancel (&( cur # "InequList" ->ₛ "next") # Ptr |-> lower).
      cancel (InequList upper n up).
      cancel (InequList y n l0).
      cancel (InequList lower n lo).
      cancel (InequList remain n re).
      cancel (&( "BP0") # Ptr |-> BP0).
      cancel (&( BP0 # "BoundPair" ->ₛ "upper") # Ptr |->_).
      cancel (&( BP0 # "BoundPair" ->ₛ "lower") # Ptr |->_).
      cancel (&( BP0 # "BoundPair" ->ₛ "remain") # Ptr |->_).
      apply store_ptr_undef_store_ptr.
    + split_pures; dump_pre_spatial; auto.
  - split_pures; try solve [dump_pre_spatial; auto; lia].
    + match goal with
      | Hsafe : safeExec ATrue (eliminate_from num _ _) _ |- _ =>
          unfold eliminate_from in Hsafe at 1; prog_nf in Hsafe; simpl in Hsafe;
          unfold eliminate_body in Hsafe at 1; prog_nf in Hsafe;
          safe_choice_r Hsafe; safe_choice_l Hsafe;
          [dump_pre_spatial; exact Hsafe | rewrite <- coef_Znth_nth by lia; lia]
      end.
    + dump_pre_spatial.
      match goal with
      | Hform : form_BP up lo re b |- _ =>
          unfold form_BP, add_lower in *; destruct Hform as [? [? ?]];
          subst; simpl; auto
      end.
Qed. 

Lemma proof_of_eliminate_entail_wit_2_3 : eliminate_entail_wit_2_3.
Proof.
  LLM_pre_process ltac:(int_auto). subst todo.
  Exists up. Exists lo. Exists (x :: re). Exists l0.
  Exists (add_remain x b).
  split_pure_spatial.
  - simpl; Exists h; Exists remain; split_pure_spatial.
    + cancel (mpz_coef_array h n x).
      cancel (&( cur # "InequList" ->ₛ "coef") # Ptr |-> h).
      cancel (&( cur # "InequList" ->ₛ "next") # Ptr |-> remain).
      cancel (InequList remain n re).
      cancel (InequList y n l0).
      cancel (InequList upper n up).
      cancel (InequList lower n lo).
      cancel (&( "BP0") # Ptr |-> BP0).
      cancel (&( BP0 # "BoundPair" ->ₛ "upper") # Ptr |->_).
      cancel (&( BP0 # "BoundPair" ->ₛ "lower") # Ptr |->_).
      cancel (&( BP0 # "BoundPair" ->ₛ "remain") # Ptr |->_).
      apply store_ptr_undef_store_ptr.
    + split_pures; dump_pre_spatial; auto.
  - split_pures; try solve [dump_pre_spatial; auto; lia].
    + match goal with
      | Hsafe : safeExec ATrue (eliminate_from num _ _) _ |- _ =>
          unfold eliminate_from in Hsafe at 1; prog_nf in Hsafe; simpl in Hsafe;
          unfold eliminate_body in Hsafe at 1; prog_nf in Hsafe;
          safe_choice_r Hsafe; safe_choice_r Hsafe;
          [dump_pre_spatial; exact Hsafe | rewrite <- coef_Znth_nth by lia; auto]
      end.
    + dump_pre_spatial.
      match goal with
      | Hform : form_BP up lo re b |- _ =>
          unfold form_BP, add_remain in *; destruct Hform as [? [? ?]];
          subst; simpl; auto
      end.
Qed. 

Lemma proof_of_eliminate_return_wit_1 : eliminate_return_wit_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  subst.
  Exists b up lo re upper lower remain.
  split_pure_spatial.
  - sep_apply (inequlist_0_implies_nil todo n).
    Intros.
    subst.
    cancel; dump_pre_spatial; auto.
  - sep_apply (inequlist_0_implies_nil todo n).
    Intros.
    subst.
    unfold eliminate_from in PreH2 at 1.
    simpl in PreH2.
    split_pures; try solve [dump_pre_spatial; auto; try lia].
Qed. 

Lemma proof_of_generate_new_constr_entail_wit_1 : generate_new_constr_entail_wit_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  Exists l (@nil Z) (coef_Znth cur_num c1 0) (- coef_Znth cur_num c2 0) (Zgcd (coef_Znth cur_num c1 0)
                 (- coef_Znth cur_num c2 0)) ((- coef_Znth cur_num c2 0) ÷
          Zgcd (coef_Znth cur_num c1 0)
               (- coef_Znth cur_num c2 0)) (coef_Znth cur_num c1 0 ÷
          Zgcd (coef_Znth cur_num c1 0)
               (- coef_Znth cur_num c2 0)) 0.
  prop_apply (mpz_coef_array_length r1 (num + 1) c1 PreH13).
  Intros.
  prop_apply (mpz_coef_array_length r2 (num + 1) c2 PreH14).
  Intros.
  split_pure_spatial.
  - cancel (mpz_coef_array retval_7 (num + 1) l).
    cancel (mpz_coef_array r1 (num + 1) c1).
    cancel (mpz_coef_array r2 (num + 1) c2).
    repeat cancel.
  - split_pures.
    all: try solve [dump_pre_spatial; subst; auto; try lia].
    + dump_pre_spatial.
      match goal with
      | Hsafe : safeExec ATrue (generate_new_constr_prog _ _ _) _ |- _ =>
          unfold generate_new_constr_prog in Hsafe at 1; prog_nf in Hsafe;
          safe_step Hsafe
      end.
      assert (Hgpos : 0 < Zgcd (coef_Znth cur_num c1 0)
                 (- coef_Znth cur_num c2 0)).
      { pose proof (Z.gcd_nonneg (coef_Znth cur_num c1 0)
                     (- coef_Znth cur_num c2 0)).
        destruct (Zgcd (coef_Znth cur_num c1 0)
                   (- coef_Znth cur_num c2 0)) eqn:Hg; try lia.
        apply Z.gcd_eq_0_l in Hg; lia. }
      rewrite zdiv_equiv by lia.
      rewrite zdiv_equiv by lia.
      match goal with
      | Hsafe : safeExec ATrue (generate_new_constr_from _ _ _ _ 0 nil) _ |- _ =>
          exact Hsafe
      end.
    + dump_pre_spatial. unfold coef_pre_eq. intros j Hj. lia.
Qed. 

Lemma proof_of_generate_new_constr_entail_wit_2 : generate_new_constr_entail_wit_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  set (v := (m2_v * coef_Znth i c2 0 +
             m1_v * coef_Znth i c1 0)).
  Exists (coef_replace_Znth i v c3) (prefix ++ v :: nil) an_v bn_v g_v m1_v m2_v v.
  subst v.
  split_pure_spatial.
  - repeat rewrite <- PreH10.
    repeat rewrite <- PreH3.
    repeat rewrite <- PreH4.
    repeat rewrite <- PreH5.
    repeat rewrite <- PreH6.
    repeat rewrite <- PreH7.
    change (store_Z (res + i * sizeof("__mpz_struct"))
        (m1_v * coef_Znth i c1 0 +
         m2_v * coef_Znth i c2 0))
      with (mpz_store res i
        (m1_v * coef_Znth i c1 0 +
         m2_v * coef_Znth i c2 0)).
    replace (m1_v * coef_Znth i c1 0 +
             m2_v * coef_Znth i c2 0)
      with (m2_v * coef_Znth i c2 0 +
            m1_v * coef_Znth i c1 0) by lia.
    sep_apply (mpz_coef_array_merge res i (num + 1)
      (m2_v * coef_Znth i c2 0 +
       m1_v * coef_Znth i c1 0) c3);
      try lia; try assumption.
    cancel (mpz_coef_array r1 (num + 1) c1).
    cancel (mpz_coef_array r2 (num + 1) c2).
    cancel (mpz_coef_array res (num + 1)
      (coef_replace_Znth i
        (m2_v * coef_Znth i c2 0 +
         m1_v * coef_Znth i c1 0) c3)).
    repeat cancel.
  - split_pures; try solve [dump_pre_spatial; subst; auto; try lia].
    + dump_pre_spatial.
      unfold generate_new_constr_from in PreH2 at 1. prog_nf in PreH2.
      destruct (skipn (Z.to_nat i) (Constraint_list c1)) as [|x0 xs] eqn:Hskip.
      { assert (Z.to_nat i < Datatypes.length (Constraint_list c1))%nat as Hilt.
        { rewrite <- (Nat2Z.id (Datatypes.length (Constraint_list c1))).
          apply Z2Nat.inj_lt; try lia.
          unfold coef_Zlength in PreH17.
          lia. }
        pose proof (proj2 (nth_error_Some (Constraint_list c1) (Z.to_nat i)) Hilt)
          as Hsome.
        replace (Z.to_nat i) with (Z.to_nat i + 0)%nat in Hsome by lia.
        rewrite <- (@nth_error_skipn Z (Z.to_nat i) (Constraint_list c1) 0%nat) in Hsome.
        rewrite Hskip in Hsome.
        simpl in Hsome.
        contradiction Hsome; reflexivity. }
      cbn in PreH2.
      prog_nf in PreH2.
      change (match Z.to_nat i with
              | 0%nat => const c1
              | S m => nth m (coef c1) 0
              end) with (coef_Znth i c1 0) in PreH2.
      change (match Z.to_nat i with
              | 0%nat => const c2
              | S m => nth m (coef c2) 0
              end) with (coef_Znth i c2 0) in PreH2.
      replace (m1_v * coef_Znth i c1 0 +
               m2_v * coef_Znth i c2 0)
        with (m2_v * coef_Znth i c2 0 +
              m1_v * coef_Znth i c1 0) in PreH2 by lia.
      unfold generate_new_constr_from.
      replace (skipn (Z.to_nat (i + 1)) (Constraint_list c1)) with xs.
      2:{
        replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
        assert (forall (A: Type) (n: nat) (l: list A),
          tl (skipn n l) = skipn (S n) l) as Htail.
        { intros A n.
          induction n; intros [|a l0]; simpl; auto. }
        pose proof (Htail Z (Z.to_nat i) (Constraint_list c1)) as Htail_i.
        rewrite Hskip in Htail_i.
        simpl in Htail_i.
        exact Htail_i.
      }
      exact PreH2.
    + dump_pre_spatial. rewrite Zlength_app_cons. lia.
    + dump_pre_spatial. rewrite coef_replace_Znth_length. assumption.
    + dump_pre_spatial.
      eapply coef_pre_eq_extend; eauto; lia.
Qed. 

Lemma proof_of_generate_new_constr_return_wit_1_split_goal_1 : generate_new_constr_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  assert (Hi : i = num + 1) by lia.
  assert (Heq : c3 = list_Constraint prefix).
  { eapply coef_pre_eq_complete; eauto. lia. }
  subst c3.
  unfold generate_new_constr_from.
  assert (Hskip :
    skipn (Z.to_nat i) (Constraint_list c1) = nil).
  { apply skipn_all2.
    apply Nat2Z.inj_le.
    rewrite Z2Nat.id by lia.
    unfold coef_Zlength in PreH16.
    lia. }
  rewrite Hskip.
  cbn.
  prog_nf.
  reflexivity.
Qed.

Lemma proof_of_generate_new_constr_return_wit_1 : generate_new_constr_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply (proof_of_generate_new_constr_return_wit_1_split_goal_1
    c1 c2 r1 r2 num cur_num c3 prefix an_v bn_v g_v m1_v m2_v i res
    PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11
    PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19).
Qed. 

Lemma proof_of_generate_new_constr_partial_solve_wit_16_pure_split_goal_1 : generate_new_constr_partial_solve_wit_16_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial.
  match goal with
  | Hsafe : safeExec ATrue (generate_new_constr_prog _ _ _) _ |- _ =>
      unfold generate_new_constr_prog in Hsafe;
      safe_step Hsafe
  end.
  pose proof (gcd_divexact_pos
                (coef_Znth cur_num c1 0)
                (-(coef_Znth cur_num c2 0))
                ltac:(lia) ltac:(lia)) as [Hg_nonzero _].
  exact Hg_nonzero.
Qed.

Lemma proof_of_generate_new_constr_partial_solve_wit_16_pure_split_goal_2 : generate_new_constr_partial_solve_wit_16_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial.
  match goal with
  | Hsafe : safeExec ATrue (generate_new_constr_prog _ _ _) _ |- _ =>
      unfold generate_new_constr_prog in Hsafe;
      safe_step Hsafe
  end.
  pose proof (gcd_divexact_pos
                (coef_Znth cur_num c1 0)
                (-(coef_Znth cur_num c2 0))
                ltac:(lia) ltac:(lia)) as [Hg_nonzero [_ Hbn_div]].
  assert (Hg_pos : 0 < Zgcd (coef_Znth cur_num c1 0)
                            (-(coef_Znth cur_num c2 0))).
  { pose proof (Z.gcd_nonneg (coef_Znth cur_num c1 0)
                               (-(coef_Znth cur_num c2 0))).
    lia. }
  rewrite Z.quot_div_nonneg by lia.
  exact Hbn_div.
Qed.

Lemma proof_of_generate_new_constr_partial_solve_wit_16_pure : generate_new_constr_partial_solve_wit_16_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply (proof_of_generate_new_constr_partial_solve_wit_16_pure_split_goal_1
      c1 c2 X r1 r2 num cur_num retval retval_2 retval_3 retval_4 retval_5
      retval_6 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10
      PreH11 PreH12 PreH13 PreH14 PreH15 PreH16).
  - Goal_apply (proof_of_generate_new_constr_partial_solve_wit_16_pure_split_goal_2
      c1 c2 X r1 r2 num cur_num retval retval_2 retval_3 retval_4 retval_5
      retval_6 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10
      PreH11 PreH12 PreH13 PreH14 PreH15 PreH16).
Qed. 

Lemma proof_of_generate_new_constr_partial_solve_wit_17_pure_split_goal_1 : generate_new_constr_partial_solve_wit_17_pure_split_goal_1.
Abort.

Lemma proof_of_generate_new_constr_partial_solve_wit_17_pure_split_goal_2 : generate_new_constr_partial_solve_wit_17_pure_split_goal_2.
Abort.

Lemma proof_of_generate_new_constr_partial_solve_wit_17_pure : generate_new_constr_partial_solve_wit_17_pure.
Proof.
  LLM_pre_process ltac:(int_auto).
  repeat split_pures; dump_pre_spatial.
  - match goal with
    | Hsafe : safeExec ATrue (generate_new_constr_prog _ _ _) _ |- _ =>
        unfold generate_new_constr_prog in Hsafe;
        safe_step Hsafe
    end.
    pose proof (gcd_divexact_pos
                  (coef_Znth cur_num c1 0)
                  (-(coef_Znth cur_num c2 0))
                  ltac:(lia) ltac:(lia)) as [Hg_nonzero [Han_div _]].
    assert (Hg_pos : 0 < Zgcd (coef_Znth cur_num c1 0)
                              (-(coef_Znth cur_num c2 0))) by
      (pose proof (Z.gcd_nonneg (coef_Znth cur_num c1 0)
                                (-(coef_Znth cur_num c2 0)));
       lia).
    rewrite Z.quot_div_nonneg by lia.
    exact Han_div.
  - match goal with
    | Hsafe : safeExec ATrue (generate_new_constr_prog _ _ _) _ |- _ =>
        unfold generate_new_constr_prog in Hsafe;
        safe_step Hsafe
    end.
    pose proof (gcd_divexact_pos
                  (coef_Znth cur_num c1 0)
                  (-(coef_Znth cur_num c2 0))
                  ltac:(lia) ltac:(lia)) as [Hg_nonzero _].
    exact Hg_nonzero.
Qed. 

Lemma proof_of_generate_new_constraint_list_entail_wit_1_split_goal_1 : generate_new_constraint_list_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto); reflexivity.
Qed.

Lemma proof_of_generate_new_constraint_list_entail_wit_1_split_goal_2 : generate_new_constraint_list_entail_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto); reflexivity.
Qed.

Lemma proof_of_generate_new_constraint_list_entail_wit_1 : generate_new_constraint_list_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply (proof_of_generate_new_constraint_list_entail_wit_1_split_goal_1
      n l1 num cur_num PreH1 PreH2 PreH3 PreH4).
  - Goal_apply (proof_of_generate_new_constraint_list_entail_wit_1_split_goal_2
      n l1 l2 l_init num cur_num PreH1 PreH2 PreH3 PreH4).
Qed. 

Lemma proof_of_generate_new_constraint_list_entail_wit_2 : generate_new_constraint_list_entail_wit_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  destruct l12 as [| c1_cur l12_tail].
  - simpl. Intros. contradiction.
  - simpl. Intros p1_coef p1_next.
    Exists l11 (c1_cur :: l12_tail) l12_tail c1_cur (@nil Constraint) l2 acc.
    split_pure_spatial.
    + simpl.
      Exists p1_coef p1_next.
      split_pure_spatial.
      * cancel (InequList_seg r1 p1 n l11).
        cancel (&( p1 # "InequList" ->ₛ "coef") # Ptr |-> p1_coef).
        cancel (mpz_coef_array p1_coef n c1_cur).
        cancel (&( p1 # "InequList" ->ₛ "next") # Ptr |-> p1_next).
        cancel (InequList p1_next n l12_tail).
        cancel (InequList r2 n l2).
        cancel (InequList res n acc).
      * split_pures; dump_pre_spatial; subst; auto; try lia; try reflexivity.
    + split_pures; try solve [dump_pre_spatial; subst; auto; try lia; try reflexivity].
Qed. 

Lemma proof_of_generate_new_constraint_list_entail_wit_3_split_goal_1 : generate_new_constraint_list_entail_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  subst l12 l22.
  inversion PreH7; subst.
  simpl.
  unfold generate_new_constraints_inner_body, generate_new_constraints_after_one.
  prog_nf.
  try reflexivity.
Qed.

Lemma proof_of_generate_new_constraint_list_entail_wit_3 : generate_new_constraint_list_entail_wit_3.
Proof.
  aggressive_pre_process.
  Goal_apply (proof_of_generate_new_constraint_list_entail_wit_3_split_goal_1
    n l1 l2 num cur_num l11 l12 l12_tail c1_cur l21 l22 acc p1 p2 x l0 h
    x_2 l0_2 h_2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9
    PreH10 PreH11 PreH12 PreH13).
Qed. 

Lemma proof_of_generate_new_constraint_list_entail_wit_4 : generate_new_constraint_list_entail_wit_4.
Proof.
  LLM_pre_process ltac:(int_auto).
  subst n l1 l12 l2 l22.
  Exists l11 (c1_cur :: l12_tail) l12_tail c1_cur
    (l21 ++ c2_cur :: nil) l22_tail (c3 :: acc).
  split_pure_spatial.
  - sep_apply (InequList_seg_append l21 c2_cur (num + 1) r2 p2 p2_next
      p2_coef PreH9 PreH11).
    cancel (InequList retval_2 (num + 1) (c3 :: acc)).
    simpl.
    Exists p1_coef p1_next.
    split_pure_spatial.
    + cancel (InequList_seg r1 p1 (num + 1) l11).
      cancel (&( p1 # "InequList" ->ₛ "coef") # Ptr |-> p1_coef).
      cancel (mpz_coef_array p1_coef (num + 1) c1_cur).
      cancel (&( p1 # "InequList" ->ₛ "next") # Ptr |-> p1_next).
      cancel (InequList p1_next (num + 1) l12_tail).
      cancel (InequList_seg r2 p2_next (num + 1) (l21 ++ c2_cur :: nil)).
      cancel (InequList p2_next (num + 1) l22_tail).
    + split_pures; try solve [dump_pre_spatial; subst; auto; try lia; try reflexivity].
  - split_pures; try solve [dump_pre_spatial; subst; auto; try lia; try reflexivity].
    dump_pre_spatial.
    rewrite <- app_assoc.
    reflexivity.
Qed. 

Lemma proof_of_generate_new_constraint_list_entail_wit_5 : generate_new_constraint_list_entail_wit_5.
Proof.
  LLM_pre_process ltac:(int_auto); subst.
  inversion PreH6; subst; clear PreH6. injection H as Hx Hl. subst x l0.
  Exists (l11 ++ c1_cur :: nil).
  Exists l12_tail.
  Exists acc.
  split_pure_spatial.
  - sep_apply (InequList_seg_append l11 c1_cur (num + 1) r1 p1 y h PreH8 PreH1).
    sep_apply (InequList_seg_app l21 l22 (num + 1) r2 0).
    LLM_pre_process ltac:(int_auto).
  - sep_apply (inequlist_0_implies_nil l22 (num + 1)).
    LLM_pre_process ltac:(int_auto).
    subst l22.
    simpl in PreH4.
    prog_nf in PreH4.
    rewrite app_nil_r in PreH4.
    rewrite app_nil_r.
    split_pures; try solve [dump_pre_spatial; subst; auto; try lia; try reflexivity].
    * dump_pre_spatial.
      rewrite <- app_assoc.
      reflexivity.
Qed. 

Lemma proof_of_generate_new_constraint_list_return_wit_1_split_goal_1 : generate_new_constraint_list_return_wit_1_split_goal_1.
Abort.

Lemma proof_of_generate_new_constraint_list_return_wit_1_split_goal_spatial : generate_new_constraint_list_return_wit_1_split_goal_spatial.
Abort.

Lemma proof_of_generate_new_constraint_list_return_wit_1 : generate_new_constraint_list_return_wit_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  subst p1.
  sep_apply (inequlist_0_implies_nil l12 n).
  Intros_p Hnil.
  subst l12.
  simpl generate_new_constraint_list_loop in PreH2.
  Exists acc.
  split_pure_spatial.
  - subst l1.
    rewrite app_nil_r.
    assert (Hdeg : forall p n l,
      InequList_seg p 0 n l |-- InequList p n l).
    {
      intros ptr width items; revert ptr; induction items as [|item items IH]; intros ptr; simpl.
      - LLM_pre_process ltac:(lia || int_auto).
      - Intros c z. sep_apply (IH z). Exists c z.
        split_pure_spatial; [repeat cancel | split_pures; dump_pre_spatial; assumption].
    }
    sep_apply (Hdeg r1 n l11).
    cancel.
  - dump_pre_spatial; exact PreH2.
Qed.

Lemma proof_of_generate_new_constraint_list_partial_solve_wit_1_pure_split_goal_1 : generate_new_constraint_list_partial_solve_wit_1_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
Qed.

Lemma proof_of_generate_new_constraint_list_partial_solve_wit_1_pure : generate_new_constraint_list_partial_solve_wit_1_pure.
Proof.
  aggressive_pre_process.
  Goal_apply (proof_of_generate_new_constraint_list_partial_solve_wit_1_pure_split_goal_1
    n l1 l2 X r1 r2 num cur_num init l11 l12 l12_tail c1_cur l21 l22
    l22_tail c2_cur acc p1 p2 p1_coef p2_coef p1_next p2_next res PreH1
    PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12
    PreH13 PreH14 PreH15 PreH16 PreH17).
Qed.

