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

From SimpleC.EE.Applications_human.gmp.fme Require Import fme_gmp_proof_manual_core.
From SimpleC.EE.Applications_human.gmp.fme Require Import fme_gmp_proof_manual_shadow.

Include fme_gmp_proof_manual_core.
Include fme_gmp_proof_manual_shadow.

Lemma proof_of_lia_deduction_low_level_spec_entail_low_level_spec_aux : lia_deduction_low_level_spec_entail_low_level_spec_aux.
Proof.
  unfold lia_deduction_low_level_spec_entail_low_level_spec_aux.
  intros B p1_low_level_spec_aux l1_low_level_spec_aux c_low_level_spec_aux X_low_level_spec_aux BP0 pr n.
  LLM_pre_process ltac:(int_auto).
  Intros BP0_upper BP0_lower BP0_remain.
  prop_apply (InequList_coef_Zlength
    p1_low_level_spec_aux (n + 1) l1_low_level_spec_aux).
  Intros_p Hcoef_lengths.
  pose proof (proof_of_lia_deduction_triple
    n l1_low_level_spec_aux) as Htriple.
  assert (Hpre :
    1 <= n /\
    (forall c : Constraint,
      In c l1_low_level_spec_aux -> coef_Zlength c = n + 1)).
  { split; [lia | exact Hcoef_lengths]. }
  assert (Herr_free :
    ~ MonadErr.err (lia_deduction_prog n l1_low_level_spec_aux) tt).
  {
    unfold Hoare in Htriple.
    destruct Htriple as [_ Herr].
    intro Herrun.
    eapply Herr; eauto.
  }
  Exists p1_low_level_spec_aux.
  Exists l1_low_level_spec_aux.
  Exists (fun r x =>
    (lia_deduction_prog n l1_low_level_spec_aux).(MonadErr.nrm)
      tt r x).
  Exists BP0.
  Exists BP0_upper BP0_lower BP0_remain.
  split_pure_spatial.
  - cancel (&( "BP0") # Ptr |-> BP0).
    cancel (&( BP0 # "BoundPair" ->ₛ "upper") # Ptr |-> BP0_upper).
    cancel (&( BP0 # "BoundPair" ->ₛ "lower") # Ptr |-> BP0_lower).
    cancel (&( BP0 # "BoundPair" ->ₛ "remain") # Ptr |-> BP0_remain).
    cancel (pr # Ptr |-> p1_low_level_spec_aux).
    cancel (InequList p1_low_level_spec_aux (n + 1) l1_low_level_spec_aux).
    Intros_r retval.
    apply_sepcon_adjoint.
    cancel.
    Split.
    + 
      Intros p2_3. Intros l2_3. Intros. Intros. Intros.
      Left.
      Exists p2_3. Exists l2_3. 
      split_pure_spatial.
      * cancel (&( "BP0") # Ptr |-> BP0).
        cancel (pr # Ptr |-> p2_3).
        cancel (&( BP0 # "BoundPair" ->ₛ "upper") # Ptr |->_).
        cancel (&( BP0 # "BoundPair" ->ₛ "lower") # Ptr |->_).
        cancel (&( BP0 # "BoundPair" ->ₛ "remain") # Ptr |->_).
      * split_pures.
        -- dump_pre_spatial; auto.
        -- dump_pre_spatial.
           match goal with
           | Hret : safeExec ATrue (return (makepair 1 l2_3)) _ |- _ =>
               apply safeExec_ret_Atrue_finnal in Hret;
               destruct Hret as [σ Hrun]
           end.
           unfold applyf.
           eapply (highstepbind_derive
             (lia_deduction_prog n l1_low_level_spec_aux)
             c_low_level_spec_aux ATrue (makepair 1 l2_3) ATrue).
           ++ apply (proj2 (hs_eval_equiv_angelic_triple
                (lia_deduction_prog n l1_low_level_spec_aux)
                ATrue (makepair 1 l2_3) ATrue)).
              unfold valid_angelic_triple, ATrue.
              intros [] _.
              exists (makepair 1 l2_3), σ.
              split; [exact Hrun | auto].
           ++ assumption.
    + 
      Intros p2_4. Intros l2_4. Intros. Intros. Intros.
      Right.
      Exists p2_4. Exists l2_4. 
      split_pure_spatial.
      * cancel (&( "BP0") # Ptr |-> BP0).
        cancel (pr # Ptr |-> p2_4).
        cancel (InequList p2_4 (n + 1) l2_4).
        cancel (&( BP0 # "BoundPair" ->ₛ "upper") # Ptr |->_).
        cancel (&( BP0 # "BoundPair" ->ₛ "lower") # Ptr |->_).
        cancel (&( BP0 # "BoundPair" ->ₛ "remain") # Ptr |->_).
      * split_pures.
        -- dump_pre_spatial; auto.
        -- dump_pre_spatial.
           match goal with
           | Hret : safeExec ATrue (return (makepair 0 l2_4)) _ |- _ =>
               apply safeExec_ret_Atrue_finnal in Hret;
               destruct Hret as [σ Hrun]
           end.
           unfold applyf.
           eapply (highstepbind_derive
             (lia_deduction_prog n l1_low_level_spec_aux)
             c_low_level_spec_aux ATrue (makepair 0 l2_4) ATrue).
           ++ apply (proj2 (hs_eval_equiv_angelic_triple
                (lia_deduction_prog n l1_low_level_spec_aux)
                ATrue (makepair 0 l2_4) ATrue)).
              unfold valid_angelic_triple, ATrue.
              intros [] _.
              exists (makepair 0 l2_4), σ.
              split; [exact Hrun | auto].
           ++ assumption.
  - split_pures; dump_pre_spatial; auto.
    apply safeExec_monad_Atrue_finnal.
    exact Herr_free.
Qed. 

Lemma proof_of_lia_deduction_low_level_spec_entail_high_level_spec : lia_deduction_low_level_spec_entail_high_level_spec.
Proof.
  LLM_pre_process ltac:(int_auto).
  Intros BP0_upper BP0_lower BP0_remain.
  prop_apply (InequList_coef_Zlength p1 (n + 1) l1).
  Intros_p Hcoef_lengths.
  pose proof (proof_of_lia_deduction_triple n l1) as Htriple.
  assert (Hpre : 1 <= n /\
    (forall c : Constraint, In c l1 -> coef_Zlength c = n + 1)).
  {
    split.
    - lia.
    - exact Hcoef_lengths.
  }
  assert (Herr_free : ~ MonadErr.err (lia_deduction_prog n l1) tt).
  {
    unfold Hoare in Htriple.
    destruct Htriple as [_ Herr].
    intro Herrun.
    eapply Herr; eauto.
  }
  Exists p1.
  Exists l1.
  Exists (fun r x => (lia_deduction_prog n l1).(MonadErr.nrm) tt r x).
  Exists BP0.
  Exists BP0_upper BP0_lower BP0_remain.
  split_pure_spatial.
  - cancel (&( "BP0") # Ptr |-> BP0).
    cancel (&( BP0 # "BoundPair" ->ₛ "upper") # Ptr |-> BP0_upper).
    cancel (&( BP0 # "BoundPair" ->ₛ "lower") # Ptr |-> BP0_lower).
    cancel (&( BP0 # "BoundPair" ->ₛ "remain") # Ptr |-> BP0_remain).
    cancel (pr # Ptr |-> p1).
    cancel (InequList p1 (n + 1) l1).
    Intros_r retval.
    apply_sepcon_adjoint.
    cancel.
    Split.
    + Intros p2_3.
      Intros l2_2.
      Intros.
      Intros.
      Intros.
      match goal with
      | Hsafe : safeExec ATrue (return (makepair 1 l2_2)) _ |- _ =>
          apply safeExec_ret_Atrue_finnal in Hsafe;
          destruct Hsafe as [σ Hrun]
      end.
      unfold Hoare in Htriple.
      destruct Htriple as [Hpost _].
      specialize (Hpost (makepair 1 l2_2) tt σ Hpre Hrun).
      simpl in Hpost.
      destruct Hpost as [[Hret Hunsat] | [Hret [Himpl Hzero]]].
      * Left.
        Exists p2_3 BP0.
        split_pure_spatial.
        -- LLM_pre_process ltac:(lia || int_auto).
        -- split_pures; dump_pre_spatial; auto.
      * lia.
    + Intros p2_4.
      Intros l2_3.
      Intros.
      Intros.
      Intros.
      match goal with
      | Hsafe : safeExec ATrue (return (makepair 0 l2_3)) _ |- _ =>
          apply safeExec_ret_Atrue_finnal in Hsafe;
          destruct Hsafe as [σ Hrun]
      end.
      unfold Hoare in Htriple.
      destruct Htriple as [Hpost _].
      specialize (Hpost (makepair 0 l2_3) tt σ Hpre Hrun).
      simpl in Hpost.
      destruct Hpost as [[Hret Hunsat] | [Hret [Himpl Hzero]]].
      * lia.
      * Right.
        Exists p2_4 l2_3 BP0.
        split_pure_spatial.
        -- LLM_pre_process ltac:(lia || int_auto).
        -- split_pures; dump_pre_spatial; auto.
  - split_pures; dump_pre_spatial; auto.
    apply safeExec_monad_Atrue_finnal.
    exact Herr_free.
Qed. 

Lemma proof_of_real_shadow_low_level_spec_entail_low_level_spec_aux : real_shadow_low_level_spec_entail_low_level_spec_aux.
Proof.
  unfold real_shadow_low_level_spec_entail_low_level_spec_aux.
  intros B p1_low_level_spec_aux l1_low_level_spec_aux c_low_level_spec_aux X_low_level_spec_aux BP0 pr n.
  LLM_pre_process ltac:(int_auto).
  Intros BP0_upper BP0_lower BP0_remain.
  Exists p1_low_level_spec_aux l1_low_level_spec_aux.
  Exists (fun l => weakestpre (c_low_level_spec_aux l) X_low_level_spec_aux).
  Exists BP0 BP0_upper BP0_lower BP0_remain.
  split_pure_spatial.
  - cancel (&( "BP0") # Ptr |-> BP0).
    cancel (&( BP0 # "BoundPair" ->ₛ "upper") # Ptr |-> BP0_upper).
    cancel (&( BP0 # "BoundPair" ->ₛ "lower") # Ptr |-> BP0_lower).
    cancel (&( BP0 # "BoundPair" ->ₛ "remain") # Ptr |-> BP0_remain).
    cancel (pr # Ptr |-> p1_low_level_spec_aux).
    cancel (InequList p1_low_level_spec_aux (n + 1) l1_low_level_spec_aux).
    apply_sepcon_adjoint.
    cancel.
    Intros p2_2 l2_2. Intros.
    Exists p2_2 l2_2.
    split_pure_spatial.
    + cancel (&( "BP0") # Ptr |-> BP0).
      cancel (pr # Ptr |-> p2_2).
      cancel (InequList p2_2 (n + 1) l2_2).
      cancel (&( BP0 # "BoundPair" ->ₛ "upper") # Ptr |->_).
      cancel (&( BP0 # "BoundPair" ->ₛ "lower") # Ptr |->_).
      cancel (&( BP0 # "BoundPair" ->ₛ "remain") # Ptr |->_).
    + dump_pre_spatial.
      unfold applyf.
      match goal with
      | Hret : safeExec ATrue (return l2_2) _ |- _ =>
          unfold safeExec, safe in Hret |- *;
          destruct Hret as [s [Hs Hwp]];
          rewrite wp_ret in Hwp;
          exists s; split; assumption
      end.
  - split_pures; dump_pre_spatial; auto.
    unfold safeExec, safe in H |- *.
    destruct H as [s [Hs Hwp]].
    rewrite wp_bind in Hwp.
    exists s; split; assumption.
Qed. 

Lemma proof_of_real_shadow_low_level_spec_entail_high_level_spec : real_shadow_low_level_spec_entail_high_level_spec.
Proof.
  unfold real_shadow_low_level_spec_entail_high_level_spec.
  intros p1 l1 local_BP0 pr n.
  LLM_pre_process ltac:(int_auto).
  Intros BP0_upper BP0_lower BP0_remain.
  prop_apply (InequList_coef_Zlength p1 (n + 1) l1).
  Intros_p Hcoef_lengths.
  Exists p1 l1.
  Exists (fun l (_ : unit) => LP_implies l1 l /\ InequList_Zeros l 1 (n + 1)).
  Exists local_BP0 BP0_upper BP0_lower BP0_remain.
  split_pure_spatial.
  - cancel (&( "BP0") # Ptr |-> local_BP0).
    cancel (&( local_BP0 # "BoundPair" ->ₛ "upper") # Ptr |-> BP0_upper).
    cancel (&( local_BP0 # "BoundPair" ->ₛ "lower") # Ptr |-> BP0_lower).
    cancel (&( local_BP0 # "BoundPair" ->ₛ "remain") # Ptr |-> BP0_remain).
    cancel (pr # Ptr |-> p1).
    cancel (InequList p1 (n + 1) l1).
    apply_sepcon_adjoint.
    cancel.
    Intros p2_2 l2_2. Intros.
    Exists p2_2 l2_2.
    split_pure_spatial.
    + cancel (&( "BP0") # Ptr |-> local_BP0).
      cancel (pr # Ptr |-> p2_2).
      cancel (InequList p2_2 (n + 1) l2_2).
      cancel (&( local_BP0 # "BoundPair" ->ₛ "upper") # Ptr |->_).
      cancel (&( local_BP0 # "BoundPair" ->ₛ "lower") # Ptr |->_).
      cancel (&( local_BP0 # "BoundPair" ->ₛ "remain") # Ptr |->_).
    + match goal with
      | Hret : safeExec ATrue (return l2_2) _ |- _ =>
          unfold safeExec, safe in Hret;
          destruct Hret as [s [Hs Hwp]];
          rewrite wp_ret in Hwp;
          destruct Hwp as [Himpl Hzeros]
      end.
      split_pures; dump_pre_spatial; assumption.
  - split_pures; dump_pre_spatial; auto.
    pose proof (proof_of_real_shadow_triple n l1) as Htriple.
    unfold Hoare in Htriple.
    destruct Htriple as [Hpost Herr].
    unfold safeExec, safe, weakestpre.
    exists tt; split; [exact I |].
    split.
    + intro He. eapply Herr; [split; [lia | exact Hcoef_lengths] | exact He].
    + intros l s Hrun.
      assert (Hn : 1 <= n) by lia.
      specialize (Hpost l tt s (conj Hn Hcoef_lengths) Hrun).
      tauto.
Qed. 

Lemma proof_of_generate_new_constraint_list_low_level_spec_entail_low_level_spec_aux_with_rel : generate_new_constraint_list_low_level_spec_entail_low_level_spec_aux_with_rel.
Proof.
  LLM_pre_process ltac:(int_auto).
  prop_apply (InequList_coef_Zlength r1 n l1).
  prop_apply (InequList_coef_Zlength r2 n l2).
  Intros_p Hlen_r1.
  Intros_p Hlen_r2.
  pose proof (proof_of_generate_new_constraint_list_triple
                cur_num
                l1
                l2
                l_init) as Htriple.
  assert (Hpair :
    forall c1 c2 : Constraint,
      In c1 l1 ->
      In c2 l2 ->
      1 <= cur_num /\
      cur_num < coef_Zlength c1 /\
      coef_Zlength c1 = coef_Zlength c2 /\
      coef_Znth cur_num c1 0 > 0 /\
      coef_Znth cur_num c2 0 < 0).
  {
    intros c1 c2 Hc1 Hc2.
    repeat split; try lia.
    - pose proof (Hlen_r1 c1 Hc1); lia.
    - rewrite (Hlen_r1 c1 Hc1), (Hlen_r2 c2 Hc2); reflexivity.
    - exact (H4 c1 Hc1).
    - exact (H5 c2 Hc2).
  }
  assert (Herr_free : ~ MonadErr.err (generate_new_constraint_list_prog
    cur_num l1 l2
    l_init) tt).
  {
    unfold Hoare in Htriple.
    destruct Htriple as [_ Herr].
    intro Herrun.
    eapply Herr; eauto.
  }
  Exists n.
  Exists l1.
  Exists l2.
  Exists l_init.
  Exists (fun l x => (generate_new_constraint_list_prog
    cur_num l1 l2
    l_init).(MonadErr.nrm) tt l x).
  split_pure_spatial.
  - cancel (InequList r1 n l1).
    cancel (InequList r2 n l2).
    cancel (InequList init n l_init).
    Intros_r retval.
    apply_sepcon_adjoint.
    cancel.
    Intros l3_2.
    Intros.
    Intros.
    match goal with
    | Hsafe : safeExec ATrue (return l3_2) _ |- _ =>
        apply safeExec_ret_Atrue_finnal in Hsafe;
        destruct Hsafe as [σ Hrun]
    end.
    unfold Hoare in Htriple.
    destruct Htriple as [Hpost _].
    specialize (Hpost l3_2 tt σ Hpair Hrun).
    destruct Hpost as [l4 [Hgen Heq]].
    Exists l3_2 l4.
    split_pure_spatial.
    + LLM_pre_process ltac:(lia || int_auto).
    + split_pures; dump_pre_spatial; auto.
      unfold applyf.
      eapply (highstepbind_derive
        (generate_new_constraint_list_prog
          cur_num
          l1
          l2
          l_init)
        c ATrue l3_2 ATrue).
      * apply (proj2 (hs_eval_equiv_angelic_triple
          (generate_new_constraint_list_prog
            cur_num
            l1
            l2
            l_init)
          ATrue l3_2 ATrue)).
        unfold valid_angelic_triple, ATrue.
        intros [] _.
        exists l3_2, σ.
        split.
        -- exact Hrun.
        -- auto.
      * assumption.
  - split_pures; dump_pre_spatial; auto.
    apply safeExec_monad_Atrue_finnal.
    exact Herr_free.
Qed. 

Lemma proof_of_generate_new_constraint_list_low_level_spec_entail_high_level_spec : generate_new_constraint_list_low_level_spec_entail_high_level_spec.
Proof.
  unfold generate_new_constraint_list_low_level_spec_entail_high_level_spec.
  intros n l1 l2 l_init r1 r2 local_num cur_num init.
  LLM_pre_process ltac:(int_auto).
  prop_apply (InequList_coef_Zlength r1 n l1).
  prop_apply (InequList_coef_Zlength r2 n l2).
  Intros_p Hlen_r1.
  Intros_p Hlen_r2.
  pose proof (proof_of_generate_new_constraint_list_triple cur_num l1 l2 l_init) as Htriple.
  assert (Hpair :
    forall c1 c2 : Constraint,
      In c1 l1 ->
      In c2 l2 ->
      1 <= cur_num /\
      cur_num < coef_Zlength c1 /\
      coef_Zlength c1 = coef_Zlength c2 /\
      coef_Znth cur_num c1 0 > 0 /\
      coef_Znth cur_num c2 0 < 0).
  {
    intros c1 c2 Hc1 Hc2.
    pose proof (H3 c1 Hc1) as Hpos.
    pose proof (H4 c2 Hc2) as Hneg.
    pose proof (Hlen_r1 c1 Hc1) as Hlen1.
    pose proof (Hlen_r2 c2 Hc2) as Hlen2.
    repeat split; try lia.
  }
  assert (Herr_free : ~ MonadErr.err (generate_new_constraint_list_prog cur_num l1 l2 l_init) tt).
  {
    unfold Hoare in Htriple.
    destruct Htriple as [_ Herr].
    intro Herrun.
    eapply Herr; eauto.
  }
  Exists n.
  Exists l1.
  Exists l2.
  Exists l_init.
  Exists (fun l x => (generate_new_constraint_list_prog cur_num l1 l2 l_init).(MonadErr.nrm) tt l x).
  split_pure_spatial.
  - cancel (InequList r1 n l1).
    cancel (InequList r2 n l2).
    cancel (InequList init n l_init).
    Intros_r retval.
    apply_sepcon_adjoint.
    cancel.
    Intros l3_2.
    Intros.
    Intros.
    match goal with
    | Hsafe : safeExec ATrue (return l3_2) _ |- _ =>
        apply safeExec_ret_Atrue_finnal in Hsafe;
        destruct Hsafe as [σ Hrun]
    end.
    unfold Hoare in Htriple.
    destruct Htriple as [Hpost _].
        specialize (Hpost l3_2 tt σ Hpair Hrun).
        destruct Hpost as [l4 [Hgen Hl3]].
        Exists l3_2.
        Exists l4.
        split_pure_spatial.
        + cancel (InequList r1 n l1).
          cancel (InequList r2 n l2).
          cancel (InequList retval n l3_2).
        + split_pures; dump_pre_spatial; auto.
  - split_pures; try solve [dump_pre_spatial; subst; auto; try lia].
    dump_pre_spatial.
    apply safeExec_monad_Atrue_finnal.
    exact Herr_free.
Qed. 

Lemma proof_of_generate_new_constr_low_level_spec_entail_low_level_spec_aux : generate_new_constr_low_level_spec_entail_low_level_spec_aux.
Proof.
  LLM_pre_process ltac:(int_auto).
  Exists c1.
  Exists c2.
  Exists (fun result => weakestpre (c result) X).
  split_pure_spatial.
  - cancel (mpz_coef_array r1 (num + 1) c1).
    cancel (mpz_coef_array r2 (num + 1) c2).
    Intros_r retval.
    apply_sepcon_adjoint.
    Intros c3_2.
    Intros.
    Exists c3_2.
    split_pure_spatial.
    + LLM_pre_process ltac:(lia || int_auto).
    + split_pures; dump_pre_spatial; auto.
      unfold applyf, safeExec, safe, weakestpre in H6 |- *.
      destruct H6 as [s [Hs [Hret_safe Hcont]]].
      assert (Hr : (s, c3_2, s) ∈ MonadErr.nrm (return c3_2)) by (split; reflexivity).
      specialize (Hcont c3_2 s Hr).
      exists s.
      split.
      * exact Hs.
      * exact Hcont.
  - split_pures; dump_pre_spatial; auto.
    unfold safeExec, safe in H |- *.
    destruct H as [s [Hs Hwp]].
    rewrite wp_bind in Hwp.
    exists s.
    split.
    + exact Hs.
    + exact Hwp.
Qed. 

Lemma proof_of_generate_new_constr_low_level_spec_entail_high_level_spec : generate_new_constr_low_level_spec_entail_high_level_spec.
Proof.
  unfold generate_new_constr_low_level_spec_entail_high_level_spec.
  intros c1 c2 r1 r2 num cur_num.
  LLM_pre_process ltac:(int_auto).
  assert (Hr1_nonnull : r1 <> NULL) by exact H2.
  assert (Hr2_nonnull : r2 <> NULL) by exact H3.
  prop_apply (mpz_coef_array_length r1 (num + 1) c1 Hr1_nonnull).
  prop_apply (mpz_coef_array_length r2 (num + 1) c2 Hr2_nonnull).
  Intros_p Hlen_r1.
  Intros_p Hlen_r2.
  pose proof (proof_of_generate_new_constr_triple cur_num c1 c2) as Htriple.
  assert (Hpre :
    1 <= cur_num /\
    cur_num < coef_Zlength c1 /\
    coef_Zlength c1 = coef_Zlength c2 /\
    coef_Znth cur_num c1 0 > 0 /\
    coef_Znth cur_num c2 0 < 0).
  { repeat split; try lia. }
  assert (Herr_free : ~ MonadErr.err (generate_new_constr_prog cur_num c1 c2) tt).
  {
    unfold Hoare in Htriple.
    destruct Htriple as [_ Herr].
    intro Herrun.
    eapply Herr; eauto.
  }
  Exists c1.
  Exists c2.
  Exists (fun c x => (generate_new_constr_prog cur_num c1 c2).(MonadErr.nrm) tt c x).
  split_pure_spatial.
  - cancel (mpz_coef_array r1 (num + 1) c1).
    cancel (mpz_coef_array r2 (num + 1) c2).
    Intros_r retval.
    apply_sepcon_adjoint.
    cancel.
    Intros c3_2.
    Intros.
    Intros. Intros.
    match goal with
    | Hsafe : safeExec ATrue (return c3_2) _ |- _ =>
        apply safeExec_ret_Atrue_finnal in Hsafe;
        destruct Hsafe as [σ Hrun]
    end.
    unfold Hoare in Htriple.
    destruct Htriple as [Hpost _].
        specialize (Hpost c3_2 tt σ Hpre Hrun).
        Exists c3_2.
        split_pure_spatial.
        + cancel (mpz_coef_array r1 (num + 1) c1).
          cancel (mpz_coef_array r2 (num + 1) c2).
          cancel (mpz_coef_array retval (num + 1) c3_2).
        + split_pures; dump_pre_spatial; auto.
  - split_pures; try solve [dump_pre_spatial; subst; auto; try lia].
    dump_pre_spatial.
    apply safeExec_monad_Atrue_finnal.
    exact Herr_free.
Qed. 

Lemma proof_of_eliminate_low_level_spec_entail_low_level_spec_aux_with_rel : eliminate_low_level_spec_entail_low_level_spec_aux_with_rel.
Proof.
  unfold eliminate_low_level_spec_entail_low_level_spec_aux_with_rel.
  intros B n_low_level_spec_aux_with_rel l_low_level_spec_aux_with_rel c_low_level_spec_aux_with_rel X_low_level_spec_aux_with_rel BP0 r num.
  LLM_pre_process ltac:(int_auto).
  pose proof (proof_of_eliminate_prog_triple num l_low_level_spec_aux_with_rel) as Htriple.
  assert (Herr_free : ~ MonadErr.err (eliminate_prog num l_low_level_spec_aux_with_rel) tt).
  {
    unfold Hoare in Htriple.
    destruct Htriple as [_ Herr].
    intro Herrun.
    eapply Herr; [exact I | exact Herrun].
  }
  Exists n_low_level_spec_aux_with_rel.
  Exists l_low_level_spec_aux_with_rel.
  Exists (fun b x => (eliminate_prog num l_low_level_spec_aux_with_rel).(MonadErr.nrm) tt b x).
  Exists BP0.
  split_pure_spatial.
  - cancel (&( "BP0") # Ptr |-> BP0).
    cancel (&( BP0 # "BoundPair" ->ₛ "upper") # Ptr |->_).
    cancel (&( BP0 # "BoundPair" ->ₛ "lower") # Ptr |->_).
    cancel (&( BP0 # "BoundPair" ->ₛ "remain") # Ptr |->_).
    cancel (InequList r n_low_level_spec_aux_with_rel l_low_level_spec_aux_with_rel).
    apply_sepcon_adjoint.
    Intros b_2 up_2 lo_2 re_2 BP0_upper_2 BP0_lower_2 BP0_remain_2.
    Intros.
    match goal with
    | Hsafe : safeExec ATrue (return b_2) _ |- _ =>
        apply safeExec_ret_Atrue_finnal in Hsafe;
        destruct Hsafe as [σ Hrun]
    end.
    unfold Hoare in Htriple.
    destruct Htriple as [Hpost _].
    specialize (Hpost b_2 tt σ I Hrun).
    Exists b_2 up_2 lo_2 re_2 BP0_upper_2 BP0_lower_2 BP0_remain_2.
    split_pure_spatial.
    + cancel (&( "BP0") # Ptr |-> BP0).
      cancel (&( BP0 # "BoundPair" ->ₛ "upper") # Ptr |-> BP0_upper_2).
      cancel (InequList BP0_upper_2 n_low_level_spec_aux_with_rel up_2).
      cancel (&( BP0 # "BoundPair" ->ₛ "lower") # Ptr |-> BP0_lower_2).
      cancel (InequList BP0_lower_2 n_low_level_spec_aux_with_rel lo_2).
      cancel (&( BP0 # "BoundPair" ->ₛ "remain") # Ptr |-> BP0_remain_2).
      cancel (InequList BP0_remain_2 n_low_level_spec_aux_with_rel re_2).
    + split_pures.
      * dump_pre_spatial.
        unfold applyf.
        eapply (highstepbind_derive
          (eliminate_prog num l_low_level_spec_aux_with_rel)
          c_low_level_spec_aux_with_rel ATrue b_2 ATrue).
        -- apply (proj2 (hs_eval_equiv_angelic_triple
            (eliminate_prog num l_low_level_spec_aux_with_rel)
            ATrue b_2 ATrue)).
          unfold valid_angelic_triple, ATrue.
          intros [] _.
          exists b_2, σ.
          split; [exact Hrun | auto].
        -- assumption.
      * dump_pre_spatial.
        exact Hpost.
      * dump_pre_spatial.
        match goal with
        | Hform : form_BP up_2 lo_2 re_2 b_2 |- _ => exact Hform
        end.
  - split_pures; try solve [dump_pre_spatial; subst; auto; try lia].
    dump_pre_spatial.
    apply safeExec_monad_Atrue_finnal.
    exact Herr_free.
Qed. 

Lemma proof_of_eliminate_low_level_spec_entail_low_level_spec_aux : eliminate_low_level_spec_entail_low_level_spec_aux.
Proof.
  unfold eliminate_low_level_spec_entail_low_level_spec_aux.
  intros B n_low_level_spec_aux l_low_level_spec_aux c_low_level_spec_aux X_low_level_spec_aux BP0 r num.
  LLM_pre_process ltac:(int_auto).
  pose proof (proof_of_eliminate_prog_triple num l_low_level_spec_aux) as Htriple.
  assert (Herr_free :
    ~ MonadErr.err (eliminate_prog num l_low_level_spec_aux) tt).
  {
    unfold Hoare in Htriple.
    destruct Htriple as [_ Herr].
    intro Herrun.
    eapply Herr; [exact I | exact Herrun].
  }
  Exists n_low_level_spec_aux.
  Exists l_low_level_spec_aux.
  Exists (fun b x =>
    (eliminate_prog num l_low_level_spec_aux).(MonadErr.nrm) tt b x).
  Exists BP0.
  split_pure_spatial.
  - cancel (&( "BP0") # Ptr |-> BP0).
    cancel (&( BP0 # "BoundPair" ->ₛ "upper") # Ptr |->_).
    cancel (&( BP0 # "BoundPair" ->ₛ "lower") # Ptr |->_).
    cancel (&( BP0 # "BoundPair" ->ₛ "remain") # Ptr |->_).
    cancel (InequList r n_low_level_spec_aux l_low_level_spec_aux).
    apply_sepcon_adjoint.
    Intros b_2 up_2 lo_2 re_2 BP0_upper_2 BP0_lower_2 BP0_remain_2.
    Intros.
    match goal with
    | Hsafe : safeExec ATrue (return b_2) _ |- _ =>
        apply safeExec_ret_Atrue_finnal in Hsafe;
        destruct Hsafe as [σ Hrun]
    end.
    Exists b_2 up_2 lo_2 re_2 BP0_upper_2 BP0_lower_2 BP0_remain_2.
    split_pure_spatial.
    + cancel (&( "BP0") # Ptr |-> BP0).
      cancel (&( BP0 # "BoundPair" ->ₛ "upper") # Ptr |-> BP0_upper_2).
      cancel (InequList BP0_upper_2 n_low_level_spec_aux up_2).
      cancel (&( BP0 # "BoundPair" ->ₛ "lower") # Ptr |-> BP0_lower_2).
      cancel (InequList BP0_lower_2 n_low_level_spec_aux lo_2).
      cancel (&( BP0 # "BoundPair" ->ₛ "remain") # Ptr |-> BP0_remain_2).
      cancel (InequList BP0_remain_2 n_low_level_spec_aux re_2).
    + split_pures.
      * dump_pre_spatial.
        unfold applyf.
        eapply (highstepbind_derive
          (eliminate_prog num l_low_level_spec_aux)
          c_low_level_spec_aux ATrue b_2 ATrue).
        -- apply (proj2 (hs_eval_equiv_angelic_triple
            (eliminate_prog num l_low_level_spec_aux)
            ATrue b_2 ATrue)).
          unfold valid_angelic_triple, ATrue.
          intros [] _.
          exists b_2, σ.
          split; [exact Hrun | auto].
        -- assumption.
      * dump_pre_spatial.
        match goal with
        | Hform : form_BP up_2 lo_2 re_2 b_2 |- _ => exact Hform
        end.
  - split_pures; try solve [dump_pre_spatial; subst; auto; try lia].
    dump_pre_spatial.
    apply safeExec_monad_Atrue_finnal.
    exact Herr_free.
Qed. 

Lemma proof_of_eliminate_low_level_spec_entail_high_level_spec : eliminate_low_level_spec_entail_high_level_spec.
Proof.
  unfold eliminate_low_level_spec_entail_high_level_spec.
  intros n l local_BP0 r num.
  LLM_pre_process ltac:(int_auto).
  pose proof (proof_of_eliminate_prog_triple num l) as Htriple.
  assert (Herr_free : ~ MonadErr.err (eliminate_prog num l) tt).
  {
    unfold Hoare in Htriple.
    destruct Htriple as [_ Herr].
    intro Herrun.
    eapply Herr; [exact I | exact Herrun].
  }
  Exists n.
  Exists l.
  Exists (fun b x => (eliminate_prog num l).(MonadErr.nrm) tt b x).
  Exists local_BP0.
  split_pure_spatial.
  - cancel (&( "BP0") # Ptr |-> local_BP0).
    cancel (&( local_BP0 # "BoundPair" ->ₛ "upper") # Ptr |->_).
    cancel (&( local_BP0 # "BoundPair" ->ₛ "lower") # Ptr |->_).
    cancel (&( local_BP0 # "BoundPair" ->ₛ "remain") # Ptr |->_).
    cancel (InequList r n l).
    apply_sepcon_adjoint.
    Intros b_2 up_2 lo_2 re_2 BP0_upper_2 BP0_lower_2 BP0_remain_2.
    Intros.
    match goal with
    | Hsafe : safeExec ATrue (return b_2) _ |- _ =>
        apply safeExec_ret_Atrue_finnal in Hsafe;
        destruct Hsafe as [σ Hrun]
    end.
    unfold Hoare in Htriple.
    destruct Htriple as [Hpost _].
    specialize (Hpost b_2 tt σ I Hrun).
    Exists b_2 up_2 lo_2 re_2 BP0_upper_2 BP0_lower_2 BP0_remain_2.
    split_pure_spatial.
    + cancel (&( "BP0") # Ptr |-> local_BP0).
      cancel (&( local_BP0 # "BoundPair" ->ₛ "upper") # Ptr |-> BP0_upper_2).
      cancel (InequList BP0_upper_2 n up_2).
      cancel (&( local_BP0 # "BoundPair" ->ₛ "lower") # Ptr |-> BP0_lower_2).
      cancel (InequList BP0_lower_2 n lo_2).
      cancel (&( local_BP0 # "BoundPair" ->ₛ "remain") # Ptr |-> BP0_remain_2).
      cancel (InequList BP0_remain_2 n re_2).
    + split_pures.
      * dump_pre_spatial.
        exact Hpost.
      * dump_pre_spatial.
        match goal with
        | Hform : form_BP up_2 lo_2 re_2 b_2 |- _ => exact Hform
        end.
      * dump_pre_spatial.
        match goal with
        | Hform : form_BP up_2 lo_2 re_2 b_2 |- _ =>
            pose proof (eliminate_pos_neg l b_2 num
              Hpost ltac:(lia) up_2 lo_2 re_2 Hform) as [Hpos _]
        end.
        exact Hpos.
      * dump_pre_spatial.
        match goal with
        | Hform : form_BP up_2 lo_2 re_2 b_2 |- _ =>
            pose proof (eliminate_pos_neg l b_2 num
              Hpost ltac:(lia) up_2 lo_2 re_2 Hform) as [_ Hneg]
        end.
        exact Hneg.
  - split_pures; try solve [dump_pre_spatial; subst; auto; try lia].
    dump_pre_spatial.
    apply safeExec_monad_Atrue_finnal.
    exact Herr_free.
Qed. 
