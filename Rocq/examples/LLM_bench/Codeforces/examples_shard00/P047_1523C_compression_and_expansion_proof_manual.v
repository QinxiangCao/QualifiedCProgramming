From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard00 Require Import P047_1523C_compression_and_expansion_goal.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard00 Require Import P047_1523C_compression_and_expansion_c_program.
#[local] Existing Instance P047_1523C_compression_and_expansion_c_program.ProgramCEnv | 0.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard00 Require Import P047_1523C_compression_and_expansion_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P047_1523C_compression_and_expansion_lib.
Local Open Scope sac.

Lemma proof_of_solver_safety_wit_8_split_goal_1 : solver_safety_wit_8_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (BoundedItem_Znth n active (depth-1) PreH18 ltac:(lia)).
  dump_pre_spatial. int_auto.
Qed.

Lemma proof_of_solver_safety_wit_8_split_goal_2 : solver_safety_wit_8_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (BoundedItem_Znth n active (depth-1) PreH18 ltac:(lia)).
  dump_pre_spatial. int_auto.
Qed.

Lemma proof_of_solver_safety_wit_8 : solver_safety_wit_8.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_8_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_8_split_goal_2.
Qed.

Lemma proof_of_solver_entail_wit_1 : solver_entail_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with HP : Pre ?xs |- _ =>
    pose proof HP as Hpre; destruct HP as [Hb [Hv [items Hspec]]]
  end.
  Exists items (repeat (@None Z) (Z.to_nat 1005)) (@nil Z) (@nil Z) (@nil Z).
  split_pure_spatial.
  - sep_apply (IntArray.undef_full_to_mixed_full (&("stack")) 1005).
    sep_apply (IntArray.undef_full_to_undef_seg flat (n * n)).
    sep_apply (IntArray.undef_full_to_undef_seg lengths n).
    rewrite !IntArray.seg_empty.
    cancel.
    try (entailer_with ltac:(reflexivity)).
  - split_pures; dump_pre_spatial;
      try assumption; try lia; try reflexivity.
    + intros k Hk. rewrite PreH5 in *. apply PreH3. exact Hk.
    + left. auto.
    + apply BoundedItem_nil.
    + unfold LengthsPrefix. split; [reflexivity | intros; lia].
Qed.

Lemma proof_of_solver_entail_wit_2 : solver_entail_wit_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (Spec_nonone_pop__semantic_transitions last_numbers items active line
    PreH8 PreH15 ltac:(lia) PreH1) as [Hline Hpop].
  assert (Hdepth : 1 <= depth).
  { destruct Hpop as [prefix [last [suffix [Heq Hrest]]]].
    rewrite Heq, Zlength_app, Zlength_cons in PreH14.
    pose proof (Zlength_nonneg prefix). pose proof (Zlength_nonneg suffix). lia. }
  pose proof (PreH23 (depth-1) ltac:(lia)) as Hcell.
  Exists items cells active (Znth line items nil) flat_data lengths_data.
  split_pure_spatial.
  - pose proof (IntArray.mixed_full_split_to_mixed_missing_i
      (&("stack")) (depth-1) 1005 cells inhabitant ltac:(lia)) as Hsplit.
    rewrite Hcell in Hsplit.
    change (IntArray.mixed_full (&("stack")) 1005 cells |--
      (((&("stack")) + (depth-1)*sizeof(INT)) # Int |-> Znth (depth-1) active 0) **
      IntArray.mixed_missing_i (&("stack")) (depth-1) 0 1005 cells) in Hsplit.
    sep_apply_l_atomic Hsplit. cancel.
  - split_pures; dump_pre_spatial; auto; lia.
Qed.

Lemma proof_of_solver_entail_wit_4 : solver_entail_wit_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PopTarget_remove_last__semantic_transitions n active target x
    PreH19 PreH18 ltac:(rewrite <- PreH17; exact PreH1))
    as [Htwo [Hlength [Hpop [Hbounded Hprefix]]]].
  assert (Hcorr : forall k, 0 <= k < depth-1 ->
    Znth k cells inhabitant = Some (Znth k (removelast active) 0)).
  { intros k Hk. rewrite Hprefix by lia. apply PreH26. lia. }
  pose proof (Hcorr ((depth-1)-1) ltac:(lia)) as Hcell.
  Exists items cells (removelast active) target flat_data lengths_data.
  split_pure_spatial.
  - pose proof (IntArray.mixed_missing_i_merge_to_mixed_full
      (&("stack")) (depth-1) 1005 (Some (Znth (depth-1) active 0)) cells ltac:(lia)) as Hmerge.
    change ((((&("stack")) + (depth-1)*sizeof(INT)) # Int |-> Znth (depth-1) active 0) **
      IntArray.mixed_missing_i (&("stack")) (depth-1) 0 1005 cells |--
      IntArray.mixed_full (&("stack")) 1005
        (replace_Znth (depth-1) (Some (Znth (depth-1) active 0)) cells)) in Hmerge.
    sep_apply Hmerge.
    rewrite <- PreH27, replace_Znth_Znth.
    pose proof (IntArray.mixed_full_split_to_mixed_missing_i
      (&("stack")) ((depth-1)-1) 1005 cells inhabitant ltac:(lia)) as Hsplit.
    rewrite Hcell in Hsplit.
    change (IntArray.mixed_full (&("stack")) 1005 cells |--
      (((&("stack")) + ((depth-1)-1)*sizeof(INT)) # Int |->
        Znth ((depth-1)-1) (removelast active) 0) **
      IntArray.mixed_missing_i (&("stack")) ((depth-1)-1) 0 1005 cells) in Hsplit.
    sep_apply_l_atomic Hsplit. cancel.
  - split_pures; dump_pre_spatial; auto; lia.
Qed.

Lemma proof_of_solver_entail_wit_5_1 : solver_entail_wit_5_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hnext : Znth line items nil = active ++ 1 :: nil).
  { eapply Spec_one_append__semantic_transitions; eauto; lia. }
  assert (Hnewbound : BoundedItem n (active ++ 1 :: nil)).
  { apply BoundedItem_append_one; auto. }
  pose proof (stack_append_one_invariant__semantic_transitions
    cells active depth (@inhabitant (option Z) H0) PreH14 ltac:(lia)
    PreH23) as [Hnewlength Hnewcells].
  Exists items (replace_Znth depth (Some 1) cells) (active ++ 1 :: nil) flat_data lengths_data.
  split_pure_spatial.
  - sep_apply (store_int_undef_store_int (&("x")) (Znth line last_numbers 0)).
    cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia; try congruence.
    rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
Qed.

Lemma proof_of_solver_entail_wit_5_2 : solver_entail_wit_5_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hx : 1 <= x <= n) by (rewrite PreH12; apply PreH6; lia).
  pose proof (PopTarget_last_match__semantic_transitions n active target x
    PreH19 Hx PreH18 ltac:(rewrite <- PreH17; exact PreH1)) as [Htarget Hbounded].
  rewrite <- PreH17 in Htarget.
  Exists items (replace_Znth (depth-1) (Some x) cells) target flat_data lengths_data.
  split_pure_spatial.
  - sep_apply_l_atomic (store_int_undef_store_int (&("x")) x).
    pose proof (IntArray.mixed_missing_i_merge_to_mixed_full
      (&("stack")) (depth-1) 1005 (Some x) cells ltac:(lia)) as Hmerge.
    change ((((&("stack")) + (depth-1)*sizeof(INT)) # Int |-> x) **
      IntArray.mixed_missing_i (&("stack")) (depth-1) 0 1005 cells |--
      IntArray.mixed_full (&("stack")) 1005
        (replace_Znth (depth-1) (Some x) cells)) in Hmerge.
    sep_apply Hmerge. cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    + rewrite Htarget, Zlength_replace_Znth. exact PreH17.
    + rewrite Zlength_replace_Znth. exact PreH25.
    + intros k Hk. rewrite Htarget.
      destruct (Z.eq_dec k (depth-1)) as [-> | Hne].
      * rewrite !Znth_replace_Znth_Same by lia. reflexivity.
      * rewrite !Znth_replace_Znth_Diff by lia. apply PreH26. exact Hk.
Qed.

Lemma proof_of_solver_entail_wit_6 : solver_entail_wit_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists items cells active flat_data flat_data (lengths_data ++ depth :: nil).
  split_pure_spatial.
  - cancel (IntArray.full values n last_numbers).
    cancel (IntArray.mixed_full (&( "stack" )) 1005 cells).
    cancel (IntArray.seg flat 0 total flat_data).
    cancel (IntArray.undef_seg flat total (n * n)).
    cancel (IntArray.seg lengths 0 (line + 1)
      (lengths_data ++ depth :: nil)).
    cancel (IntArray.undef_seg lengths (line + 1) n).
  - split_pures;
      dump_pre_spatial;
      try assumption;
      try lia;
      try nia;
      try solve [simpl; rewrite app_nil_r; reflexivity];
      try solve [
        replace depth with (Zlength (Znth line items nil)) by
          (rewrite <- PreH10, <- PreH13; reflexivity);
        eapply LengthsPrefix_snoc__flattening_and_completion; eauto; lia].
Qed.

(* Provided by the generated auto proof.
Lemma proof_of_solver_entail_wit_7 : solver_entail_wit_7.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists items cells active flat_before flat_data lengths_data.
  split_pure_spatial.
  - pose proof (IntArray.mixed_full_split_to_mixed_missing_i
      (&("stack")) i 1005 cells (@inhabitant (option Z) H0) ltac:(lia)) as Hsplit.
    rewrite (PreH27 i ltac:(lia)) in Hsplit.
    change (IntArray.mixed_full (&("stack")) 1005 cells |--
      (((&("stack")) + i * sizeof(INT)) # Int |-> Znth i active 0) **
      IntArray.mixed_missing_i (&("stack")) i 0 1005 cells) in Hsplit.
    sep_apply_l_atomic Hsplit.
    cancel (IntArray.full values n last_numbers).
    cancel (IntArray.seg flat 0 total flat_data).
    cancel (IntArray.undef_seg flat total (n * n)).
    cancel (IntArray.seg lengths 0 (line + 1) lengths_data).
    cancel (IntArray.undef_seg lengths (line + 1) n).
    cancel (IntArray.mixed_missing_i (&( "stack" )) i 0 1005 cells).
    cancel (((&( "stack" )) + i * sizeof(INT)) # Int
      |-> Znth i active 0).
  - split_pures;
      dump_pre_spatial;
      try assumption;
      try lia;
      try nia;
      try solve [apply PreH27; lia].
Qed.
*)

Lemma proof_of_solver_entail_wit_8 : solver_entail_wit_8.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists items cells active flat_before (flat_data ++ Znth i active 0 :: nil) lengths_data.
  split_pure_spatial.
  - cancel (IntArray.full values n last_numbers).
    cancel (IntArray.mixed_full (&( "stack" )) 1005 cells).
    cancel (IntArray.seg flat 0 (total + 1)
      (flat_data ++ Znth i active 0 :: nil)).
    cancel (IntArray.undef_seg flat (total + 1) (n * n)).
    cancel (IntArray.seg lengths 0 (line + 1) lengths_data).
    cancel (IntArray.undef_seg lengths (line + 1) n).
  - split_pures;
      dump_pre_spatial;
      try assumption;
      try lia;
      try nia;
      try solve [
        rewrite Zlength_app, Zlength_cons, Zlength_nil;
        lia].
  all: try match goal with
    | Hflat : ?fd = ?fb ++ sublist 0 ?idx ?xs
      |- ?fd ++ Znth ?idx ?xs 0 :: nil =
         ?fb ++ sublist 0 (?idx + 1) ?xs =>
        rewrite Hflat;
        rewrite (sublist_snoc_Znth__flattening_and_completion
          Z 0 idx xs) by lia;
        symmetry;
        apply app_assoc
    end.
Qed.

Lemma proof_of_solver_entail_wit_9 : solver_entail_wit_9.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hi : i = depth) by lia.
  subst i.
  assert (Hflatnext : FlatPrefix items (line + 1) flat_data).
  {
    rewrite PreH20.
    replace (sublist 0 depth active) with active.
    - rewrite PreH11.
      eapply FlatPrefix_snoc__flattening_and_completion; eauto; lia.
    - symmetry; apply sublist_self.
      lia.
  }
  assert (Hcurrent : CurrentItem items (line + 1) active).
  {
    unfold CurrentItem.
    right.
    split; [lia |].
    replace (line + 1 - 1) with line by lia.
    exact PreH11.
  }
  Exists items cells active flat_data lengths_data.
  split_pure_spatial.
  - repeat cancel.
  - split_pures; dump_pre_spatial; try lia; try assumption.
Qed.

Lemma proof_of_solver_entail_wit_10 : solver_entail_wit_10.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hline : line = n) by lia.
  subst line.
  pose proof (FlatPrefix_full__flattening_and_completion
    items n flat_data PreH19 ltac:(lia)) as Hflat.
  destruct PreH20 as [Hlength Hnth].
  assert (Hobserve : forall k, 0 <= k < n ->
    Znth k lengths_data 0 = Zlength (Znth k items (@inhabitant (list Z) H1))).
  { intros k Hk. rewrite (Znth_indep items k (@inhabitant (list Z) H1) nil) by lia.
    apply Hnth. exact Hk. }
  Exists items flat_data lengths_data.
  split_pure_spatial.
  - sep_apply (store_int_undef_store_int (&("depth")) depth).
    sep_apply (IntArray.mixed_full_to_undef_full (&("stack")) 1005 cells).
    sep_apply (IntArray.seg_to_full flat 0 total flat_data).
    sep_apply (IntArray.seg_to_full lengths 0 n lengths_data).
    rewrite IntArray.undef_seg_empty.
    replace (flat + 0 * sizeof(INT)) with flat by lia.
    replace (lengths + 0 * sizeof(INT)) with lengths by lia.
    replace (total - 0) with total by lia.
    replace (n - 0) with n by lia.
    rewrite sepcon_emp_equiv. cancel.
  - split_pures; dump_pre_spatial; assumption.
Qed.

Lemma proof_of_solver_return_wit_1 : solver_return_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists items lengths_data.
  rewrite PreH6 in PreH7.
  rewrite PreH6, PreH7.
  split_pure_spatial.
  - cancel (IntArray.full values n last_numbers).
    cancel (IntArray.full flat (Zlength (concat items)) (concat items)).
    cancel (IntArray.undef_seg flat (Zlength (concat items)) (n * n)).
    cancel (IntArray.full lengths n lengths_data).
  - split_pures; dump_pre_spatial; auto.
Qed.
