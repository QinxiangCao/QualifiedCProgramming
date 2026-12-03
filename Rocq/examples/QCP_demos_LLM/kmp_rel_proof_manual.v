From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.QCP_demos_LLM Require Import kmp_rel_goal.
From SimpleC.EE.QCP_demos_LLM Require Import kmp_rel_proof_auto.
Import naive_C_Rules.
From MonadLib Require Export MonadLib.
From MonadLib.MonadErr Require Export StateRelMonadErr.
Export MonadNotation.
Local Open Scope monad.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap relations.
From FP Require Import PartialOrder_Setoid BourbakiWitt.
Require Import SimpleC.EE.QCP_demos_LLM.kmp_rel_lib.
Local Open Scope sac.

Lemma proof_of_inner_entail_wit_2_split_goal_1 : inner_entail_wit_2_split_goal_1.
Proof. Abort.

Lemma proof_of_inner_entail_wit_2_split_goal_2 : inner_entail_wit_2_split_goal_2.
Proof. Abort.

Lemma proof_of_inner_entail_wit_2 : inner_entail_wit_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength vnext m vnext0).
  Intros_p Hlen.
  split_pure_spatial; [cancel | ].
  pose proof PreH1 as Hsafe.
  unfold inner_loop in Hsafe at 1. prog_nf in Hsafe.
  unfold_loop in Hsafe. prog_nf in Hsafe.
  unfold inner_body in Hsafe at 1. prog_nf in Hsafe.
  safe_step Hsafe.
  split_pures; dump_pre_spatial; auto; lia.
Qed.

Lemma proof_of_inner_entail_wit_3_split_goal_1 : inner_entail_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof PreH5 as Hsafe.
  unfold inner_loop in Hsafe at 1. prog_nf in Hsafe.
  unfold_loop in Hsafe. prog_nf in Hsafe.
  unfold inner_body in Hsafe at 1. prog_nf in Hsafe.
  safe_step Hsafe.
  rewrite app_Znth1 in PreH2 by lia.
  safe_choice_r Hsafe.
  - safe_choice_r Hsafe. unfold continue in Hsafe. prog_nf in Hsafe. exact Hsafe.
Qed.

Lemma proof_of_inner_entail_wit_3 : inner_entail_wit_3.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_inner_entail_wit_3_split_goal_1.
Qed.

Lemma proof_of_inner_return_wit_1_split_goal_1 : inner_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof PreH5 as Hsafe.
  unfold inner_loop in Hsafe at 1. prog_nf in Hsafe.
  unfold_loop in Hsafe. prog_nf in Hsafe.
  unfold inner_body in Hsafe at 1. prog_nf in Hsafe.
  safe_step Hsafe.
  rewrite app_Znth1 in PreH2 by lia.
  safe_choice_r Hsafe.
  - safe_choice_l Hsafe. unfold break in Hsafe. prog_nf in Hsafe. exact Hsafe.
Qed.

Lemma proof_of_inner_return_wit_1 : inner_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_inner_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_inner_return_wit_2_split_goal_1 : inner_return_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof PreH4 as Hsafe.
  unfold inner_loop in Hsafe at 1. prog_nf in Hsafe.
  unfold_loop in Hsafe. prog_nf in Hsafe.
  unfold inner_body in Hsafe at 1. prog_nf in Hsafe.
  safe_step Hsafe.
  rewrite app_Znth1 in PreH1 by lia.
  safe_choice_l Hsafe. unfold break in Hsafe. prog_nf in Hsafe. exact Hsafe.
Qed.

Lemma proof_of_inner_return_wit_2 : inner_return_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_inner_return_wit_2_split_goal_1.
Qed.

Lemma proof_of_constr_entail_wit_1 : constr_entail_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply (IntArray.full_Zlength retval n (replace_Znth 0 0 l)).
  Intros_p Hlen.
  rewrite replace_Znth_length in Hlen.
  destruct l as [|a t].
  - rewrite Zlength_nil in Hlen; lia.
  - change (replace_Znth 0 0 (a :: t)) with (0 :: t).
    Exists (0 :: nil) t.
    split_pure_spatial.
    + cancel (CharArray.full patn (n+1) (str ++ 0 :: nil)).
      sep_apply (IntArray.full_split_to_full retval 1 n (0 :: t) ltac:(lia)).
      assert (Hp: sublist 0 1 (0 :: t) = (0 :: nil)).
      { change (sublist 0 1 ((0 :: nil) ++ t) = (0 :: nil)).
        rewrite sublist_split_app_l by (cbn; lia).
        apply sublist_self; reflexivity. }
      assert (Hs: sublist 1 n (0 :: t) = t).
      { rewrite sublist_cons2 by (rewrite Zlength_cons in *; lia).
        replace (1-1) with 0 by lia.
        apply sublist_self. rewrite Zlength_cons in Hlen; lia. }
      rewrite Hp, Hs. cancel.
    + split_pures; dump_pre_spatial; try lia.
      unfold constr_loop in PreH1 at 1. prog_nf in PreH1.
      exact PreH1.
Qed.

Lemma proof_of_constr_entail_wit_2_split_goal_1 : constr_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply (IntArray.full_Zlength vnext i vnext0).
  Intros_p Hlen. dump_pre_spatial. exact Hlen.
Qed.

Lemma proof_of_constr_entail_wit_2_split_goal_2 : constr_entail_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_constr_entail_wit_2_split_goal_spatial : constr_entail_wit_2_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply (IntArray.full_merge_to_full vnext i n vnext0 l0 ltac:(lia)).
  cancel.
Qed.

Lemma proof_of_constr_entail_wit_2 : constr_entail_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_constr_entail_wit_2_split_goal_spatial.
  - Goal_apply proof_of_constr_entail_wit_2_split_goal_1.
  - Goal_apply proof_of_constr_entail_wit_2_split_goal_2.
Qed.

Lemma proof_of_constr_entail_wit_3 : constr_entail_wit_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst l.
  prop_apply (IntArray.full_Zlength vnext n (replace_Znth i j (vnext0 ++ l0))).
  Intros_p Hlen.
  rewrite replace_Znth_length in Hlen.
  destruct l0 as [|a t].
  - rewrite Zlength_app, Zlength_nil in Hlen; lia.
  - Exists (vnext0 ++ (j :: nil)) t.
    rewrite (replace_Znth_app_r i j vnext0 (a :: t)) by (rewrite PreH6; lia).
    rewrite replace_Znth_nothing by (rewrite PreH6; lia).
    replace (i - Zlength vnext0) with 0 by lia.
    change (replace_Znth 0 j (a :: t)) with (j :: t).
    replace (vnext0 ++ j :: t) with ((vnext0 ++ (j :: nil)) ++ t)
      by (rewrite <- app_assoc; reflexivity).
    split_pure_spatial.
    + cancel (CharArray.full patn (n+1) (str ++ 0 :: nil)).
      sep_apply (IntArray.full_split_to_full vnext (i+1) n ((vnext0 ++ (j :: nil)) ++ t) ltac:(lia)).
      assert (Hz: Zlength (vnext0 ++ (j :: nil)) = i+1)
        by (rewrite Zlength_app; cbn; lia).
      assert (Hp: sublist 0 (i+1) ((vnext0 ++ (j :: nil)) ++ t) = vnext0 ++ (j :: nil)).
      { rewrite sublist_split_app_l by lia.
        apply sublist_self. lia. }
      assert (Hs: sublist (i+1) n ((vnext0 ++ (j :: nil)) ++ t) = t).
      { rewrite sublist_split_app_r with (len := Zlength (vnext0 ++ (j :: nil))) by lia.
        replace (i+1-Zlength (vnext0 ++ (j :: nil))) with 0 by lia.
        apply sublist_self. rewrite Zlength_app, Zlength_cons in Hlen. lia. }
      rewrite Hp, Hs. cancel.
    + split_pures; dump_pre_spatial; try lia.
      unfold constr_loop_from_after in PreH1 at 1. prog_nf in PreH1.
      exact PreH1.
Qed.

Lemma proof_of_constr_return_wit_1 : constr_return_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply (IntArray.full_length (vnext + i * sizeof ( INT ))).
  Intros_p Htail.
  assert (i = n) by lia; subst i.
  prop_apply CharArray.full_Zlength.
  Intros_p Hstr.
  prop_apply (IntArray.full_Zlength (vnext + n * sizeof ( INT ))).
  Intros_p Hnil.
  Exists vnext0.
  split_pure_spatial.
  - replace (n - n) with 0 in Hnil by lia.
    apply Zlength_nil_inv in Hnil; subst l0.
    cbn.
    Intros_p Hzero.
    Intros_p Hnil_eq.
    cancel.
  - dump_pre_spatial.
    apply string_Zlength in Hstr.
    unfold constr_loop_from in PreH2.
    prog_nf in PreH2.
    unfold_loop in PreH2.
    prog_nf in PreH2.
    safe_choice_r PreH2; try lia.
    exact PreH2.
Qed.

Lemma proof_of_constr_partial_solve_wit_5_pure_split_goal_1 : constr_partial_solve_wit_5_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply CharArray.full_Zlength.
  Intros_p Hstr.
  apply string_Zlength in Hstr.
  dump_pre_spatial.
  unfold constr_loop_from in PreH8.
  prog_nf in PreH8.
  unfold_loop in PreH8.
  prog_nf in PreH8.
  safe_choice_l PreH8; try lia.
  unfold constr_body in PreH8 at 1.
  prog_nf in PreH8.
  safe_step PreH8.
  prog_nf in PreH8.
  rewrite app_Znth1 by lia.
  change (safeExec ATrue (bind (inner_loop 0 str vnext0 (Znth i str 0) j)
    (fun j' => constr_loop_from 0 str (i + 1) (vnext0 ++ [j']) j')) X).
  exact PreH8.
Qed.

Lemma proof_of_constr_partial_solve_wit_5_pure : constr_partial_solve_wit_5_pure.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_constr_partial_solve_wit_5_pure_split_goal_1.
Qed.

Lemma proof_of_match_entail_wit_1_split_goal_1 : match_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_match_entail_wit_1 : match_entail_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_match_entail_wit_1_split_goal_1.
Qed.

Lemma proof_of_match_entail_wit_2_split_goal_1 : match_entail_wit_2_split_goal_1.
Proof. Abort.

Lemma proof_of_match_entail_wit_2 : match_entail_wit_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (CharArray.full_Zlength patn (n + 1) (patn0 ++ 0 :: nil)).
  Intros_p Hpatn.
  apply string_Zlength in Hpatn.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try lia.
    unfold applyf, match_loop_from_after in PreH2.
    prog_nf in PreH2.
    safe_choice_r PreH2.
    + unfold continue in PreH2.
      prog_nf in PreH2.
      exact PreH2.
    + lia.
Qed.

Lemma proof_of_match_return_wit_1 : match_return_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (CharArray.full_Zlength text (m + 1) (text0 ++ 0 :: nil)).
  Intros_p Htext.
  apply string_Zlength in Htext.
  Exists (@None Z).
  split_pure_spatial.
  - cancel (CharArray.full patn (n + 1) (patn0 ++ 0 :: nil)).
    cancel (CharArray.full text (m + 1) (text0 ++ 0 :: nil)).
    cancel (IntArray.full vnext n vnext0).
  - split_pures.
    + dump_pre_spatial.
      unfold match_loop_from in PreH2 at 1.
      prog_nf in PreH2.
      unfold_loop in PreH2.
      prog_nf in PreH2.
      safe_choice_r PreH2.
      * unfold continue in PreH2.
        prog_nf in PreH2.
        exact PreH2.
      * lia.
    + dump_pre_spatial. reflexivity.
Qed.

Lemma proof_of_match_return_wit_2 : match_return_wit_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (CharArray.full_Zlength patn (n + 1) (patn0 ++ 0 :: nil)).
  Intros_p Hpatn.
  apply string_Zlength in Hpatn.
  Exists (Some (i - n + 1)).
  split_pure_spatial.
  - cancel (CharArray.full patn (n + 1) (patn0 ++ 0 :: nil)).
    cancel (CharArray.full text (m + 1) (text0 ++ 0 :: nil)).
    cancel (IntArray.full vnext n vnext0).
  - split_pures.
    + dump_pre_spatial.
      unfold applyf in PreH2 at 1.
      prog_nf in PreH2.
      unfold match_loop_from_after in PreH2 at 1.
      prog_nf in PreH2.
      rewrite Hpatn in PreH2.
      safe_choice_l PreH2; try lia.
      unfold break in PreH2.
      prog_nf in PreH2.
      exact PreH2.
    + dump_pre_spatial. reflexivity.
Qed.

Lemma proof_of_match_partial_solve_wit_4_pure_split_goal_1 : match_partial_solve_wit_4_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (CharArray.full_Zlength text (m + 1) (text0 ++ 0 :: nil)).
  Intros_p Htext.
  apply string_Zlength in Htext.
  dump_pre_spatial.
  unfold match_loop_from in PreH10.
  prog_nf in PreH10.
  unfold_loop in PreH10.
  prog_nf in PreH10.
  safe_choice_l PreH10.
  - unfold match_body in PreH10 at 1.
    prog_nf in PreH10.
    safe_step PreH10.
    prog_nf in PreH10.
    rewrite app_Znth1 by lia.
    exact PreH10.
  - lia.
Qed.

Lemma proof_of_match_partial_solve_wit_4_pure : match_partial_solve_wit_4_pure.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_match_partial_solve_wit_4_pure_split_goal_1.
Qed.

Lemma proof_of_match_low_level_spec_entail_high_level_spec : match_low_level_spec_entail_high_level_spec.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists patn0 text0 vnext0 n.
  remember (match_loop 0 patn0 text0 vnext0) as prog.
  Exists m (fun (r: option Z) x => prog.(MonadErr.nrm) tt r x).
  do 2 prop_apply CharArray.full_Zlength; Intros.
  prop_apply IntArray.full_length; Intros.
  apply string_Zlength in H3.
  apply string_Zlength in H4.
  rewrite <- Zlength_correct in H5.
  assert (Zlength patn0 > 0) by lia.
  rewrite <- Zlength_nonnil in H6.
  pose proof match_loop_sound 0 patn0 text0 vnext0 H6 ltac:(lia) H.
	  split_pure_spatial.
	  - cancel.
	    Intros_r retval.
    apply derivable1_wand_sepcon_adjoint.
	    Intros ret.
	    subst prog.
	    destruct (@Hoare_safeexec_compose unit (option Z)
	                ATrue
	                (match_loop 0 patn0 text0
	                   vnext0)
	                (fun res _ =>
	                   match res with
	                   | Some r => first_occur patn0 text0 r
	                   | None => no_occurance patn0 text0
	                   end)
	                H7 ATrue ret tt H8 I) as [σ [Hpost _]].
	    destruct ret; simpl in H9; subst retval.
	    + Right.
	      split_pure_spatial.
	      * cancel (CharArray.full patn (n + 1) (patn0 ++ 0 :: nil)).
	        cancel (CharArray.full text (m + 1) (text0 ++ 0 :: nil)).
	        cancel (IntArray.full vnext n vnext0).
	      * split_pures.
	        -- dump_pre_spatial. apply first_occur_nonneg in Hpost; auto.
	        -- dump_pre_spatial. exact Hpost.
    + Left.
      split_pure_spatial.
      * cancel (CharArray.full patn (n + 1) (patn0 ++ 0 :: nil)).
        cancel (CharArray.full text (m + 1) (text0 ++ 0 :: nil)).
        cancel (IntArray.full vnext n vnext0).
	      * split_pures.
	        -- dump_pre_spatial. reflexivity.
	        -- dump_pre_spatial. exact Hpost.
	  - split_pures.
	    + dump_pre_spatial.
	      subst prog.
	      apply safeExec_monad_Atrue_finnal.
	      intro Herr.
	      eapply (proj2 H7); [exact I | exact Herr].
	    + dump_pre_spatial. lia.
	    + dump_pre_spatial. lia.
	    + dump_pre_spatial. lia.
Qed.

Lemma proof_of_constr_low_level_spec_entail_high_level_spec : constr_low_level_spec_entail_high_level_spec.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply CharArray.full_Zlength; Intros.
  apply string_Zlength in H1.
  Exists str n.
  assert (Zlength str > 0) by lia.
  apply Zlength_nonnil in H2.
  pose proof constr_loop_sound 0 str H2.
  Exists (fun r x => (constr_loop 0 str).(MonadErr.nrm) tt r x).
  split_pure_spatial.
  - cancel.
    Intros_r retval.
    apply derivable1_wand_sepcon_adjoint.
	    Intros vnext.
	    Exists vnext.
	    split_pure_spatial.
	    + cancel.
	    + dump_pre_spatial.
	      destruct (@Hoare_safeexec_compose unit (list Z)
	                  ATrue
	                  (constr_loop 0 str)
	                  (fun vnext _ =>
	                     is_prefix_func vnext str /\
	                     Zlength vnext = Zlength str)
	                  H3 ATrue vnext tt H4 I) as [σ [[Hprefix _] _]].
	      exact Hprefix.
	  - split_pures.
	    + dump_pre_spatial.
	      apply safeExec_monad_Atrue_finnal.
	      intro Herr.
	      eapply (proj2 H3); [exact I | exact Herr].
	    + dump_pre_spatial. lia.
	    + dump_pre_spatial. lia.
Qed.

Lemma proof_of_inner_low_level_spec_entail_bind_spec : inner_low_level_spec_entail_bind_spec.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists str0 vnext0 n m (fun r (_ : unit) => safeExec ATrue (f r) X).
  split_pure_spatial.
  - apply sepcon_cancel_res_emp.
    Intros_r retval.
    apply derivable1_wand_sepcon_adjoint.
    Intros_p Hret. Intros_p Hlo. Intros_p Hhi.
    split_pure_spatial; [cancel | ].
    split_pures; dump_pre_spatial; auto.
    unfold applyf.
    exact (unit_return_extract__inner_steps retval _ Hret).
  - split_pures; dump_pre_spatial; auto.
    apply unit_bind_factor__inner_steps. assumption.
Qed.

