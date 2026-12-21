From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel Require Import glibc_slist_multi_merge_rel_c_program.
#[local] Existing Instance glibc_slist_multi_merge_rel_c_program.ProgramCEnv | 0.
From SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel Require Import glibc_slist_multi_merge_rel_goal.
From SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel Require Import glibc_slist_multi_merge_rel_proof_auto.
Import naive_C_Rules.
From MonadLib Require Export MonadLib.
From MonadLib.MonadErr Require Export StateRelMonadErr.
Export MonadNotation.
Local Open Scope monad.
From AUXLib Require Import relations.
From FP Require Import PartialOrder_Setoid BourbakiWitt.
From SimpleC.EE.QCP_demos_LLM Require Import sll_lib.
Require Import glibc_slist_lib.
Require Import glibc_slist_multi_merge_rel_lib.
Local Open Scope sac.

Lemma proof_of_glibc_slist_clean_multi_merge_entail_wit_2_1 : glibc_slist_clean_multi_merge_entail_wit_2_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  sep_apply_left (sll_zero z l4 PreH5).
  Intros.
  subst_eqs.
  destruct l0_2 as [| l0_2_head l0_2_tail].
  - unfold sll.
    Intros.
    contradiction.
  -
    Exists (l1 ++ x_4 :: x_3 :: nil). Exists (l0_2_head :: l0_2_tail). Exists l0. Exists nil.
    split_pure_spatial.
    + sep_apply_left (sllseg_len1 cursor x_4 y PreH9).
    sep_apply_left (sllseg_len1 y x_3 y_3 PreH7).
    sep_apply_left (sllseg_sllseg x_2 cursor y l1 (x_4 :: nil)).
    sep_apply_left (sllseg_sllseg x_2 y y_3 (l1 ++ x_4 :: nil) (x_3 :: nil)).
    replace ((l1 ++ x_4 :: nil) ++ x_3 :: nil)
      with (l1 ++ x_4 :: x_3 :: nil).
    2: { rewrite <- app_assoc. reflexivity. }
    unfold sll at 2.
    cancel.
    sep_apply_left (store_ptr_undef_store_ptr (&("node")) y).
    unfold sll at 2.
    split_pure_spatial.
    * fold sll.
      cancel.
    * split_pures; dump_pre_spatial; try unfold NULL in *; auto.
    + split_pures.
      * dump_pre_spatial.
      unfold glibc_slist_clean_multi_merge_M_loop in PreH8 at 1.
      prog_nf in PreH8.
      unfold glibc_slist_clean_multi_merge_M_loop_aux in PreH8 at 1.
      prog_nf in PreH8.
      unfold_loop in PreH8.
      prog_nf in PreH8.
      unfold glibc_slist_clean_multi_merge_M_loop_body in PreH8 at 1.
      prog_nf in PreH8.
      safe_choice_r PreH8.
      { prog_nf in PreH8.
        unfold glibc_slist_clean_multi_merge_M_loop_M2 in PreH8 at 1.
        prog_nf in PreH8.
        safe_choice_l PreH8.
        - prog_nf in PreH8.
           prog_nf in PreH8.
           unfold continue in PreH8 at 1.
           prog_nf in PreH8.
           unfold glibc_slist_clean_multi_merge_M_loop.
           prog_nf.
           unfold glibc_slist_clean_multi_merge_M_loop_aux.
           prog_nf.
           exact PreH8.
        - intro Hnil; discriminate Hnil. }
      { unfold glibc_slist_clean_multi_merge_guardP; simpl.
        left; intro Hnil; discriminate Hnil. }
      * dump_pre_spatial; try unfold NULL in *; auto.
      * dump_pre_spatial; try unfold NULL in *; auto.
      * dump_pre_spatial; try unfold NULL in *; auto.
Qed.
Lemma proof_of_glibc_slist_clean_multi_merge_entail_wit_2_2 : glibc_slist_clean_multi_merge_entail_wit_2_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  subst_eqs.
  destruct l0_2 as [| l0_2_head l0_2_tail].
  - unfold sll.
    Intros.
    contradiction.
  -
    Exists (l1_2 ++ x_4 :: x_3 :: nil).
    Exists (l0_2_head :: l0_2_tail).
    Exists l0.
    Exists l4.
    split_pure_spatial.
    + sep_apply_left (sllseg_len1 cursor x_4 y_2 PreH9).
      sep_apply_left (sllseg_len1 y_2 x_3 y_4 PreH7).
      sep_apply_left (sllseg_sllseg x_2 cursor y_2 l1_2 (x_4 :: nil)).
      sep_apply_left (sllseg_sllseg x_2 y_2 y_4 (l1_2 ++ x_4 :: nil) (x_3 :: nil)).
      replace ((l1_2 ++ x_4 :: nil) ++ x_3 :: nil)
        with (l1_2 ++ x_4 :: x_3 :: nil).
      2: { rewrite <- app_assoc. reflexivity. }
      cancel.
      sep_apply_left (store_ptr_undef_store_ptr (&("node")) y_2).
    fold sll.
    cancel.
    + split_pures.
      * dump_pre_spatial.
        unfold glibc_slist_clean_multi_merge_M_loop in PreH8 at 1.
        prog_nf in PreH8.
        unfold glibc_slist_clean_multi_merge_M_loop_aux in PreH8 at 1.
        prog_nf in PreH8.
        unfold_loop in PreH8.
        prog_nf in PreH8.
        unfold glibc_slist_clean_multi_merge_M_loop_body in PreH8 at 1.
        prog_nf in PreH8.
        safe_choice_r PreH8.
        { prog_nf in PreH8.
          unfold glibc_slist_clean_multi_merge_M_loop_M2 in PreH8 at 1.
          prog_nf in PreH8.
          safe_choice_l PreH8.
          - prog_nf in PreH8.
            prog_nf in PreH8.
            unfold continue in PreH8 at 1.
            prog_nf in PreH8.
            unfold glibc_slist_clean_multi_merge_M_loop.
            prog_nf.
            unfold glibc_slist_clean_multi_merge_M_loop_aux.
            prog_nf.
            exact PreH8.
          - intro Hnil; discriminate Hnil. }
        { unfold glibc_slist_clean_multi_merge_guardP; simpl.
          left; intro Hnil; discriminate Hnil. }
      * dump_pre_spatial; try unfold NULL in *; auto.
      * dump_pre_spatial; try unfold NULL in *; auto.
      * dump_pre_spatial; try unfold NULL in *; auto.
Qed.
Lemma proof_of_glibc_slist_clean_multi_merge_entail_wit_2_3 : glibc_slist_clean_multi_merge_entail_wit_2_3.
Proof.
  LLM_pre_process ltac:(int_auto).
  subst_eqs.
  destruct l0_2 as [| l0_2_head l0_2_tail].
  - unfold sll.
    Intros.
    contradiction.
  -
    Exists (l1 ++ x_4 :: x_3 :: nil).
    Exists (l0_2_head :: l0_2_tail).
    Exists l3.
    Exists l0.
    split_pure_spatial.
    + sep_apply_left (sllseg_len1 cursor x_4 z PreH11).
      sep_apply_left (sllseg_len1 z x_3 y_3 PreH8).
      sep_apply_left (sllseg_sllseg x_2 cursor z l1 (x_4 :: nil)).
      sep_apply_left (sllseg_sllseg x_2 z y_3 (l1 ++ x_4 :: nil) (x_3 :: nil)).
      replace ((l1 ++ x_4 :: nil) ++ x_3 :: nil)
        with (l1 ++ x_4 :: x_3 :: nil).
      2: { rewrite <- app_assoc. reflexivity. }
    cancel.
      sep_apply_left (store_ptr_undef_store_ptr (&("node")) z).
    fold sll.
    cancel.
    + split_pures.
      * dump_pre_spatial.
        unfold glibc_slist_clean_multi_merge_M_loop in PreH10 at 1.
        prog_nf in PreH10.
        unfold glibc_slist_clean_multi_merge_M_loop_aux in PreH10 at 1.
        prog_nf in PreH10.
        unfold_loop in PreH10.
        prog_nf in PreH10.
        unfold glibc_slist_clean_multi_merge_M_loop_body in PreH10 at 1.
        prog_nf in PreH10.
        safe_choice_r PreH10.
        { prog_nf in PreH10.
          unfold glibc_slist_clean_multi_merge_M_loop_M2 in PreH10 at 1.
          prog_nf in PreH10.
          safe_choice_r PreH10.
          - prog_nf in PreH10.
            prog_nf in PreH10.
            unfold continue in PreH10 at 1.
            prog_nf in PreH10.
            unfold glibc_slist_clean_multi_merge_M_loop.
            prog_nf.
            unfold glibc_slist_clean_multi_merge_M_loop_aux.
            prog_nf.
            exact PreH10.
          - intro Hnil; discriminate Hnil. }
        { unfold glibc_slist_clean_multi_merge_guardP; simpl.
          right; intro Hnil; discriminate Hnil. }
      * dump_pre_spatial; try unfold NULL in *; auto.
      * dump_pre_spatial; try unfold NULL in *; auto.
      * dump_pre_spatial; try unfold NULL in *; auto.
Qed.
Lemma proof_of_glibc_slist_clean_multi_merge_entail_wit_2_4 : glibc_slist_clean_multi_merge_entail_wit_2_4.
Proof.
  LLM_pre_process ltac:(int_auto).
  subst_eqs.
  destruct l0_2 as [| l0_2_head l0_2_tail].
  - unfold sll.
    Intros.
    contradiction.
  -
    Exists (l1_2 ++ x_4 :: x_3 :: nil).
    Exists (l0_2_head :: l0_2_tail).
    Exists l3.
    Exists l0.
    split_pure_spatial.
    + sep_apply_left (sllseg_len1 cursor x_4 z PreH11).
      sep_apply_left (sllseg_len1 z x_3 y_4 PreH8).
      sep_apply_left (sllseg_sllseg x_2 cursor z l1_2 (x_4 :: nil)).
      sep_apply_left (sllseg_sllseg x_2 z y_4 (l1_2 ++ x_4 :: nil) (x_3 :: nil)).
      replace ((l1_2 ++ x_4 :: nil) ++ x_3 :: nil)
        with (l1_2 ++ x_4 :: x_3 :: nil).
      2: { rewrite <- app_assoc. reflexivity. }
    cancel.
      sep_apply_left (store_ptr_undef_store_ptr (&("node")) z).
    fold sll.
    cancel.
    + split_pures.
      * dump_pre_spatial.
        unfold glibc_slist_clean_multi_merge_M_loop in PreH10 at 1.
        prog_nf in PreH10.
        unfold glibc_slist_clean_multi_merge_M_loop_aux in PreH10 at 1.
        prog_nf in PreH10.
        unfold_loop in PreH10.
        prog_nf in PreH10.
        unfold glibc_slist_clean_multi_merge_M_loop_body in PreH10 at 1.
        prog_nf in PreH10.
        safe_choice_r PreH10.
        { prog_nf in PreH10.
          unfold glibc_slist_clean_multi_merge_M_loop_M2 in PreH10 at 1.
          prog_nf in PreH10.
          safe_choice_r PreH10.
          - prog_nf in PreH10.
            prog_nf in PreH10.
            unfold continue in PreH10 at 1.
            prog_nf in PreH10.
            unfold glibc_slist_clean_multi_merge_M_loop.
            prog_nf.
            unfold glibc_slist_clean_multi_merge_M_loop_aux.
            prog_nf.
            exact PreH10.
          - intro Hnil; discriminate Hnil. }
        { unfold glibc_slist_clean_multi_merge_guardP; simpl.
          right; intro Hnil; discriminate Hnil. }
      * dump_pre_spatial; try unfold NULL in *; auto.
      * dump_pre_spatial; try unfold NULL in *; auto.
      * dump_pre_spatial; try unfold NULL in *; auto.
Qed.
Lemma proof_of_glibc_slist_clean_multi_merge_entail_wit_2_5 : glibc_slist_clean_multi_merge_entail_wit_2_5.
Proof.
  LLM_pre_process ltac:(int_auto).
  subst_eqs.
  destruct l0_2 as [| l0_2_head l0_2_tail].
  - unfold sll.
    Intros.
    contradiction.
  -
    Exists (l1 ++ x_4 :: x_3 :: nil).
    Exists (l0_2_head :: l0_2_tail).
    Exists l3.
    Exists l0.
    split_pure_spatial.
    + sep_apply_left (sllseg_len1 cursor x_4 z PreH9).
      sep_apply_left (sllseg_len1 z x_3 y_3 PreH5).
      sep_apply_left (sllseg_sllseg x_2 cursor z l1 (x_4 :: nil)).
      sep_apply_left (sllseg_sllseg x_2 z y_3 (l1 ++ x_4 :: nil) (x_3 :: nil)).
      replace ((l1 ++ x_4 :: nil) ++ x_3 :: nil)
        with (l1 ++ x_4 :: x_3 :: nil).
      2: { rewrite <- app_assoc. reflexivity. }
    cancel.
      sep_apply_left (store_ptr_undef_store_ptr (&("node")) z).
    fold sll.
    cancel.
    + split_pures.
      * dump_pre_spatial.
        unfold glibc_slist_clean_multi_merge_M_loop in PreH8 at 1.
        prog_nf in PreH8.
        unfold glibc_slist_clean_multi_merge_M_loop_aux in PreH8 at 1.
        prog_nf in PreH8.
        unfold_loop in PreH8.
        prog_nf in PreH8.
        unfold glibc_slist_clean_multi_merge_M_loop_body in PreH8 at 1.
        prog_nf in PreH8.
        safe_choice_r PreH8.
        { prog_nf in PreH8.
          unfold glibc_slist_clean_multi_merge_M_loop_M2 in PreH8 at 1.
          prog_nf in PreH8.
          safe_choice_r PreH8.
          - prog_nf in PreH8.
            prog_nf in PreH8.
            unfold continue in PreH8 at 1.
            prog_nf in PreH8.
            unfold glibc_slist_clean_multi_merge_M_loop.
            prog_nf.
            unfold glibc_slist_clean_multi_merge_M_loop_aux.
            prog_nf.
            exact PreH8.
          - intro Hnil; discriminate Hnil. }
        { unfold glibc_slist_clean_multi_merge_guardP; simpl.
          right; intro Hnil; discriminate Hnil. }
      * dump_pre_spatial; try unfold NULL in *; auto.
      * dump_pre_spatial; try unfold NULL in *; auto.
      * dump_pre_spatial; try unfold NULL in *; auto.
Qed.
Lemma proof_of_glibc_slist_clean_multi_merge_entail_wit_2_6 : glibc_slist_clean_multi_merge_entail_wit_2_6.
Proof.
  LLM_pre_process ltac:(int_auto).
  subst_eqs.
  destruct l0_2 as [| l0_2_head l0_2_tail].
  - unfold sll.
    Intros.
    contradiction.
  -
    Exists (l1_2 ++ x_4 :: x_3 :: nil).
    Exists (l0_2_head :: l0_2_tail).
    Exists l3.
    Exists l0.
    split_pure_spatial.
    + sep_apply_left (sllseg_len1 cursor x_4 z PreH9).
      sep_apply_left (sllseg_len1 z x_3 y_4 PreH5).
      sep_apply_left (sllseg_sllseg x_2 cursor z l1_2 (x_4 :: nil)).
      sep_apply_left (sllseg_sllseg x_2 z y_4 (l1_2 ++ x_4 :: nil) (x_3 :: nil)).
      replace ((l1_2 ++ x_4 :: nil) ++ x_3 :: nil)
        with (l1_2 ++ x_4 :: x_3 :: nil).
      2: { rewrite <- app_assoc. reflexivity. }
    cancel.
      sep_apply_left (store_ptr_undef_store_ptr (&("node")) z).
    fold sll.
    cancel.
    + split_pures.
      * dump_pre_spatial.
        unfold glibc_slist_clean_multi_merge_M_loop in PreH8 at 1.
        prog_nf in PreH8.
        unfold glibc_slist_clean_multi_merge_M_loop_aux in PreH8 at 1.
        prog_nf in PreH8.
        unfold_loop in PreH8.
        prog_nf in PreH8.
        unfold glibc_slist_clean_multi_merge_M_loop_body in PreH8 at 1.
        prog_nf in PreH8.
        safe_choice_r PreH8.
        { prog_nf in PreH8.
          unfold glibc_slist_clean_multi_merge_M_loop_M2 in PreH8 at 1.
          prog_nf in PreH8.
          safe_choice_r PreH8.
          - prog_nf in PreH8.
            prog_nf in PreH8.
            unfold continue in PreH8 at 1.
            prog_nf in PreH8.
            unfold glibc_slist_clean_multi_merge_M_loop.
            prog_nf.
            unfold glibc_slist_clean_multi_merge_M_loop_aux.
            prog_nf.
            exact PreH8.
          - intro Hnil; discriminate Hnil. }
        { unfold glibc_slist_clean_multi_merge_guardP; simpl.
          right; intro Hnil; discriminate Hnil. }
      * dump_pre_spatial; try unfold NULL in *; auto.
      * dump_pre_spatial; try unfold NULL in *; auto.
      * dump_pre_spatial; try unfold NULL in *; auto.
Qed.
Lemma proof_of_glibc_slist_clean_multi_merge_entail_wit_2_7 : glibc_slist_clean_multi_merge_entail_wit_2_7.
Proof.
  LLM_pre_process ltac:(int_auto).
  subst_eqs.
  destruct l0_2 as [| l0_2_head l0_2_tail].
  - unfold sll.
    Intros.
    contradiction.
  -
    Exists (l1_2 ++ x_4 :: x_3 :: nil).
    Exists (l0_2_head :: l0_2_tail).
    Exists l3.
    Exists l0.
    split_pure_spatial.
    + sep_apply_left (sllseg_len1 cursor x_4 z PreH10).
      sep_apply_left (sllseg_len1 z x_3 y_4 PreH7).
      sep_apply_left (sllseg_sllseg x_2 cursor z l1_2 (x_4 :: nil)).
      sep_apply_left (sllseg_sllseg x_2 z y_4 (l1_2 ++ x_4 :: nil) (x_3 :: nil)).
      replace ((l1_2 ++ x_4 :: nil) ++ x_3 :: nil)
        with (l1_2 ++ x_4 :: x_3 :: nil).
      2: { rewrite <- app_assoc. reflexivity. }
    cancel.
      sep_apply_left (store_ptr_undef_store_ptr (&("node")) z).
    fold sll.
    cancel.
    + split_pures.
      * dump_pre_spatial.
        unfold glibc_slist_clean_multi_merge_M_loop in PreH9 at 1.
        prog_nf in PreH9.
        unfold glibc_slist_clean_multi_merge_M_loop_aux in PreH9 at 1.
        prog_nf in PreH9.
        unfold_loop in PreH9.
        prog_nf in PreH9.
        unfold glibc_slist_clean_multi_merge_M_loop_body in PreH9 at 1.
        prog_nf in PreH9.
        safe_choice_r PreH9.
        { prog_nf in PreH9.
          unfold glibc_slist_clean_multi_merge_M_loop_M2 in PreH9 at 1.
          prog_nf in PreH9.
          safe_choice_r PreH9.
          - prog_nf in PreH9.
            prog_nf in PreH9.
            unfold continue in PreH9 at 1.
            prog_nf in PreH9.
            unfold glibc_slist_clean_multi_merge_M_loop.
            prog_nf.
            unfold glibc_slist_clean_multi_merge_M_loop_aux.
            prog_nf.
            exact PreH9.
          - intro Hnil; discriminate Hnil. }
        { unfold glibc_slist_clean_multi_merge_guardP; simpl.
          right; intro Hnil; discriminate Hnil. }
      * dump_pre_spatial; try unfold NULL in *; auto.
      * dump_pre_spatial; try unfold NULL in *; auto.
      * dump_pre_spatial; try unfold NULL in *; auto.
Qed.
Lemma proof_of_glibc_slist_clean_multi_merge_entail_wit_2_8 : glibc_slist_clean_multi_merge_entail_wit_2_8.
Proof.
  LLM_pre_process ltac:(int_auto).
  subst_eqs.
  destruct l0_2 as [| l0_2_head l0_2_tail].
  - unfold sll.
    Intros.
    contradiction.
  -
    Exists (l1 ++ x_4 :: x_3 :: nil).
    Exists (l0_2_head :: l0_2_tail).
    Exists l3.
    Exists l0.
    split_pure_spatial.
    + sep_apply_left (sllseg_len1 cursor x_4 z PreH10).
      sep_apply_left (sllseg_len1 z x_3 y_3 PreH7).
      sep_apply_left (sllseg_sllseg x_2 cursor z l1 (x_4 :: nil)).
      sep_apply_left (sllseg_sllseg x_2 z y_3 (l1 ++ x_4 :: nil) (x_3 :: nil)).
      replace ((l1 ++ x_4 :: nil) ++ x_3 :: nil)
        with (l1 ++ x_4 :: x_3 :: nil).
      2: { rewrite <- app_assoc. reflexivity. }
    cancel.
      sep_apply_left (store_ptr_undef_store_ptr (&("node")) z).
    fold sll.
    cancel.
    + split_pures.
      * dump_pre_spatial.
        unfold glibc_slist_clean_multi_merge_M_loop in PreH9 at 1.
        prog_nf in PreH9.
        unfold glibc_slist_clean_multi_merge_M_loop_aux in PreH9 at 1.
        prog_nf in PreH9.
        unfold_loop in PreH9.
        prog_nf in PreH9.
        unfold glibc_slist_clean_multi_merge_M_loop_body in PreH9 at 1.
        prog_nf in PreH9.
        safe_choice_r PreH9.
        { prog_nf in PreH9.
          unfold glibc_slist_clean_multi_merge_M_loop_M2 in PreH9 at 1.
          prog_nf in PreH9.
          safe_choice_r PreH9.
          - prog_nf in PreH9.
            prog_nf in PreH9.
            unfold continue in PreH9 at 1.
            prog_nf in PreH9.
            unfold glibc_slist_clean_multi_merge_M_loop.
            prog_nf.
            unfold glibc_slist_clean_multi_merge_M_loop_aux.
            prog_nf.
            exact PreH9.
          - intro Hnil; discriminate Hnil. }
        { unfold glibc_slist_clean_multi_merge_guardP; simpl.
          right; intro Hnil; discriminate Hnil. }
      * dump_pre_spatial; try unfold NULL in *; auto.
      * dump_pre_spatial; try unfold NULL in *; auto.
      * dump_pre_spatial; try unfold NULL in *; auto.
Qed.
Lemma proof_of_glibc_slist_clean_multi_merge_entail_wit_2_9 : glibc_slist_clean_multi_merge_entail_wit_2_9.
Proof.
  LLM_pre_process ltac:(int_auto).
  subst_eqs.
  destruct l0_2 as [| l0_2_head l0_2_tail].
  - unfold sll.
    Intros.
    contradiction.
  -
    Exists (l1_2 ++ x_4 :: x_3 :: nil).
    Exists (l0_2_head :: l0_2_tail).
    Exists l0.
    Exists l4.
    split_pure_spatial.
    + sep_apply_left (sllseg_len1 cursor x_4 y_2 PreH9).
      sep_apply_left (sllseg_len1 y_2 x_3 y_4 PreH7).
      sep_apply_left (sllseg_sllseg x_2 cursor y_2 l1_2 (x_4 :: nil)).
      sep_apply_left (sllseg_sllseg x_2 y_2 y_4 (l1_2 ++ x_4 :: nil) (x_3 :: nil)).
      replace ((l1_2 ++ x_4 :: nil) ++ x_3 :: nil)
        with (l1_2 ++ x_4 :: x_3 :: nil).
      2: { rewrite <- app_assoc. reflexivity. }
    cancel.
      sep_apply_left (store_ptr_undef_store_ptr (&("node")) y_2).
    fold sll.
    cancel.
    + split_pures.
      * dump_pre_spatial.
        unfold glibc_slist_clean_multi_merge_M_loop in PreH8 at 1.
        prog_nf in PreH8.
        unfold glibc_slist_clean_multi_merge_M_loop_aux in PreH8 at 1.
        prog_nf in PreH8.
        unfold_loop in PreH8.
        prog_nf in PreH8.
        unfold glibc_slist_clean_multi_merge_M_loop_body in PreH8 at 1.
        prog_nf in PreH8.
        safe_choice_r PreH8.
        { prog_nf in PreH8.
          unfold glibc_slist_clean_multi_merge_M_loop_M2 in PreH8 at 1.
          prog_nf in PreH8.
          safe_choice_l PreH8.
          - prog_nf in PreH8.
            prog_nf in PreH8.
            unfold continue in PreH8 at 1.
            prog_nf in PreH8.
            unfold glibc_slist_clean_multi_merge_M_loop.
            prog_nf.
            unfold glibc_slist_clean_multi_merge_M_loop_aux.
            prog_nf.
            exact PreH8.
          - intro Hnil; discriminate Hnil. }
        { unfold glibc_slist_clean_multi_merge_guardP; simpl.
          left; intro Hnil; discriminate Hnil. }
      * dump_pre_spatial; try unfold NULL in *; auto.
      * dump_pre_spatial; try unfold NULL in *; auto.
      * dump_pre_spatial; try unfold NULL in *; auto.
Qed.
Lemma proof_of_glibc_slist_clean_multi_merge_entail_wit_2_10 : glibc_slist_clean_multi_merge_entail_wit_2_10.
Proof.
  LLM_pre_process ltac:(int_auto).
  subst_eqs.
  destruct l0_2 as [| l0_2_head l0_2_tail].
  - unfold sll.
    Intros.
    contradiction.
  -
    Exists (l1 ++ x_4 :: x_3 :: nil).
    Exists (l0_2_head :: l0_2_tail).
    Exists l0.
    Exists l4.
    split_pure_spatial.
    + sep_apply_left (sllseg_len1 cursor x_4 y PreH9).
      sep_apply_left (sllseg_len1 y x_3 y_3 PreH7).
      sep_apply_left (sllseg_sllseg x_2 cursor y l1 (x_4 :: nil)).
      sep_apply_left (sllseg_sllseg x_2 y y_3 (l1 ++ x_4 :: nil) (x_3 :: nil)).
      replace ((l1 ++ x_4 :: nil) ++ x_3 :: nil)
        with (l1 ++ x_4 :: x_3 :: nil).
      2: { rewrite <- app_assoc. reflexivity. }
    cancel.
      sep_apply_left (store_ptr_undef_store_ptr (&("node")) y).
    fold sll.
    cancel.
    + split_pures.
      * dump_pre_spatial.
        unfold glibc_slist_clean_multi_merge_M_loop in PreH8 at 1.
        prog_nf in PreH8.
        unfold glibc_slist_clean_multi_merge_M_loop_aux in PreH8 at 1.
        prog_nf in PreH8.
        unfold_loop in PreH8.
        prog_nf in PreH8.
        unfold glibc_slist_clean_multi_merge_M_loop_body in PreH8 at 1.
        prog_nf in PreH8.
        safe_choice_r PreH8.
        { prog_nf in PreH8.
          unfold glibc_slist_clean_multi_merge_M_loop_M2 in PreH8 at 1.
          prog_nf in PreH8.
          safe_choice_l PreH8.
          - prog_nf in PreH8.
            prog_nf in PreH8.
            unfold continue in PreH8 at 1.
            prog_nf in PreH8.
            unfold glibc_slist_clean_multi_merge_M_loop.
            prog_nf.
            unfold glibc_slist_clean_multi_merge_M_loop_aux.
            prog_nf.
            exact PreH8.
          - intro Hnil; discriminate Hnil. }
        { unfold glibc_slist_clean_multi_merge_guardP; simpl.
          left; intro Hnil; discriminate Hnil. }
      * dump_pre_spatial; try unfold NULL in *; auto.
      * dump_pre_spatial; try unfold NULL in *; auto.
      * dump_pre_spatial; try unfold NULL in *; auto.
Qed.
