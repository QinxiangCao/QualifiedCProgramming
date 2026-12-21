From SimpleC.EE.Applications_human.minisat Require Import solver_qcp_solver_propagate_c_program.
From SimpleC.Verification Require Import VCPrelude.
From Stdlib Require Import Reals.
Local Open Scope R_scope.
Local Open Scope Z_scope.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.minisat.solver_qcp_lib.
Local Open Scope sac.


Require Export SimpleC.EE.Applications_human.minisat.solver_qcp_proof_common.

Require Import SimpleC.EE.Applications_human.minisat.solver_qcp_solver_propagate_goal.
Require Import SimpleC.EE.Applications_human.minisat.solver_qcp_proof_automation.
Lemma proof_of_solver_propagate_entail_wit_11_7_scan_same : solver_propagate_entail_wit_11_7_scan_same.
Proof.
  LLM_pre_process ltac:(lia).
  bind_fact (watch_memory = raw_prefix ++ scan_current :: raw_suffix) as Hmemory.
  bind_fact (Zlength raw_prefix = ii) as Hprefix.
  bind_fact (candidate_post_memory = watch_memory) as Hcandidate.
  sep_apply_l_atomic (PtrArray.full_to_seg begin (Zlength source_words) candidate_post_memory).
  sep_apply (Vecp.rep_ptr_intro ws begin candidate_post_memory cap
    (Zlength watch_memory) (Zlength source_words) (Zlength watch_memory)).
  2: { vec_buf_solve. }
  2: { lia. }
  2: { rewrite Hcandidate; lia. }
  2: { rewrite Hcandidate; lia. }
  2: { rewrite Hcandidate; lia. }
  2: { rewrite Hcandidate; lia. }
  msat_propagate_scan_step_close 1 clause_contents ii watch_memory scan_current
    Hmemory Hprefix Hcandidate.
Qed.



Lemma proof_of_solver_propagate_entail_wit_12_2_scan_move : solver_propagate_entail_wit_12_2_scan_move.
Proof.
  LLM_pre_process ltac:(lia).
  bind_fact (watch_memory = raw_prefix ++ scan_current :: raw_suffix) as Hmemory.
  bind_fact (Zlength raw_prefix = ii) as Hprefix.
  bind_fact (candidate_post_memory = watch_memory) as Hcandidate.
  sep_apply (PtrArray.full_to_seg begin (Zlength source_words) candidate_post_memory).
  sep_apply (Vecp.rep_ptr_intro ws begin candidate_post_memory cap
    (Zlength watch_memory) (Zlength source_words) (Zlength watch_memory)).
  2: { vec_buf_solve. }
  2: { lia. }
  2: { subst candidate_post_memory; lia. }
  2: { subst candidate_post_memory; reflexivity. }
  2: { subst candidate_post_memory; lia. }
  2: { subst candidate_post_memory; reflexivity. }
  msat_propagate_scan_step_close 1 clause_contents ii watch_memory scan_current
    Hmemory Hprefix Hcandidate.
Qed.



Lemma proof_of_solver_propagate_entail_wit_12_10_scan_move : solver_propagate_entail_wit_12_10_scan_move.
Proof.
  LLM_pre_process ltac:(lia).
  bind_fact (watch_memory = raw_prefix ++ scan_current :: raw_suffix) as Hmemory.
  bind_fact (Zlength raw_prefix = ii) as Hprefix.
  bind_fact (candidate_post_memory = watch_memory) as Hcandidate.
  sep_apply (PtrArray.full_to_seg begin (Zlength source_words) candidate_post_memory).
  sep_apply (Vecp.rep_ptr_intro ws begin candidate_post_memory cap).
  2: { vec_buf_solve. }
  2: { subst candidate_post_memory; lia. }
  2: { subst candidate_post_memory; lia. }
  2: { subst candidate_post_memory; lia. }
  2: { subst candidate_post_memory; lia. }
  2: { subst candidate_post_memory; lia. }
  msat_propagate_scan_step_close_nested_addr 0 clause_contents ii watch_memory scan_current
    Hmemory Hprefix Hcandidate.
Qed.



Lemma proof_of_solver_propagate_entail_wit_20_15_real_satisfied : solver_propagate_entail_wit_20_15_real_satisfied.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  msat_real_satisfied_dispatch.
Qed.



Lemma proof_of_solver_propagate_entail_wit_20_18_real_satisfied : solver_propagate_entail_wit_20_18_real_satisfied.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  msat_real_satisfied_dispatch.
Qed.



Lemma proof_of_solver_propagate_entail_wit_25_1_unit_success : solver_propagate_entail_wit_25_1_unit_success.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Left.
  Exists Mnext memory_next logical_next next_wm retained_next moved_next rest_next garbage_next ii_next jj_next prop_count_next simp_count_next rsn_next trl_next Mentry_next source_words_next.
  subst lvl_next.
  split_pure_spatial.
  - unfold solver_propagation_scan_core_at, stats_propagate_scan.
    rewrite !msat_dot_field_addr_arrow.
    msat_cancel_sound.
    csimpl.
    cancel.
  - split_pures; dump_pre_spatial; try assumption; try reflexivity; try lia.
Qed.



Lemma proof_of_solver_propagate_partial_solve_wit_94_binary_keep_pure : solver_propagate_partial_solve_wit_94_binary_keep_pure.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  bind_fact (Znth ii tagged_memory 0 = scan_current) as H_Znth.
  bind_fact (tagged_memory = replace_Znth jj scan_current watch_memory) as H_tagged_memory.
  bind_fact (is_tag scan_current = msat_true) as H_is_tag.
  bind_fact (ii < Zlength source_words) as H_ii.
  bind_fact (watch_memory = raw_prefix ++ scan_current :: raw_suffix) as H_watch_memory.
  bind_fact (Zlength raw_prefix = ii) as H_Zlength.
  bind_fact (solver_propagation_scan_semantics n F A_arr K Mscan p confl retained rest) as
    H_solver_propagation_scan_semantics.
  bind_fact (propagation_watch_scan_physical source_words retained moved rest garbage watch_memory ii jj) as
    H_propagation_watch_scan_physical.
  bind_fact (Zlength watch_memory = Zlength source_words) as H_Zlength_3.
  bind_fact (0 <= ii) as H_ii_2.
  bind_fact (ii <= Zlength source_words) as H_ii_3.
  bind_fact (0 <= Zlength source_words) as H_Zlength_4.
  pose proof H_propagation_watch_scan_physical as Hphys.
  unfold propagation_watch_scan_physical in Hphys.
  destruct Hphys as [Hperm [Hmem [Hkept [Hkg Hlen]]]].
  assert (Hrest_shape : rest = scan_current :: raw_suffix).
  {
    assert (Hconcat : raw_prefix ++ scan_current :: raw_suffix =
      (retained ++ garbage) ++ rest).
    {
      rewrite <- H_watch_memory, Hmem, app_assoc.
      reflexivity.
    }
    apply app_eq_app in Hconcat as [[m [Hm Htail]] | [m [Hm Htail]]].
    - assert (HZ : Zlength m = 0).
      {
        rewrite Hm in H_Zlength.
        rewrite Zlength_app, Hkg in H_Zlength.
        lia.
      }
      destruct m as [|a m].
      + exact Htail.
      + exfalso.
        rewrite Zlength_cons in HZ.
        pose proof (Zlength_nonneg m).
        lia.
    - assert (HZ : Zlength m = 0).
      {
        rewrite Hm in Hkg.
        rewrite Zlength_app, H_Zlength in Hkg.
        lia.
      }
      destruct m as [|a m].
      + symmetry.
        simpl in Htail.
        exact Htail.
      + exfalso.
        rewrite Zlength_cons in HZ.
        pose proof (Zlength_nonneg m).
        lia.
  }
  assert (Hcursor :
    Znth ii (replace_Znth ii scan_current watch_memory) 0 = scan_current).
  {
    apply Znth_replace_Znth_Same.
    rewrite H_Zlength_3.
    lia.
  }
  assert (Hsem : solver_propagation_scan_semantics n F A_arr K Mscan p 0 retained rest).
  {
    unfold solver_propagation_scan_semantics in H_solver_propagation_scan_semantics |- *.
    destruct H_solver_propagation_scan_semantics as [Hlive | Hconf].
    - destruct Hlive as [Hc Hrestsem].
      left.
      split.
      + reflexivity.
      + exact Hrestsem.
    - destruct Hconf as [Hne [Hnil _]].
      rewrite Hnil in Hrest_shape.
      discriminate.
  }
  assert (Hcf_zero : confl = 0).
  {
    destruct H_solver_propagation_scan_semantics as [[Hc _] | [_ [Hnil _]]].
    - exact Hc.
    - rewrite Hrest_shape in Hnil.
      discriminate.
  }
  assert (Hreuse0 : minisat_propagation_reuse_scan M0 Mscan p 0 rest).
  {
    rewrite <- Hcf_zero.
    assumption.
  }
  split_pures; dump_pre_spatial; try rewrite Hcursor;
    solve [auto | lia | unfold tagged_word; exact H_is_tag].
Qed.



Lemma proof_of_solver_propagate_partial_solve_wit_297_scan_move_pure : solver_propagate_partial_solve_wit_297_scan_move_pure.
Proof.
  msat_close_clause_hdr_word_nonneg.
Qed.


Lemma proof_of_solver_propagate_which_implies_wit_13 : solver_propagate_which_implies_wit_13.
Proof.
LLM_pre_process ltac:(lia || int_auto).
  subst i.
  sep_apply_l_atomic
    (PtrArray.full_split_to_missing_i begin ii (Zlength source_words)
      tagged_enqueue_conflict_memory 0);
    msat_manual_entailer_with ltac:(lia).
Qed.


Lemma proof_of_solver_propagate_which_implies_wit_17 : solver_propagate_which_implies_wit_17.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists (replace_Znth ii (Znth ii tagged_memory 0) tagged_memory).
  msat_propagate_ptr_missing_merge begin ii source_words tagged_memory i;
    msat_manual_entailer_with ltac:(lia).
Qed.



Lemma proof_of_solver_propagate_which_implies_wit_21 : solver_propagate_which_implies_wit_21.
Proof.
LLM_pre_process ltac:(lia || int_auto).
unfold clause_db_pair_focus, clause_db_pair_frame,
    MiniSatClause.rep, IntArray.full.
  Intros is_learnt.
  Exists is_learnt.
  msat_manual_entailer_with ltac:(int_auto).
Qed.


Lemma proof_of_solver_propagate_which_implies_wit_28 : solver_propagate_which_implies_wit_28.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold clause_db_pair_frame.
  Intros is_learnt_scan.
  Exists is_learnt_scan.
  pose proof
    (clause_hdr_word_div2 is_learnt_scan (Zlength clause_contents)
      (Zlength_nonneg clause_contents)) as Hhdr.
  split_pure_spatial.
  - cancel (activity_state scan_current is_learnt_scan (Zlength clause_contents)).
    cancel.
  - dump_pre_spatial.
    rewrite zdiv_equiv.
    + exact Hhdr.
    + unfold clause_hdr_word.
      destruct is_learnt_scan;
        pose proof (Zlength_nonneg clause_contents); lia.
    + lia.
Qed.


Lemma proof_of_solver_propagate_which_implies_wit_53 : solver_propagate_which_implies_wit_53.
Proof.
LLM_pre_process ltac:(lia || int_auto).
bind_fact ( i = begin + copy_src * sizeof ( PTR ) ) as H_i.
  bind_fact ( j = begin + copy_dst * sizeof ( PTR ) ) as H_j.
  destruct (Z.eq_dec copy_dst copy_src) as [Heq | Hneq].
  - subst copy_dst.
    Left; intros.
    sep_apply_l_atomic (PtrArray.full_split_to_missing_i begin copy_src
      (Zlength source_words) copy_memory 0).
    + dump_pre_spatial. lia.
    + (Intros; split_pure_spatial; [cancel | split_pures; dump_pre_spatial; solve [auto | (lia)] ..]).
      rewrite H_i.
      cancel.
  - assert (Hlt : copy_dst < copy_src) by lia.
    Right; intros.
    prop_apply_p (PtrArray.full_Zlength begin (Zlength source_words)
      copy_memory).
    Intros_p Hlen.
    sep_apply_l_atomic (PtrArray.full_split_to_seg begin copy_dst
      (Zlength source_words) copy_memory).
    + dump_pre_spatial. lia.
    + sep_apply_l_atomic (PtrArray.seg_split_to_seg begin copy_dst
        (copy_dst + 1) (Zlength source_words)
        (sublist copy_dst (Zlength source_words) copy_memory)).
      * dump_pre_spatial. lia.
      * rewrite !Zsublist_Zsublist by lia.
        replace (0 + copy_dst) with copy_dst by lia.
        replace (copy_dst + 1 - copy_dst + copy_dst)
          with (copy_dst + 1) by lia.
        replace (Zlength source_words - copy_dst + copy_dst)
          with (Zlength source_words) by lia.
        sep_apply_l_atomic (PtrArray.seg_split_to_seg begin
          (copy_dst + 1) copy_src (Zlength source_words)
          (sublist (copy_dst + 1) (Zlength source_words) copy_memory)).
        -- dump_pre_spatial. lia.
        -- rewrite !Zsublist_Zsublist by lia.
           replace (0 + (copy_dst + 1)) with (copy_dst + 1) by lia.
           replace (copy_src - (copy_dst + 1) + (copy_dst + 1))
             with copy_src by lia.
           replace (Zlength source_words - (copy_dst + 1) +
             (copy_dst + 1)) with (Zlength source_words) by lia.
           sep_apply_l_atomic (PtrArray.seg_split_to_seg begin copy_src
             (copy_src + 1) (Zlength source_words)
             (sublist copy_src (Zlength source_words) copy_memory)).
           ++ dump_pre_spatial. lia.
           ++ rewrite !Zsublist_Zsublist by lia.
              replace (0 + copy_src) with copy_src by lia.
              replace (copy_src + 1 - copy_src + copy_src)
                with (copy_src + 1) by lia.
              replace (Zlength source_words - copy_src + copy_src)
                with (Zlength source_words) by lia.
              rewrite (sublist_single 0 copy_src copy_memory) by lia.
              rewrite (sublist_single 0 copy_dst copy_memory) by lia.
              rewrite !PtrArray.seg_unfold, !PtrArray.seg_empty.
              (Intros; split_pure_spatial; [cancel | split_pures; dump_pre_spatial; solve [auto | (lia)] ..]).
              rewrite H_i, H_j.
              cancel.
Qed.


Lemma proof_of_solver_propagate_entail_wit_7_scan_move : solver_propagate_entail_wit_7_scan_move.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  cancel.
  bind_fact (retval_2 = tag_lit (Znth ii tagged_enqueue_conflict_memory 0))
      as H_retval_2.
  bind_fact ( scratch_base0 = clause_lits_addr (ms_binary Mscan) ) as H_scratch_base0.
  bind_fact ( retval = clause_lits_addr (ms_binary Mscan) ) as H_retval_ptr.
  bind_fact (Znth ii tagged_enqueue_conflict_memory 0 = scan_current) as H_Znth.
  bind_fact ( confl = ms_binary Mscan ) as H_confl.
  bind_fact (watch_memory = raw_prefix ++ scan_current :: raw_suffix) as H_watch_memory.
  bind_fact ( Zlength raw_prefix = ii ) as H_Zlength_2.
  bind_fact (tagged_enqueue_conflict_memory = replace_Znth jj scan_current watch_memory)
      as H_tagged_enqueue_conflict_memory.
  rewrite <- H_scratch_base0.
  rewrite H_confl.
  rewrite H_Znth in H_retval_2.
  sep_apply_l_atomic (PtrArray.full_to_seg begin (Zlength source_words) tagged_enqueue_conflict_memory).
  sep_apply (Vecp.rep_ptr_intro ws begin tagged_enqueue_conflict_memory cap
    (Zlength tagged_enqueue_conflict_memory) (Zlength source_words)
    (Zlength tagged_enqueue_conflict_memory)).
  2: { first [lia | vec_buf_solve]. }
  2: { first [lia | vec_buf_solve]. }
  2: { first [lia | vec_buf_solve]. }
  2: { first [lia | vec_buf_solve]. }
  2: { first [lia | vec_buf_solve]. }
  2: { first [lia | vec_buf_solve]. }
  cancel.
  Exists scratch_base0 (retval_2 :: lit_neg_c p :: nil) tagged_enqueue_conflict_memory (ii + 1) (jj + 1).
  cancel.
  split_pure_spatial.
  - rewrite H_retval_ptr, <- H_scratch_base0.
    rewrite IntArray.full_unfold, IntArray.seg_unfold, IntArray.seg_empty.
    rewrite Z.mul_0_l, Z.add_0_r, Z.mul_1_l.
    split_pure_spatial.
    + cancel (solver_propagate_frame s Mscan).
      cancel.
    + split_pures; dump_pre_spatial; reflexivity.
  - split_pures; dump_pre_spatial;
      solve [auto | lia | msat_binary_copy_start_close raw_suffix H_watch_memory
        H_Zlength_2 H_tagged_enqueue_conflict_memory H_retval_2 H_Znth].
Qed.



Lemma proof_of_solver_propagate_entail_wit_11_5_scan_same : solver_propagate_entail_wit_11_5_scan_same.
Proof.
  LLM_pre_process ltac:(lia).
  bind_fact (watch_memory = raw_prefix ++ scan_current :: raw_suffix) as Hmemory.
  bind_fact (Zlength raw_prefix = ii) as Hprefix.
  bind_fact (candidate_post_memory = watch_memory) as Hcandidate.
  sep_apply (PtrArray.full_to_seg begin (Zlength source_words) candidate_post_memory).
  sep_apply (Vecp.rep_ptr_intro ws begin candidate_post_memory cap).
  2: { subst candidate_post_memory; first [lia | vec_buf_solve]. }
  2: { subst candidate_post_memory; first [lia | vec_buf_solve]. }
  2: { subst candidate_post_memory; first [lia | vec_buf_solve]. }
  2: { subst candidate_post_memory; first [lia | vec_buf_solve]. }
  2: { subst candidate_post_memory; first [lia | vec_buf_solve]. }
  2: { subst candidate_post_memory; first [lia | vec_buf_solve]. }
  msat_propagate_scan_step_close 1 clause_contents ii watch_memory scan_current
    Hmemory Hprefix Hcandidate.
Qed.



Lemma proof_of_solver_propagate_entail_wit_11_12_scan_same : solver_propagate_entail_wit_11_12_scan_same.
Proof.
  LLM_pre_process ltac:(lia).
  bind_fact (watch_memory = raw_prefix ++ scan_current :: raw_suffix) as Hmemory.
  bind_fact (Zlength raw_prefix = ii) as Hprefix.
  bind_fact (candidate_post_memory = watch_memory) as Hcandidate.
  sep_apply_l_atomic (PtrArray.full_to_seg begin (Zlength source_words) candidate_post_memory).
  sep_apply (Vecp.rep_ptr_intro ws begin candidate_post_memory cap
    (Zlength watch_memory) (Zlength source_words) (Zlength watch_memory)).
  2: { try rewrite Hcandidate; first [lia | vec_buf_solve]. }
  2: { try rewrite Hcandidate; first [lia | vec_buf_solve]. }
  2: { try rewrite Hcandidate; first [lia | vec_buf_solve]. }
  2: { try rewrite Hcandidate; first [lia | vec_buf_solve]. }
  2: { try rewrite Hcandidate; first [lia | vec_buf_solve]. }
  2: { try rewrite Hcandidate; first [lia | vec_buf_solve]. }
  msat_propagate_scan_step_close 0 clause_contents ii watch_memory scan_current
    Hmemory Hprefix Hcandidate.
Qed.



Lemma proof_of_solver_propagate_entail_wit_12_8_scan_move : solver_propagate_entail_wit_12_8_scan_move.
Proof.
  LLM_pre_process ltac:(lia).
  bind_fact (watch_memory = raw_prefix ++ scan_current :: raw_suffix) as Hmemory.
  bind_fact (Zlength raw_prefix = ii) as Hprefix.
  bind_fact (candidate_post_memory = watch_memory) as Hcandidate.
  sep_apply (PtrArray.full_to_seg begin (Zlength source_words) candidate_post_memory).
  sep_apply (Vecp.rep_ptr_intro ws begin candidate_post_memory cap
    (Zlength watch_memory) (Zlength source_words) (Zlength watch_memory)).
  2: { subst candidate_post_memory; first [reflexivity | lia | vec_buf_solve]. }
  2: { subst candidate_post_memory; first [reflexivity | lia | vec_buf_solve]. }
  2: { subst candidate_post_memory; first [reflexivity | lia | vec_buf_solve]. }
  2: { subst candidate_post_memory; first [reflexivity | lia | vec_buf_solve]. }
  2: { subst candidate_post_memory; first [reflexivity | lia | vec_buf_solve]. }
  2: { subst candidate_post_memory; first [reflexivity | lia | vec_buf_solve]. }
  msat_propagate_scan_step_close_nested_addr 1 clause_contents ii watch_memory scan_current
    Hmemory Hprefix Hcandidate.
Qed.



Section BinaryKeep1.
(* Keep the nested stats address intact for msat_dot_field_addr_arrow. *)
Local Arguments eval_addr_expr : simpl never.

Lemma proof_of_solver_propagate_entail_wit_19_1_binary_keep : solver_propagate_entail_wit_19_1_binary_keep.
Proof.
  LLM_pre_process ltac:(lia || int_auto). unfold stats_propagations, stats_inspects in *.
  msat_propagate_binary_keep.
Qed.
End BinaryKeep1.



Lemma proof_of_solver_propagate_entail_wit_20_13_real_satisfied : solver_propagate_entail_wit_20_13_real_satisfied.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  msat_real_satisfied_dispatch.
Qed.



Lemma proof_of_solver_propagate_entail_wit_20_20_real_satisfied : solver_propagate_entail_wit_20_20_real_satisfied.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  msat_real_satisfied_dispatch.
Qed.



Lemma proof_of_solver_propagate_entail_wit_26_1_real_migrated : solver_propagate_entail_wit_26_1_real_migrated.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Left.
  Exists Mnext memory_next logical_next next_wm retained_next moved_next rest_next garbage_next ii_next jj_next prop_count_next simp_count_next rsn_next trl_next Mentry_next source_words_next.
  subst lvl_next.
  split_pure_spatial.
  - unfold solver_propagation_scan_core_at, stats_propagate_scan.
    cbn -[ptr_size_Z Znth Vecp.rep_ptr].
    cancel (solver_propagate_frame s Mnext).
    cancel.
  - split_pures; dump_pre_spatial; try assumption; try reflexivity; try lia.
Qed.



Lemma proof_of_solver_propagate_entail_wit_27_6_unit_conflict : solver_propagate_entail_wit_27_6_unit_conflict.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  bind_fact (lvl_next = levels_entry) as H_lvl_next.
  Right.
  Exists Mnext memory_next logical_next next_wm retained_next moved_next rest_next
    garbage_next ii_next jj_next prop_count_next simp_count_next rsn_next trl_next
    Mentry_next source_words_next.
  msat_propagate_binary_keep_close H_lvl_next.
Qed.



Lemma proof_of_solver_propagate_partial_solve_wit_6_pure : solver_propagate_partial_solve_wit_6_pure.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 rewrite !Z.sub_0_r. msat_manual_entailer_with ltac:(lia).
Qed.


Lemma proof_of_solver_propagate_partial_solve_wit_259_scan_same_pure : solver_propagate_partial_solve_wit_259_scan_same_pure.
Proof.
  LLM_pre_process ltac:(lia || int_auto). unfold stats_propagations, stats_inspects in *.
  msat_propagate_close_scan_first_lit_assigned.
Qed.


Lemma proof_of_solver_propagate_partial_solve_wit_306_scan_move_pure : solver_propagate_partial_solve_wit_306_scan_move_pure.
Proof.
  msat_close_clause_hdr_word_nonneg.
Qed.


Lemma proof_of_solver_propagate_which_implies_wit_37 : solver_propagate_which_implies_wit_37.
Proof.
LLM_pre_process ltac:(lia || int_auto).
bind_fact ( solver_shape Mscan ) as H_solver_shape.
  bind_fact ( ms_wm Mscan = replace_Znth p logical_words scan_wm ) as H_ms_wm.
  unfold solver_shape in H_solver_shape.
  rewrite H_ms_wm in H_solver_shape.
  rewrite Zlength_replace_Znth in H_solver_shape.
  (Intros; split_pure_spatial; [cancel | split_pures; dump_pre_spatial; solve [auto | (lia)] ..]); intuition (try lia).
Qed.


Lemma proof_of_solver_propagate_which_implies_wit_47 : solver_propagate_which_implies_wit_47.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  simpl_nonptr_sizeof.
  assert (Hoffset : offset = Zlength clause_contents) by lia.
  subst offset.
  LLM_pre_process ltac:(lia || int_auto).
Qed.


Lemma proof_of_solver_propagate_entail_wit_11_9_scan_same : solver_propagate_entail_wit_11_9_scan_same.
Proof.
  LLM_pre_process ltac:(lia).
  bind_fact (watch_memory = raw_prefix ++ scan_current :: raw_suffix) as Hmemory.
  bind_fact (Zlength raw_prefix = ii) as Hprefix.
  bind_fact (candidate_post_memory = watch_memory) as Hcandidate.
  sep_apply (PtrArray.full_to_seg begin (Zlength source_words) candidate_post_memory).
  sep_apply (Vecp.rep_ptr_intro ws begin candidate_post_memory cap).
  2: { subst candidate_post_memory; first [lia | vec_buf_solve]. }
  2: { subst candidate_post_memory; first [lia | vec_buf_solve]. }
  2: { subst candidate_post_memory; first [lia | vec_buf_solve]. }
  2: { subst candidate_post_memory; first [lia | vec_buf_solve]. }
  2: { subst candidate_post_memory; first [lia | vec_buf_solve]. }
  2: { subst candidate_post_memory; first [lia | vec_buf_solve]. }
  msat_propagate_scan_step_close 0 clause_contents ii watch_memory scan_current
    Hmemory Hprefix Hcandidate.
Qed.



Lemma proof_of_solver_propagate_entail_wit_12_6_scan_move : solver_propagate_entail_wit_12_6_scan_move.
Proof.
  LLM_pre_process ltac:(lia).
  bind_fact (watch_memory = raw_prefix ++ scan_current :: raw_suffix) as Hmemory.
  bind_fact (Zlength raw_prefix = ii) as Hprefix.
  bind_fact (candidate_post_memory = watch_memory) as Hcandidate.
  sep_apply_l_atomic (PtrArray.full_to_seg begin (Zlength source_words) candidate_post_memory).
  sep_apply (Vecp.rep_ptr_intro ws begin candidate_post_memory cap
    (Zlength watch_memory) (Zlength source_words) (Zlength watch_memory)).
  2: { try rewrite Hcandidate; first [lia | vec_buf_solve]. }
  2: { try rewrite Hcandidate; first [lia | vec_buf_solve]. }
  2: { try rewrite Hcandidate; first [lia | vec_buf_solve]. }
  2: { try rewrite Hcandidate; first [lia | vec_buf_solve]. }
  2: { try rewrite Hcandidate; first [lia | vec_buf_solve]. }
  2: { try rewrite Hcandidate; first [lia | vec_buf_solve]. }
  msat_propagate_scan_step_close 1 clause_contents ii watch_memory scan_current
    Hmemory Hprefix Hcandidate.
Qed.



Lemma proof_of_solver_propagate_entail_wit_12_11_scan_move : solver_propagate_entail_wit_12_11_scan_move.
Proof.
  LLM_pre_process ltac:(lia).
  bind_fact (watch_memory = raw_prefix ++ scan_current :: raw_suffix) as Hmemory.
  bind_fact (Zlength raw_prefix = ii) as Hprefix.
  bind_fact (candidate_post_memory = watch_memory) as Hcandidate.
  sep_apply (PtrArray.full_to_seg begin (Zlength source_words) candidate_post_memory).
  sep_apply (Vecp.rep_ptr_intro ws begin candidate_post_memory cap
    (Zlength watch_memory) (Zlength source_words) (Zlength watch_memory)).
  2: { subst candidate_post_memory; first [reflexivity | lia | vec_buf_solve]. }
  2: { subst candidate_post_memory; first [reflexivity | lia | vec_buf_solve]. }
  2: { subst candidate_post_memory; first [reflexivity | lia | vec_buf_solve]. }
  2: { subst candidate_post_memory; first [reflexivity | lia | vec_buf_solve]. }
  2: { subst candidate_post_memory; first [reflexivity | lia | vec_buf_solve]. }
  2: { subst candidate_post_memory; first [reflexivity | lia | vec_buf_solve]. }
  msat_propagate_scan_step_close_nested_addr 0 clause_contents ii watch_memory scan_current
    Hmemory Hprefix Hcandidate.
Qed.



Lemma proof_of_solver_propagate_entail_wit_20_8_real_satisfied : solver_propagate_entail_wit_20_8_real_satisfied.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  msat_real_satisfied_dispatch.
Qed.



Lemma proof_of_solver_propagate_entail_wit_20_22_real_satisfied : solver_propagate_entail_wit_20_22_real_satisfied.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  msat_real_satisfied_dispatch.
Qed.



Lemma proof_of_solver_propagate_entail_wit_23_1_binary_keep : solver_propagate_entail_wit_23_1_binary_keep.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Left.
  Exists Mnext memory_next logical_next next_wm retained_next moved_next rest_next garbage_next ii_next jj_next prop_count_next simp_count_next rsn_next trl_next Mentry_next source_words_next.
  subst lvl_next.
  split_pure_spatial.
  - unfold solver_propagation_scan_core_at, stats_propagate_scan.
    cbn -[ptr_size_Z Znth].
    msat_cancel_sound.
    csimpl.
    cancel.
  - split_pures; dump_pre_spatial; try assumption; try reflexivity; try lia.
Qed.



Lemma proof_of_solver_propagate_entail_wit_27_5_unit_conflict : solver_propagate_entail_wit_27_5_unit_conflict.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  bind_fact (lvl_next = levels_entry) as H_lvl_next.
  Left.
  Exists Mnext memory_next logical_next next_wm retained_next moved_next rest_next
    garbage_next ii_next jj_next prop_count_next simp_count_next rsn_next trl_next
    Mentry_next source_words_next.
  msat_propagate_binary_keep_close H_lvl_next.
Qed.



Lemma proof_of_solver_propagate_partial_solve_wit_265_scan_same_pure : solver_propagate_partial_solve_wit_265_scan_same_pure.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  try replace (retval_5 - 0) with retval_5 in * by lia.
  subst retval_5. rewrite <- PreH73.
  split_pures; dump_pre_spatial; first [ assumption | lia ].
Qed.



Lemma proof_of_solver_propagate_partial_solve_wit_293_scan_same_pure : solver_propagate_partial_solve_wit_293_scan_same_pure.
Proof.
  msat_close_clause_hdr_word_nonneg.
Qed.


Lemma proof_of_solver_propagate_partial_solve_wit_299_scan_move_pure : solver_propagate_partial_solve_wit_299_scan_move_pure.
Proof.
  msat_close_clause_hdr_word_nonneg.
Qed.


Lemma proof_of_solver_propagate_partial_solve_wit_311_scan_move_pure : solver_propagate_partial_solve_wit_311_scan_move_pure.
Proof.
  msat_close_clause_hdr_word_nonneg.
Qed.


Lemma proof_of_solver_propagate_partial_solve_wit_414_scan_same_pure : solver_propagate_partial_solve_wit_414_scan_same_pure.
Proof.  LLM_pre_process ltac:(lia || int_auto).
  destruct PreH9 as (Hs1 & Hs2 & Hs3 & _).
  unfold lit_var_c in PreH2, PreH3.
  pose proof (Z_div_mod_eq_full candidate 2) as Hdm.
  pose proof (Z.mod_pos_bound candidate 2 ltac:(lia)) as Hmb.
  split_pures; dump_pre_spatial; lia.
Qed.



