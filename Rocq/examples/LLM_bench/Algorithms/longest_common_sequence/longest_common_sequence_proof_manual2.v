From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.Algorithms.longest_common_sequence Require Import longest_common_sequence_goal.
From SimpleC.EE.LLM_bench.Algorithms.longest_common_sequence Require Import longest_common_sequence_c_program.
#[local] Existing Instance longest_common_sequence_c_program.ProgramCEnv | 0.
From SimpleC.EE.LLM_bench.Algorithms.longest_common_sequence Require Import longest_common_sequence_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Algorithms.longest_common_sequence.longest_common_sequence_lib.
Local Open Scope sac.
Local Opaque IntArray.full IntArray.seg IntArray.undef_full IntArray.undef_seg IntArray.mixed_full IntArray.mixed_seg.

Require Import SimpleC.EE.LLM_bench.Algorithms.longest_common_sequence.longest_common_sequence_proof_manual1.

Lemma proof_of_longest_common_sequence_entail_wit_1 : longest_common_sequence_entail_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: try nia.
  all: lcsn_pack.
  sep_apply (IntArray.undef_full_split_to_undef_seg (&("table")) ((n + 1) * (n + 1)) 1002001 ltac:(nia)).
  sep_apply (IntArray.undef_seg_to_undef_full (&("table")) 0 ((n + 1) * (n + 1))).
  replace ((&("table")) + 0 * sizeof (INT)) with (&("table")) by lia.
  rewrite Z.sub_0_r.
  Exists (repeat (@None Z) (Z.to_nat ((n + 1) * (n + 1))))
         (repeat 0 (Z.to_nat ((n + 1) * (n + 1)))).
  lcsn_public.
  split_pure_spatial.
  - try cancel (IntArray.undef_seg (&("table")) ((n+1)*(n+1)) 1002001).
    cancel (IntArray.full x n xs).
    cancel (IntArray.full y n ys).
    sep_apply_l_atomic
      (IntArray.undef_full_to_mixed_full (&("table"))
        ((n + 1) * (n + 1))).
    cancel (IntArray.mixed_full (&("table"))
      ((n + 1) * (n + 1))
      (repeat (@None Z) (Z.to_nat ((n + 1) * (n + 1))))).
  - split_pures; try solve [dump_pre_spatial; lcsn_shape]; try (dump_pre_spatial; nia).
    dump_pre_spatial.
    apply lcsn_column_pure; try lia.
    apply lcsn_column_progress_zero__column_init_update.
    lia.
Qed.

Lemma proof_of_longest_common_sequence_entail_wit_2 : longest_common_sequence_entail_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_longest_common_sequence_entail_wit_2_split_goal_1.
Qed.

Lemma proof_of_longest_common_sequence_entail_wit_3 : longest_common_sequence_entail_wit_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: try nia.
  all: lcsn_pack.
  Exists (replace_Znth (stride * i) (Some 0) mixed_table)
         (replace_Znth (stride * i) 0 table_l).
  lcsn_public.
  split_pure_spatial.
  - try cancel (IntArray.undef_seg (&("table")) ((n+1)*(n+1)) 1002001).
    cancel (IntArray.full x n xs).
    cancel (IntArray.full y n ys).
    cancel (IntArray.mixed_full (&("table"))
      ((n + 1) * (n + 1))
      (replace_Znth (stride * i) (Some 0) mixed_table)).
  - split_pures; try solve [dump_pre_spatial; lcsn_shape]; try (dump_pre_spatial; nia).
    dump_pre_spatial.
    apply lcsn_column_pure; try lia.
    eapply lcsn_column_write_progress__column_init_update; eauto; lia.
Qed.

Lemma proof_of_longest_common_sequence_entail_wit_4 : longest_common_sequence_entail_wit_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: try nia.
  all: lcsn_pack.
  Exists mixed_table table_l.
  lcsn_public.
  split_pure_spatial.
  - try cancel (IntArray.undef_seg (&("table")) ((n+1)*(n+1)) 1002001).
    sep_apply_l_atomic (store_int_undef_store_int (&("i")) i).
    cancel (&("i") # Int |->_).
    cancel (IntArray.full x n xs).
    cancel (IntArray.full y n ys).
    cancel (IntArray.mixed_full (&("table"))
      ((n + 1) * (n + 1)) mixed_table).
  - split_pures; try solve [dump_pre_spatial; lcsn_shape]; dump_pre_spatial; try assumption; try lia.
    apply lcsn_boundary_pure; try lia.
    eapply lcsn_column_complete_boundary_start__boundary_phase.
    + lia.
    + replace (n + 1) with i by lia.
      assumption.
Qed.

Lemma proof_of_longest_common_sequence_entail_wit_5 : longest_common_sequence_entail_wit_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: try nia.
  all: lcsn_pack.
  Exists (replace_Znth j (Some 0) mixed_table)
    (replace_Znth j 0 table_l).
  lcsn_public.
  split_pure_spatial.
  - try cancel (IntArray.undef_seg (&("table")) ((n+1)*(n+1)) 1002001).
    cancel (IntArray.full x n xs).
    cancel (IntArray.full y n ys).
    cancel (IntArray.mixed_full (&("table"))
      ((n + 1) * (n + 1))
      (replace_Znth j (Some 0) mixed_table)).
  - split_pures; try solve [dump_pre_spatial; lcsn_shape]; dump_pre_spatial; try assumption; try lia.
    apply lcsn_boundary_pure; try lia.
    eapply lcsn_boundary_write_progress__boundary_phase.
    + lia.
    + assumption.
Qed.

Lemma proof_of_longest_common_sequence_entail_wit_6 : longest_common_sequence_entail_wit_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: try nia.
  all: lcsn_pack.
  Exists mixed_table table_l.
  assert (Hj : j = n + 1) by lia.
  subst j.
  pose proof
    (lcsn_boundaries_complete_rows_start__row_phase_entry
       xs ys mixed_table table_l n PreH9) as Hrows.
  lcsn_public.
  split_pure_spatial.
  - try cancel (IntArray.undef_seg (&("table")) ((n+1)*(n+1)) 1002001).
    cancel (IntArray.full x n xs).
    cancel (IntArray.full y n ys).
    cancel (IntArray.mixed_full (&("table"))
      ((n + 1) * (n + 1)) mixed_table).
    sep_apply (store_int_undef_store_int (&( "j" )) (n + 1)).
    cancel (&( "j" ) # Int |->_).
  - split_pures; try solve [dump_pre_spatial; lcsn_shape].
    all: dump_pre_spatial; try assumption; try lia; try nia.
Qed.

Lemma proof_of_longest_common_sequence_entail_wit_7 : longest_common_sequence_entail_wit_7.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: try nia.
  all: lcsn_pack.
  Exists mixed_table table_l.
  pose proof
    (lcsn_rows_start_row__row_phase_entry
       xs ys mixed_table table_l n i PreH1 PreH11) as Hrow.
  lcsn_public.
  split_pure_spatial.
  - try cancel (IntArray.undef_seg (&("table")) ((n+1)*(n+1)) 1002001).
    cancel (IntArray.full x n xs).
    cancel (IntArray.full y n ys).
    cancel (IntArray.mixed_full (&("table"))
      ((n + 1) * (n + 1)) mixed_table).
  - split_pures; try solve [dump_pre_spatial; lcsn_shape].
    all: dump_pre_spatial; try assumption; try lia; try nia.
Qed.

Lemma proof_of_longest_common_sequence_entail_wit_8 : longest_common_sequence_entail_wit_8.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_longest_common_sequence_entail_wit_8_split_goal_1.
  - Goal_apply proof_of_longest_common_sequence_entail_wit_8_split_goal_2.
  - Goal_apply proof_of_longest_common_sequence_entail_wit_8_split_goal_3.
Qed.

Lemma proof_of_longest_common_sequence_entail_wit_9_1 : longest_common_sequence_entail_wit_9_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: try nia.
  all: lcsn_pack.
  assert (Hprogress :
    LCSNRowProgressFacts xs ys
      (replace_Znth (LCSNCellIndex n i j)
        (Some (Znth (LCSNCellIndex n (i - 1) (j - 1)) table_l 0 + 1))
        mixed_table)
      (replace_Znth (LCSNCellIndex n i j)
        (Znth (LCSNCellIndex n (i - 1) (j - 1)) table_l 0 + 1)
        table_l)
      n i (j + 1)).
  {
    eapply lcsn_equal_write_progress__equal_write_and_row_exit;
      try eassumption; lia.
  }
  assert (Hmixed_len :
    Zlength mixed_table = (n + 1) * (n + 1)).
  {
    unfold LCSNRowProgressFacts, LCSNLogicalTableShape in PreH5.
    tauto.
  }
  subst stride.
  rewrite PreH31 in *.
  Exists
    (replace_Znth (LCSNCellIndex n i j)
      (Some (Znth (LCSNCellIndex n (i - 1) (j - 1)) table_l 0 + 1))
      mixed_table)
    (replace_Znth (LCSNCellIndex n i j)
      (Znth (LCSNCellIndex n (i - 1) (j - 1)) table_l 0 + 1)
      table_l).
  lcsn_public.
  split_pure_spatial.
  - try cancel (IntArray.undef_seg (&("table")) ((n+1)*(n+1)) 1002001).
    cancel (IntArray.full x n xs).
    cancel (IntArray.full y n ys).
    sep_apply_l_atomic
      (IntArray.seg_single (&("table"))
        ((n + 1) * (i - 1) + (j - 1))
        (Znth ((n + 1) * (i - 1) + (j - 1)) table_l 0)).
    sep_apply_l_atomic
      (IntArray.seg_to_mixed_seg (&("table"))
        ((n + 1) * (i - 1) + (j - 1))
        ((n + 1) * (i - 1) + (j - 1) + 1)
        (Znth ((n + 1) * (i - 1) + (j - 1)) table_l 0 :: nil)).
    sep_apply_l_atomic
      (IntArray.mixed_seg_merge_to_mixed_seg (&("table"))
        0
        ((n + 1) * (i - 1) + (j - 1))
        ((n + 1) * (i - 1) + (j - 1) + 1)
        (sublist 0 ((n + 1) * (i - 1) + (j - 1)) mixed_table)
        (map (@Some Z)
          (Znth ((n + 1) * (i - 1) + (j - 1)) table_l 0 :: nil))).
    + dump_pre_spatial. lia.
    + cbn [map].
      rewrite <- PreH9.
      rewrite <-
        (sublist_single
          None ((n + 1) * (i - 1) + (j - 1)) mixed_table) by
        (rewrite Hmixed_len; lia).
      rewrite <-
        (sublist_split
          0
          ((n + 1) * (i - 1) + (j - 1) + 1)
          ((n + 1) * (i - 1) + (j - 1))
          mixed_table) by
        (try rewrite Hmixed_len; lia).
      sep_apply_l_atomic
        (IntArray.mixed_seg_merge_to_mixed_seg (&("table"))
          0
          ((n + 1) * (i - 1) + (j - 1) + 1)
          ((n + 1) * i + j)
          (sublist 0 ((n + 1) * (i - 1) + (j - 1) + 1)
            mixed_table)
          (sublist ((n + 1) * (i - 1) + (j - 1) + 1)
            ((n + 1) * i + j) mixed_table)).
      { dump_pre_spatial. lia. }
      rewrite <-
        (sublist_split
          0
          ((n + 1) * i + j)
          ((n + 1) * (i - 1) + (j - 1) + 1)
          mixed_table) by
        (try rewrite Hmixed_len; lia).
      sep_apply_l_atomic
        (IntArray.seg_single (&("table"))
          ((n + 1) * i + j)
          (Znth ((n + 1) * (i - 1) + (j - 1)) table_l 0 + 1)).
      sep_apply_l_atomic
        (IntArray.seg_to_mixed_seg (&("table"))
          ((n + 1) * i + j)
          ((n + 1) * i + j + 1)
          ((Znth ((n + 1) * (i - 1) + (j - 1)) table_l 0 + 1)
            :: nil)).
      sep_apply_l_atomic
        (IntArray.mixed_seg_merge_to_mixed_seg (&("table"))
          0
          ((n + 1) * i + j)
          ((n + 1) * i + j + 1)
          (sublist 0 ((n + 1) * i + j) mixed_table)
          (map (@Some Z)
            ((Znth ((n + 1) * (i - 1) + (j - 1)) table_l 0 + 1)
              :: nil))).
      { dump_pre_spatial. lia. }
      cbn [map].
      sep_apply_l_atomic
        (IntArray.mixed_seg_merge_to_mixed_full (&("table"))
          0
          ((n + 1) * i + j + 1)
          ((n + 1) * (n + 1))
          (sublist 0 ((n + 1) * i + j) mixed_table ++
            Some
              (Znth ((n + 1) * (i - 1) + (j - 1)) table_l 0 + 1)
              :: nil)
          (sublist ((n + 1) * i + j + 1)
            ((n + 1) * (n + 1)) mixed_table)).
      { dump_pre_spatial. lia. }
      rewrite <- app_assoc.
      cbn [List.app].
      rewrite <- Hmixed_len.
      rewrite <-
        (lcsn_replace_Znth_as_sublist__equal_write_and_row_exit
          None mixed_table ((n + 1) * i + j)
          (Some
            (Znth ((n + 1) * (i - 1) + (j - 1)) table_l 0 + 1))) by
        (rewrite Hmixed_len; lia).
      replace ((&("table")) + 0 * sizeof(INT)) with (&("table")) by lia.
      replace (((n + 1) * (n + 1)) - 0)
        with ((n + 1) * (n + 1)) by lia.
      rewrite IntArray.undef_seg_empty.
      replace (Zlength mixed_table - 0) with (Zlength mixed_table) by lia.
      unfold LCSNCellIndex.
      replace (i * (n + 1) + j) with ((n + 1) * i + j) by lia.
      replace ((i - 1) * (n + 1) + (j - 1))
        with ((n + 1) * (i - 1) + (j - 1)) by lia.
      cancel
        (IntArray.mixed_full (&("table")) (Zlength mixed_table)
          (replace_Znth ((n + 1) * i + j)
            (Some
              (Znth ((n + 1) * (i - 1) + (j - 1)) table_l 0 + 1))
            mixed_table)).
      cancel emp.
  - split_pures; try solve [dump_pre_spatial; lcsn_shape];
      dump_pre_spatial;
      try assumption;
      try lia;
      try nia.
Qed.

Lemma proof_of_longest_common_sequence_entail_wit_9_2 : longest_common_sequence_entail_wit_9_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: try nia.
  all: lcsn_pack.
  subst stride.
  rewrite PreH31 in *.
  set (aidx := (n + 1) * (i - 1) + j) in *.
  set (lidx := (n + 1) * i + (j - 1)) in *.
  set (cidx := (n + 1) * i + j) in *.
  set (total := (n + 1) * (n + 1)) in *.
  set (above := Znth aidx table_l 0) in *.
  set (left := Znth lidx table_l 0) in *.
  assert (Hmax : Z.max above left = above) by (apply Z.max_l; lia).
  assert (Hmixed_len : Zlength mixed_table = total).
  {
    pose proof PreH6 as Hprogress.
    unfold LCSNRowProgressFacts, LCSNLogicalTableShape in Hprogress.
    tauto.
  }
  assert (Hmemory :
    (((((sublist 0 aidx mixed_table ++ (Some above :: nil)) ++
         sublist (aidx + 1) lidx mixed_table) ++ (Some left :: nil)) ++
       (Some above :: nil)) ++ sublist (cidx + 1) total mixed_table) =
    replace_Znth cidx (Some (Z.max above left)) mixed_table).
  {
    assert (Hprefix :
      (((sublist 0 aidx mixed_table ++ (Some above :: nil)) ++
         sublist (aidx + 1) lidx mixed_table) ++ (Some left :: nil)) =
      sublist 0 cidx mixed_table).
    {
      rewrite <- PreH10, <- PreH11.
      rewrite <- (sublist_single None aidx mixed_table) by
        (rewrite Hmixed_len; unfold aidx, total; nia).
      rewrite <- (sublist_single None lidx mixed_table) by
        (rewrite Hmixed_len; unfold lidx, total; nia).
      rewrite <- (sublist_split 0 (aidx + 1) aidx mixed_table) by
        (try rewrite Hmixed_len; unfold aidx, total; nia).
      rewrite <- (sublist_split 0 lidx (aidx + 1) mixed_table) by
        (try rewrite Hmixed_len; unfold aidx, lidx, total; nia).
      rewrite <- (sublist_split 0 (lidx + 1) lidx mixed_table) by
        (try rewrite Hmixed_len; unfold lidx, total; nia).
      replace (lidx + 1) with cidx by (unfold lidx, cidx; lia).
      reflexivity.
    }
    rewrite Hprefix.
    rewrite replace_Znth_sublist__max_write by
      (rewrite Hmixed_len; unfold cidx, total; nia).
    rewrite Hmax, Hmixed_len.
    rewrite <- app_assoc.
    reflexivity.
  }
  Exists (replace_Znth cidx (Some (Z.max above left)) mixed_table)
         (replace_Znth cidx (Z.max above left) table_l).
  lcsn_public.
  split_pure_spatial.
  - try cancel (IntArray.undef_seg (&("table")) ((n+1)*(n+1)) 1002001).
    rewrite IntArray.undef_seg_empty.
    sep_apply_l_atomic (IntArray.mixed_seg_single (&("table")) aidx (Some above)).
    sep_apply_l_atomic
      (IntArray.mixed_seg_merge_to_mixed_seg (&("table")) 0 aidx (aidx + 1)
        (sublist 0 aidx mixed_table) (Some above :: nil)).
    + dump_pre_spatial. unfold aidx. nia.
    + sep_apply_l_atomic
        (IntArray.mixed_seg_merge_to_mixed_seg (&("table")) 0 (aidx + 1) lidx
          (sublist 0 aidx mixed_table ++ (Some above :: nil))
          (sublist (aidx + 1) lidx mixed_table)).
      * dump_pre_spatial. unfold aidx, lidx. nia.
      * sep_apply_l_atomic (IntArray.mixed_seg_single (&("table")) lidx (Some left)).
        sep_apply_l_atomic
          (IntArray.mixed_seg_merge_to_mixed_seg (&("table")) 0 lidx (lidx + 1)
            ((sublist 0 aidx mixed_table ++ (Some above :: nil)) ++
             sublist (aidx + 1) lidx mixed_table) (Some left :: nil)).
        -- dump_pre_spatial. unfold lidx. nia.
        -- replace (lidx + 1) with cidx by (unfold lidx, cidx; lia).
           sep_apply_l_atomic (IntArray.mixed_seg_single (&("table")) cidx (Some above)).
           sep_apply_l_atomic
             (IntArray.mixed_seg_merge_to_mixed_seg (&("table")) 0 cidx (cidx + 1)
               (((sublist 0 aidx mixed_table ++ (Some above :: nil)) ++
                 sublist (aidx + 1) lidx mixed_table) ++ (Some left :: nil))
               (Some above :: nil)).
           ++ dump_pre_spatial. unfold cidx. nia.
           ++ sep_apply_l_atomic
                (IntArray.mixed_seg_merge_to_mixed_full (&("table")) 0 (cidx + 1) total
                  ((((sublist 0 aidx mixed_table ++ (Some above :: nil)) ++
                     sublist (aidx + 1) lidx mixed_table) ++ (Some left :: nil)) ++
                   (Some above :: nil))
                  (sublist (cidx + 1) total mixed_table)).
              ** dump_pre_spatial. unfold cidx, total. nia.
              ** replace ((&("table")) + 0 * sizeof(INT)) with (&("table")) by lia.
                 replace (total - 0) with total by lia.
                 rewrite Hmemory.
                 cancel (IntArray.mixed_full (&("table")) total
                   (replace_Znth cidx (Some (Z.max above left)) mixed_table)).
                 cancel (IntArray.full x n xs).
                 cancel (IntArray.full y n ys).
                 sep_apply_l_atomic
                   (store_int_undef_store_int (&( "above")) above).
                 sep_apply_l_atomic
                   (store_int_undef_store_int (&( "left")) left).
                 cancel.
  - split_pures; try solve [dump_pre_spatial; lcsn_shape].
    all: dump_pre_spatial.
    all: try nia.
    cbv delta [cidx above left aidx lidx].
    replace ((n + 1) * i + j) with (LCSNCellIndex n i j)
      by (unfold LCSNCellIndex; nia).
    replace ((n + 1) * (i - 1) + j)
      with (LCSNCellIndex n (i - 1) j)
      by (unfold LCSNCellIndex; nia).
    replace ((n + 1) * i + (j - 1))
      with (LCSNCellIndex n i (j - 1))
      by (unfold LCSNCellIndex; nia).
    apply lcsn_row_pure; try lia.
    exact (lcsn_max_write_progress__max_write
      xs ys mixed_table table_l n i j
      ltac:(lia) ltac:(lia) PreH6 PreH12).
Qed.

Lemma proof_of_longest_common_sequence_entail_wit_9_3 : longest_common_sequence_entail_wit_9_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: try nia.
  all: lcsn_pack.
  subst stride.
  rewrite PreH31 in *.
  set (aidx := (n + 1) * (i - 1) + j) in *.
  set (lidx := (n + 1) * i + (j - 1)) in *.
  set (cidx := (n + 1) * i + j) in *.
  set (total := (n + 1) * (n + 1)) in *.
  set (above := Znth aidx table_l 0) in *.
  set (left := Znth lidx table_l 0) in *.
  assert (Hmax : Z.max above left = left) by (apply Z.max_r; lia).
  assert (Hmixed_len : Zlength mixed_table = total).
  {
    pose proof PreH6 as Hprogress.
    unfold LCSNRowProgressFacts, LCSNLogicalTableShape in Hprogress.
    tauto.
  }
  assert (Hmemory :
    (((((sublist 0 aidx mixed_table ++ (Some above :: nil)) ++
         sublist (aidx + 1) lidx mixed_table) ++ (Some left :: nil)) ++
       (Some left :: nil)) ++ sublist (cidx + 1) total mixed_table) =
    replace_Znth cidx (Some (Z.max above left)) mixed_table).
  {
    assert (Hprefix :
      (((sublist 0 aidx mixed_table ++ (Some above :: nil)) ++
         sublist (aidx + 1) lidx mixed_table) ++ (Some left :: nil)) =
      sublist 0 cidx mixed_table).
    {
      rewrite <- PreH10, <- PreH11.
      rewrite <- (sublist_single None aidx mixed_table) by
        (rewrite Hmixed_len; unfold aidx, total; nia).
      rewrite <- (sublist_single None lidx mixed_table) by
        (rewrite Hmixed_len; unfold lidx, total; nia).
      rewrite <- (sublist_split 0 (aidx + 1) aidx mixed_table) by
        (try rewrite Hmixed_len; unfold aidx, total; nia).
      rewrite <- (sublist_split 0 lidx (aidx + 1) mixed_table) by
        (try rewrite Hmixed_len; unfold aidx, lidx, total; nia).
      rewrite <- (sublist_split 0 (lidx + 1) lidx mixed_table) by
        (try rewrite Hmixed_len; unfold lidx, total; nia).
      replace (lidx + 1) with cidx by (unfold lidx, cidx; lia).
      reflexivity.
    }
    rewrite Hprefix.
    rewrite replace_Znth_sublist__max_write by
      (rewrite Hmixed_len; unfold cidx, total; nia).
    rewrite Hmax, Hmixed_len.
    rewrite <- app_assoc.
    reflexivity.
  }
  Exists (replace_Znth cidx (Some (Z.max above left)) mixed_table)
         (replace_Znth cidx (Z.max above left) table_l).
  lcsn_public.
  split_pure_spatial.
  - try cancel (IntArray.undef_seg (&("table")) ((n+1)*(n+1)) 1002001).
    rewrite IntArray.undef_seg_empty.
    sep_apply_l_atomic (IntArray.mixed_seg_single (&("table")) aidx (Some above)).
    sep_apply_l_atomic
      (IntArray.mixed_seg_merge_to_mixed_seg (&("table")) 0 aidx (aidx + 1)
        (sublist 0 aidx mixed_table) (Some above :: nil)).
    + dump_pre_spatial. unfold aidx. nia.
    + sep_apply_l_atomic
        (IntArray.mixed_seg_merge_to_mixed_seg (&("table")) 0 (aidx + 1) lidx
          (sublist 0 aidx mixed_table ++ (Some above :: nil))
          (sublist (aidx + 1) lidx mixed_table)).
      * dump_pre_spatial. unfold aidx, lidx. nia.
      * sep_apply_l_atomic (IntArray.mixed_seg_single (&("table")) lidx (Some left)).
        sep_apply_l_atomic
          (IntArray.mixed_seg_merge_to_mixed_seg (&("table")) 0 lidx (lidx + 1)
            ((sublist 0 aidx mixed_table ++ (Some above :: nil)) ++
             sublist (aidx + 1) lidx mixed_table) (Some left :: nil)).
        -- dump_pre_spatial. unfold lidx. nia.
        -- replace (lidx + 1) with cidx by (unfold lidx, cidx; lia).
           sep_apply_l_atomic (IntArray.mixed_seg_single (&("table")) cidx (Some left)).
           sep_apply_l_atomic
             (IntArray.mixed_seg_merge_to_mixed_seg (&("table")) 0 cidx (cidx + 1)
               (((sublist 0 aidx mixed_table ++ (Some above :: nil)) ++
                 sublist (aidx + 1) lidx mixed_table) ++ (Some left :: nil))
               (Some left :: nil)).
           ++ dump_pre_spatial. unfold cidx. nia.
           ++ sep_apply_l_atomic
                (IntArray.mixed_seg_merge_to_mixed_full (&("table")) 0 (cidx + 1) total
                  ((((sublist 0 aidx mixed_table ++ (Some above :: nil)) ++
                     sublist (aidx + 1) lidx mixed_table) ++ (Some left :: nil)) ++
                   (Some left :: nil))
                  (sublist (cidx + 1) total mixed_table)).
              ** dump_pre_spatial. unfold cidx, total. nia.
              ** replace ((&("table")) + 0 * sizeof(INT)) with (&("table")) by lia.
                 replace (total - 0) with total by lia.
                 rewrite Hmemory.
                 cancel (IntArray.mixed_full (&("table")) total
                   (replace_Znth cidx (Some (Z.max above left)) mixed_table)).
                 cancel (IntArray.full x n xs).
                 cancel (IntArray.full y n ys).
                 sep_apply_l_atomic
                   (store_int_undef_store_int (&( "above")) above).
                 sep_apply_l_atomic
                   (store_int_undef_store_int (&( "left")) left).
                 cancel.
  - split_pures; try solve [dump_pre_spatial; lcsn_shape].
    all: dump_pre_spatial.
    all: try nia.
    cbv delta [cidx above left aidx lidx].
    replace ((n + 1) * i + j) with (LCSNCellIndex n i j)
      by (unfold LCSNCellIndex; nia).
    replace ((n + 1) * (i - 1) + j)
      with (LCSNCellIndex n (i - 1) j)
      by (unfold LCSNCellIndex; nia).
    replace ((n + 1) * i + (j - 1))
      with (LCSNCellIndex n i (j - 1))
      by (unfold LCSNCellIndex; nia).
    apply lcsn_row_pure; try lia.
    exact (lcsn_max_write_progress__max_write
      xs ys mixed_table table_l n i j
      ltac:(lia) ltac:(lia) PreH6 PreH12).
Qed.

Lemma proof_of_longest_common_sequence_entail_wit_10 : longest_common_sequence_entail_wit_10.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: try nia.
  Exists mixed_table table_l.
  LLM_pre_process ltac:(lia || int_auto).
  all: try nia.
Qed.

Lemma proof_of_longest_common_sequence_entail_wit_11 : longest_common_sequence_entail_wit_11.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: try nia.
  all: lcsn_pack.
  assert (Hrows :
    LCSNRowsProgressFacts xs ys mixed_table table_l n (i + 1)).
  {
    eapply lcsn_row_finish_progress__equal_write_and_row_exit;
      try eassumption; lia.
  }
  Exists mixed_table table_l.
  lcsn_public.
  split_pure_spatial.
  - try cancel (IntArray.undef_seg (&("table")) ((n+1)*(n+1)) 1002001).
    sep_apply store_int_undef_store_int.
    cancel ((( &( "j" ) )) # Int |->_).
    cancel (IntArray.full x n xs).
    cancel (IntArray.full y n ys).
    cancel (IntArray.mixed_full (&("table"))
      ((n + 1) * (n + 1)) mixed_table).
  - split_pures; try solve [dump_pre_spatial; lcsn_shape];
      dump_pre_spatial;
      try assumption;
      try lia;
      try nia.
Qed.

Lemma proof_of_longest_common_sequence_entail_wit_12 : longest_common_sequence_entail_wit_12.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: try nia.
  all: lcsn_pack.
  assert (Hi : i = n + 1) by lia.
  subst i.
  pose proof
    (lcsn_completed_rows_result__finalize_and_return_index
      xs ys mixed_table table_l n PreH3 PreH11) as Hresult.
  pose proof
    (lcsn_initialized_mixed_full_to_full__finalize_and_return_index
      xs ys mixed_table table_l n PreH3 PreH11) as Hmixed.
  rewrite Hmixed in PreH11 |- *.
  Exists (map (@Some Z) table_l) table_l.
  lcsn_public.
  split_pure_spatial.
  - try cancel (IntArray.undef_seg (&("table")) ((n+1)*(n+1)) 1002001).
    sep_apply_l_atomic
      (IntArray.mixed_full_to_full (&("table"))
        ((n + 1) * (n + 1)) table_l).
    cancel.
    sep_apply_l_atomic
      (store_int_undef_store_int (&( "i" )) (n + 1)).
    cancel ((( &( "i" ) )) # Int |->_).
  - split_pures; try solve [dump_pre_spatial; lcsn_shape]; dump_pre_spatial; auto.
    exact (proj2 Hresult).
  all: try nia.
Qed.

Lemma proof_of_longest_common_sequence_entail_wit_13_split_goal_spatial :
  longest_common_sequence_entail_wit_13_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply (scratch_full_tail_undef (&("table"))
    ((n + 1) * (n + 1)) 1002001 table_l ltac:(nia)).
  cancel.
Qed.

Lemma proof_of_longest_common_sequence_entail_wit_13_split_goal_1 :
  longest_common_sequence_entail_wit_13_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  apply lcsn_table_length_result; try lia; split; assumption.
Qed.

Lemma proof_of_longest_common_sequence_entail_wit_13 :
  longest_common_sequence_entail_wit_13.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_longest_common_sequence_entail_wit_13_split_goal_spatial.
  - Goal_apply proof_of_longest_common_sequence_entail_wit_13_split_goal_1.
Qed.

Lemma proof_of_longest_common_sequence_which_implies_wit_1 : longest_common_sequence_which_implies_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_longest_common_sequence_which_implies_wit_1_split_goal_spatial.
  - Goal_apply proof_of_longest_common_sequence_which_implies_wit_1_split_goal_1.
  - Goal_apply proof_of_longest_common_sequence_which_implies_wit_1_split_goal_2.
  - Goal_apply proof_of_longest_common_sequence_which_implies_wit_1_split_goal_3.
  - Goal_apply proof_of_longest_common_sequence_which_implies_wit_1_split_goal_4.
Qed.

Lemma proof_of_longest_common_sequence_which_implies_wit_2 : longest_common_sequence_which_implies_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_longest_common_sequence_which_implies_wit_2_split_goal_spatial.
  - Goal_apply proof_of_longest_common_sequence_which_implies_wit_2_split_goal_1.
  - Goal_apply proof_of_longest_common_sequence_which_implies_wit_2_split_goal_2.
  - Goal_apply proof_of_longest_common_sequence_which_implies_wit_2_split_goal_3.
Qed.
