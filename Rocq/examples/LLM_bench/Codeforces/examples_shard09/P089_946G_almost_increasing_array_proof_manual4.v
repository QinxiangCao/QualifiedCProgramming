From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Import P089_946G_almost_increasing_array_goal.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Import P089_946G_almost_increasing_array_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_lib.
Local Open Scope sac.



Lemma proof_of_solver_entail_wit_12_16 : solver_entail_wit_12_16.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (dp_body_master__dp_body_branches_k2 values vals_l c_l dp0_l
     (replace_Znth i (0 + 1) dp0_l) m0 m1 mX
     i n nvals retval retval_2 retval_6 retval_3 retval_4 retval_5
     (0 + 1) (0 + 1) best0 best1 best0_prefix (best0) (0 + 1)
     PreH38 PreH40 PreH43 PreH50 PreH47 PreH49 PreH53
     PreH34 ltac:(lia) PreH31 ltac:(lia) PreH5 ltac:(lia)
     PreH28 PreH23 PreH19 ltac:(lia) PreH62 PreH63 PreH64 PreH65 PreH66
     PreH67 PreH68 PreH69
     ltac:(intros r Hr; specialize (PreH61 r Hr); lia)
     ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) eq_refl ltac:(lia)
     ltac:(lia) ltac:(lia)) as HM.
  Exists c_l
    vals_l
    (replace_Znth i (0 + 1) dp0_l)
    bit_l1
    bit_l1_2
    bit_l1_3
    (MaxBitInsert m0 retval (0 + 1))
    (MaxBitInsert m1 retval_2 (0 + 1))
    (MaxBitInsert mX retval_6 (Znth (i - 1) (replace_Znth i (0 + 1) dp0_l) 0)).
  split_pure_spatial.
  - repeat cancel.
  - split_pures; try (dump_pre_spatial; first [tauto | lia]).
    dump_pre_spatial. intros k3 Hk3.
    pose proof (PreH3 k3 Hk3). pose proof (PreH10 k3 Hk3). pose proof (PreH14 k3 Hk3).
    lia.
Qed.

Lemma proof_of_solver_entail_wit_12_17 : solver_entail_wit_12_17.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (dp_body_master__dp_body_branches_k2 values vals_l c_l dp0_l
     (replace_Znth i (retval_3 + 1) dp0_l) m0 m1 mX
     i n nvals retval retval_2 retval_6 retval_3 retval_4 retval_5
     (retval_3 + 1) (retval_5 + 1) best0 best1 best0_prefix (retval_3 + 1) (best1)
     PreH38 PreH40 PreH43 PreH50 PreH47 PreH49 PreH53
     PreH34 ltac:(lia) PreH31 ltac:(lia) PreH5 ltac:(lia)
     PreH28 PreH23 PreH19 ltac:(lia) PreH62 PreH63 PreH64 PreH65 PreH66
     PreH67 PreH68 PreH69
     ltac:(intros r Hr; specialize (PreH61 r Hr); lia)
     ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) eq_refl ltac:(lia)
     ltac:(lia) ltac:(lia)) as HM.
  Exists c_l
    vals_l
    (replace_Znth i (retval_3 + 1) dp0_l)
    bit_l1
    bit_l1_2
    bit_l1_3
    (MaxBitInsert m0 retval (retval_3 + 1))
    (MaxBitInsert m1 retval_2 (retval_5 + 1))
    (MaxBitInsert mX retval_6 (Znth (i - 1) (replace_Znth i (retval_3 + 1) dp0_l) 0)).
  split_pure_spatial.
  - repeat cancel.
  - split_pures; try (dump_pre_spatial; first [tauto | lia]).
    dump_pre_spatial. intros k3 Hk3.
    pose proof (PreH3 k3 Hk3). pose proof (PreH10 k3 Hk3). pose proof (PreH14 k3 Hk3).
    lia.
Qed.

Lemma proof_of_solver_entail_wit_12_18 : solver_entail_wit_12_18.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (dp_body_master__dp_body_branches_k2 values vals_l c_l dp0_l
     (replace_Znth i (0 + 1) dp0_l) m0 m1 mX
     i n nvals retval retval_2 retval_6 retval_3 retval_4 retval_5
     (0 + 1) (retval_5 + 1) best0 best1 best0_prefix (0 + 1) (best1)
     PreH38 PreH40 PreH43 PreH50 PreH47 PreH49 PreH53
     PreH34 ltac:(lia) PreH31 ltac:(lia) PreH5 ltac:(lia)
     PreH28 PreH23 PreH19 ltac:(lia) PreH62 PreH63 PreH64 PreH65 PreH66
     PreH67 PreH68 PreH69
     ltac:(intros r Hr; specialize (PreH61 r Hr); lia)
     ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) eq_refl ltac:(lia)
     ltac:(lia) ltac:(lia)) as HM.
  Exists c_l
    vals_l
    (replace_Znth i (0 + 1) dp0_l)
    bit_l1
    bit_l1_2
    bit_l1_3
    (MaxBitInsert m0 retval (0 + 1))
    (MaxBitInsert m1 retval_2 (retval_5 + 1))
    (MaxBitInsert mX retval_6 (Znth (i - 1) (replace_Znth i (0 + 1) dp0_l) 0)).
  split_pure_spatial.
  - repeat cancel.
  - split_pures; try (dump_pre_spatial; first [tauto | lia]).
    dump_pre_spatial. intros k3 Hk3.
    pose proof (PreH3 k3 Hk3). pose proof (PreH10 k3 Hk3). pose proof (PreH14 k3 Hk3).
    lia.
Qed.

Lemma proof_of_solver_entail_wit_12_19 : solver_entail_wit_12_19.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (dp_body_master__dp_body_branches_k2 values vals_l c_l dp0_l
     (replace_Znth i (retval_3 + 1) dp0_l) m0 m1 mX
     i n nvals retval retval_2 retval_6 retval_3 retval_4 retval_5
     (retval_3 + 1) (retval_5 + 1) best0 best1 best0_prefix (retval_3 + 1) (best1)
     PreH38 PreH40 PreH43 PreH50 PreH47 PreH49 PreH53
     PreH34 ltac:(lia) PreH31 ltac:(lia) PreH5 ltac:(lia)
     PreH28 PreH23 PreH19 ltac:(lia) PreH62 PreH63 PreH64 PreH65 PreH66
     PreH67 PreH68 PreH69
     ltac:(intros r Hr; specialize (PreH61 r Hr); lia)
     ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) eq_refl ltac:(lia)
     ltac:(lia) ltac:(lia)) as HM.
  Exists c_l
    vals_l
    (replace_Znth i (retval_3 + 1) dp0_l)
    bit_l1
    bit_l1_2
    bit_l1_3
    (MaxBitInsert m0 retval (retval_3 + 1))
    (MaxBitInsert m1 retval_2 (retval_5 + 1))
    (MaxBitInsert mX retval_6 (Znth (i - 1) (replace_Znth i (retval_3 + 1) dp0_l) 0)).
  split_pure_spatial.
  - repeat cancel.
  - split_pures; try (dump_pre_spatial; first [tauto | lia]).
    dump_pre_spatial. intros k3 Hk3.
    pose proof (PreH3 k3 Hk3). pose proof (PreH10 k3 Hk3). pose proof (PreH14 k3 Hk3).
    lia.
Qed.

Lemma proof_of_solver_entail_wit_12_20 : solver_entail_wit_12_20.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (dp_body_master__dp_body_branches_k2 values vals_l c_l dp0_l
     (replace_Znth i (0 + 1) dp0_l) m0 m1 mX
     i n nvals retval retval_2 retval_6 retval_3 retval_4 retval_5
     (0 + 1) (retval_5 + 1) best0 best1 best0_prefix (0 + 1) (best1)
     PreH38 PreH40 PreH43 PreH50 PreH47 PreH49 PreH53
     PreH34 ltac:(lia) PreH31 ltac:(lia) PreH5 ltac:(lia)
     PreH28 PreH23 PreH19 ltac:(lia) PreH62 PreH63 PreH64 PreH65 PreH66
     PreH67 PreH68 PreH69
     ltac:(intros r Hr; specialize (PreH61 r Hr); lia)
     ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) eq_refl ltac:(lia)
     ltac:(lia) ltac:(lia)) as HM.
  Exists c_l
    vals_l
    (replace_Znth i (0 + 1) dp0_l)
    bit_l1
    bit_l1_2
    bit_l1_3
    (MaxBitInsert m0 retval (0 + 1))
    (MaxBitInsert m1 retval_2 (retval_5 + 1))
    (MaxBitInsert mX retval_6 (Znth (i - 1) (replace_Znth i (0 + 1) dp0_l) 0)).
  split_pure_spatial.
  - repeat cancel.
  - split_pures; try (dump_pre_spatial; first [tauto | lia]).
    dump_pre_spatial. intros k3 Hk3.
    pose proof (PreH3 k3 Hk3). pose proof (PreH10 k3 Hk3). pose proof (PreH14 k3 Hk3).
    lia.
Qed.

Lemma proof_of_solver_entail_wit_12_21 : solver_entail_wit_12_21.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (dp_body_master__dp_body_branches_k2 values vals_l c_l dp0_l
     (replace_Znth i (retval_3 + 1) dp0_l) m0 m1 mX
     i n nvals retval retval_2 retval_6 retval_3 retval_4 retval_5
     (retval_3 + 1) (retval_4 + 1) best0 best1 best0_prefix (retval_3 + 1) (best1)
     PreH38 PreH40 PreH43 PreH50 PreH47 PreH49 PreH53
     PreH34 ltac:(lia) PreH31 ltac:(lia) PreH5 ltac:(lia)
     PreH28 PreH23 PreH19 ltac:(lia) PreH62 PreH63 PreH64 PreH65 PreH66
     PreH67 PreH68 PreH69
     ltac:(intros r Hr; specialize (PreH61 r Hr); lia)
     ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) eq_refl ltac:(lia)
     ltac:(lia) ltac:(lia)) as HM.
  Exists c_l
    vals_l
    (replace_Znth i (retval_3 + 1) dp0_l)
    bit_l1
    bit_l1_2
    bit_l1_3
    (MaxBitInsert m0 retval (retval_3 + 1))
    (MaxBitInsert m1 retval_2 (retval_4 + 1))
    (MaxBitInsert mX retval_6 (Znth (i - 1) (replace_Znth i (retval_3 + 1) dp0_l) 0)).
  split_pure_spatial.
  - repeat cancel.
  - split_pures; try (dump_pre_spatial; first [tauto | lia]).
    dump_pre_spatial. intros k3 Hk3.
    pose proof (PreH3 k3 Hk3). pose proof (PreH10 k3 Hk3). pose proof (PreH14 k3 Hk3).
    lia.
Qed.

Lemma proof_of_solver_entail_wit_12_22 : solver_entail_wit_12_22.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (dp_body_master__dp_body_branches_k2 values vals_l c_l dp0_l
     (replace_Znth i (0 + 1) dp0_l) m0 m1 mX
     i n nvals retval retval_2 retval_6 retval_3 retval_4 retval_5
     (0 + 1) (retval_4 + 1) best0 best1 best0_prefix (0 + 1) (best1)
     PreH38 PreH40 PreH43 PreH50 PreH47 PreH49 PreH53
     PreH34 ltac:(lia) PreH31 ltac:(lia) PreH5 ltac:(lia)
     PreH28 PreH23 PreH19 ltac:(lia) PreH62 PreH63 PreH64 PreH65 PreH66
     PreH67 PreH68 PreH69
     ltac:(intros r Hr; specialize (PreH61 r Hr); lia)
     ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) eq_refl ltac:(lia)
     ltac:(lia) ltac:(lia)) as HM.
  Exists c_l
    vals_l
    (replace_Znth i (0 + 1) dp0_l)
    bit_l1
    bit_l1_2
    bit_l1_3
    (MaxBitInsert m0 retval (0 + 1))
    (MaxBitInsert m1 retval_2 (retval_4 + 1))
    (MaxBitInsert mX retval_6 (Znth (i - 1) (replace_Znth i (0 + 1) dp0_l) 0)).
  split_pure_spatial.
  - repeat cancel.
  - split_pures; try (dump_pre_spatial; first [tauto | lia]).
    dump_pre_spatial. intros k3 Hk3.
    pose proof (PreH3 k3 Hk3). pose proof (PreH10 k3 Hk3). pose proof (PreH14 k3 Hk3).
    lia.
Qed.

Lemma proof_of_solver_entail_wit_12_23 : solver_entail_wit_12_23.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (dp_body_master__dp_body_branches_k2 values vals_l c_l dp0_l
     (replace_Znth i (retval_3 + 1) dp0_l) m0 m1 mX
     i n nvals retval retval_2 retval_6 retval_3 retval_4 retval_5
     (retval_3 + 1) (0 + 1) best0 best1 best0_prefix (retval_3 + 1) (best1)
     PreH38 PreH40 PreH43 PreH50 PreH47 PreH49 PreH53
     PreH34 ltac:(lia) PreH31 ltac:(lia) PreH5 ltac:(lia)
     PreH28 PreH23 PreH19 ltac:(lia) PreH62 PreH63 PreH64 PreH65 PreH66
     PreH67 PreH68 PreH69
     ltac:(intros r Hr; specialize (PreH61 r Hr); lia)
     ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) eq_refl ltac:(lia)
     ltac:(lia) ltac:(lia)) as HM.
  Exists c_l
    vals_l
    (replace_Znth i (retval_3 + 1) dp0_l)
    bit_l1
    bit_l1_2
    bit_l1_3
    (MaxBitInsert m0 retval (retval_3 + 1))
    (MaxBitInsert m1 retval_2 (0 + 1))
    (MaxBitInsert mX retval_6 (Znth (i - 1) (replace_Znth i (retval_3 + 1) dp0_l) 0)).
  split_pure_spatial.
  - repeat cancel.
  - split_pures; try (dump_pre_spatial; first [tauto | lia]).
    dump_pre_spatial. intros k3 Hk3.
    pose proof (PreH3 k3 Hk3). pose proof (PreH10 k3 Hk3). pose proof (PreH14 k3 Hk3).
    lia.
Qed.

Lemma proof_of_solver_entail_wit_12_24 : solver_entail_wit_12_24.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (dp_body_master__dp_body_branches_k2 values vals_l c_l dp0_l
     (replace_Znth i (0 + 1) dp0_l) m0 m1 mX
     i n nvals retval retval_2 retval_6 retval_3 retval_4 retval_5
     (0 + 1) (0 + 1) best0 best1 best0_prefix (0 + 1) (best1)
     PreH38 PreH40 PreH43 PreH50 PreH47 PreH49 PreH53
     PreH34 ltac:(lia) PreH31 ltac:(lia) PreH5 ltac:(lia)
     PreH28 PreH23 PreH19 ltac:(lia) PreH62 PreH63 PreH64 PreH65 PreH66
     PreH67 PreH68 PreH69
     ltac:(intros r Hr; specialize (PreH61 r Hr); lia)
     ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) eq_refl ltac:(lia)
     ltac:(lia) ltac:(lia)) as HM.
  Exists c_l
    vals_l
    (replace_Znth i (0 + 1) dp0_l)
    bit_l1
    bit_l1_2
    bit_l1_3
    (MaxBitInsert m0 retval (0 + 1))
    (MaxBitInsert m1 retval_2 (0 + 1))
    (MaxBitInsert mX retval_6 (Znth (i - 1) (replace_Znth i (0 + 1) dp0_l) 0)).
  split_pure_spatial.
  - repeat cancel.
  - split_pures; try (dump_pre_spatial; first [tauto | lia]).
    dump_pre_spatial. intros k3 Hk3.
    pose proof (PreH3 k3 Hk3). pose proof (PreH10 k3 Hk3). pose proof (PreH14 k3 Hk3).
    lia.
Qed.

Lemma proof_of_solver_entail_wit_12_25 : solver_entail_wit_12_25.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct (dp_core__dp_body_branches_k3 values vals_l c_l dp0_l
              m0 m1 mX (replace_Znth i (retval_3 + 1) dp0_l)
              n nvals i retval retval_2 retval_6 (retval_3 + 1) (retval_5 + 1)
              ltac:(lia) ltac:(lia) PreH40 PreH47 PreH49 PreH50 PreH53
              PreH34 ltac:(lia) PreH31 ltac:(lia) PreH5 ltac:(lia)
              PreH62 PreH64 PreH65 PreH66
              ltac:(rewrite <- PreH28; lia)
              ltac:(rewrite <- PreH23, <- PreH19; lia)
              eq_refl)
    as [Hbest0 [Hbest1 [Hd0r [Hd1r [Hdiff [Hsame
       [Hlen' [Hdp' [Hm0' [Hm1' HmX']]]]]]]]]].
  assert (Hl0 : Zlength m0 = nvals + 1) by (apply (proj1 PreH64)).
  assert (Hl1 : Zlength m1 = nvals + 1) by (apply (proj1 PreH65)).
  assert (HlX : Zlength mX = nvals + 1) by (apply (proj1 PreH66)).
  assert (HX : Znth (i - 1) (replace_Znth i (retval_3 + 1) dp0_l) 0
               = Znth (i - 1) dp0_l 0) by (apply Hdiff; lia).
  pose proof (PreH63 (i - 1) ltac:(lia)) as HdpX.
  Exists c_l
    vals_l
    (replace_Znth i (retval_3 + 1) dp0_l)
    bit_l1
    bit_l1_2
    bit_l1_3
    (MaxBitInsert m0 retval (retval_3 + 1))
    (MaxBitInsert m1 retval_2 (retval_5 + 1))
    (MaxBitInsert mX retval_6
            (Znth (i - 1) (replace_Znth i (retval_3 + 1) dp0_l) 0)).
  split_pure_spatial.
  - do 12 (try cancel).
  - split_pures; dump_pre_spatial.
    all: try (exact PreH38 || exact PreH39 || exact PreH40 || exact PreH41
              || exact PreH42 || exact PreH43 || exact PreH44 || exact PreH47
              || exact PreH48 || exact PreH50 || exact PreH51 || exact PreH52
              || exact PreH53 || exact PreH70 || exact PreH71 || exact PreH72
              || exact PreH73 || lia
              || exact PreH15 || exact PreH11 || exact PreH4
              || exact Hdp' || exact Hm0' || exact Hm1').
    + intros k3 Hk3.
      pose proof (PreH14 k3 ltac:(lia)). pose proof (PreH10 k3 ltac:(lia)).
      pose proof (PreH3 k3 ltac:(lia)). repeat split; lia.
    + intros r Hr. rewrite HX. repeat split;
        [ apply (maxbitinsert_bound__dp_body_branches_k3 m0 retval
                   (retval_3 + 1) r (-1000000000) n)
        | apply (maxbitinsert_bound__dp_body_branches_k3 m0 retval
                   (retval_3 + 1) r (-1000000000) n)
        | apply (maxbitinsert_bound__dp_body_branches_k3 m1 retval_2
                   (retval_5 + 1) r (-1000000000) n)
        | apply (maxbitinsert_bound__dp_body_branches_k3 m1 retval_2
                   (retval_5 + 1) r (-1000000000) n)
        | apply (maxbitinsert_bound__dp_body_branches_k3 mX retval_6
                   (Znth (i - 1) dp0_l 0) r (-1000000000) n)
        | apply (maxbitinsert_bound__dp_body_branches_k3 mX retval_6
                   (Znth (i - 1) dp0_l 0) r (-1000000000) n) ];
        try lia;
        try (intros q Hq; pose proof (PreH61 q ltac:(lia)); lia).
    + intros k4 Hk4. destruct (Z.eq_dec k4 i) as [Heq | Hne].
      * subst k4. rewrite Hsame. lia.
      * rewrite (Hdiff k4 ltac:(lia) Hne). apply PreH63; lia.
    + replace (i + 1 - 1) with i by lia. rewrite HX. exact HmX'.
    + apply (clamped_keep__dp_body_branches_k3 dp0_l
               (replace_Znth i (retval_3 + 1) dp0_l) i best0 (retval_3 + 1));
        try lia; auto.
      intros j Hj. apply Hdiff; lia.
    + apply (clamped_best1_keep__dp_body_branches_k3 values i best1 (retval_5 + 1));
        try lia; auto.
    + replace (i + 1 - 1) with (i - 1 + 1) by lia.
      apply (clamped_update__dp_body_branches_k3 dp0_l
               (replace_Znth i (retval_3 + 1) dp0_l) (i - 1) best0_prefix
               (Znth (i - 1) (replace_Znth i (retval_3 + 1) dp0_l) 0));
        try lia; auto.
      intros j Hj. apply Hdiff; lia.
Qed.

Lemma proof_of_solver_entail_wit_12_26 : solver_entail_wit_12_26.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct (dp_core__dp_body_branches_k3 values vals_l c_l dp0_l
              m0 m1 mX (replace_Znth i (0 + 1) dp0_l)
              n nvals i retval retval_2 retval_6 (0 + 1) (retval_5 + 1)
              ltac:(lia) ltac:(lia) PreH40 PreH47 PreH49 PreH50 PreH53
              PreH34 ltac:(lia) PreH31 ltac:(lia) PreH5 ltac:(lia)
              PreH62 PreH64 PreH65 PreH66
              ltac:(rewrite <- PreH28; lia)
              ltac:(rewrite <- PreH23, <- PreH19; lia)
              eq_refl)
    as [Hbest0 [Hbest1 [Hd0r [Hd1r [Hdiff [Hsame
       [Hlen' [Hdp' [Hm0' [Hm1' HmX']]]]]]]]]].
  assert (Hl0 : Zlength m0 = nvals + 1) by (apply (proj1 PreH64)).
  assert (Hl1 : Zlength m1 = nvals + 1) by (apply (proj1 PreH65)).
  assert (HlX : Zlength mX = nvals + 1) by (apply (proj1 PreH66)).
  assert (HX : Znth (i - 1) (replace_Znth i (0 + 1) dp0_l) 0
               = Znth (i - 1) dp0_l 0) by (apply Hdiff; lia).
  pose proof (PreH63 (i - 1) ltac:(lia)) as HdpX.
  Exists c_l
    vals_l
    (replace_Znth i (0 + 1) dp0_l)
    bit_l1
    bit_l1_2
    bit_l1_3
    (MaxBitInsert m0 retval (0 + 1))
    (MaxBitInsert m1 retval_2 (retval_5 + 1))
    (MaxBitInsert mX retval_6
            (Znth (i - 1) (replace_Znth i (0 + 1) dp0_l) 0)).
  split_pure_spatial.
  - do 12 (try cancel).
  - split_pures; dump_pre_spatial.
    all: try (exact PreH38 || exact PreH39 || exact PreH40 || exact PreH41
              || exact PreH42 || exact PreH43 || exact PreH44 || exact PreH47
              || exact PreH48 || exact PreH50 || exact PreH51 || exact PreH52
              || exact PreH53 || exact PreH70 || exact PreH71 || exact PreH72
              || exact PreH73 || lia
              || exact PreH15 || exact PreH11 || exact PreH4
              || exact Hdp' || exact Hm0' || exact Hm1').
    + intros k3 Hk3.
      pose proof (PreH14 k3 ltac:(lia)). pose proof (PreH10 k3 ltac:(lia)).
      pose proof (PreH3 k3 ltac:(lia)). repeat split; lia.
    + intros r Hr. rewrite HX. repeat split;
        [ apply (maxbitinsert_bound__dp_body_branches_k3 m0 retval
                   (0 + 1) r (-1000000000) n)
        | apply (maxbitinsert_bound__dp_body_branches_k3 m0 retval
                   (0 + 1) r (-1000000000) n)
        | apply (maxbitinsert_bound__dp_body_branches_k3 m1 retval_2
                   (retval_5 + 1) r (-1000000000) n)
        | apply (maxbitinsert_bound__dp_body_branches_k3 m1 retval_2
                   (retval_5 + 1) r (-1000000000) n)
        | apply (maxbitinsert_bound__dp_body_branches_k3 mX retval_6
                   (Znth (i - 1) dp0_l 0) r (-1000000000) n)
        | apply (maxbitinsert_bound__dp_body_branches_k3 mX retval_6
                   (Znth (i - 1) dp0_l 0) r (-1000000000) n) ];
        try lia;
        try (intros q Hq; pose proof (PreH61 q ltac:(lia)); lia).
    + intros k4 Hk4. destruct (Z.eq_dec k4 i) as [Heq | Hne].
      * subst k4. rewrite Hsame. lia.
      * rewrite (Hdiff k4 ltac:(lia) Hne). apply PreH63; lia.
    + replace (i + 1 - 1) with i by lia. rewrite HX. exact HmX'.
    + apply (clamped_keep__dp_body_branches_k3 dp0_l
               (replace_Znth i (0 + 1) dp0_l) i best0 (0 + 1));
        try lia; auto.
      intros j Hj. apply Hdiff; lia.
    + apply (clamped_best1_keep__dp_body_branches_k3 values i best1 (retval_5 + 1));
        try lia; auto.
    + replace (i + 1 - 1) with (i - 1 + 1) by lia.
      apply (clamped_update__dp_body_branches_k3 dp0_l
               (replace_Znth i (0 + 1) dp0_l) (i - 1) best0_prefix
               (Znth (i - 1) (replace_Znth i (0 + 1) dp0_l) 0));
        try lia; auto.
      intros j Hj. apply Hdiff; lia.
Qed.

Lemma proof_of_solver_entail_wit_12_27 : solver_entail_wit_12_27.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct (dp_core__dp_body_branches_k3 values vals_l c_l dp0_l
              m0 m1 mX (replace_Znth i (retval_3 + 1) dp0_l)
              n nvals i retval retval_2 retval_6 (retval_3 + 1) (retval_5 + 1)
              ltac:(lia) ltac:(lia) PreH40 PreH47 PreH49 PreH50 PreH53
              PreH34 ltac:(lia) PreH31 ltac:(lia) PreH5 ltac:(lia)
              PreH62 PreH64 PreH65 PreH66
              ltac:(rewrite <- PreH28; lia)
              ltac:(rewrite <- PreH23, <- PreH19; lia)
              eq_refl)
    as [Hbest0 [Hbest1 [Hd0r [Hd1r [Hdiff [Hsame
       [Hlen' [Hdp' [Hm0' [Hm1' HmX']]]]]]]]]].
  assert (Hl0 : Zlength m0 = nvals + 1) by (apply (proj1 PreH64)).
  assert (Hl1 : Zlength m1 = nvals + 1) by (apply (proj1 PreH65)).
  assert (HlX : Zlength mX = nvals + 1) by (apply (proj1 PreH66)).
  assert (HX : Znth (i - 1) (replace_Znth i (retval_3 + 1) dp0_l) 0
               = Znth (i - 1) dp0_l 0) by (apply Hdiff; lia).
  pose proof (PreH63 (i - 1) ltac:(lia)) as HdpX.
  Exists c_l
    vals_l
    (replace_Znth i (retval_3 + 1) dp0_l)
    bit_l1
    bit_l1_2
    bit_l1_3
    (MaxBitInsert m0 retval (retval_3 + 1))
    (MaxBitInsert m1 retval_2 (retval_5 + 1))
    (MaxBitInsert mX retval_6
            (Znth (i - 1) (replace_Znth i (retval_3 + 1) dp0_l) 0)).
  split_pure_spatial.
  - do 12 (try cancel).
  - split_pures; dump_pre_spatial.
    all: try (exact PreH38 || exact PreH39 || exact PreH40 || exact PreH41
              || exact PreH42 || exact PreH43 || exact PreH44 || exact PreH47
              || exact PreH48 || exact PreH50 || exact PreH51 || exact PreH52
              || exact PreH53 || exact PreH70 || exact PreH71 || exact PreH72
              || exact PreH73 || lia
              || exact PreH15 || exact PreH11 || exact PreH4
              || exact Hdp' || exact Hm0' || exact Hm1').
    + intros k3 Hk3.
      pose proof (PreH14 k3 ltac:(lia)). pose proof (PreH10 k3 ltac:(lia)).
      pose proof (PreH3 k3 ltac:(lia)). repeat split; lia.
    + intros r Hr. rewrite HX. repeat split;
        [ apply (maxbitinsert_bound__dp_body_branches_k3 m0 retval
                   (retval_3 + 1) r (-1000000000) n)
        | apply (maxbitinsert_bound__dp_body_branches_k3 m0 retval
                   (retval_3 + 1) r (-1000000000) n)
        | apply (maxbitinsert_bound__dp_body_branches_k3 m1 retval_2
                   (retval_5 + 1) r (-1000000000) n)
        | apply (maxbitinsert_bound__dp_body_branches_k3 m1 retval_2
                   (retval_5 + 1) r (-1000000000) n)
        | apply (maxbitinsert_bound__dp_body_branches_k3 mX retval_6
                   (Znth (i - 1) dp0_l 0) r (-1000000000) n)
        | apply (maxbitinsert_bound__dp_body_branches_k3 mX retval_6
                   (Znth (i - 1) dp0_l 0) r (-1000000000) n) ];
        try lia;
        try (intros q Hq; pose proof (PreH61 q ltac:(lia)); lia).
    + intros k4 Hk4. destruct (Z.eq_dec k4 i) as [Heq | Hne].
      * subst k4. rewrite Hsame. lia.
      * rewrite (Hdiff k4 ltac:(lia) Hne). apply PreH63; lia.
    + replace (i + 1 - 1) with i by lia. rewrite HX. exact HmX'.
    + apply (clamped_keep__dp_body_branches_k3 dp0_l
               (replace_Znth i (retval_3 + 1) dp0_l) i best0 (retval_3 + 1));
        try lia; auto.
      intros j Hj. apply Hdiff; lia.
    + apply (clamped_best1_keep__dp_body_branches_k3 values i best1 (retval_5 + 1));
        try lia; auto.
    + replace (i + 1 - 1) with (i - 1 + 1) by lia.
      apply (clamped_update__dp_body_branches_k3 dp0_l
               (replace_Znth i (retval_3 + 1) dp0_l) (i - 1) best0_prefix
               (Znth (i - 1) (replace_Znth i (retval_3 + 1) dp0_l) 0));
        try lia; auto.
      intros j Hj. apply Hdiff; lia.
Qed.

Lemma proof_of_solver_entail_wit_12_28 : solver_entail_wit_12_28.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct (dp_core__dp_body_branches_k3 values vals_l c_l dp0_l
              m0 m1 mX (replace_Znth i (0 + 1) dp0_l)
              n nvals i retval retval_2 retval_6 (0 + 1) (retval_5 + 1)
              ltac:(lia) ltac:(lia) PreH40 PreH47 PreH49 PreH50 PreH53
              PreH34 ltac:(lia) PreH31 ltac:(lia) PreH5 ltac:(lia)
              PreH62 PreH64 PreH65 PreH66
              ltac:(rewrite <- PreH28; lia)
              ltac:(rewrite <- PreH23, <- PreH19; lia)
              eq_refl)
    as [Hbest0 [Hbest1 [Hd0r [Hd1r [Hdiff [Hsame
       [Hlen' [Hdp' [Hm0' [Hm1' HmX']]]]]]]]]].
  assert (Hl0 : Zlength m0 = nvals + 1) by (apply (proj1 PreH64)).
  assert (Hl1 : Zlength m1 = nvals + 1) by (apply (proj1 PreH65)).
  assert (HlX : Zlength mX = nvals + 1) by (apply (proj1 PreH66)).
  assert (HX : Znth (i - 1) (replace_Znth i (0 + 1) dp0_l) 0
               = Znth (i - 1) dp0_l 0) by (apply Hdiff; lia).
  pose proof (PreH63 (i - 1) ltac:(lia)) as HdpX.
  Exists c_l
    vals_l
    (replace_Znth i (0 + 1) dp0_l)
    bit_l1
    bit_l1_2
    bit_l1_3
    (MaxBitInsert m0 retval (0 + 1))
    (MaxBitInsert m1 retval_2 (retval_5 + 1))
    (MaxBitInsert mX retval_6
            (Znth (i - 1) (replace_Znth i (0 + 1) dp0_l) 0)).
  split_pure_spatial.
  - do 12 (try cancel).
  - split_pures; dump_pre_spatial.
    all: try (exact PreH38 || exact PreH39 || exact PreH40 || exact PreH41
              || exact PreH42 || exact PreH43 || exact PreH44 || exact PreH47
              || exact PreH48 || exact PreH50 || exact PreH51 || exact PreH52
              || exact PreH53 || exact PreH70 || exact PreH71 || exact PreH72
              || exact PreH73 || lia
              || exact PreH15 || exact PreH11 || exact PreH4
              || exact Hdp' || exact Hm0' || exact Hm1').
    + intros k3 Hk3.
      pose proof (PreH14 k3 ltac:(lia)). pose proof (PreH10 k3 ltac:(lia)).
      pose proof (PreH3 k3 ltac:(lia)). repeat split; lia.
    + intros r Hr. rewrite HX. repeat split;
        [ apply (maxbitinsert_bound__dp_body_branches_k3 m0 retval
                   (0 + 1) r (-1000000000) n)
        | apply (maxbitinsert_bound__dp_body_branches_k3 m0 retval
                   (0 + 1) r (-1000000000) n)
        | apply (maxbitinsert_bound__dp_body_branches_k3 m1 retval_2
                   (retval_5 + 1) r (-1000000000) n)
        | apply (maxbitinsert_bound__dp_body_branches_k3 m1 retval_2
                   (retval_5 + 1) r (-1000000000) n)
        | apply (maxbitinsert_bound__dp_body_branches_k3 mX retval_6
                   (Znth (i - 1) dp0_l 0) r (-1000000000) n)
        | apply (maxbitinsert_bound__dp_body_branches_k3 mX retval_6
                   (Znth (i - 1) dp0_l 0) r (-1000000000) n) ];
        try lia;
        try (intros q Hq; pose proof (PreH61 q ltac:(lia)); lia).
    + intros k4 Hk4. destruct (Z.eq_dec k4 i) as [Heq | Hne].
      * subst k4. rewrite Hsame. lia.
      * rewrite (Hdiff k4 ltac:(lia) Hne). apply PreH63; lia.
    + replace (i + 1 - 1) with i by lia. rewrite HX. exact HmX'.
    + apply (clamped_keep__dp_body_branches_k3 dp0_l
               (replace_Znth i (0 + 1) dp0_l) i best0 (0 + 1));
        try lia; auto.
      intros j Hj. apply Hdiff; lia.
    + apply (clamped_best1_keep__dp_body_branches_k3 values i best1 (retval_5 + 1));
        try lia; auto.
    + replace (i + 1 - 1) with (i - 1 + 1) by lia.
      apply (clamped_update__dp_body_branches_k3 dp0_l
               (replace_Znth i (0 + 1) dp0_l) (i - 1) best0_prefix
               (Znth (i - 1) (replace_Znth i (0 + 1) dp0_l) 0));
        try lia; auto.
      intros j Hj. apply Hdiff; lia.
Qed.
