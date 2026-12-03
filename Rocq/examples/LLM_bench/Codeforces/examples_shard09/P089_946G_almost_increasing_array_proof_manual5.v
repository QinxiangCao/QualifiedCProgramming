From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Import P089_946G_almost_increasing_array_goal.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Import P089_946G_almost_increasing_array_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_lib.
Local Open Scope sac.



Lemma proof_of_solver_entail_wit_12_29 : solver_entail_wit_12_29.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct (dp_core__dp_body_branches_k3 values vals_l c_l dp0_l
              m0 m1 mX (replace_Znth i (retval_3 + 1) dp0_l)
              n nvals i retval retval_2 retval_6 (retval_3 + 1) (retval_4 + 1)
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
    (MaxBitInsert m1 retval_2 (retval_4 + 1))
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
                   (retval_4 + 1) r (-1000000000) n)
        | apply (maxbitinsert_bound__dp_body_branches_k3 m1 retval_2
                   (retval_4 + 1) r (-1000000000) n)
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
    + apply (clamped_best1_keep__dp_body_branches_k3 values i best1 (retval_4 + 1));
        try lia; auto.
    + replace (i + 1 - 1) with (i - 1 + 1) by lia.
      apply (clamped_update__dp_body_branches_k3 dp0_l
               (replace_Znth i (retval_3 + 1) dp0_l) (i - 1) best0_prefix
               (Znth (i - 1) (replace_Znth i (retval_3 + 1) dp0_l) 0));
        try lia; auto.
      intros j Hj. apply Hdiff; lia.
Qed.

Lemma proof_of_solver_entail_wit_12_30 : solver_entail_wit_12_30.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct (dp_core__dp_body_branches_k3 values vals_l c_l dp0_l
              m0 m1 mX (replace_Znth i (0 + 1) dp0_l)
              n nvals i retval retval_2 retval_6 (0 + 1) (retval_4 + 1)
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
    (MaxBitInsert m1 retval_2 (retval_4 + 1))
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
                   (retval_4 + 1) r (-1000000000) n)
        | apply (maxbitinsert_bound__dp_body_branches_k3 m1 retval_2
                   (retval_4 + 1) r (-1000000000) n)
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
    + apply (clamped_best1_keep__dp_body_branches_k3 values i best1 (retval_4 + 1));
        try lia; auto.
    + replace (i + 1 - 1) with (i - 1 + 1) by lia.
      apply (clamped_update__dp_body_branches_k3 dp0_l
               (replace_Znth i (0 + 1) dp0_l) (i - 1) best0_prefix
               (Znth (i - 1) (replace_Znth i (0 + 1) dp0_l) 0));
        try lia; auto.
      intros j Hj. apply Hdiff; lia.
Qed.

Lemma proof_of_solver_entail_wit_12_31 : solver_entail_wit_12_31.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct (dp_core__dp_body_branches_k3 values vals_l c_l dp0_l
              m0 m1 mX (replace_Znth i (retval_3 + 1) dp0_l)
              n nvals i retval retval_2 retval_6 (retval_3 + 1) (0 + 1)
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
    (MaxBitInsert m1 retval_2 (0 + 1))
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
                   (0 + 1) r (-1000000000) n)
        | apply (maxbitinsert_bound__dp_body_branches_k3 m1 retval_2
                   (0 + 1) r (-1000000000) n)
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
    + apply (clamped_best1_keep__dp_body_branches_k3 values i best1 (0 + 1));
        try lia; auto.
    + replace (i + 1 - 1) with (i - 1 + 1) by lia.
      apply (clamped_update__dp_body_branches_k3 dp0_l
               (replace_Znth i (retval_3 + 1) dp0_l) (i - 1) best0_prefix
               (Znth (i - 1) (replace_Znth i (retval_3 + 1) dp0_l) 0));
        try lia; auto.
      intros j Hj. apply Hdiff; lia.
Qed.

Lemma proof_of_solver_entail_wit_12_32 : solver_entail_wit_12_32.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct (dp_core__dp_body_branches_k3 values vals_l c_l dp0_l
              m0 m1 mX (replace_Znth i (0 + 1) dp0_l)
              n nvals i retval retval_2 retval_6 (0 + 1) (0 + 1)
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
    (MaxBitInsert m1 retval_2 (0 + 1))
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
                   (0 + 1) r (-1000000000) n)
        | apply (maxbitinsert_bound__dp_body_branches_k3 m1 retval_2
                   (0 + 1) r (-1000000000) n)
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
    + apply (clamped_best1_keep__dp_body_branches_k3 values i best1 (0 + 1));
        try lia; auto.
    + replace (i + 1 - 1) with (i - 1 + 1) by lia.
      apply (clamped_update__dp_body_branches_k3 dp0_l
               (replace_Znth i (0 + 1) dp0_l) (i - 1) best0_prefix
               (Znth (i - 1) (replace_Znth i (0 + 1) dp0_l) 0));
        try lia; auto.
      intros j Hj. apply Hdiff; lia.
Qed.

Lemma proof_of_solver_entail_wit_12_33 : solver_entail_wit_12_33.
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
    + apply (clamped_update__dp_body_branches_k3 dp0_l
               (replace_Znth i (retval_3 + 1) dp0_l) i best0 (retval_3 + 1));
        try lia; auto.
      intros j Hj. apply Hdiff; lia.
    + apply (clamped_best1_update__dp_body_branches_k3 values i best1 (retval_5 + 1));
        try lia; auto.
    + replace (i + 1 - 1) with (i - 1 + 1) by lia.
      apply (clamped_keep__dp_body_branches_k3 dp0_l
               (replace_Znth i (retval_3 + 1) dp0_l) (i - 1) best0_prefix
               (Znth (i - 1) (replace_Znth i (retval_3 + 1) dp0_l) 0));
        try lia; auto.
      intros j Hj. apply Hdiff; lia.
Qed.

Lemma proof_of_solver_entail_wit_12_34 : solver_entail_wit_12_34.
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
    + apply (clamped_update__dp_body_branches_k3 dp0_l
               (replace_Znth i (0 + 1) dp0_l) i best0 (0 + 1));
        try lia; auto.
      intros j Hj. apply Hdiff; lia.
    + apply (clamped_best1_update__dp_body_branches_k3 values i best1 (retval_5 + 1));
        try lia; auto.
    + replace (i + 1 - 1) with (i - 1 + 1) by lia.
      apply (clamped_keep__dp_body_branches_k3 dp0_l
               (replace_Znth i (0 + 1) dp0_l) (i - 1) best0_prefix
               (Znth (i - 1) (replace_Znth i (0 + 1) dp0_l) 0));
        try lia; auto.
      intros j Hj. apply Hdiff; lia.
Qed.

Lemma proof_of_solver_entail_wit_12_35 : solver_entail_wit_12_35.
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
    + apply (clamped_update__dp_body_branches_k3 dp0_l
               (replace_Znth i (retval_3 + 1) dp0_l) i best0 (retval_3 + 1));
        try lia; auto.
      intros j Hj. apply Hdiff; lia.
    + apply (clamped_best1_update__dp_body_branches_k3 values i best1 (retval_5 + 1));
        try lia; auto.
    + replace (i + 1 - 1) with (i - 1 + 1) by lia.
      apply (clamped_keep__dp_body_branches_k3 dp0_l
               (replace_Znth i (retval_3 + 1) dp0_l) (i - 1) best0_prefix
               (Znth (i - 1) (replace_Znth i (retval_3 + 1) dp0_l) 0));
        try lia; auto.
      intros j Hj. apply Hdiff; lia.
Qed.

Lemma proof_of_solver_entail_wit_12_36 : solver_entail_wit_12_36.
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
    + apply (clamped_update__dp_body_branches_k3 dp0_l
               (replace_Znth i (0 + 1) dp0_l) i best0 (0 + 1));
        try lia; auto.
      intros j Hj. apply Hdiff; lia.
    + apply (clamped_best1_update__dp_body_branches_k3 values i best1 (retval_5 + 1));
        try lia; auto.
    + replace (i + 1 - 1) with (i - 1 + 1) by lia.
      apply (clamped_keep__dp_body_branches_k3 dp0_l
               (replace_Znth i (0 + 1) dp0_l) (i - 1) best0_prefix
               (Znth (i - 1) (replace_Znth i (0 + 1) dp0_l) 0));
        try lia; auto.
      intros j Hj. apply Hdiff; lia.
Qed.

Lemma proof_of_solver_entail_wit_12_37 : solver_entail_wit_12_37.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hsi : StrictIncPrefix vals_l nvals) by (destruct PreH53 as [HH _]; exact HH).
  assert (Hci : Znth i c_l 0 = KeyAt values i) by (apply PreH50; lia).
  assert (Hci1 : Znth (i - 1) c_l 0 = KeyAt values (i - 1)) by (apply PreH50; lia).
  rewrite Hci in PreH31, PreH34. rewrite Hci1 in PreH5.
  assert (HdpL : Zlength (replace_Znth i (retval_3 + 1) dp0_l) = n).
  { rewrite Zlength_replace_Znth__dp_body_branches_k4. exact PreH49. }
  assert (Hkeep : forall j, 0 <= j < i ->
            Znth j (replace_Znth i (retval_3 + 1) dp0_l) 0 = Znth j dp0_l 0).
  { intros j Hj. apply Znth_replace_Znth_Diff; lia. }
  assert (Hnew : Znth i (replace_Znth i (retval_3 + 1) dp0_l) 0 = retval_3 + 1).
  { apply Znth_replace_Znth_Same. lia. }
  assert (Hkeep1 : Znth (i - 1) (replace_Znth i (retval_3 + 1) dp0_l) 0
                   = Znth (i - 1) dp0_l 0) by (apply Hkeep; lia).
  assert (Hbest0 : Best0EndingAt values i (retval_3 + 1)).
  { apply (best0_step_val__dp_body_branches_k4 values vals_l dp0_l m0 nvals i
             retval retval_3 (retval_3 + 1));
      [lia | exact PreH53 | exact PreH62 | exact PreH64 | exact PreH34 | exact PreH28 | lia]. }
  assert (Hbest1 : Best1EndingAt values i (retval_4 + 1)).
  { apply (best1_step__dp_body_branches_k4 values vals_l dp0_l m1 mX nvals i
             retval_2 retval_4 retval_5 retval_4);
      [lia | exact PreH53 | exact PreH62 | exact PreH65 | exact PreH66 | exact PreH31
      | exact PreH23 | exact PreH19 | lia]. }
  assert (Hd0b : retval_3 + 1 <= n).
  { pose proof (best0_value_bound__dp_body_branches_k4 values i (retval_3 + 1) ltac:(lia) Hbest0).
    lia. }
  assert (Hd1b : retval_4 + 1 <= n).
  { pose proof (best1_value_bound__dp_body_branches_k4 values i (retval_4 + 1) ltac:(lia) Hbest1).
    lia. }
  assert (HDP : DP0Prefix values (replace_Znth i (retval_3 + 1) dp0_l) (i + 1)).
  { apply (dp0prefix_step__dp_body_branches_k4 values dp0_l
             (replace_Znth i (retval_3 + 1) dp0_l) i (retval_3 + 1));
      [exact PreH62 | lia | exact Hkeep | exact Hnew | exact Hbest0]. }
  assert (Hdpb : forall k_4, 0 <= k_4 < i + 1 ->
            1 <= Znth k_4 (replace_Znth i (retval_3 + 1) dp0_l) 0 <= n).
  { intros k4 Hk4. destruct (Z.eq_dec k4 i) as [He | Hne].
    - subst k4. rewrite Hnew. lia.
    - rewrite (Hkeep k4 ltac:(lia)). apply PreH63. lia. }
  assert (HB0 : Bit0Model values vals_l (replace_Znth i (retval_3 + 1) dp0_l)
                  (MaxBitInsert m0 retval (retval_3 + 1)) (i + 1) nvals).
  { apply (bit_model_insert__dp_body_branches_k4 values vals_l dp0_l
             (replace_Znth i (retval_3 + 1) dp0_l) m0 nvals i retval (retval_3 + 1));
      [lia | exact Hsi | exact PreH64 | exact PreH34 | exact Hkeep | exact Hnew]. }
  assert (HB1 : Bit1Model values vals_l (MaxBitInsert m1 retval_2 (retval_4 + 1))
                  (i + 1) nvals).
  { apply (bit1_model_insert__dp_body_branches_k4 values vals_l m1 nvals i retval_2
             (retval_4 + 1));
      [lia | exact Hsi | exact PreH65 | exact PreH31 | exact Hbest1]. }
  assert (HBX : Bit0Model values vals_l (replace_Znth i (retval_3 + 1) dp0_l)
                  (MaxBitInsert mX retval_6
                     (Znth (i - 1) (replace_Znth i (retval_3 + 1) dp0_l) 0)) (i + 1 - 1) nvals).
  { replace (i + 1 - 1) with (i - 1 + 1) by lia.
    apply (bit_model_insert__dp_body_branches_k4 values vals_l dp0_l
             (replace_Znth i (retval_3 + 1) dp0_l) mX nvals (i - 1) retval_6
             (Znth (i - 1) (replace_Znth i (retval_3 + 1) dp0_l) 0));
      [lia | exact Hsi | exact PreH66 | exact PreH5 | | reflexivity].
    intros j Hj. apply Hkeep. lia. }
  assert (HCP : ClampedPrefixMax (replace_Znth i (retval_3 + 1) dp0_l) (i + 1) (retval_3 + 1)).
  { apply (clamped_step__dp_body_branches_k4 dp0_l (replace_Znth i (retval_3 + 1) dp0_l)
             i best0 (retval_3 + 1) (retval_3 + 1));
      [lia | exact PreH67 | exact Hkeep | exact Hnew | lia | lia]. }
  assert (HCB : ClampedBest1Upto values (i + 1) (retval_4 + 1)).
  { apply (clamped_best1_step__dp_body_branches_k4 values i best1 (retval_4 + 1) (retval_4 + 1));
      [lia | exact PreH68 | exact Hbest1 | lia | lia]. }
  assert (HCPp : ClampedPrefixMax (replace_Znth i (retval_3 + 1) dp0_l) (i + 1 - 1) best0_prefix).
  { replace (i + 1 - 1) with (i - 1 + 1) by lia.
    apply (clamped_keep_step__dp_body_branches_k4 dp0_l (replace_Znth i (retval_3 + 1) dp0_l)
             (i - 1) best0_prefix);
      [lia | exact PreH69 | | exact PreH1].
    intros j Hj. apply Hkeep. lia. }
  assert (Hm0L : Zlength m0 = nvals + 1) by (destruct PreH64 as [HH _]; exact HH).
  assert (Hm1L : Zlength m1 = nvals + 1) by (destruct PreH65 as [HH _]; exact HH).
  assert (HmXL : Zlength mX = nvals + 1) by (destruct PreH66 as [HH _]; exact HH).
  assert (HmXv : 1 <= Znth (i - 1) (replace_Znth i (retval_3 + 1) dp0_l) 0 <= n).
  { rewrite Hkeep1. apply PreH63. lia. }
  assert (Hmb : forall r, 0 <= r <= nvals ->
     (((-1000000000 <= Znth r (MaxBitInsert m0 retval (retval_3 + 1)) 0 <= n /\
        -1000000000 <= Znth r (MaxBitInsert m1 retval_2 (retval_4 + 1)) 0) /\
       Znth r (MaxBitInsert m1 retval_2 (retval_4 + 1)) 0 <= n) /\
      -1000000000 <= Znth r (MaxBitInsert mX retval_6
        (Znth (i - 1) (replace_Znth i (retval_3 + 1) dp0_l) 0)) 0) /\
     Znth r (MaxBitInsert mX retval_6
        (Znth (i - 1) (replace_Znth i (retval_3 + 1) dp0_l) 0)) 0 <= n).
  { intros r Hr.
    pose proof (maxbitinsert_bound__dp_body_branches_k4 m0 retval (retval_3 + 1)
                  (-1000000000) n nvals Hm0L ltac:(lia)
                  ltac:(intros q Hq; pose proof (PreH61 q Hq); lia) ltac:(lia) r Hr) as H0.
    pose proof (maxbitinsert_bound__dp_body_branches_k4 m1 retval_2 (retval_4 + 1)
                  (-1000000000) n nvals Hm1L ltac:(lia)
                  ltac:(intros q Hq; pose proof (PreH61 q Hq); lia) ltac:(lia) r Hr) as H1.
    pose proof (maxbitinsert_bound__dp_body_branches_k4 mX retval_6
                  (Znth (i - 1) (replace_Znth i (retval_3 + 1) dp0_l) 0)
                  (-1000000000) n nvals HmXL ltac:(lia)
                  ltac:(intros q Hq; pose proof (PreH61 q Hq); lia) ltac:(lia) r Hr) as H2.
    lia. }
  assert (Hbb : forall k_3, 0 <= k_3 < nvals + 1 ->
     (((-1000000000 <= Znth k_3 bit_l1 0 <= 1000000000 /\
        -1000000000 <= Znth k_3 bit_l1_2 0) /\
       Znth k_3 bit_l1_2 0 <= 1000000000) /\ -1000000000 <= Znth k_3 bit_l1_3 0) /\
      Znth k_3 bit_l1_3 0 <= 1000000000).
  { intros k3 Hk3. pose proof (PreH14 k3 Hk3). pose proof (PreH10 k3 Hk3).
    pose proof (PreH3 k3 Hk3). lia. }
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
  - do 12 cancel.
  - split_pures; dump_pre_spatial; first [assumption | lia].
Qed.
