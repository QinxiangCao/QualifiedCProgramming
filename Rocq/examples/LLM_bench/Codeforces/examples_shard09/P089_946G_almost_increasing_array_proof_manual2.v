From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Import P089_946G_almost_increasing_array_goal.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Import P089_946G_almost_increasing_array_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_lib.
Local Open Scope sac.



Lemma proof_of_solver_entail_wit_12_1 : solver_entail_wit_12_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hci : Znth i c_l 0 = KeyAt values i) by (apply PreH50; lia).
  assert (Hcim : Znth (i - 1) c_l 0 = KeyAt values (i - 1)) by (apply PreH50; lia).
  rewrite Hci in PreH34, PreH31.
  rewrite Hcim in PreH5.
  assert (Hsi : StrictIncPrefix vals_l nvals) by (destruct PreH53 as [Hs _]; exact Hs).
  assert (Hlm0 : Zlength m0 = nvals + 1) by (destruct PreH64 as [Hz _]; exact Hz).
  assert (Hlm1 : Zlength m1 = nvals + 1) by (destruct PreH65 as [Hz _]; exact Hz).
  assert (HlmX : Zlength mX = nvals + 1) by (destruct PreH66 as [Hz _]; exact Hz).
  assert (Hdpi : Znth i (replace_Znth i (retval_3 + 1) dp0_l) 0 = retval_3 + 1)
    by (apply Znth_replace_Znth_Same; lia).
  assert (Hdpj : forall j, 0 <= j < n -> j <> i ->
                 Znth j (replace_Znth i (retval_3 + 1) dp0_l) 0 = Znth j dp0_l 0)
    by (intros j Hj Hne; apply Znth_replace_Znth_Diff; lia).
  assert (Hdpim : Znth (i - 1) (replace_Znth i (retval_3 + 1) dp0_l) 0
                  = Znth (i - 1) dp0_l 0) by (apply Hdpj; lia).
  assert (Hdpimb : 1 <= Znth (i - 1) dp0_l 0 <= n) by (apply PreH63; lia).
  assert (HB0 : Best0EndingAt values i (retval_3 + 1)).
  { replace (retval_3 + 1) with (Z.max retval_3 0 + 1) by lia.
    apply (best0_step__dp_body_branches_k1 values vals_l dp0_l m0 i nvals retval retval_3);
      [lia | exact PreH53 | exact PreH62 | exact PreH64 | exact PreH34 | lia | exact PreH28]. }
  assert (HB1v : Best1EndingAt values i (retval_5 + 1)).
  { replace (retval_5 + 1) with (Z.max (Z.max retval_4 retval_5) 0 + 1) by lia.
    apply (best1_step__dp_body_branches_k1 values vals_l dp0_l m1 mX i nvals retval_2 retval_4 retval_5);
      [lia | exact PreH53 | exact PreH62 | exact PreH65 | exact PreH66 | exact PreH31 | lia
      | exact PreH23 | exact PreH19]. }
  pose proof (best0_val_bound__dp_body_branches_k1 values i (retval_3 + 1) HB0 ltac:(lia)) as Hb0b.
  pose proof (best1_val_bound__dp_body_branches_k1 values i (retval_5 + 1) HB1v ltac:(lia)) as Hb1b.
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
  - split_pures.
    all: dump_pre_spatial.
    + lia.
    + lia.
    + lia.
    + exact PreH41.
    + lia.
    + lia.
    + lia.
    + lia.
    + lia.
    + lia.
    + lia.
    + rewrite zlength_replace__dp_body_branches_k1. lia.
    + exact PreH50.
    + exact PreH51.
    + exact PreH52.
    + exact PreH53.
    + intros k3 Hk3. pose proof (PreH14 k3 Hk3). pose proof (PreH10 k3 Hk3).
      pose proof (PreH3 k3 Hk3). lia.
    + lia.
    + lia.
    + lia.
    + exact PreH15.
    + exact PreH11.
    + exact PreH4.
    + intros r Hr.
      assert (H0 : Znth r (MaxBitInsert m0 retval (retval_3 + 1)) 0
                     = Z.max (Znth r m0 0) (retval_3 + 1)
                   \/ Znth r (MaxBitInsert m0 retval (retval_3 + 1)) 0 = Znth r m0 0).
      { destruct (Z.eq_dec r retval) as [He | Hne].
        - left. rewrite He. apply maxbitinsert_same__dp_body_branches_k1. lia.
        - right. apply maxbitinsert_diff__dp_body_branches_k1; lia. }
      assert (H1 : Znth r (MaxBitInsert m1 retval_2 (retval_5 + 1)) 0
                     = Z.max (Znth r m1 0) (retval_5 + 1)
                   \/ Znth r (MaxBitInsert m1 retval_2 (retval_5 + 1)) 0 = Znth r m1 0).
      { destruct (Z.eq_dec r retval_2) as [He | Hne].
        - left. rewrite He. apply maxbitinsert_same__dp_body_branches_k1. lia.
        - right. apply maxbitinsert_diff__dp_body_branches_k1; lia. }
      assert (HX : Znth r (MaxBitInsert mX retval_6 (Znth (i - 1) (replace_Znth i (retval_3 + 1) dp0_l) 0)) 0
                     = Z.max (Znth r mX 0) (Znth (i - 1) (replace_Znth i (retval_3 + 1) dp0_l) 0)
                   \/ Znth r (MaxBitInsert mX retval_6 (Znth (i - 1) (replace_Znth i (retval_3 + 1) dp0_l) 0)) 0
                     = Znth r mX 0).
      { destruct (Z.eq_dec r retval_6) as [He | Hne].
        - left. rewrite He. apply maxbitinsert_same__dp_body_branches_k1. lia.
        - right. apply maxbitinsert_diff__dp_body_branches_k1; lia. }
      pose proof (PreH61 r Hr). lia.
    + intros j Hj. destruct (Z.eq_dec j i) as [He | Hne].
      * rewrite He. rewrite Hdpi. exact HB0.
      * rewrite Hdpj by lia. apply PreH62; lia.
    + intros k4 Hk4. destruct (Z.eq_dec k4 i) as [He | Hne].
      * rewrite He. rewrite Hdpi. lia.
      * rewrite Hdpj by lia. apply PreH63; lia.
    + apply (bit0_model_insert__dp_body_branches_k1 values vals_l dp0_l
               (replace_Znth i (retval_3 + 1) dp0_l) m0 i nvals retval (retval_3 + 1));
        [exact PreH64 | exact Hsi | lia | intros j Hj; apply Hdpj; lia | exact Hdpi
        | exact PreH34 | lia | unfold MaxBitNeg; lia].
    + apply (bit1_model_insert__dp_body_branches_k1 values vals_l m1 i nvals retval_2 (retval_5 + 1));
        [exact PreH65 | exact Hsi | lia | exact PreH31 | lia | exact HB1v
        | unfold MaxBitNeg; lia].
    + replace (i + 1 - 1) with (i - 1 + 1) by lia.
      apply (bit0_model_insert__dp_body_branches_k1 values vals_l dp0_l
               (replace_Znth i (retval_3 + 1) dp0_l) mX (i - 1) nvals retval_6
               (Znth (i - 1) (replace_Znth i (retval_3 + 1) dp0_l) 0));
        [exact PreH66 | exact Hsi | lia | intros j Hj; apply Hdpj; lia | reflexivity
        | exact PreH5 | lia | unfold MaxBitNeg; lia].
    + apply (clamped_step_up__dp_body_branches_k1 dp0_l
               (replace_Znth i (retval_3 + 1) dp0_l) i best0 (retval_3 + 1));
        [exact PreH67 | lia | intros j Hj; apply Hdpj; lia | exact Hdpi | lia].
    + apply (clamped_best1_step__dp_body_branches_k1 values i best1 (retval_5 + 1));
        [exact PreH68 | lia | exact HB1v | lia].
    + replace (i + 1 - 1) with (i - 1 + 1) by lia.
      apply (clamped_step_up__dp_body_branches_k1 dp0_l
               (replace_Znth i (retval_3 + 1) dp0_l) (i - 1) best0_prefix
               (Znth (i - 1) (replace_Znth i (retval_3 + 1) dp0_l) 0));
        [exact PreH69 | lia | intros j Hj; apply Hdpj; lia | reflexivity | lia].
    + lia.
    + lia.
    + lia.
    + lia.
    + lia.
    + lia.
Qed.

Lemma proof_of_solver_entail_wit_12_2 : solver_entail_wit_12_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hci : Znth i c_l 0 = KeyAt values i) by (apply PreH50; lia).
  assert (Hcim : Znth (i - 1) c_l 0 = KeyAt values (i - 1)) by (apply PreH50; lia).
  rewrite Hci in PreH34, PreH31.
  rewrite Hcim in PreH5.
  assert (Hsi : StrictIncPrefix vals_l nvals) by (destruct PreH53 as [Hs _]; exact Hs).
  assert (Hlm0 : Zlength m0 = nvals + 1) by (destruct PreH64 as [Hz _]; exact Hz).
  assert (Hlm1 : Zlength m1 = nvals + 1) by (destruct PreH65 as [Hz _]; exact Hz).
  assert (HlmX : Zlength mX = nvals + 1) by (destruct PreH66 as [Hz _]; exact Hz).
  assert (Hdpi : Znth i (replace_Znth i (0 + 1) dp0_l) 0 = 0 + 1)
    by (apply Znth_replace_Znth_Same; lia).
  assert (Hdpj : forall j, 0 <= j < n -> j <> i ->
                 Znth j (replace_Znth i (0 + 1) dp0_l) 0 = Znth j dp0_l 0)
    by (intros j Hj Hne; apply Znth_replace_Znth_Diff; lia).
  assert (Hdpim : Znth (i - 1) (replace_Znth i (0 + 1) dp0_l) 0
                  = Znth (i - 1) dp0_l 0) by (apply Hdpj; lia).
  assert (Hdpimb : 1 <= Znth (i - 1) dp0_l 0 <= n) by (apply PreH63; lia).
  assert (HB0 : Best0EndingAt values i (0 + 1)).
  { replace (0 + 1) with (Z.max retval_3 0 + 1) by lia.
    apply (best0_step__dp_body_branches_k1 values vals_l dp0_l m0 i nvals retval retval_3);
      [lia | exact PreH53 | exact PreH62 | exact PreH64 | exact PreH34 | lia | exact PreH28]. }
  assert (HB1v : Best1EndingAt values i (retval_5 + 1)).
  { replace (retval_5 + 1) with (Z.max (Z.max retval_4 retval_5) 0 + 1) by lia.
    apply (best1_step__dp_body_branches_k1 values vals_l dp0_l m1 mX i nvals retval_2 retval_4 retval_5);
      [lia | exact PreH53 | exact PreH62 | exact PreH65 | exact PreH66 | exact PreH31 | lia
      | exact PreH23 | exact PreH19]. }
  pose proof (best0_val_bound__dp_body_branches_k1 values i (0 + 1) HB0 ltac:(lia)) as Hb0b.
  pose proof (best1_val_bound__dp_body_branches_k1 values i (retval_5 + 1) HB1v ltac:(lia)) as Hb1b.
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
  - split_pures.
    all: dump_pre_spatial.
    + lia.
    + lia.
    + lia.
    + exact PreH41.
    + lia.
    + lia.
    + lia.
    + lia.
    + lia.
    + lia.
    + lia.
    + rewrite zlength_replace__dp_body_branches_k1. lia.
    + exact PreH50.
    + exact PreH51.
    + exact PreH52.
    + exact PreH53.
    + intros k3 Hk3. pose proof (PreH14 k3 Hk3). pose proof (PreH10 k3 Hk3).
      pose proof (PreH3 k3 Hk3). lia.
    + lia.
    + lia.
    + lia.
    + exact PreH15.
    + exact PreH11.
    + exact PreH4.
    + intros r Hr.
      assert (H0 : Znth r (MaxBitInsert m0 retval (0 + 1)) 0
                     = Z.max (Znth r m0 0) (0 + 1)
                   \/ Znth r (MaxBitInsert m0 retval (0 + 1)) 0 = Znth r m0 0).
      { destruct (Z.eq_dec r retval) as [He | Hne].
        - left. rewrite He. apply maxbitinsert_same__dp_body_branches_k1. lia.
        - right. apply maxbitinsert_diff__dp_body_branches_k1; lia. }
      assert (H1 : Znth r (MaxBitInsert m1 retval_2 (retval_5 + 1)) 0
                     = Z.max (Znth r m1 0) (retval_5 + 1)
                   \/ Znth r (MaxBitInsert m1 retval_2 (retval_5 + 1)) 0 = Znth r m1 0).
      { destruct (Z.eq_dec r retval_2) as [He | Hne].
        - left. rewrite He. apply maxbitinsert_same__dp_body_branches_k1. lia.
        - right. apply maxbitinsert_diff__dp_body_branches_k1; lia. }
      assert (HX : Znth r (MaxBitInsert mX retval_6 (Znth (i - 1) (replace_Znth i (0 + 1) dp0_l) 0)) 0
                     = Z.max (Znth r mX 0) (Znth (i - 1) (replace_Znth i (0 + 1) dp0_l) 0)
                   \/ Znth r (MaxBitInsert mX retval_6 (Znth (i - 1) (replace_Znth i (0 + 1) dp0_l) 0)) 0
                     = Znth r mX 0).
      { destruct (Z.eq_dec r retval_6) as [He | Hne].
        - left. rewrite He. apply maxbitinsert_same__dp_body_branches_k1. lia.
        - right. apply maxbitinsert_diff__dp_body_branches_k1; lia. }
      pose proof (PreH61 r Hr). lia.
    + intros j Hj. destruct (Z.eq_dec j i) as [He | Hne].
      * rewrite He. rewrite Hdpi. exact HB0.
      * rewrite Hdpj by lia. apply PreH62; lia.
    + intros k4 Hk4. destruct (Z.eq_dec k4 i) as [He | Hne].
      * rewrite He. rewrite Hdpi. lia.
      * rewrite Hdpj by lia. apply PreH63; lia.
    + apply (bit0_model_insert__dp_body_branches_k1 values vals_l dp0_l
               (replace_Znth i (0 + 1) dp0_l) m0 i nvals retval (0 + 1));
        [exact PreH64 | exact Hsi | lia | intros j Hj; apply Hdpj; lia | exact Hdpi
        | exact PreH34 | lia | unfold MaxBitNeg; lia].
    + apply (bit1_model_insert__dp_body_branches_k1 values vals_l m1 i nvals retval_2 (retval_5 + 1));
        [exact PreH65 | exact Hsi | lia | exact PreH31 | lia | exact HB1v
        | unfold MaxBitNeg; lia].
    + replace (i + 1 - 1) with (i - 1 + 1) by lia.
      apply (bit0_model_insert__dp_body_branches_k1 values vals_l dp0_l
               (replace_Znth i (0 + 1) dp0_l) mX (i - 1) nvals retval_6
               (Znth (i - 1) (replace_Znth i (0 + 1) dp0_l) 0));
        [exact PreH66 | exact Hsi | lia | intros j Hj; apply Hdpj; lia | reflexivity
        | exact PreH5 | lia | unfold MaxBitNeg; lia].
    + apply (clamped_step_up__dp_body_branches_k1 dp0_l
               (replace_Znth i (0 + 1) dp0_l) i best0 (0 + 1));
        [exact PreH67 | lia | intros j Hj; apply Hdpj; lia | exact Hdpi | lia].
    + apply (clamped_best1_step__dp_body_branches_k1 values i best1 (retval_5 + 1));
        [exact PreH68 | lia | exact HB1v | lia].
    + replace (i + 1 - 1) with (i - 1 + 1) by lia.
      apply (clamped_step_up__dp_body_branches_k1 dp0_l
               (replace_Znth i (0 + 1) dp0_l) (i - 1) best0_prefix
               (Znth (i - 1) (replace_Znth i (0 + 1) dp0_l) 0));
        [exact PreH69 | lia | intros j Hj; apply Hdpj; lia | reflexivity | lia].
    + lia.
    + lia.
    + lia.
    + lia.
    + lia.
    + lia.
Qed.

Lemma proof_of_solver_entail_wit_12_3 : solver_entail_wit_12_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hci : Znth i c_l 0 = KeyAt values i) by (apply PreH50; lia).
  assert (Hcim : Znth (i - 1) c_l 0 = KeyAt values (i - 1)) by (apply PreH50; lia).
  rewrite Hci in PreH34, PreH31.
  rewrite Hcim in PreH5.
  assert (Hsi : StrictIncPrefix vals_l nvals) by (destruct PreH53 as [Hs _]; exact Hs).
  assert (Hlm0 : Zlength m0 = nvals + 1) by (destruct PreH64 as [Hz _]; exact Hz).
  assert (Hlm1 : Zlength m1 = nvals + 1) by (destruct PreH65 as [Hz _]; exact Hz).
  assert (HlmX : Zlength mX = nvals + 1) by (destruct PreH66 as [Hz _]; exact Hz).
  assert (Hdpi : Znth i (replace_Znth i (retval_3 + 1) dp0_l) 0 = retval_3 + 1)
    by (apply Znth_replace_Znth_Same; lia).
  assert (Hdpj : forall j, 0 <= j < n -> j <> i ->
                 Znth j (replace_Znth i (retval_3 + 1) dp0_l) 0 = Znth j dp0_l 0)
    by (intros j Hj Hne; apply Znth_replace_Znth_Diff; lia).
  assert (Hdpim : Znth (i - 1) (replace_Znth i (retval_3 + 1) dp0_l) 0
                  = Znth (i - 1) dp0_l 0) by (apply Hdpj; lia).
  assert (Hdpimb : 1 <= Znth (i - 1) dp0_l 0 <= n) by (apply PreH63; lia).
  assert (HB0 : Best0EndingAt values i (retval_3 + 1)).
  { replace (retval_3 + 1) with (Z.max retval_3 0 + 1) by lia.
    apply (best0_step__dp_body_branches_k1 values vals_l dp0_l m0 i nvals retval retval_3);
      [lia | exact PreH53 | exact PreH62 | exact PreH64 | exact PreH34 | lia | exact PreH28]. }
  assert (HB1v : Best1EndingAt values i (retval_5 + 1)).
  { replace (retval_5 + 1) with (Z.max (Z.max retval_4 retval_5) 0 + 1) by lia.
    apply (best1_step__dp_body_branches_k1 values vals_l dp0_l m1 mX i nvals retval_2 retval_4 retval_5);
      [lia | exact PreH53 | exact PreH62 | exact PreH65 | exact PreH66 | exact PreH31 | lia
      | exact PreH23 | exact PreH19]. }
  pose proof (best0_val_bound__dp_body_branches_k1 values i (retval_3 + 1) HB0 ltac:(lia)) as Hb0b.
  pose proof (best1_val_bound__dp_body_branches_k1 values i (retval_5 + 1) HB1v ltac:(lia)) as Hb1b.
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
  - split_pures.
    all: dump_pre_spatial.
    + lia.
    + lia.
    + lia.
    + exact PreH41.
    + lia.
    + lia.
    + lia.
    + lia.
    + lia.
    + lia.
    + lia.
    + rewrite zlength_replace__dp_body_branches_k1. lia.
    + exact PreH50.
    + exact PreH51.
    + exact PreH52.
    + exact PreH53.
    + intros k3 Hk3. pose proof (PreH14 k3 Hk3). pose proof (PreH10 k3 Hk3).
      pose proof (PreH3 k3 Hk3). lia.
    + lia.
    + lia.
    + lia.
    + exact PreH15.
    + exact PreH11.
    + exact PreH4.
    + intros r Hr.
      assert (H0 : Znth r (MaxBitInsert m0 retval (retval_3 + 1)) 0
                     = Z.max (Znth r m0 0) (retval_3 + 1)
                   \/ Znth r (MaxBitInsert m0 retval (retval_3 + 1)) 0 = Znth r m0 0).
      { destruct (Z.eq_dec r retval) as [He | Hne].
        - left. rewrite He. apply maxbitinsert_same__dp_body_branches_k1. lia.
        - right. apply maxbitinsert_diff__dp_body_branches_k1; lia. }
      assert (H1 : Znth r (MaxBitInsert m1 retval_2 (retval_5 + 1)) 0
                     = Z.max (Znth r m1 0) (retval_5 + 1)
                   \/ Znth r (MaxBitInsert m1 retval_2 (retval_5 + 1)) 0 = Znth r m1 0).
      { destruct (Z.eq_dec r retval_2) as [He | Hne].
        - left. rewrite He. apply maxbitinsert_same__dp_body_branches_k1. lia.
        - right. apply maxbitinsert_diff__dp_body_branches_k1; lia. }
      assert (HX : Znth r (MaxBitInsert mX retval_6 (Znth (i - 1) (replace_Znth i (retval_3 + 1) dp0_l) 0)) 0
                     = Z.max (Znth r mX 0) (Znth (i - 1) (replace_Znth i (retval_3 + 1) dp0_l) 0)
                   \/ Znth r (MaxBitInsert mX retval_6 (Znth (i - 1) (replace_Znth i (retval_3 + 1) dp0_l) 0)) 0
                     = Znth r mX 0).
      { destruct (Z.eq_dec r retval_6) as [He | Hne].
        - left. rewrite He. apply maxbitinsert_same__dp_body_branches_k1. lia.
        - right. apply maxbitinsert_diff__dp_body_branches_k1; lia. }
      pose proof (PreH61 r Hr). lia.
    + intros j Hj. destruct (Z.eq_dec j i) as [He | Hne].
      * rewrite He. rewrite Hdpi. exact HB0.
      * rewrite Hdpj by lia. apply PreH62; lia.
    + intros k4 Hk4. destruct (Z.eq_dec k4 i) as [He | Hne].
      * rewrite He. rewrite Hdpi. lia.
      * rewrite Hdpj by lia. apply PreH63; lia.
    + apply (bit0_model_insert__dp_body_branches_k1 values vals_l dp0_l
               (replace_Znth i (retval_3 + 1) dp0_l) m0 i nvals retval (retval_3 + 1));
        [exact PreH64 | exact Hsi | lia | intros j Hj; apply Hdpj; lia | exact Hdpi
        | exact PreH34 | lia | unfold MaxBitNeg; lia].
    + apply (bit1_model_insert__dp_body_branches_k1 values vals_l m1 i nvals retval_2 (retval_5 + 1));
        [exact PreH65 | exact Hsi | lia | exact PreH31 | lia | exact HB1v
        | unfold MaxBitNeg; lia].
    + replace (i + 1 - 1) with (i - 1 + 1) by lia.
      apply (bit0_model_insert__dp_body_branches_k1 values vals_l dp0_l
               (replace_Znth i (retval_3 + 1) dp0_l) mX (i - 1) nvals retval_6
               (Znth (i - 1) (replace_Znth i (retval_3 + 1) dp0_l) 0));
        [exact PreH66 | exact Hsi | lia | intros j Hj; apply Hdpj; lia | reflexivity
        | exact PreH5 | lia | unfold MaxBitNeg; lia].
    + apply (clamped_step_up__dp_body_branches_k1 dp0_l
               (replace_Znth i (retval_3 + 1) dp0_l) i best0 (retval_3 + 1));
        [exact PreH67 | lia | intros j Hj; apply Hdpj; lia | exact Hdpi | lia].
    + apply (clamped_best1_step__dp_body_branches_k1 values i best1 (retval_5 + 1));
        [exact PreH68 | lia | exact HB1v | lia].
    + replace (i + 1 - 1) with (i - 1 + 1) by lia.
      apply (clamped_step_up__dp_body_branches_k1 dp0_l
               (replace_Znth i (retval_3 + 1) dp0_l) (i - 1) best0_prefix
               (Znth (i - 1) (replace_Znth i (retval_3 + 1) dp0_l) 0));
        [exact PreH69 | lia | intros j Hj; apply Hdpj; lia | reflexivity | lia].
    + lia.
    + lia.
    + lia.
    + lia.
    + lia.
    + lia.
Qed.

Lemma proof_of_solver_entail_wit_12_4 : solver_entail_wit_12_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hci : Znth i c_l 0 = KeyAt values i) by (apply PreH50; lia).
  assert (Hcim : Znth (i - 1) c_l 0 = KeyAt values (i - 1)) by (apply PreH50; lia).
  rewrite Hci in PreH34, PreH31.
  rewrite Hcim in PreH5.
  assert (Hsi : StrictIncPrefix vals_l nvals) by (destruct PreH53 as [Hs _]; exact Hs).
  assert (Hlm0 : Zlength m0 = nvals + 1) by (destruct PreH64 as [Hz _]; exact Hz).
  assert (Hlm1 : Zlength m1 = nvals + 1) by (destruct PreH65 as [Hz _]; exact Hz).
  assert (HlmX : Zlength mX = nvals + 1) by (destruct PreH66 as [Hz _]; exact Hz).
  assert (Hdpi : Znth i (replace_Znth i (0 + 1) dp0_l) 0 = 0 + 1)
    by (apply Znth_replace_Znth_Same; lia).
  assert (Hdpj : forall j, 0 <= j < n -> j <> i ->
                 Znth j (replace_Znth i (0 + 1) dp0_l) 0 = Znth j dp0_l 0)
    by (intros j Hj Hne; apply Znth_replace_Znth_Diff; lia).
  assert (Hdpim : Znth (i - 1) (replace_Znth i (0 + 1) dp0_l) 0
                  = Znth (i - 1) dp0_l 0) by (apply Hdpj; lia).
  assert (Hdpimb : 1 <= Znth (i - 1) dp0_l 0 <= n) by (apply PreH63; lia).
  assert (HB0 : Best0EndingAt values i (0 + 1)).
  { replace (0 + 1) with (Z.max retval_3 0 + 1) by lia.
    apply (best0_step__dp_body_branches_k1 values vals_l dp0_l m0 i nvals retval retval_3);
      [lia | exact PreH53 | exact PreH62 | exact PreH64 | exact PreH34 | lia | exact PreH28]. }
  assert (HB1v : Best1EndingAt values i (retval_5 + 1)).
  { replace (retval_5 + 1) with (Z.max (Z.max retval_4 retval_5) 0 + 1) by lia.
    apply (best1_step__dp_body_branches_k1 values vals_l dp0_l m1 mX i nvals retval_2 retval_4 retval_5);
      [lia | exact PreH53 | exact PreH62 | exact PreH65 | exact PreH66 | exact PreH31 | lia
      | exact PreH23 | exact PreH19]. }
  pose proof (best0_val_bound__dp_body_branches_k1 values i (0 + 1) HB0 ltac:(lia)) as Hb0b.
  pose proof (best1_val_bound__dp_body_branches_k1 values i (retval_5 + 1) HB1v ltac:(lia)) as Hb1b.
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
  - split_pures.
    all: dump_pre_spatial.
    + lia.
    + lia.
    + lia.
    + exact PreH41.
    + lia.
    + lia.
    + lia.
    + lia.
    + lia.
    + lia.
    + lia.
    + rewrite zlength_replace__dp_body_branches_k1. lia.
    + exact PreH50.
    + exact PreH51.
    + exact PreH52.
    + exact PreH53.
    + intros k3 Hk3. pose proof (PreH14 k3 Hk3). pose proof (PreH10 k3 Hk3).
      pose proof (PreH3 k3 Hk3). lia.
    + lia.
    + lia.
    + lia.
    + exact PreH15.
    + exact PreH11.
    + exact PreH4.
    + intros r Hr.
      assert (H0 : Znth r (MaxBitInsert m0 retval (0 + 1)) 0
                     = Z.max (Znth r m0 0) (0 + 1)
                   \/ Znth r (MaxBitInsert m0 retval (0 + 1)) 0 = Znth r m0 0).
      { destruct (Z.eq_dec r retval) as [He | Hne].
        - left. rewrite He. apply maxbitinsert_same__dp_body_branches_k1. lia.
        - right. apply maxbitinsert_diff__dp_body_branches_k1; lia. }
      assert (H1 : Znth r (MaxBitInsert m1 retval_2 (retval_5 + 1)) 0
                     = Z.max (Znth r m1 0) (retval_5 + 1)
                   \/ Znth r (MaxBitInsert m1 retval_2 (retval_5 + 1)) 0 = Znth r m1 0).
      { destruct (Z.eq_dec r retval_2) as [He | Hne].
        - left. rewrite He. apply maxbitinsert_same__dp_body_branches_k1. lia.
        - right. apply maxbitinsert_diff__dp_body_branches_k1; lia. }
      assert (HX : Znth r (MaxBitInsert mX retval_6 (Znth (i - 1) (replace_Znth i (0 + 1) dp0_l) 0)) 0
                     = Z.max (Znth r mX 0) (Znth (i - 1) (replace_Znth i (0 + 1) dp0_l) 0)
                   \/ Znth r (MaxBitInsert mX retval_6 (Znth (i - 1) (replace_Znth i (0 + 1) dp0_l) 0)) 0
                     = Znth r mX 0).
      { destruct (Z.eq_dec r retval_6) as [He | Hne].
        - left. rewrite He. apply maxbitinsert_same__dp_body_branches_k1. lia.
        - right. apply maxbitinsert_diff__dp_body_branches_k1; lia. }
      pose proof (PreH61 r Hr). lia.
    + intros j Hj. destruct (Z.eq_dec j i) as [He | Hne].
      * rewrite He. rewrite Hdpi. exact HB0.
      * rewrite Hdpj by lia. apply PreH62; lia.
    + intros k4 Hk4. destruct (Z.eq_dec k4 i) as [He | Hne].
      * rewrite He. rewrite Hdpi. lia.
      * rewrite Hdpj by lia. apply PreH63; lia.
    + apply (bit0_model_insert__dp_body_branches_k1 values vals_l dp0_l
               (replace_Znth i (0 + 1) dp0_l) m0 i nvals retval (0 + 1));
        [exact PreH64 | exact Hsi | lia | intros j Hj; apply Hdpj; lia | exact Hdpi
        | exact PreH34 | lia | unfold MaxBitNeg; lia].
    + apply (bit1_model_insert__dp_body_branches_k1 values vals_l m1 i nvals retval_2 (retval_5 + 1));
        [exact PreH65 | exact Hsi | lia | exact PreH31 | lia | exact HB1v
        | unfold MaxBitNeg; lia].
    + replace (i + 1 - 1) with (i - 1 + 1) by lia.
      apply (bit0_model_insert__dp_body_branches_k1 values vals_l dp0_l
               (replace_Znth i (0 + 1) dp0_l) mX (i - 1) nvals retval_6
               (Znth (i - 1) (replace_Znth i (0 + 1) dp0_l) 0));
        [exact PreH66 | exact Hsi | lia | intros j Hj; apply Hdpj; lia | reflexivity
        | exact PreH5 | lia | unfold MaxBitNeg; lia].
    + apply (clamped_step_up__dp_body_branches_k1 dp0_l
               (replace_Znth i (0 + 1) dp0_l) i best0 (0 + 1));
        [exact PreH67 | lia | intros j Hj; apply Hdpj; lia | exact Hdpi | lia].
    + apply (clamped_best1_step__dp_body_branches_k1 values i best1 (retval_5 + 1));
        [exact PreH68 | lia | exact HB1v | lia].
    + replace (i + 1 - 1) with (i - 1 + 1) by lia.
      apply (clamped_step_up__dp_body_branches_k1 dp0_l
               (replace_Znth i (0 + 1) dp0_l) (i - 1) best0_prefix
               (Znth (i - 1) (replace_Znth i (0 + 1) dp0_l) 0));
        [exact PreH69 | lia | intros j Hj; apply Hdpj; lia | reflexivity | lia].
    + lia.
    + lia.
    + lia.
    + lia.
    + lia.
    + lia.
Qed.

Lemma proof_of_solver_entail_wit_12_5 : solver_entail_wit_12_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hci : Znth i c_l 0 = KeyAt values i) by (apply PreH50; lia).
  assert (Hcim : Znth (i - 1) c_l 0 = KeyAt values (i - 1)) by (apply PreH50; lia).
  rewrite Hci in PreH34, PreH31.
  rewrite Hcim in PreH5.
  assert (Hsi : StrictIncPrefix vals_l nvals) by (destruct PreH53 as [Hs _]; exact Hs).
  assert (Hlm0 : Zlength m0 = nvals + 1) by (destruct PreH64 as [Hz _]; exact Hz).
  assert (Hlm1 : Zlength m1 = nvals + 1) by (destruct PreH65 as [Hz _]; exact Hz).
  assert (HlmX : Zlength mX = nvals + 1) by (destruct PreH66 as [Hz _]; exact Hz).
  assert (Hdpi : Znth i (replace_Znth i (retval_3 + 1) dp0_l) 0 = retval_3 + 1)
    by (apply Znth_replace_Znth_Same; lia).
  assert (Hdpj : forall j, 0 <= j < n -> j <> i ->
                 Znth j (replace_Znth i (retval_3 + 1) dp0_l) 0 = Znth j dp0_l 0)
    by (intros j Hj Hne; apply Znth_replace_Znth_Diff; lia).
  assert (Hdpim : Znth (i - 1) (replace_Znth i (retval_3 + 1) dp0_l) 0
                  = Znth (i - 1) dp0_l 0) by (apply Hdpj; lia).
  assert (Hdpimb : 1 <= Znth (i - 1) dp0_l 0 <= n) by (apply PreH63; lia).
  assert (HB0 : Best0EndingAt values i (retval_3 + 1)).
  { replace (retval_3 + 1) with (Z.max retval_3 0 + 1) by lia.
    apply (best0_step__dp_body_branches_k1 values vals_l dp0_l m0 i nvals retval retval_3);
      [lia | exact PreH53 | exact PreH62 | exact PreH64 | exact PreH34 | lia | exact PreH28]. }
  assert (HB1v : Best1EndingAt values i (retval_4 + 1)).
  { replace (retval_4 + 1) with (Z.max (Z.max retval_4 retval_5) 0 + 1) by lia.
    apply (best1_step__dp_body_branches_k1 values vals_l dp0_l m1 mX i nvals retval_2 retval_4 retval_5);
      [lia | exact PreH53 | exact PreH62 | exact PreH65 | exact PreH66 | exact PreH31 | lia
      | exact PreH23 | exact PreH19]. }
  pose proof (best0_val_bound__dp_body_branches_k1 values i (retval_3 + 1) HB0 ltac:(lia)) as Hb0b.
  pose proof (best1_val_bound__dp_body_branches_k1 values i (retval_4 + 1) HB1v ltac:(lia)) as Hb1b.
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
  - split_pures.
    all: dump_pre_spatial.
    + lia.
    + lia.
    + lia.
    + exact PreH41.
    + lia.
    + lia.
    + lia.
    + lia.
    + lia.
    + lia.
    + lia.
    + rewrite zlength_replace__dp_body_branches_k1. lia.
    + exact PreH50.
    + exact PreH51.
    + exact PreH52.
    + exact PreH53.
    + intros k3 Hk3. pose proof (PreH14 k3 Hk3). pose proof (PreH10 k3 Hk3).
      pose proof (PreH3 k3 Hk3). lia.
    + lia.
    + lia.
    + lia.
    + exact PreH15.
    + exact PreH11.
    + exact PreH4.
    + intros r Hr.
      assert (H0 : Znth r (MaxBitInsert m0 retval (retval_3 + 1)) 0
                     = Z.max (Znth r m0 0) (retval_3 + 1)
                   \/ Znth r (MaxBitInsert m0 retval (retval_3 + 1)) 0 = Znth r m0 0).
      { destruct (Z.eq_dec r retval) as [He | Hne].
        - left. rewrite He. apply maxbitinsert_same__dp_body_branches_k1. lia.
        - right. apply maxbitinsert_diff__dp_body_branches_k1; lia. }
      assert (H1 : Znth r (MaxBitInsert m1 retval_2 (retval_4 + 1)) 0
                     = Z.max (Znth r m1 0) (retval_4 + 1)
                   \/ Znth r (MaxBitInsert m1 retval_2 (retval_4 + 1)) 0 = Znth r m1 0).
      { destruct (Z.eq_dec r retval_2) as [He | Hne].
        - left. rewrite He. apply maxbitinsert_same__dp_body_branches_k1. lia.
        - right. apply maxbitinsert_diff__dp_body_branches_k1; lia. }
      assert (HX : Znth r (MaxBitInsert mX retval_6 (Znth (i - 1) (replace_Znth i (retval_3 + 1) dp0_l) 0)) 0
                     = Z.max (Znth r mX 0) (Znth (i - 1) (replace_Znth i (retval_3 + 1) dp0_l) 0)
                   \/ Znth r (MaxBitInsert mX retval_6 (Znth (i - 1) (replace_Znth i (retval_3 + 1) dp0_l) 0)) 0
                     = Znth r mX 0).
      { destruct (Z.eq_dec r retval_6) as [He | Hne].
        - left. rewrite He. apply maxbitinsert_same__dp_body_branches_k1. lia.
        - right. apply maxbitinsert_diff__dp_body_branches_k1; lia. }
      pose proof (PreH61 r Hr). lia.
    + intros j Hj. destruct (Z.eq_dec j i) as [He | Hne].
      * rewrite He. rewrite Hdpi. exact HB0.
      * rewrite Hdpj by lia. apply PreH62; lia.
    + intros k4 Hk4. destruct (Z.eq_dec k4 i) as [He | Hne].
      * rewrite He. rewrite Hdpi. lia.
      * rewrite Hdpj by lia. apply PreH63; lia.
    + apply (bit0_model_insert__dp_body_branches_k1 values vals_l dp0_l
               (replace_Znth i (retval_3 + 1) dp0_l) m0 i nvals retval (retval_3 + 1));
        [exact PreH64 | exact Hsi | lia | intros j Hj; apply Hdpj; lia | exact Hdpi
        | exact PreH34 | lia | unfold MaxBitNeg; lia].
    + apply (bit1_model_insert__dp_body_branches_k1 values vals_l m1 i nvals retval_2 (retval_4 + 1));
        [exact PreH65 | exact Hsi | lia | exact PreH31 | lia | exact HB1v
        | unfold MaxBitNeg; lia].
    + replace (i + 1 - 1) with (i - 1 + 1) by lia.
      apply (bit0_model_insert__dp_body_branches_k1 values vals_l dp0_l
               (replace_Znth i (retval_3 + 1) dp0_l) mX (i - 1) nvals retval_6
               (Znth (i - 1) (replace_Znth i (retval_3 + 1) dp0_l) 0));
        [exact PreH66 | exact Hsi | lia | intros j Hj; apply Hdpj; lia | reflexivity
        | exact PreH5 | lia | unfold MaxBitNeg; lia].
    + apply (clamped_step_up__dp_body_branches_k1 dp0_l
               (replace_Znth i (retval_3 + 1) dp0_l) i best0 (retval_3 + 1));
        [exact PreH67 | lia | intros j Hj; apply Hdpj; lia | exact Hdpi | lia].
    + apply (clamped_best1_step__dp_body_branches_k1 values i best1 (retval_4 + 1));
        [exact PreH68 | lia | exact HB1v | lia].
    + replace (i + 1 - 1) with (i - 1 + 1) by lia.
      apply (clamped_step_up__dp_body_branches_k1 dp0_l
               (replace_Znth i (retval_3 + 1) dp0_l) (i - 1) best0_prefix
               (Znth (i - 1) (replace_Znth i (retval_3 + 1) dp0_l) 0));
        [exact PreH69 | lia | intros j Hj; apply Hdpj; lia | reflexivity | lia].
    + lia.
    + lia.
    + lia.
    + lia.
    + lia.
    + lia.
Qed.

Lemma proof_of_solver_entail_wit_12_6 : solver_entail_wit_12_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hci : Znth i c_l 0 = KeyAt values i) by (apply PreH50; lia).
  assert (Hcim : Znth (i - 1) c_l 0 = KeyAt values (i - 1)) by (apply PreH50; lia).
  rewrite Hci in PreH34, PreH31.
  rewrite Hcim in PreH5.
  assert (Hsi : StrictIncPrefix vals_l nvals) by (destruct PreH53 as [Hs _]; exact Hs).
  assert (Hlm0 : Zlength m0 = nvals + 1) by (destruct PreH64 as [Hz _]; exact Hz).
  assert (Hlm1 : Zlength m1 = nvals + 1) by (destruct PreH65 as [Hz _]; exact Hz).
  assert (HlmX : Zlength mX = nvals + 1) by (destruct PreH66 as [Hz _]; exact Hz).
  assert (Hdpi : Znth i (replace_Znth i (0 + 1) dp0_l) 0 = 0 + 1)
    by (apply Znth_replace_Znth_Same; lia).
  assert (Hdpj : forall j, 0 <= j < n -> j <> i ->
                 Znth j (replace_Znth i (0 + 1) dp0_l) 0 = Znth j dp0_l 0)
    by (intros j Hj Hne; apply Znth_replace_Znth_Diff; lia).
  assert (Hdpim : Znth (i - 1) (replace_Znth i (0 + 1) dp0_l) 0
                  = Znth (i - 1) dp0_l 0) by (apply Hdpj; lia).
  assert (Hdpimb : 1 <= Znth (i - 1) dp0_l 0 <= n) by (apply PreH63; lia).
  assert (HB0 : Best0EndingAt values i (0 + 1)).
  { replace (0 + 1) with (Z.max retval_3 0 + 1) by lia.
    apply (best0_step__dp_body_branches_k1 values vals_l dp0_l m0 i nvals retval retval_3);
      [lia | exact PreH53 | exact PreH62 | exact PreH64 | exact PreH34 | lia | exact PreH28]. }
  assert (HB1v : Best1EndingAt values i (retval_4 + 1)).
  { replace (retval_4 + 1) with (Z.max (Z.max retval_4 retval_5) 0 + 1) by lia.
    apply (best1_step__dp_body_branches_k1 values vals_l dp0_l m1 mX i nvals retval_2 retval_4 retval_5);
      [lia | exact PreH53 | exact PreH62 | exact PreH65 | exact PreH66 | exact PreH31 | lia
      | exact PreH23 | exact PreH19]. }
  pose proof (best0_val_bound__dp_body_branches_k1 values i (0 + 1) HB0 ltac:(lia)) as Hb0b.
  pose proof (best1_val_bound__dp_body_branches_k1 values i (retval_4 + 1) HB1v ltac:(lia)) as Hb1b.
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
  - split_pures.
    all: dump_pre_spatial.
    + lia.
    + lia.
    + lia.
    + exact PreH41.
    + lia.
    + lia.
    + lia.
    + lia.
    + lia.
    + lia.
    + lia.
    + rewrite zlength_replace__dp_body_branches_k1. lia.
    + exact PreH50.
    + exact PreH51.
    + exact PreH52.
    + exact PreH53.
    + intros k3 Hk3. pose proof (PreH14 k3 Hk3). pose proof (PreH10 k3 Hk3).
      pose proof (PreH3 k3 Hk3). lia.
    + lia.
    + lia.
    + lia.
    + exact PreH15.
    + exact PreH11.
    + exact PreH4.
    + intros r Hr.
      assert (H0 : Znth r (MaxBitInsert m0 retval (0 + 1)) 0
                     = Z.max (Znth r m0 0) (0 + 1)
                   \/ Znth r (MaxBitInsert m0 retval (0 + 1)) 0 = Znth r m0 0).
      { destruct (Z.eq_dec r retval) as [He | Hne].
        - left. rewrite He. apply maxbitinsert_same__dp_body_branches_k1. lia.
        - right. apply maxbitinsert_diff__dp_body_branches_k1; lia. }
      assert (H1 : Znth r (MaxBitInsert m1 retval_2 (retval_4 + 1)) 0
                     = Z.max (Znth r m1 0) (retval_4 + 1)
                   \/ Znth r (MaxBitInsert m1 retval_2 (retval_4 + 1)) 0 = Znth r m1 0).
      { destruct (Z.eq_dec r retval_2) as [He | Hne].
        - left. rewrite He. apply maxbitinsert_same__dp_body_branches_k1. lia.
        - right. apply maxbitinsert_diff__dp_body_branches_k1; lia. }
      assert (HX : Znth r (MaxBitInsert mX retval_6 (Znth (i - 1) (replace_Znth i (0 + 1) dp0_l) 0)) 0
                     = Z.max (Znth r mX 0) (Znth (i - 1) (replace_Znth i (0 + 1) dp0_l) 0)
                   \/ Znth r (MaxBitInsert mX retval_6 (Znth (i - 1) (replace_Znth i (0 + 1) dp0_l) 0)) 0
                     = Znth r mX 0).
      { destruct (Z.eq_dec r retval_6) as [He | Hne].
        - left. rewrite He. apply maxbitinsert_same__dp_body_branches_k1. lia.
        - right. apply maxbitinsert_diff__dp_body_branches_k1; lia. }
      pose proof (PreH61 r Hr). lia.
    + intros j Hj. destruct (Z.eq_dec j i) as [He | Hne].
      * rewrite He. rewrite Hdpi. exact HB0.
      * rewrite Hdpj by lia. apply PreH62; lia.
    + intros k4 Hk4. destruct (Z.eq_dec k4 i) as [He | Hne].
      * rewrite He. rewrite Hdpi. lia.
      * rewrite Hdpj by lia. apply PreH63; lia.
    + apply (bit0_model_insert__dp_body_branches_k1 values vals_l dp0_l
               (replace_Znth i (0 + 1) dp0_l) m0 i nvals retval (0 + 1));
        [exact PreH64 | exact Hsi | lia | intros j Hj; apply Hdpj; lia | exact Hdpi
        | exact PreH34 | lia | unfold MaxBitNeg; lia].
    + apply (bit1_model_insert__dp_body_branches_k1 values vals_l m1 i nvals retval_2 (retval_4 + 1));
        [exact PreH65 | exact Hsi | lia | exact PreH31 | lia | exact HB1v
        | unfold MaxBitNeg; lia].
    + replace (i + 1 - 1) with (i - 1 + 1) by lia.
      apply (bit0_model_insert__dp_body_branches_k1 values vals_l dp0_l
               (replace_Znth i (0 + 1) dp0_l) mX (i - 1) nvals retval_6
               (Znth (i - 1) (replace_Znth i (0 + 1) dp0_l) 0));
        [exact PreH66 | exact Hsi | lia | intros j Hj; apply Hdpj; lia | reflexivity
        | exact PreH5 | lia | unfold MaxBitNeg; lia].
    + apply (clamped_step_up__dp_body_branches_k1 dp0_l
               (replace_Znth i (0 + 1) dp0_l) i best0 (0 + 1));
        [exact PreH67 | lia | intros j Hj; apply Hdpj; lia | exact Hdpi | lia].
    + apply (clamped_best1_step__dp_body_branches_k1 values i best1 (retval_4 + 1));
        [exact PreH68 | lia | exact HB1v | lia].
    + replace (i + 1 - 1) with (i - 1 + 1) by lia.
      apply (clamped_step_up__dp_body_branches_k1 dp0_l
               (replace_Znth i (0 + 1) dp0_l) (i - 1) best0_prefix
               (Znth (i - 1) (replace_Znth i (0 + 1) dp0_l) 0));
        [exact PreH69 | lia | intros j Hj; apply Hdpj; lia | reflexivity | lia].
    + lia.
    + lia.
    + lia.
    + lia.
    + lia.
    + lia.
Qed.

Lemma proof_of_solver_entail_wit_12_7 : solver_entail_wit_12_7.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hci : Znth i c_l 0 = KeyAt values i) by (apply PreH50; lia).
  assert (Hcim : Znth (i - 1) c_l 0 = KeyAt values (i - 1)) by (apply PreH50; lia).
  rewrite Hci in PreH34, PreH31.
  rewrite Hcim in PreH5.
  assert (Hsi : StrictIncPrefix vals_l nvals) by (destruct PreH53 as [Hs _]; exact Hs).
  assert (Hlm0 : Zlength m0 = nvals + 1) by (destruct PreH64 as [Hz _]; exact Hz).
  assert (Hlm1 : Zlength m1 = nvals + 1) by (destruct PreH65 as [Hz _]; exact Hz).
  assert (HlmX : Zlength mX = nvals + 1) by (destruct PreH66 as [Hz _]; exact Hz).
  assert (Hdpi : Znth i (replace_Znth i (retval_3 + 1) dp0_l) 0 = retval_3 + 1)
    by (apply Znth_replace_Znth_Same; lia).
  assert (Hdpj : forall j, 0 <= j < n -> j <> i ->
                 Znth j (replace_Znth i (retval_3 + 1) dp0_l) 0 = Znth j dp0_l 0)
    by (intros j Hj Hne; apply Znth_replace_Znth_Diff; lia).
  assert (Hdpim : Znth (i - 1) (replace_Znth i (retval_3 + 1) dp0_l) 0
                  = Znth (i - 1) dp0_l 0) by (apply Hdpj; lia).
  assert (Hdpimb : 1 <= Znth (i - 1) dp0_l 0 <= n) by (apply PreH63; lia).
  assert (HB0 : Best0EndingAt values i (retval_3 + 1)).
  { replace (retval_3 + 1) with (Z.max retval_3 0 + 1) by lia.
    apply (best0_step__dp_body_branches_k1 values vals_l dp0_l m0 i nvals retval retval_3);
      [lia | exact PreH53 | exact PreH62 | exact PreH64 | exact PreH34 | lia | exact PreH28]. }
  assert (HB1v : Best1EndingAt values i (0 + 1)).
  { replace (0 + 1) with (Z.max (Z.max retval_4 retval_5) 0 + 1) by lia.
    apply (best1_step__dp_body_branches_k1 values vals_l dp0_l m1 mX i nvals retval_2 retval_4 retval_5);
      [lia | exact PreH53 | exact PreH62 | exact PreH65 | exact PreH66 | exact PreH31 | lia
      | exact PreH23 | exact PreH19]. }
  pose proof (best0_val_bound__dp_body_branches_k1 values i (retval_3 + 1) HB0 ltac:(lia)) as Hb0b.
  pose proof (best1_val_bound__dp_body_branches_k1 values i (0 + 1) HB1v ltac:(lia)) as Hb1b.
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
  - split_pures.
    all: dump_pre_spatial.
    + lia.
    + lia.
    + lia.
    + exact PreH41.
    + lia.
    + lia.
    + lia.
    + lia.
    + lia.
    + lia.
    + lia.
    + rewrite zlength_replace__dp_body_branches_k1. lia.
    + exact PreH50.
    + exact PreH51.
    + exact PreH52.
    + exact PreH53.
    + intros k3 Hk3. pose proof (PreH14 k3 Hk3). pose proof (PreH10 k3 Hk3).
      pose proof (PreH3 k3 Hk3). lia.
    + lia.
    + lia.
    + lia.
    + exact PreH15.
    + exact PreH11.
    + exact PreH4.
    + intros r Hr.
      assert (H0 : Znth r (MaxBitInsert m0 retval (retval_3 + 1)) 0
                     = Z.max (Znth r m0 0) (retval_3 + 1)
                   \/ Znth r (MaxBitInsert m0 retval (retval_3 + 1)) 0 = Znth r m0 0).
      { destruct (Z.eq_dec r retval) as [He | Hne].
        - left. rewrite He. apply maxbitinsert_same__dp_body_branches_k1. lia.
        - right. apply maxbitinsert_diff__dp_body_branches_k1; lia. }
      assert (H1 : Znth r (MaxBitInsert m1 retval_2 (0 + 1)) 0
                     = Z.max (Znth r m1 0) (0 + 1)
                   \/ Znth r (MaxBitInsert m1 retval_2 (0 + 1)) 0 = Znth r m1 0).
      { destruct (Z.eq_dec r retval_2) as [He | Hne].
        - left. rewrite He. apply maxbitinsert_same__dp_body_branches_k1. lia.
        - right. apply maxbitinsert_diff__dp_body_branches_k1; lia. }
      assert (HX : Znth r (MaxBitInsert mX retval_6 (Znth (i - 1) (replace_Znth i (retval_3 + 1) dp0_l) 0)) 0
                     = Z.max (Znth r mX 0) (Znth (i - 1) (replace_Znth i (retval_3 + 1) dp0_l) 0)
                   \/ Znth r (MaxBitInsert mX retval_6 (Znth (i - 1) (replace_Znth i (retval_3 + 1) dp0_l) 0)) 0
                     = Znth r mX 0).
      { destruct (Z.eq_dec r retval_6) as [He | Hne].
        - left. rewrite He. apply maxbitinsert_same__dp_body_branches_k1. lia.
        - right. apply maxbitinsert_diff__dp_body_branches_k1; lia. }
      pose proof (PreH61 r Hr). lia.
    + intros j Hj. destruct (Z.eq_dec j i) as [He | Hne].
      * rewrite He. rewrite Hdpi. exact HB0.
      * rewrite Hdpj by lia. apply PreH62; lia.
    + intros k4 Hk4. destruct (Z.eq_dec k4 i) as [He | Hne].
      * rewrite He. rewrite Hdpi. lia.
      * rewrite Hdpj by lia. apply PreH63; lia.
    + apply (bit0_model_insert__dp_body_branches_k1 values vals_l dp0_l
               (replace_Znth i (retval_3 + 1) dp0_l) m0 i nvals retval (retval_3 + 1));
        [exact PreH64 | exact Hsi | lia | intros j Hj; apply Hdpj; lia | exact Hdpi
        | exact PreH34 | lia | unfold MaxBitNeg; lia].
    + apply (bit1_model_insert__dp_body_branches_k1 values vals_l m1 i nvals retval_2 (0 + 1));
        [exact PreH65 | exact Hsi | lia | exact PreH31 | lia | exact HB1v
        | unfold MaxBitNeg; lia].
    + replace (i + 1 - 1) with (i - 1 + 1) by lia.
      apply (bit0_model_insert__dp_body_branches_k1 values vals_l dp0_l
               (replace_Znth i (retval_3 + 1) dp0_l) mX (i - 1) nvals retval_6
               (Znth (i - 1) (replace_Znth i (retval_3 + 1) dp0_l) 0));
        [exact PreH66 | exact Hsi | lia | intros j Hj; apply Hdpj; lia | reflexivity
        | exact PreH5 | lia | unfold MaxBitNeg; lia].
    + apply (clamped_step_up__dp_body_branches_k1 dp0_l
               (replace_Znth i (retval_3 + 1) dp0_l) i best0 (retval_3 + 1));
        [exact PreH67 | lia | intros j Hj; apply Hdpj; lia | exact Hdpi | lia].
    + apply (clamped_best1_step__dp_body_branches_k1 values i best1 (0 + 1));
        [exact PreH68 | lia | exact HB1v | lia].
    + replace (i + 1 - 1) with (i - 1 + 1) by lia.
      apply (clamped_step_up__dp_body_branches_k1 dp0_l
               (replace_Znth i (retval_3 + 1) dp0_l) (i - 1) best0_prefix
               (Znth (i - 1) (replace_Znth i (retval_3 + 1) dp0_l) 0));
        [exact PreH69 | lia | intros j Hj; apply Hdpj; lia | reflexivity | lia].
    + lia.
    + lia.
    + lia.
    + lia.
    + lia.
    + lia.
Qed.
