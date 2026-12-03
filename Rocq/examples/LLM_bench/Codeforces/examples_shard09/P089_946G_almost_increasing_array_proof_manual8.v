From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Import P089_946G_almost_increasing_array_goal.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Import P089_946G_almost_increasing_array_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_lib.
Local Open Scope sac.



Lemma proof_of_solver_entail_wit_12_50 : solver_entail_wit_12_50.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hlm0 : Zlength m0 = nvals + 1) by exact (proj1 PreH64).
  assert (Hlm1 : Zlength m1 = nvals + 1) by exact (proj1 PreH65).
  assert (HlmX : Zlength mX = nvals + 1) by exact (proj1 PreH66).
  pose proof (dp_step_core__dp_body_branches_k5
                values vals_l c_l dp0_l m0 m1 mX nvals i
                retval retval_2 retval_6 retval_3 retval_4 retval_5
                (0 + 1) (retval_5 + 1)
                (replace_Znth i (0 + 1) dp0_l)
                ltac:(lia) ltac:(lia) PreH53
                ltac:(rewrite <- PreH40; exact PreH50)
                PreH62 PreH64 PreH65 PreH66 PreH34 PreH31 PreH5
                ltac:(lia) ltac:(lia) ltac:(lia)
                PreH28 PreH23 PreH19 ltac:(lia) ltac:(lia) eq_refl) as Hcore.
  destruct Hcore as [Hbest0 [Hbest1 [Hd0b [Hd1b [Hnew [Hagree [Hlen'
                    [Hdp' [Hm0' [Hm1' HmX']]]]]]]]]].
  assert (HdXv : Znth (i - 1) (replace_Znth i (0 + 1) dp0_l) 0
                 = Znth (i - 1) dp0_l 0) by (apply Hagree; lia).
  assert (HdXb : 1 <= Znth (i - 1) dp0_l 0 <= n) by (apply PreH63; lia).
  assert (HdpB : forall k_4 : Z, 0 <= k_4 < i + 1 ->
            1 <= Znth k_4 (replace_Znth i (0 + 1) dp0_l) 0 <= n).
  { intros k Hk. destruct (Z.eq_dec k i) as [-> | Hne].
    - rewrite Hnew. lia.
    - rewrite Hagree by lia. apply PreH63; lia. }
  assert (Hbitb : forall k_3 : Z, 0 <= k_3 < nvals + 1 ->
            (((-1000000000 <= Znth k_3 bit_l1_3 0 <= 1000000000 /\
               -1000000000 <= Znth k_3 bit_l1_2 0) /\
              Znth k_3 bit_l1_2 0 <= 1000000000) /\
             -1000000000 <= Znth k_3 bit_l1 0) /\
            Znth k_3 bit_l1 0 <= 1000000000).
  { intros k Hk. pose proof (PreH14 k Hk). pose proof (PreH10 k Hk).
    pose proof (PreH3 k Hk). lia. }
  assert (Hmb : forall r : Z, 0 <= r <= nvals ->
            (((-1000000000 <=
               Znth r (MaxBitInsert m0 retval (0 + 1)) 0 <= n /\
               -1000000000 <=
               Znth r (MaxBitInsert m1 retval_2 (retval_5 + 1)) 0) /\
              Znth r (MaxBitInsert m1 retval_2 (retval_5 + 1)) 0 <= n) /\
             -1000000000 <=
             Znth r (MaxBitInsert mX retval_6
                       (Znth (i - 1) (replace_Znth i (0 + 1) dp0_l) 0)) 0) /\
            Znth r (MaxBitInsert mX retval_6
                      (Znth (i - 1) (replace_Znth i (0 + 1) dp0_l) 0)) 0
            <= n).
  { intros r Hr. pose proof (PreH61 r Hr) as Hb.
    pose proof (maxbitinsert_bounds__dp_body_branches_k5 m0 retval (0 + 1) r
                  (-1000000000) n ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as B0.
    pose proof (maxbitinsert_bounds__dp_body_branches_k5 m1 retval_2 (retval_5 + 1) r
                  (-1000000000) n ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as B1.
    pose proof (maxbitinsert_bounds__dp_body_branches_k5 mX retval_6
                  (Znth (i - 1) (replace_Znth i (0 + 1) dp0_l) 0) r
                  (-1000000000) n ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as BX.
    lia. }
  assert (HmX2 : Bit0Model values vals_l (replace_Znth i (0 + 1) dp0_l)
                   (MaxBitInsert mX retval_6
                      (Znth (i - 1) (replace_Znth i (0 + 1) dp0_l) 0))
                   (i + 1 - 1) nvals).
  { replace (i + 1 - 1) with i by lia. exact HmX'. }
  assert (Hcp1 : ClampedPrefixMax (replace_Znth i (0 + 1) dp0_l)
                   (i + 1) (0 + 1)).
  { apply (clamped_step__dp_body_branches_k5 dp0_l
             (replace_Znth i (0 + 1) dp0_l) i best0 (0 + 1) (0 + 1)
             PreH67 Hagree Hnew ltac:(lia) ltac:(lia)).
    left. split; [reflexivity | lia]. }
  assert (Hcb1 : ClampedBest1Upto values (i + 1) best1).
  { apply (clamped_best1_step__dp_body_branches_k5 values i best1 (retval_5 + 1) best1
             PreH68 Hbest1 ltac:(lia) ltac:(lia)).
    right. split; [reflexivity | lia]. }
  assert (Hcp2 : ClampedPrefixMax (replace_Znth i (0 + 1) dp0_l)
                   (i + 1 - 1) best0_prefix).
  { replace (i + 1 - 1) with (i - 1 + 1) by lia.
    apply (clamped_step__dp_body_branches_k5 dp0_l
             (replace_Znth i (0 + 1) dp0_l) (i - 1) best0_prefix
             (Znth (i - 1) (replace_Znth i (0 + 1) dp0_l) 0) best0_prefix
             PreH69 ltac:(intros j Hj; apply Hagree; lia) eq_refl ltac:(lia) ltac:(lia)).
    right. split; [reflexivity | exact PreH1]. }
  assert (Hdpl : Zlength (replace_Znth i (0 + 1) dp0_l) = n) by lia.
  assert (Hbb : forall k_3 : Z, 0 <= k_3 < nvals + 1 ->
    (((-1000000000 <= Znth k_3 bit_l1 0 <= 1000000000 /\
       -1000000000 <= Znth k_3 bit_l1_2 0) /\ Znth k_3 bit_l1_2 0 <= 1000000000) /\
     -1000000000 <= Znth k_3 bit_l1_3 0) /\ Znth k_3 bit_l1_3 0 <= 1000000000).
  { intros k3 Hk3. pose proof (PreH14 k3 Hk3). pose proof (PreH10 k3 Hk3).
    pose proof (PreH3 k3 Hk3). lia. }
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
  - repeat cancel.
  - split_pures; dump_pre_spatial; first [assumption | lia].
Qed.

Lemma proof_of_solver_entail_wit_12_51 : solver_entail_wit_12_51.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hlm0 : Zlength m0 = nvals + 1) by exact (proj1 PreH64).
  assert (Hlm1 : Zlength m1 = nvals + 1) by exact (proj1 PreH65).
  assert (HlmX : Zlength mX = nvals + 1) by exact (proj1 PreH66).
  pose proof (dp_step_core__dp_body_branches_k5
                values vals_l c_l dp0_l m0 m1 mX nvals i
                retval retval_2 retval_6 retval_3 retval_4 retval_5
                (retval_3 + 1) (retval_5 + 1)
                (replace_Znth i (retval_3 + 1) dp0_l)
                ltac:(lia) ltac:(lia) PreH53
                ltac:(rewrite <- PreH40; exact PreH50)
                PreH62 PreH64 PreH65 PreH66 PreH34 PreH31 PreH5
                ltac:(lia) ltac:(lia) ltac:(lia)
                PreH28 PreH23 PreH19 ltac:(lia) ltac:(lia) eq_refl) as Hcore.
  destruct Hcore as [Hbest0 [Hbest1 [Hd0b [Hd1b [Hnew [Hagree [Hlen'
                    [Hdp' [Hm0' [Hm1' HmX']]]]]]]]]].
  assert (HdXv : Znth (i - 1) (replace_Znth i (retval_3 + 1) dp0_l) 0
                 = Znth (i - 1) dp0_l 0) by (apply Hagree; lia).
  assert (HdXb : 1 <= Znth (i - 1) dp0_l 0 <= n) by (apply PreH63; lia).
  assert (HdpB : forall k_4 : Z, 0 <= k_4 < i + 1 ->
            1 <= Znth k_4 (replace_Znth i (retval_3 + 1) dp0_l) 0 <= n).
  { intros k Hk. destruct (Z.eq_dec k i) as [-> | Hne].
    - rewrite Hnew. lia.
    - rewrite Hagree by lia. apply PreH63; lia. }
  assert (Hbitb : forall k_3 : Z, 0 <= k_3 < nvals + 1 ->
            (((-1000000000 <= Znth k_3 bit_l1_3 0 <= 1000000000 /\
               -1000000000 <= Znth k_3 bit_l1_2 0) /\
              Znth k_3 bit_l1_2 0 <= 1000000000) /\
             -1000000000 <= Znth k_3 bit_l1 0) /\
            Znth k_3 bit_l1 0 <= 1000000000).
  { intros k Hk. pose proof (PreH14 k Hk). pose proof (PreH10 k Hk).
    pose proof (PreH3 k Hk). lia. }
  assert (Hmb : forall r : Z, 0 <= r <= nvals ->
            (((-1000000000 <=
               Znth r (MaxBitInsert m0 retval (retval_3 + 1)) 0 <= n /\
               -1000000000 <=
               Znth r (MaxBitInsert m1 retval_2 (retval_5 + 1)) 0) /\
              Znth r (MaxBitInsert m1 retval_2 (retval_5 + 1)) 0 <= n) /\
             -1000000000 <=
             Znth r (MaxBitInsert mX retval_6
                       (Znth (i - 1) (replace_Znth i (retval_3 + 1) dp0_l) 0)) 0) /\
            Znth r (MaxBitInsert mX retval_6
                      (Znth (i - 1) (replace_Znth i (retval_3 + 1) dp0_l) 0)) 0
            <= n).
  { intros r Hr. pose proof (PreH61 r Hr) as Hb.
    pose proof (maxbitinsert_bounds__dp_body_branches_k5 m0 retval (retval_3 + 1) r
                  (-1000000000) n ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as B0.
    pose proof (maxbitinsert_bounds__dp_body_branches_k5 m1 retval_2 (retval_5 + 1) r
                  (-1000000000) n ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as B1.
    pose proof (maxbitinsert_bounds__dp_body_branches_k5 mX retval_6
                  (Znth (i - 1) (replace_Znth i (retval_3 + 1) dp0_l) 0) r
                  (-1000000000) n ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as BX.
    lia. }
  assert (HmX2 : Bit0Model values vals_l (replace_Znth i (retval_3 + 1) dp0_l)
                   (MaxBitInsert mX retval_6
                      (Znth (i - 1) (replace_Znth i (retval_3 + 1) dp0_l) 0))
                   (i + 1 - 1) nvals).
  { replace (i + 1 - 1) with i by lia. exact HmX'. }
  assert (Hcp1 : ClampedPrefixMax (replace_Znth i (retval_3 + 1) dp0_l)
                   (i + 1) (retval_3 + 1)).
  { apply (clamped_step__dp_body_branches_k5 dp0_l
             (replace_Znth i (retval_3 + 1) dp0_l) i best0 (retval_3 + 1) (retval_3 + 1)
             PreH67 Hagree Hnew ltac:(lia) ltac:(lia)).
    left. split; [reflexivity | lia]. }
  assert (Hcb1 : ClampedBest1Upto values (i + 1) best1).
  { apply (clamped_best1_step__dp_body_branches_k5 values i best1 (retval_5 + 1) best1
             PreH68 Hbest1 ltac:(lia) ltac:(lia)).
    right. split; [reflexivity | lia]. }
  assert (Hcp2 : ClampedPrefixMax (replace_Znth i (retval_3 + 1) dp0_l)
                   (i + 1 - 1) best0_prefix).
  { replace (i + 1 - 1) with (i - 1 + 1) by lia.
    apply (clamped_step__dp_body_branches_k5 dp0_l
             (replace_Znth i (retval_3 + 1) dp0_l) (i - 1) best0_prefix
             (Znth (i - 1) (replace_Znth i (retval_3 + 1) dp0_l) 0) best0_prefix
             PreH69 ltac:(intros j Hj; apply Hagree; lia) eq_refl ltac:(lia) ltac:(lia)).
    right. split; [reflexivity | exact PreH1]. }
  assert (Hdpl : Zlength (replace_Znth i (retval_3 + 1) dp0_l) = n) by lia.
  assert (Hbb : forall k_3 : Z, 0 <= k_3 < nvals + 1 ->
    (((-1000000000 <= Znth k_3 bit_l1 0 <= 1000000000 /\
       -1000000000 <= Znth k_3 bit_l1_2 0) /\ Znth k_3 bit_l1_2 0 <= 1000000000) /\
     -1000000000 <= Znth k_3 bit_l1_3 0) /\ Znth k_3 bit_l1_3 0 <= 1000000000).
  { intros k3 Hk3. pose proof (PreH14 k3 Hk3). pose proof (PreH10 k3 Hk3).
    pose proof (PreH3 k3 Hk3). lia. }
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
  - repeat cancel.
  - split_pures; dump_pre_spatial; first [assumption | lia].
Qed.

Lemma proof_of_solver_entail_wit_12_52 : solver_entail_wit_12_52.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hlm0 : Zlength m0 = nvals + 1) by exact (proj1 PreH64).
  assert (Hlm1 : Zlength m1 = nvals + 1) by exact (proj1 PreH65).
  assert (HlmX : Zlength mX = nvals + 1) by exact (proj1 PreH66).
  pose proof (dp_step_core__dp_body_branches_k5
                values vals_l c_l dp0_l m0 m1 mX nvals i
                retval retval_2 retval_6 retval_3 retval_4 retval_5
                (0 + 1) (retval_5 + 1)
                (replace_Znth i (0 + 1) dp0_l)
                ltac:(lia) ltac:(lia) PreH53
                ltac:(rewrite <- PreH40; exact PreH50)
                PreH62 PreH64 PreH65 PreH66 PreH34 PreH31 PreH5
                ltac:(lia) ltac:(lia) ltac:(lia)
                PreH28 PreH23 PreH19 ltac:(lia) ltac:(lia) eq_refl) as Hcore.
  destruct Hcore as [Hbest0 [Hbest1 [Hd0b [Hd1b [Hnew [Hagree [Hlen'
                    [Hdp' [Hm0' [Hm1' HmX']]]]]]]]]].
  assert (HdXv : Znth (i - 1) (replace_Znth i (0 + 1) dp0_l) 0
                 = Znth (i - 1) dp0_l 0) by (apply Hagree; lia).
  assert (HdXb : 1 <= Znth (i - 1) dp0_l 0 <= n) by (apply PreH63; lia).
  assert (HdpB : forall k_4 : Z, 0 <= k_4 < i + 1 ->
            1 <= Znth k_4 (replace_Znth i (0 + 1) dp0_l) 0 <= n).
  { intros k Hk. destruct (Z.eq_dec k i) as [-> | Hne].
    - rewrite Hnew. lia.
    - rewrite Hagree by lia. apply PreH63; lia. }
  assert (Hbitb : forall k_3 : Z, 0 <= k_3 < nvals + 1 ->
            (((-1000000000 <= Znth k_3 bit_l1_3 0 <= 1000000000 /\
               -1000000000 <= Znth k_3 bit_l1_2 0) /\
              Znth k_3 bit_l1_2 0 <= 1000000000) /\
             -1000000000 <= Znth k_3 bit_l1 0) /\
            Znth k_3 bit_l1 0 <= 1000000000).
  { intros k Hk. pose proof (PreH14 k Hk). pose proof (PreH10 k Hk).
    pose proof (PreH3 k Hk). lia. }
  assert (Hmb : forall r : Z, 0 <= r <= nvals ->
            (((-1000000000 <=
               Znth r (MaxBitInsert m0 retval (0 + 1)) 0 <= n /\
               -1000000000 <=
               Znth r (MaxBitInsert m1 retval_2 (retval_5 + 1)) 0) /\
              Znth r (MaxBitInsert m1 retval_2 (retval_5 + 1)) 0 <= n) /\
             -1000000000 <=
             Znth r (MaxBitInsert mX retval_6
                       (Znth (i - 1) (replace_Znth i (0 + 1) dp0_l) 0)) 0) /\
            Znth r (MaxBitInsert mX retval_6
                      (Znth (i - 1) (replace_Znth i (0 + 1) dp0_l) 0)) 0
            <= n).
  { intros r Hr. pose proof (PreH61 r Hr) as Hb.
    pose proof (maxbitinsert_bounds__dp_body_branches_k5 m0 retval (0 + 1) r
                  (-1000000000) n ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as B0.
    pose proof (maxbitinsert_bounds__dp_body_branches_k5 m1 retval_2 (retval_5 + 1) r
                  (-1000000000) n ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as B1.
    pose proof (maxbitinsert_bounds__dp_body_branches_k5 mX retval_6
                  (Znth (i - 1) (replace_Znth i (0 + 1) dp0_l) 0) r
                  (-1000000000) n ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as BX.
    lia. }
  assert (HmX2 : Bit0Model values vals_l (replace_Znth i (0 + 1) dp0_l)
                   (MaxBitInsert mX retval_6
                      (Znth (i - 1) (replace_Znth i (0 + 1) dp0_l) 0))
                   (i + 1 - 1) nvals).
  { replace (i + 1 - 1) with i by lia. exact HmX'. }
  assert (Hcp1 : ClampedPrefixMax (replace_Znth i (0 + 1) dp0_l)
                   (i + 1) (0 + 1)).
  { apply (clamped_step__dp_body_branches_k5 dp0_l
             (replace_Znth i (0 + 1) dp0_l) i best0 (0 + 1) (0 + 1)
             PreH67 Hagree Hnew ltac:(lia) ltac:(lia)).
    left. split; [reflexivity | lia]. }
  assert (Hcb1 : ClampedBest1Upto values (i + 1) best1).
  { apply (clamped_best1_step__dp_body_branches_k5 values i best1 (retval_5 + 1) best1
             PreH68 Hbest1 ltac:(lia) ltac:(lia)).
    right. split; [reflexivity | lia]. }
  assert (Hcp2 : ClampedPrefixMax (replace_Znth i (0 + 1) dp0_l)
                   (i + 1 - 1) best0_prefix).
  { replace (i + 1 - 1) with (i - 1 + 1) by lia.
    apply (clamped_step__dp_body_branches_k5 dp0_l
             (replace_Znth i (0 + 1) dp0_l) (i - 1) best0_prefix
             (Znth (i - 1) (replace_Znth i (0 + 1) dp0_l) 0) best0_prefix
             PreH69 ltac:(intros j Hj; apply Hagree; lia) eq_refl ltac:(lia) ltac:(lia)).
    right. split; [reflexivity | exact PreH1]. }
  assert (Hdpl : Zlength (replace_Znth i (0 + 1) dp0_l) = n) by lia.
  assert (Hbb : forall k_3 : Z, 0 <= k_3 < nvals + 1 ->
    (((-1000000000 <= Znth k_3 bit_l1 0 <= 1000000000 /\
       -1000000000 <= Znth k_3 bit_l1_2 0) /\ Znth k_3 bit_l1_2 0 <= 1000000000) /\
     -1000000000 <= Znth k_3 bit_l1_3 0) /\ Znth k_3 bit_l1_3 0 <= 1000000000).
  { intros k3 Hk3. pose proof (PreH14 k3 Hk3). pose proof (PreH10 k3 Hk3).
    pose proof (PreH3 k3 Hk3). lia. }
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
  - repeat cancel.
  - split_pures; dump_pre_spatial; first [assumption | lia].
Qed.

Lemma proof_of_solver_entail_wit_12_53 : solver_entail_wit_12_53.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hlm0 : Zlength m0 = nvals + 1) by exact (proj1 PreH64).
  assert (Hlm1 : Zlength m1 = nvals + 1) by exact (proj1 PreH65).
  assert (HlmX : Zlength mX = nvals + 1) by exact (proj1 PreH66).
  pose proof (dp_step_core__dp_body_branches_k5
                values vals_l c_l dp0_l m0 m1 mX nvals i
                retval retval_2 retval_6 retval_3 retval_4 retval_5
                (retval_3 + 1) (retval_4 + 1)
                (replace_Znth i (retval_3 + 1) dp0_l)
                ltac:(lia) ltac:(lia) PreH53
                ltac:(rewrite <- PreH40; exact PreH50)
                PreH62 PreH64 PreH65 PreH66 PreH34 PreH31 PreH5
                ltac:(lia) ltac:(lia) ltac:(lia)
                PreH28 PreH23 PreH19 ltac:(lia) ltac:(lia) eq_refl) as Hcore.
  destruct Hcore as [Hbest0 [Hbest1 [Hd0b [Hd1b [Hnew [Hagree [Hlen'
                    [Hdp' [Hm0' [Hm1' HmX']]]]]]]]]].
  assert (HdXv : Znth (i - 1) (replace_Znth i (retval_3 + 1) dp0_l) 0
                 = Znth (i - 1) dp0_l 0) by (apply Hagree; lia).
  assert (HdXb : 1 <= Znth (i - 1) dp0_l 0 <= n) by (apply PreH63; lia).
  assert (HdpB : forall k_4 : Z, 0 <= k_4 < i + 1 ->
            1 <= Znth k_4 (replace_Znth i (retval_3 + 1) dp0_l) 0 <= n).
  { intros k Hk. destruct (Z.eq_dec k i) as [-> | Hne].
    - rewrite Hnew. lia.
    - rewrite Hagree by lia. apply PreH63; lia. }
  assert (Hbitb : forall k_3 : Z, 0 <= k_3 < nvals + 1 ->
            (((-1000000000 <= Znth k_3 bit_l1_3 0 <= 1000000000 /\
               -1000000000 <= Znth k_3 bit_l1_2 0) /\
              Znth k_3 bit_l1_2 0 <= 1000000000) /\
             -1000000000 <= Znth k_3 bit_l1 0) /\
            Znth k_3 bit_l1 0 <= 1000000000).
  { intros k Hk. pose proof (PreH14 k Hk). pose proof (PreH10 k Hk).
    pose proof (PreH3 k Hk). lia. }
  assert (Hmb : forall r : Z, 0 <= r <= nvals ->
            (((-1000000000 <=
               Znth r (MaxBitInsert m0 retval (retval_3 + 1)) 0 <= n /\
               -1000000000 <=
               Znth r (MaxBitInsert m1 retval_2 (retval_4 + 1)) 0) /\
              Znth r (MaxBitInsert m1 retval_2 (retval_4 + 1)) 0 <= n) /\
             -1000000000 <=
             Znth r (MaxBitInsert mX retval_6
                       (Znth (i - 1) (replace_Znth i (retval_3 + 1) dp0_l) 0)) 0) /\
            Znth r (MaxBitInsert mX retval_6
                      (Znth (i - 1) (replace_Znth i (retval_3 + 1) dp0_l) 0)) 0
            <= n).
  { intros r Hr. pose proof (PreH61 r Hr) as Hb.
    pose proof (maxbitinsert_bounds__dp_body_branches_k5 m0 retval (retval_3 + 1) r
                  (-1000000000) n ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as B0.
    pose proof (maxbitinsert_bounds__dp_body_branches_k5 m1 retval_2 (retval_4 + 1) r
                  (-1000000000) n ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as B1.
    pose proof (maxbitinsert_bounds__dp_body_branches_k5 mX retval_6
                  (Znth (i - 1) (replace_Znth i (retval_3 + 1) dp0_l) 0) r
                  (-1000000000) n ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as BX.
    lia. }
  assert (HmX2 : Bit0Model values vals_l (replace_Znth i (retval_3 + 1) dp0_l)
                   (MaxBitInsert mX retval_6
                      (Znth (i - 1) (replace_Znth i (retval_3 + 1) dp0_l) 0))
                   (i + 1 - 1) nvals).
  { replace (i + 1 - 1) with i by lia. exact HmX'. }
  assert (Hcp1 : ClampedPrefixMax (replace_Znth i (retval_3 + 1) dp0_l)
                   (i + 1) (retval_3 + 1)).
  { apply (clamped_step__dp_body_branches_k5 dp0_l
             (replace_Znth i (retval_3 + 1) dp0_l) i best0 (retval_3 + 1) (retval_3 + 1)
             PreH67 Hagree Hnew ltac:(lia) ltac:(lia)).
    left. split; [reflexivity | lia]. }
  assert (Hcb1 : ClampedBest1Upto values (i + 1) best1).
  { apply (clamped_best1_step__dp_body_branches_k5 values i best1 (retval_4 + 1) best1
             PreH68 Hbest1 ltac:(lia) ltac:(lia)).
    right. split; [reflexivity | lia]. }
  assert (Hcp2 : ClampedPrefixMax (replace_Znth i (retval_3 + 1) dp0_l)
                   (i + 1 - 1) best0_prefix).
  { replace (i + 1 - 1) with (i - 1 + 1) by lia.
    apply (clamped_step__dp_body_branches_k5 dp0_l
             (replace_Znth i (retval_3 + 1) dp0_l) (i - 1) best0_prefix
             (Znth (i - 1) (replace_Znth i (retval_3 + 1) dp0_l) 0) best0_prefix
             PreH69 ltac:(intros j Hj; apply Hagree; lia) eq_refl ltac:(lia) ltac:(lia)).
    right. split; [reflexivity | exact PreH1]. }
  assert (Hdpl : Zlength (replace_Znth i (retval_3 + 1) dp0_l) = n) by lia.
  assert (Hbb : forall k_3 : Z, 0 <= k_3 < nvals + 1 ->
    (((-1000000000 <= Znth k_3 bit_l1 0 <= 1000000000 /\
       -1000000000 <= Znth k_3 bit_l1_2 0) /\ Znth k_3 bit_l1_2 0 <= 1000000000) /\
     -1000000000 <= Znth k_3 bit_l1_3 0) /\ Znth k_3 bit_l1_3 0 <= 1000000000).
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
    (MaxBitInsert mX retval_6
            (Znth (i - 1) (replace_Znth i (retval_3 + 1) dp0_l) 0)).
  split_pure_spatial.
  - repeat cancel.
  - split_pures; dump_pre_spatial; first [assumption | lia].
Qed.

Lemma proof_of_solver_entail_wit_12_54 : solver_entail_wit_12_54.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hlm0 : Zlength m0 = nvals + 1) by exact (proj1 PreH64).
  assert (Hlm1 : Zlength m1 = nvals + 1) by exact (proj1 PreH65).
  assert (HlmX : Zlength mX = nvals + 1) by exact (proj1 PreH66).
  pose proof (dp_step_core__dp_body_branches_k5
                values vals_l c_l dp0_l m0 m1 mX nvals i
                retval retval_2 retval_6 retval_3 retval_4 retval_5
                (0 + 1) (retval_4 + 1)
                (replace_Znth i (0 + 1) dp0_l)
                ltac:(lia) ltac:(lia) PreH53
                ltac:(rewrite <- PreH40; exact PreH50)
                PreH62 PreH64 PreH65 PreH66 PreH34 PreH31 PreH5
                ltac:(lia) ltac:(lia) ltac:(lia)
                PreH28 PreH23 PreH19 ltac:(lia) ltac:(lia) eq_refl) as Hcore.
  destruct Hcore as [Hbest0 [Hbest1 [Hd0b [Hd1b [Hnew [Hagree [Hlen'
                    [Hdp' [Hm0' [Hm1' HmX']]]]]]]]]].
  assert (HdXv : Znth (i - 1) (replace_Znth i (0 + 1) dp0_l) 0
                 = Znth (i - 1) dp0_l 0) by (apply Hagree; lia).
  assert (HdXb : 1 <= Znth (i - 1) dp0_l 0 <= n) by (apply PreH63; lia).
  assert (HdpB : forall k_4 : Z, 0 <= k_4 < i + 1 ->
            1 <= Znth k_4 (replace_Znth i (0 + 1) dp0_l) 0 <= n).
  { intros k Hk. destruct (Z.eq_dec k i) as [-> | Hne].
    - rewrite Hnew. lia.
    - rewrite Hagree by lia. apply PreH63; lia. }
  assert (Hbitb : forall k_3 : Z, 0 <= k_3 < nvals + 1 ->
            (((-1000000000 <= Znth k_3 bit_l1_3 0 <= 1000000000 /\
               -1000000000 <= Znth k_3 bit_l1_2 0) /\
              Znth k_3 bit_l1_2 0 <= 1000000000) /\
             -1000000000 <= Znth k_3 bit_l1 0) /\
            Znth k_3 bit_l1 0 <= 1000000000).
  { intros k Hk. pose proof (PreH14 k Hk). pose proof (PreH10 k Hk).
    pose proof (PreH3 k Hk). lia. }
  assert (Hmb : forall r : Z, 0 <= r <= nvals ->
            (((-1000000000 <=
               Znth r (MaxBitInsert m0 retval (0 + 1)) 0 <= n /\
               -1000000000 <=
               Znth r (MaxBitInsert m1 retval_2 (retval_4 + 1)) 0) /\
              Znth r (MaxBitInsert m1 retval_2 (retval_4 + 1)) 0 <= n) /\
             -1000000000 <=
             Znth r (MaxBitInsert mX retval_6
                       (Znth (i - 1) (replace_Znth i (0 + 1) dp0_l) 0)) 0) /\
            Znth r (MaxBitInsert mX retval_6
                      (Znth (i - 1) (replace_Znth i (0 + 1) dp0_l) 0)) 0
            <= n).
  { intros r Hr. pose proof (PreH61 r Hr) as Hb.
    pose proof (maxbitinsert_bounds__dp_body_branches_k5 m0 retval (0 + 1) r
                  (-1000000000) n ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as B0.
    pose proof (maxbitinsert_bounds__dp_body_branches_k5 m1 retval_2 (retval_4 + 1) r
                  (-1000000000) n ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as B1.
    pose proof (maxbitinsert_bounds__dp_body_branches_k5 mX retval_6
                  (Znth (i - 1) (replace_Znth i (0 + 1) dp0_l) 0) r
                  (-1000000000) n ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as BX.
    lia. }
  assert (HmX2 : Bit0Model values vals_l (replace_Znth i (0 + 1) dp0_l)
                   (MaxBitInsert mX retval_6
                      (Znth (i - 1) (replace_Znth i (0 + 1) dp0_l) 0))
                   (i + 1 - 1) nvals).
  { replace (i + 1 - 1) with i by lia. exact HmX'. }
  assert (Hcp1 : ClampedPrefixMax (replace_Znth i (0 + 1) dp0_l)
                   (i + 1) (0 + 1)).
  { apply (clamped_step__dp_body_branches_k5 dp0_l
             (replace_Znth i (0 + 1) dp0_l) i best0 (0 + 1) (0 + 1)
             PreH67 Hagree Hnew ltac:(lia) ltac:(lia)).
    left. split; [reflexivity | lia]. }
  assert (Hcb1 : ClampedBest1Upto values (i + 1) best1).
  { apply (clamped_best1_step__dp_body_branches_k5 values i best1 (retval_4 + 1) best1
             PreH68 Hbest1 ltac:(lia) ltac:(lia)).
    right. split; [reflexivity | lia]. }
  assert (Hcp2 : ClampedPrefixMax (replace_Znth i (0 + 1) dp0_l)
                   (i + 1 - 1) best0_prefix).
  { replace (i + 1 - 1) with (i - 1 + 1) by lia.
    apply (clamped_step__dp_body_branches_k5 dp0_l
             (replace_Znth i (0 + 1) dp0_l) (i - 1) best0_prefix
             (Znth (i - 1) (replace_Znth i (0 + 1) dp0_l) 0) best0_prefix
             PreH69 ltac:(intros j Hj; apply Hagree; lia) eq_refl ltac:(lia) ltac:(lia)).
    right. split; [reflexivity | exact PreH1]. }
  assert (Hdpl : Zlength (replace_Znth i (0 + 1) dp0_l) = n) by lia.
  assert (Hbb : forall k_3 : Z, 0 <= k_3 < nvals + 1 ->
    (((-1000000000 <= Znth k_3 bit_l1 0 <= 1000000000 /\
       -1000000000 <= Znth k_3 bit_l1_2 0) /\ Znth k_3 bit_l1_2 0 <= 1000000000) /\
     -1000000000 <= Znth k_3 bit_l1_3 0) /\ Znth k_3 bit_l1_3 0 <= 1000000000).
  { intros k3 Hk3. pose proof (PreH14 k3 Hk3). pose proof (PreH10 k3 Hk3).
    pose proof (PreH3 k3 Hk3). lia. }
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
  - repeat cancel.
  - split_pures; dump_pre_spatial; first [assumption | lia].
Qed.

Lemma proof_of_solver_entail_wit_12_55 : solver_entail_wit_12_55.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hlm0 : Zlength m0 = nvals + 1) by exact (proj1 PreH64).
  assert (Hlm1 : Zlength m1 = nvals + 1) by exact (proj1 PreH65).
  assert (HlmX : Zlength mX = nvals + 1) by exact (proj1 PreH66).
  pose proof (dp_step_core__dp_body_branches_k5
                values vals_l c_l dp0_l m0 m1 mX nvals i
                retval retval_2 retval_6 retval_3 retval_4 retval_5
                (retval_3 + 1) (0 + 1)
                (replace_Znth i (retval_3 + 1) dp0_l)
                ltac:(lia) ltac:(lia) PreH53
                ltac:(rewrite <- PreH40; exact PreH50)
                PreH62 PreH64 PreH65 PreH66 PreH34 PreH31 PreH5
                ltac:(lia) ltac:(lia) ltac:(lia)
                PreH28 PreH23 PreH19 ltac:(lia) ltac:(lia) eq_refl) as Hcore.
  destruct Hcore as [Hbest0 [Hbest1 [Hd0b [Hd1b [Hnew [Hagree [Hlen'
                    [Hdp' [Hm0' [Hm1' HmX']]]]]]]]]].
  assert (HdXv : Znth (i - 1) (replace_Znth i (retval_3 + 1) dp0_l) 0
                 = Znth (i - 1) dp0_l 0) by (apply Hagree; lia).
  assert (HdXb : 1 <= Znth (i - 1) dp0_l 0 <= n) by (apply PreH63; lia).
  assert (HdpB : forall k_4 : Z, 0 <= k_4 < i + 1 ->
            1 <= Znth k_4 (replace_Znth i (retval_3 + 1) dp0_l) 0 <= n).
  { intros k Hk. destruct (Z.eq_dec k i) as [-> | Hne].
    - rewrite Hnew. lia.
    - rewrite Hagree by lia. apply PreH63; lia. }
  assert (Hbitb : forall k_3 : Z, 0 <= k_3 < nvals + 1 ->
            (((-1000000000 <= Znth k_3 bit_l1_3 0 <= 1000000000 /\
               -1000000000 <= Znth k_3 bit_l1_2 0) /\
              Znth k_3 bit_l1_2 0 <= 1000000000) /\
             -1000000000 <= Znth k_3 bit_l1 0) /\
            Znth k_3 bit_l1 0 <= 1000000000).
  { intros k Hk. pose proof (PreH14 k Hk). pose proof (PreH10 k Hk).
    pose proof (PreH3 k Hk). lia. }
  assert (Hmb : forall r : Z, 0 <= r <= nvals ->
            (((-1000000000 <=
               Znth r (MaxBitInsert m0 retval (retval_3 + 1)) 0 <= n /\
               -1000000000 <=
               Znth r (MaxBitInsert m1 retval_2 (0 + 1)) 0) /\
              Znth r (MaxBitInsert m1 retval_2 (0 + 1)) 0 <= n) /\
             -1000000000 <=
             Znth r (MaxBitInsert mX retval_6
                       (Znth (i - 1) (replace_Znth i (retval_3 + 1) dp0_l) 0)) 0) /\
            Znth r (MaxBitInsert mX retval_6
                      (Znth (i - 1) (replace_Znth i (retval_3 + 1) dp0_l) 0)) 0
            <= n).
  { intros r Hr. pose proof (PreH61 r Hr) as Hb.
    pose proof (maxbitinsert_bounds__dp_body_branches_k5 m0 retval (retval_3 + 1) r
                  (-1000000000) n ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as B0.
    pose proof (maxbitinsert_bounds__dp_body_branches_k5 m1 retval_2 (0 + 1) r
                  (-1000000000) n ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as B1.
    pose proof (maxbitinsert_bounds__dp_body_branches_k5 mX retval_6
                  (Znth (i - 1) (replace_Znth i (retval_3 + 1) dp0_l) 0) r
                  (-1000000000) n ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as BX.
    lia. }
  assert (HmX2 : Bit0Model values vals_l (replace_Znth i (retval_3 + 1) dp0_l)
                   (MaxBitInsert mX retval_6
                      (Znth (i - 1) (replace_Znth i (retval_3 + 1) dp0_l) 0))
                   (i + 1 - 1) nvals).
  { replace (i + 1 - 1) with i by lia. exact HmX'. }
  assert (Hcp1 : ClampedPrefixMax (replace_Znth i (retval_3 + 1) dp0_l)
                   (i + 1) (retval_3 + 1)).
  { apply (clamped_step__dp_body_branches_k5 dp0_l
             (replace_Znth i (retval_3 + 1) dp0_l) i best0 (retval_3 + 1) (retval_3 + 1)
             PreH67 Hagree Hnew ltac:(lia) ltac:(lia)).
    left. split; [reflexivity | lia]. }
  assert (Hcb1 : ClampedBest1Upto values (i + 1) best1).
  { apply (clamped_best1_step__dp_body_branches_k5 values i best1 (0 + 1) best1
             PreH68 Hbest1 ltac:(lia) ltac:(lia)).
    right. split; [reflexivity | lia]. }
  assert (Hcp2 : ClampedPrefixMax (replace_Znth i (retval_3 + 1) dp0_l)
                   (i + 1 - 1) best0_prefix).
  { replace (i + 1 - 1) with (i - 1 + 1) by lia.
    apply (clamped_step__dp_body_branches_k5 dp0_l
             (replace_Znth i (retval_3 + 1) dp0_l) (i - 1) best0_prefix
             (Znth (i - 1) (replace_Znth i (retval_3 + 1) dp0_l) 0) best0_prefix
             PreH69 ltac:(intros j Hj; apply Hagree; lia) eq_refl ltac:(lia) ltac:(lia)).
    right. split; [reflexivity | exact PreH1]. }
  assert (Hdpl : Zlength (replace_Znth i (retval_3 + 1) dp0_l) = n) by lia.
  assert (Hbb : forall k_3 : Z, 0 <= k_3 < nvals + 1 ->
    (((-1000000000 <= Znth k_3 bit_l1 0 <= 1000000000 /\
       -1000000000 <= Znth k_3 bit_l1_2 0) /\ Znth k_3 bit_l1_2 0 <= 1000000000) /\
     -1000000000 <= Znth k_3 bit_l1_3 0) /\ Znth k_3 bit_l1_3 0 <= 1000000000).
  { intros k3 Hk3. pose proof (PreH14 k3 Hk3). pose proof (PreH10 k3 Hk3).
    pose proof (PreH3 k3 Hk3). lia. }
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
  - repeat cancel.
  - split_pures; dump_pre_spatial; first [assumption | lia].
Qed.
