From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Import P089_946G_almost_increasing_array_goal.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Import P089_946G_almost_increasing_array_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_lib.
Local Open Scope sac.



Lemma proof_of_solver_entail_wit_12_56 : solver_entail_wit_12_56.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hlm0 : Zlength m0 = nvals + 1) by exact (proj1 PreH64).
  assert (Hlm1 : Zlength m1 = nvals + 1) by exact (proj1 PreH65).
  assert (HlmX : Zlength mX = nvals + 1) by exact (proj1 PreH66).
  pose proof (dp_step_core__dp_body_branches_k5
                values vals_l c_l dp0_l m0 m1 mX nvals i
                retval retval_2 retval_6 retval_3 retval_4 retval_5
                (0 + 1) (0 + 1)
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
               Znth r (MaxBitInsert m1 retval_2 (0 + 1)) 0) /\
              Znth r (MaxBitInsert m1 retval_2 (0 + 1)) 0 <= n) /\
             -1000000000 <=
             Znth r (MaxBitInsert mX retval_6
                       (Znth (i - 1) (replace_Znth i (0 + 1) dp0_l) 0)) 0) /\
            Znth r (MaxBitInsert mX retval_6
                      (Znth (i - 1) (replace_Znth i (0 + 1) dp0_l) 0)) 0
            <= n).
  { intros r Hr. pose proof (PreH61 r Hr) as Hb.
    pose proof (maxbitinsert_bounds__dp_body_branches_k5 m0 retval (0 + 1) r
                  (-1000000000) n ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as B0.
    pose proof (maxbitinsert_bounds__dp_body_branches_k5 m1 retval_2 (0 + 1) r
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
  { apply (clamped_best1_step__dp_body_branches_k5 values i best1 (0 + 1) best1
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
    (MaxBitInsert m1 retval_2 (0 + 1))
    (MaxBitInsert mX retval_6
            (Znth (i - 1) (replace_Znth i (0 + 1) dp0_l) 0)).
  split_pure_spatial.
  - repeat cancel.
  - split_pures; dump_pre_spatial; first [assumption | lia].
Qed.

Lemma proof_of_solver_entail_wit_12_57 : solver_entail_wit_12_57.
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
                   (i + 1) (best0)).
  { apply (clamped_step__dp_body_branches_k5 dp0_l
             (replace_Znth i (retval_3 + 1) dp0_l) i best0 (retval_3 + 1) (best0)
             PreH67 Hagree Hnew ltac:(lia) ltac:(lia)).
    right. split; [reflexivity | lia]. }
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

Lemma proof_of_solver_entail_wit_12_58 : solver_entail_wit_12_58.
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
                   (i + 1) (best0)).
  { apply (clamped_step__dp_body_branches_k5 dp0_l
             (replace_Znth i (0 + 1) dp0_l) i best0 (0 + 1) (best0)
             PreH67 Hagree Hnew ltac:(lia) ltac:(lia)).
    right. split; [reflexivity | lia]. }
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

Lemma proof_of_solver_entail_wit_12_59 : solver_entail_wit_12_59.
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
                   (i + 1) (best0)).
  { apply (clamped_step__dp_body_branches_k5 dp0_l
             (replace_Znth i (retval_3 + 1) dp0_l) i best0 (retval_3 + 1) (best0)
             PreH67 Hagree Hnew ltac:(lia) ltac:(lia)).
    right. split; [reflexivity | lia]. }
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

Lemma proof_of_solver_entail_wit_12_60 : solver_entail_wit_12_60.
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
                   (i + 1) (best0)).
  { apply (clamped_step__dp_body_branches_k5 dp0_l
             (replace_Znth i (0 + 1) dp0_l) i best0 (0 + 1) (best0)
             PreH67 Hagree Hnew ltac:(lia) ltac:(lia)).
    right. split; [reflexivity | lia]. }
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

Lemma proof_of_solver_entail_wit_12_61 : solver_entail_wit_12_61.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hn : n = Zlength values) by exact PreH40.
  assert (HkeyC : Znth i c_l 0 = KeyAt values i) by (apply PreH50; lia).
  assert (HkeyC1 : Znth (i - 1) c_l 0 = KeyAt values (i - 1)) by (apply PreH50; lia).
  rewrite HkeyC in PreH34, PreH31.
  rewrite HkeyC1 in PreH5.
  assert (Hlm0 : Zlength m0 = nvals + 1) by (apply (proj1 PreH64)).
  assert (Hlm1 : Zlength m1 = nvals + 1) by (apply (proj1 PreH65)).
  assert (HlmX : Zlength mX = nvals + 1) by (apply (proj1 PreH66)).
  assert (Hdplen : Zlength (replace_Znth i (retval_3 + 1) dp0_l) = n)
    by (rewrite Zlength_replace_Znth__dp_body_branches_k6; exact PreH49).
  assert (Hnew_i : Znth i (replace_Znth i (retval_3 + 1) dp0_l) 0 = retval_3 + 1)
    by (apply Znth_replace_Znth_Same; lia).
  assert (Hnew_j : forall j, 0 <= j < i ->
            Znth j (replace_Znth i (retval_3 + 1) dp0_l) 0 = Znth j dp0_l 0)
    by (intros j Hj; apply Znth_replace_Znth_Diff; lia).
  assert (HB0 : Best0EndingAt values i (retval_3 + 1)).
  { pose proof (best0_step__dp_body_branches_k6 values vals_l dp0_l m0 i nvals retval
                  ltac:(lia) PreH53 PreH62 PreH64 PreH34) as HB.
    replace (Z.max (RangeMax m0 1 (retval + 1)) 0 + 1) with (retval_3 + 1) in HB by lia.
    exact HB. }
  assert (HB1 : Best1EndingAt values i (retval_4 + 1)).
  { pose proof (best1_step__dp_body_branches_k6 values vals_l dp0_l m1 mX i nvals
                  retval_2 ltac:(lia) PreH53 PreH62 PreH65 PreH66 PreH31) as HB.
    replace (Z.max (Z.max (RangeMax m1 1 (retval_2 + 1))
                          (RangeMax mX 1 (retval_2 + 1))) 0 + 1)
      with (retval_4 + 1) in HB by lia.
    exact HB. }
  assert (Hd0b : 1 <= retval_3 + 1 <= n).
  { pose proof (best0_bounds__dp_body_branches_k6 values i (retval_3 + 1) HB0 ltac:(lia)). lia. }
  assert (Hd1b : 1 <= retval_4 + 1 <= n).
  { pose proof (best1_bounds__dp_body_branches_k6 values i (retval_4 + 1) HB1). lia. }
  assert (HdpXb : 1 <= Znth (i - 1) (replace_Znth i (retval_3 + 1) dp0_l) 0 <= n).
  { rewrite Hnew_j by lia. apply PreH63; lia. }
  assert (HDPnew : DP0Prefix values (replace_Znth i (retval_3 + 1) dp0_l) (i + 1)).
  { intros j Hj. destruct (Z.eq_dec j i) as [He | Hne].
    - subst j. rewrite Hnew_i. exact HB0.
    - rewrite Hnew_j by lia. apply PreH62; lia. }
  assert (Hdpb : forall k_4 : Z, 0 <= k_4 < i + 1 ->
            1 <= Znth k_4 (replace_Znth i (retval_3 + 1) dp0_l) 0 <= n).
  { intros k4 Hk4. destruct (Z.eq_dec k4 i) as [He | Hne].
    - subst k4. rewrite Hnew_i. lia.
    - rewrite Hnew_j by lia. apply PreH63; lia. }
  assert (HBit0 : Bit0Model values vals_l (replace_Znth i (retval_3 + 1) dp0_l)
                    (MaxBitInsert m0 retval (retval_3 + 1)) (i + 1) nvals).
  { apply (bit0_model_insert__dp_body_branches_k6 values vals_l dp0_l
             (replace_Znth i (retval_3 + 1) dp0_l) m0 i nvals retval (retval_3 + 1));
      [lia | apply (proj1 PreH53) | exact PreH64 | exact Hnew_j | exact Hnew_i | exact PreH34]. }
  assert (HBit1 : Bit1Model values vals_l
                    (MaxBitInsert m1 retval_2 (retval_4 + 1)) (i + 1) nvals).
  { apply (bit1_model_insert__dp_body_branches_k6 values vals_l m1 i nvals retval_2
             (retval_4 + 1));
      [lia | apply (proj1 PreH53) | exact PreH65 | exact HB1 | exact PreH31]. }
  assert (HBitX : Bit0Model values vals_l (replace_Znth i (retval_3 + 1) dp0_l)
                    (MaxBitInsert mX retval_6
                       (Znth (i - 1) (replace_Znth i (retval_3 + 1) dp0_l) 0))
                    (i + 1 - 1) nvals).
  { replace (i + 1 - 1) with ((i - 1) + 1) by lia.
    apply (bit0_model_insert__dp_body_branches_k6 values vals_l dp0_l
             (replace_Znth i (retval_3 + 1) dp0_l) mX (i - 1) nvals retval_6
             (Znth (i - 1) (replace_Znth i (retval_3 + 1) dp0_l) 0));
      [lia | apply (proj1 PreH53) | exact PreH66 | | reflexivity | exact PreH5].
    intros j Hj. apply Hnew_j; lia. }
  assert (HCP : ClampedPrefixMax (replace_Znth i (retval_3 + 1) dp0_l) (i + 1) best0).
  { apply (clamped_prefix_step_keep__dp_body_branches_k6
             (replace_Znth i (retval_3 + 1) dp0_l) i best0 (retval_3 + 1));
      [ | lia | exact Hnew_i | lia].
    apply (clamped_prefix_ext__dp_body_branches_k6 dp0_l); [exact PreH67 | exact Hnew_j]. }
  assert (HCB1 : ClampedBest1Upto values (i + 1) best1).
  { apply (clamped_best1_step_keep__dp_body_branches_k6 values i best1 (retval_4 + 1));
      [exact PreH68 | lia | exact HB1 | lia]. }
  assert (HCP0 : ClampedPrefixMax (replace_Znth i (retval_3 + 1) dp0_l)
                   (i + 1 - 1) best0_prefix).
  { replace (i + 1 - 1) with ((i - 1) + 1) by lia.
    apply (clamped_prefix_step_keep__dp_body_branches_k6
             (replace_Znth i (retval_3 + 1) dp0_l) (i - 1) best0_prefix
             (Znth (i - 1) (replace_Znth i (retval_3 + 1) dp0_l) 0));
      [ | lia | reflexivity | exact PreH1].
    apply (clamped_prefix_ext__dp_body_branches_k6 dp0_l); [exact PreH69 |].
    intros j Hj. apply Hnew_j; lia. }
  assert (Hmb : forall r : Z, 0 <= r <= nvals ->
    (((-1000000000 <= Znth r (MaxBitInsert m0 retval (retval_3 + 1)) 0 <= n /\
       -1000000000 <= Znth r (MaxBitInsert m1 retval_2 (retval_4 + 1)) 0) /\
      Znth r (MaxBitInsert m1 retval_2 (retval_4 + 1)) 0 <= n) /\
     -1000000000 <= Znth r (MaxBitInsert mX retval_6
        (Znth (i - 1) (replace_Znth i (retval_3 + 1) dp0_l) 0)) 0) /\
     Znth r (MaxBitInsert mX retval_6
        (Znth (i - 1) (replace_Znth i (retval_3 + 1) dp0_l) 0)) 0 <= n).
  { intros r Hr.
    assert (Hb0 : -1000000000 <=
                  Znth r (MaxBitInsert m0 retval (retval_3 + 1)) 0 <= n).
    { apply (Znth_maxbitinsert_bound__dp_body_branches_k6 m0 retval (retval_3 + 1) r
               (-1000000000) n); [lia | lia | | lia | lia].
      intros t Ht. pose proof (PreH61 t ltac:(lia)). lia. }
    assert (Hb1 : -1000000000 <=
                  Znth r (MaxBitInsert m1 retval_2 (retval_4 + 1)) 0 <= n).
    { apply (Znth_maxbitinsert_bound__dp_body_branches_k6 m1 retval_2 (retval_4 + 1) r
               (-1000000000) n); [lia | lia | | lia | lia].
      intros t Ht. pose proof (PreH61 t ltac:(lia)). lia. }
    assert (HbX : -1000000000 <= Znth r (MaxBitInsert mX retval_6
        (Znth (i - 1) (replace_Znth i (retval_3 + 1) dp0_l) 0)) 0 <= n).
    { apply (Znth_maxbitinsert_bound__dp_body_branches_k6 mX retval_6
               (Znth (i - 1) (replace_Znth i (retval_3 + 1) dp0_l) 0) r
               (-1000000000) n); [lia | lia | | lia | lia].
      intros t Ht. pose proof (PreH61 t ltac:(lia)). lia. }
    lia. }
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
  { repeat sepcon_cancel. }
  split_pures; dump_pre_spatial.
  all: first [assumption | lia].
Qed.

Lemma proof_of_solver_entail_wit_12_62 : solver_entail_wit_12_62.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hn : n = Zlength values) by exact PreH40.
  assert (HkeyC : Znth i c_l 0 = KeyAt values i) by (apply PreH50; lia).
  assert (HkeyC1 : Znth (i - 1) c_l 0 = KeyAt values (i - 1)) by (apply PreH50; lia).
  rewrite HkeyC in PreH34, PreH31.
  rewrite HkeyC1 in PreH5.
  assert (Hlm0 : Zlength m0 = nvals + 1) by (apply (proj1 PreH64)).
  assert (Hlm1 : Zlength m1 = nvals + 1) by (apply (proj1 PreH65)).
  assert (HlmX : Zlength mX = nvals + 1) by (apply (proj1 PreH66)).
  assert (Hdplen : Zlength (replace_Znth i (0 + 1) dp0_l) = n)
    by (rewrite Zlength_replace_Znth__dp_body_branches_k6; exact PreH49).
  assert (Hnew_i : Znth i (replace_Znth i (0 + 1) dp0_l) 0 = 0 + 1)
    by (apply Znth_replace_Znth_Same; lia).
  assert (Hnew_j : forall j, 0 <= j < i ->
            Znth j (replace_Znth i (0 + 1) dp0_l) 0 = Znth j dp0_l 0)
    by (intros j Hj; apply Znth_replace_Znth_Diff; lia).
  assert (HB0 : Best0EndingAt values i (0 + 1)).
  { pose proof (best0_step__dp_body_branches_k6 values vals_l dp0_l m0 i nvals retval
                  ltac:(lia) PreH53 PreH62 PreH64 PreH34) as HB.
    replace (Z.max (RangeMax m0 1 (retval + 1)) 0 + 1) with (0 + 1) in HB by lia.
    exact HB. }
  assert (HB1 : Best1EndingAt values i (retval_4 + 1)).
  { pose proof (best1_step__dp_body_branches_k6 values vals_l dp0_l m1 mX i nvals
                  retval_2 ltac:(lia) PreH53 PreH62 PreH65 PreH66 PreH31) as HB.
    replace (Z.max (Z.max (RangeMax m1 1 (retval_2 + 1))
                          (RangeMax mX 1 (retval_2 + 1))) 0 + 1)
      with (retval_4 + 1) in HB by lia.
    exact HB. }
  assert (Hd0b : 1 <= 0 + 1 <= n).
  { pose proof (best0_bounds__dp_body_branches_k6 values i (0 + 1) HB0 ltac:(lia)). lia. }
  assert (Hd1b : 1 <= retval_4 + 1 <= n).
  { pose proof (best1_bounds__dp_body_branches_k6 values i (retval_4 + 1) HB1). lia. }
  assert (HdpXb : 1 <= Znth (i - 1) (replace_Znth i (0 + 1) dp0_l) 0 <= n).
  { rewrite Hnew_j by lia. apply PreH63; lia. }
  assert (HDPnew : DP0Prefix values (replace_Znth i (0 + 1) dp0_l) (i + 1)).
  { intros j Hj. destruct (Z.eq_dec j i) as [He | Hne].
    - subst j. rewrite Hnew_i. exact HB0.
    - rewrite Hnew_j by lia. apply PreH62; lia. }
  assert (Hdpb : forall k_4 : Z, 0 <= k_4 < i + 1 ->
            1 <= Znth k_4 (replace_Znth i (0 + 1) dp0_l) 0 <= n).
  { intros k4 Hk4. destruct (Z.eq_dec k4 i) as [He | Hne].
    - subst k4. rewrite Hnew_i. lia.
    - rewrite Hnew_j by lia. apply PreH63; lia. }
  assert (HBit0 : Bit0Model values vals_l (replace_Znth i (0 + 1) dp0_l)
                    (MaxBitInsert m0 retval (0 + 1)) (i + 1) nvals).
  { apply (bit0_model_insert__dp_body_branches_k6 values vals_l dp0_l
             (replace_Znth i (0 + 1) dp0_l) m0 i nvals retval (0 + 1));
      [lia | apply (proj1 PreH53) | exact PreH64 | exact Hnew_j | exact Hnew_i | exact PreH34]. }
  assert (HBit1 : Bit1Model values vals_l
                    (MaxBitInsert m1 retval_2 (retval_4 + 1)) (i + 1) nvals).
  { apply (bit1_model_insert__dp_body_branches_k6 values vals_l m1 i nvals retval_2
             (retval_4 + 1));
      [lia | apply (proj1 PreH53) | exact PreH65 | exact HB1 | exact PreH31]. }
  assert (HBitX : Bit0Model values vals_l (replace_Znth i (0 + 1) dp0_l)
                    (MaxBitInsert mX retval_6
                       (Znth (i - 1) (replace_Znth i (0 + 1) dp0_l) 0))
                    (i + 1 - 1) nvals).
  { replace (i + 1 - 1) with ((i - 1) + 1) by lia.
    apply (bit0_model_insert__dp_body_branches_k6 values vals_l dp0_l
             (replace_Znth i (0 + 1) dp0_l) mX (i - 1) nvals retval_6
             (Znth (i - 1) (replace_Znth i (0 + 1) dp0_l) 0));
      [lia | apply (proj1 PreH53) | exact PreH66 | | reflexivity | exact PreH5].
    intros j Hj. apply Hnew_j; lia. }
  assert (HCP : ClampedPrefixMax (replace_Znth i (0 + 1) dp0_l) (i + 1) best0).
  { apply (clamped_prefix_step_keep__dp_body_branches_k6
             (replace_Znth i (0 + 1) dp0_l) i best0 (0 + 1));
      [ | lia | exact Hnew_i | lia].
    apply (clamped_prefix_ext__dp_body_branches_k6 dp0_l); [exact PreH67 | exact Hnew_j]. }
  assert (HCB1 : ClampedBest1Upto values (i + 1) best1).
  { apply (clamped_best1_step_keep__dp_body_branches_k6 values i best1 (retval_4 + 1));
      [exact PreH68 | lia | exact HB1 | lia]. }
  assert (HCP0 : ClampedPrefixMax (replace_Znth i (0 + 1) dp0_l)
                   (i + 1 - 1) best0_prefix).
  { replace (i + 1 - 1) with ((i - 1) + 1) by lia.
    apply (clamped_prefix_step_keep__dp_body_branches_k6
             (replace_Znth i (0 + 1) dp0_l) (i - 1) best0_prefix
             (Znth (i - 1) (replace_Znth i (0 + 1) dp0_l) 0));
      [ | lia | reflexivity | exact PreH1].
    apply (clamped_prefix_ext__dp_body_branches_k6 dp0_l); [exact PreH69 |].
    intros j Hj. apply Hnew_j; lia. }
  assert (Hmb : forall r : Z, 0 <= r <= nvals ->
    (((-1000000000 <= Znth r (MaxBitInsert m0 retval (0 + 1)) 0 <= n /\
       -1000000000 <= Znth r (MaxBitInsert m1 retval_2 (retval_4 + 1)) 0) /\
      Znth r (MaxBitInsert m1 retval_2 (retval_4 + 1)) 0 <= n) /\
     -1000000000 <= Znth r (MaxBitInsert mX retval_6
        (Znth (i - 1) (replace_Znth i (0 + 1) dp0_l) 0)) 0) /\
     Znth r (MaxBitInsert mX retval_6
        (Znth (i - 1) (replace_Znth i (0 + 1) dp0_l) 0)) 0 <= n).
  { intros r Hr.
    assert (Hb0 : -1000000000 <=
                  Znth r (MaxBitInsert m0 retval (0 + 1)) 0 <= n).
    { apply (Znth_maxbitinsert_bound__dp_body_branches_k6 m0 retval (0 + 1) r
               (-1000000000) n); [lia | lia | | lia | lia].
      intros t Ht. pose proof (PreH61 t ltac:(lia)). lia. }
    assert (Hb1 : -1000000000 <=
                  Znth r (MaxBitInsert m1 retval_2 (retval_4 + 1)) 0 <= n).
    { apply (Znth_maxbitinsert_bound__dp_body_branches_k6 m1 retval_2 (retval_4 + 1) r
               (-1000000000) n); [lia | lia | | lia | lia].
      intros t Ht. pose proof (PreH61 t ltac:(lia)). lia. }
    assert (HbX : -1000000000 <= Znth r (MaxBitInsert mX retval_6
        (Znth (i - 1) (replace_Znth i (0 + 1) dp0_l) 0)) 0 <= n).
    { apply (Znth_maxbitinsert_bound__dp_body_branches_k6 mX retval_6
               (Znth (i - 1) (replace_Znth i (0 + 1) dp0_l) 0) r
               (-1000000000) n); [lia | lia | | lia | lia].
      intros t Ht. pose proof (PreH61 t ltac:(lia)). lia. }
    lia. }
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
  { repeat sepcon_cancel. }
  split_pures; dump_pre_spatial.
  all: first [assumption | lia].
Qed.
