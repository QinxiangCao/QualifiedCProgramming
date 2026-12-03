From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Import P082_623B_array_gcd_goal.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Import P082_623B_array_gcd_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_lib.
Local Open Scope sac.

Lemma proof_of_add_factors_entail_wit_1 : add_factors_entail_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists (@nil Z) all.
  rewrite Zlength_nil, Z.add_0_r, app_nil_r.
  subst v.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try lia; try assumption.
    apply scan_init__addfac_scan_invariant. lia.
Qed.

Lemma proof_of_add_factors_entail_wit_2 : add_factors_entail_wit_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Left.
  Exists (fs ++ [d]) (replace_Znth (k0 + Zlength fs) d all).
  rewrite Zlength_app, Zlength_cons, Zlength_nil.
  replace (k0 + (Zlength fs + Z.succ 0)) with (k0 + Zlength fs + 1) by lia.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try lia; try assumption.
    + rewrite Zlength_replace_Znth. assumption.
    + rewrite replace_Znth_sublist_append__addfac_scan_invariant by lia.
      rewrite PreH15, app_assoc. reflexivity.
    + apply scan_to_extract__addfac_scan_invariant; try assumption.
      apply (proj1 (rem_zero_iff_divide__addfac_scan_invariant v d ltac:(lia) ltac:(lia))). assumption.
Qed.

Lemma proof_of_add_factors_entail_wit_3_1 : add_factors_entail_wit_3_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Heq : v = d * (v ÷ d)).
  { pose proof (Z.quot_rem v d ltac:(lia)) as Hqr. nia. }
  assert (Hw : 1 <= v ÷ d) by nia.
  assert (Hwv : v ÷ d <= v) by nia.
  destruct PreH16 as [HF [Hsmall [Hd [Hin Hbound]]]].
  assert (HFnew : FactorsSoFar v0 (v ÷ d) fs).
  { eapply factors_so_far_quot__addfac_division_residual; eauto. }
  assert (Hsmallnew : forall q, 2 <= q -> q < d -> ~ Z.divide q (v ÷ d)).
  { intros q Hq Hqd Hdiv. apply (Hsmall q Hq Hqd).
    eapply Z.divide_trans; [exact Hdiv |].
    exists d. rewrite Heq at 1. ring. }
  assert (Hpow : 0 <= 2 ^ (Zlength fs - 1)).
  { apply Z.pow_nonneg. lia. }
  assert (HE : AddFactorsExtract v0 (v ÷ d) d fs).
  { unfold AddFactorsExtract. split; [exact HFnew |].
    split; [exact Hsmallnew |]. split; [exact Hd |].
    split; [exact Hin |]. nia. }
  assert (HS : AddFactorsScan v0 (v ÷ d) d fs).
  { unfold AddFactorsScan. split; [exact HFnew |].
    split; [exact Hsmallnew |].
    eapply doubling_bound_quot__addfac_division_residual; eauto. }
  Right. Exists fs all.
  split_pure_spatial; [cancel |].
  split_pures; dump_pre_spatial; first [assumption | lia].
Qed.

Lemma proof_of_add_factors_entail_wit_3_2 : add_factors_entail_wit_3_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Heq : v = d * (v ÷ d)).
  { pose proof (Z.quot_rem v d ltac:(lia)) as Hqr. nia. }
  assert (Hw : 1 <= v ÷ d) by nia.
  assert (Hwv : v ÷ d <= v) by nia.
  destruct PreH16 as [HF [Hsmall [Hd [Hin Hbound]]]].
  assert (HFnew : FactorsSoFar v0 (v ÷ d) fs).
  { eapply factors_so_far_quot__addfac_division_residual; eauto. }
  assert (Hsmallnew : forall q, 2 <= q -> q < d -> ~ Z.divide q (v ÷ d)).
  { intros q Hq Hqd Hdiv. apply (Hsmall q Hq Hqd).
    eapply Z.divide_trans; [exact Hdiv |].
    exists d. rewrite Heq at 1. ring. }
  assert (Hpow : 0 <= 2 ^ (Zlength fs - 1)).
  { apply Z.pow_nonneg. lia. }
  assert (HE : AddFactorsExtract v0 (v ÷ d) d fs).
  { unfold AddFactorsExtract. split; [exact HFnew |].
    split; [exact Hsmallnew |]. split; [exact Hd |].
    split; [exact Hin |]. nia. }
  assert (HS : AddFactorsScan v0 (v ÷ d) d fs).
  { unfold AddFactorsScan. split; [exact HFnew |].
    split; [exact Hsmallnew |].
    eapply doubling_bound_quot__addfac_division_residual; eauto. }
  Right. Exists fs all.
  split_pure_spatial; [cancel |].
  split_pures; dump_pre_spatial; first [assumption | lia].
Qed.

Lemma proof_of_add_factors_entail_wit_4 : add_factors_entail_wit_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct PreH15 as [HF [Hsmall Hbound]].
  assert (HR : AddFactorsResidual v0 v fs).
  { unfold AddFactorsResidual. split; [exact HF |].
    split; [| exact Hbound].
    eapply residual_is_one_or_prime__addfac_division_residual; eauto. }
  Exists fs all.
  split_pure_spatial; [cancel |].
  split_pures; dump_pre_spatial; assumption.
Qed.

Lemma proof_of_add_factors_entail_wit_5_1 : add_factors_entail_wit_5_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists fs all.
  assert (Hlen : Zlength fs <= 29).
  { apply (scan_length_bound__addfac_scan_invariant v0 v (Zlength fs)); try lia.
    exact (proj2 (proj2 PreH17)). }
  assert (Hdnext : d + 1 <= 31624) by nia.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try lia; try assumption.
    apply scan_step_divisor__addfac_scan_invariant; assumption.
Qed.

Lemma proof_of_add_factors_entail_wit_5_2 : add_factors_entail_wit_5_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists fs all.
  assert (Hdnext : d + 1 <= 31624) by nia.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try lia; try assumption.
    apply scan_step_divisor__addfac_scan_invariant; assumption.
Qed.

Lemma proof_of_add_factors_return_wit_1 : add_factors_return_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists (fs ++ [v]).
  rewrite Zlength_app, Zlength_cons, Zlength_nil.
  replace (k0 + (Zlength fs + Z.succ 0)) with (k0 + Zlength fs + 1) by lia.
  rewrite sublist_replace_Znth_snoc__addfac_frame_result by lia.
  rewrite PreH12, app_assoc.
  split_pure_spatial; [repeat progress cancel |].
  split_pures; dump_pre_spatial.
  - apply add_factors_result_append_prime__addfac_frame_result; assumption.
  - lia.
  - lia.
Qed.

Lemma proof_of_add_factors_return_wit_2 : add_factors_return_wit_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists fs. rewrite PreH12.
  split_pure_spatial; [repeat progress cancel |].
  split_pures; dump_pre_spatial.
  - eapply add_factors_result_of_residual_one__addfac_frame_result; eassumption.
  - lia.
  - lia.
Qed.

Lemma proof_of_add_factors_partial_solve_wit_5_pure_split_goal_1 : add_factors_partial_solve_wit_5_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite Zlength_replace_Znth__addfac_frame_result. assumption.
Qed.

Lemma proof_of_add_factors_partial_solve_wit_5_pure : add_factors_partial_solve_wit_5_pure.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_add_factors_partial_solve_wit_5_pure_split_goal_1.
Qed.

Lemma proof_of_add_factors_which_implies_wit_1 : add_factors_which_implies_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hshape : forall (n : nat) (lo : Z),
    Int64Array.seg_shape primes lo (lo + Z.of_nat n) |--
    EX tail, Int64Array.seg primes lo (lo + Z.of_nat n) tail).
  { induction n as [|n IH]; intros lo.
    - rewrite Z.add_0_r, Int64Array.seg_shape_empty.
      Exists (@nil Z). rewrite Int64Array.seg_empty.
      split_pure_spatial; [repeat progress cancel | dump_pre_spatial; reflexivity].
    - rewrite Int64Array.seg_shape_unfold by lia. Intros a.
      replace (lo + Z.of_nat (S n)) with ((lo + 1) + Z.of_nat n) by lia.
      sep_apply_l_atomic (IH (lo + 1)). Intros tail.
      Exists (a :: tail). rewrite Int64Array.seg_unfold. repeat progress cancel. }
  replace 256 with (k0 + Z.of_nat (Z.to_nat (256 - k0))) at 1 by lia.
  sep_apply_l_atomic (Hshape (Z.to_nat (256 - k0)) k0). Intros tail.
  replace (k0 + Z.of_nat (Z.to_nat (256 - k0))) with 256 by lia.
  prop_apply_p (Int64Array.seg_Zlength primes k0 256 tail). Intros_p Htail.
  Exists (pre ++ tail).
  split_pure_spatial.
  - sep_apply_l_atomic (Int64Array.seg_merge_to_full primes 0 k0 256 pre tail ltac:(lia)).
    rewrite Z.mul_0_l, Z.add_0_r.
    replace (256 - 0) with 256 by lia. repeat progress cancel.
  - split_pures; dump_pre_spatial.
    + rewrite Zlength_app. lia.
    + rewrite <- PreH3. apply sublist_app_exact1.
Qed.

Lemma proof_of_add_factors_which_implies_wit_2_split_goal_spatial : add_factors_which_implies_wit_2_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply_l_atomic (Int64Array.full_split_to_seg primes m 256 all ltac:(lia)).
  sep_apply_l_atomic (Int64Array.seg_to_seg_shape primes m 256 (sublist m 256 all)).
  repeat progress cancel.
Qed.

Lemma proof_of_add_factors_which_implies_wit_2 : add_factors_which_implies_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_add_factors_which_implies_wit_2_split_goal_spatial.
Qed.
