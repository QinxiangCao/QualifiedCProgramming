From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.NOIP Require Import AutomaticProofs.
From SimpleC.EE.LLM_bench.NOIP.y2025.P14635 Require Import p14635_goal.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2025.P14635.p14635_lib.
Local Open Scope sac.

#[local] Hint Resolve
  quot2_nonneg__recursive_sort_entry
  quot2_le_self__recursive_sort_entry
  quot_lt_self__recursive_sort_entry
  quot_ge_one__recursive_sort_entry
  Forall_sublist__recursive_sort_entry
  Forall_sublist_Z_local__alternating_purchase_optimum
  Forall_sublist__prefix_optimization
  : noip_sublist.

(* Reuse the already proved array-length, quotient, and sublist lemmas. *)
Ltac slice_lengths :=
  repeat match goal with |- ?antecedent |-- _ =>
    multimatch antecedent with context [IntArray.full ?base ?size ?values] =>
      tryif (match goal with _ : Zlength values = size |- _ => idtac end)
        then fail
        else prop_apply (IntArray.full_Zlength base size values);
             let length_fact := fresh "Length" in Intros_p length_fact
    end
  end.

Ltac slice_half_bounds :=
  repeat match goal with |- context [Z.quot ?difference 2] =>
    tryif (match goal with _ : 0 <= Z.quot difference 2 |- _ => idtac end)
      then fail
      else let nonneg := fresh "Nonnegative" in
           let half_lo := fresh "HalfLo" in
           let half_hi := fresh "HalfHi" in
           assert (nonneg : 0 <= difference) by lia;
           pose proof (quot2_nonneg__recursive_sort_entry difference nonneg) as half_lo;
           pose proof (quot2_le_self__recursive_sort_entry difference nonneg) as half_hi
  end.

Ltac slice_inherit_forall :=
  match goal with
  | H : Forall ?property (sublist ?old_lo ?old_hi ?source)
    |- Forall ?property (sublist ?lo ?hi ?target) =>
    first [constr_eq source target
          | let equality := fresh "EqualSlice" in
            assert (equality : sublist lo hi target = sublist lo hi source) by
              (apply sublist_eq_Znth__recursive_sort_entry; try lia;
               intros i in_range;
               match goal with Hpoint : forall _ : Z, _ |- _ =>
                 solve [eapply Hpoint; intuition lia]
               end);
            rewrite equality];
    apply (Forall_sublist__recursive_sort_entry property source lo hi old_lo old_hi old_hi);
    first [exact H | lia]
  end.

Ltac slice_solve :=
  lazymatch goal with
  | |- _ |-- _ && _ => apply _derivable1_andp_intros; slice_solve
  | |- _ |-- “ _ ” =>
      dump_pre_spatial;
      first [assumption | solve_array_side_condition |
             (slice_half_bounds; first [lia | slice_inherit_forall])]
  | _ => cancel_spatial_assertions
  end.

Ltac solve_sublist_vc := intros; slice_lengths; slice_solve.

Lemma proof_of_sort_prices_safety_wit_1 : sort_prices_safety_wit_1.
Proof. solve_vc. Qed.

Lemma proof_of_sort_prices_safety_wit_2 : sort_prices_safety_wit_2.
Proof. solve_vc. Qed.

Lemma proof_of_sort_prices_safety_wit_4 : sort_prices_safety_wit_4.
Proof. solve_vc. Qed.

Lemma proof_of_sort_prices_safety_wit_5 : sort_prices_safety_wit_5.
Proof. solve_vc. Qed.

Lemma proof_of_sort_prices_safety_wit_6 : sort_prices_safety_wit_6.
Proof. solve_vc. Qed.

Lemma proof_of_sort_prices_safety_wit_7 : sort_prices_safety_wit_7.
Proof. solve_vc. Qed.

Lemma proof_of_sort_prices_safety_wit_9 : sort_prices_safety_wit_9.
Proof. solve_vc. Qed.

Lemma proof_of_sort_prices_safety_wit_11 : sort_prices_safety_wit_11.
Proof. solve_vc. Qed.

Lemma proof_of_sort_prices_safety_wit_13 : sort_prices_safety_wit_13.
Proof. solve_vc. Qed.

Lemma proof_of_sort_prices_safety_wit_15 : sort_prices_safety_wit_15.
Proof. solve_vc. Qed.

Lemma proof_of_sort_prices_safety_wit_17 : sort_prices_safety_wit_17.
Proof. solve_vc. Qed.

Lemma proof_of_sort_prices_safety_wit_19 : sort_prices_safety_wit_19.
Proof. solve_vc. Qed.

Lemma proof_of_sort_prices_safety_wit_21 : sort_prices_safety_wit_21.
Proof. solve_vc. Qed.

Lemma proof_of_sort_prices_safety_wit_23 : sort_prices_safety_wit_23.
Proof. solve_vc. Qed.

Lemma proof_of_sort_prices_partial_solve_wit_1 : sort_prices_partial_solve_wit_1.
Proof.
  unfold sort_prices_partial_solve_wit_1, sort_prices_partial_solve_wit_1_aux.
  solve_sublist_vc.
Qed.

Lemma proof_of_sort_prices_partial_solve_wit_2 : sort_prices_partial_solve_wit_2.
Proof.
  unfold sort_prices_partial_solve_wit_2, sort_prices_partial_solve_wit_2_aux.
  solve_sublist_vc.
Qed.

Lemma proof_of_sort_prices_partial_solve_wit_3 : sort_prices_partial_solve_wit_3.
Proof.
  unfold sort_prices_partial_solve_wit_3.
  solve_array_vc.
Qed.

Lemma proof_of_sort_prices_partial_solve_wit_4 : sort_prices_partial_solve_wit_4.
Proof.
  unfold sort_prices_partial_solve_wit_4.
  solve_array_vc.
Qed.

Lemma proof_of_sort_prices_partial_solve_wit_5 : sort_prices_partial_solve_wit_5.
Proof.
  unfold sort_prices_partial_solve_wit_5.
  solve_array_vc.
Qed.

Lemma proof_of_sort_prices_partial_solve_wit_6 : sort_prices_partial_solve_wit_6.
Proof.
  unfold sort_prices_partial_solve_wit_6.
  solve_array_vc.
Qed.

Lemma proof_of_sort_prices_partial_solve_wit_7 : sort_prices_partial_solve_wit_7.
Proof.
  unfold sort_prices_partial_solve_wit_7.
  solve_array_vc.
Qed.

Lemma proof_of_sort_prices_partial_solve_wit_8 : sort_prices_partial_solve_wit_8.
Proof.
  unfold sort_prices_partial_solve_wit_8.
  solve_array_vc.
Qed.

Lemma proof_of_sort_prices_partial_solve_wit_9 : sort_prices_partial_solve_wit_9.
Proof.
  unfold sort_prices_partial_solve_wit_9.
  solve_array_vc.
Qed.

Lemma proof_of_sort_prices_partial_solve_wit_10 : sort_prices_partial_solve_wit_10.
Proof.
  unfold sort_prices_partial_solve_wit_10.
  solve_array_vc.
Qed.

Lemma proof_of_sort_prices_partial_solve_wit_11 : sort_prices_partial_solve_wit_11.
Proof.
  unfold sort_prices_partial_solve_wit_11.
  solve_array_vc.
Qed.

Lemma proof_of_sort_prices_partial_solve_wit_12 : sort_prices_partial_solve_wit_12.
Proof.
  unfold sort_prices_partial_solve_wit_12.
  solve_array_vc.
Qed.

Lemma proof_of_sort_prices_partial_solve_wit_13 : sort_prices_partial_solve_wit_13.
Proof.
  unfold sort_prices_partial_solve_wit_13.
  solve_array_vc.
Qed.

Lemma proof_of_sort_prices_partial_solve_wit_14 : sort_prices_partial_solve_wit_14.
Proof.
  unfold sort_prices_partial_solve_wit_14.
  solve_array_vc.
Qed.

Lemma proof_of_maximum_candies_safety_wit_1 : maximum_candies_safety_wit_1.
Proof. solve_vc. Qed.

Lemma proof_of_maximum_candies_safety_wit_2 : maximum_candies_safety_wit_2.
Proof. solve_vc. Qed.

Lemma proof_of_maximum_candies_safety_wit_4 : maximum_candies_safety_wit_4.
Proof. solve_vc. Qed.

Lemma proof_of_maximum_candies_safety_wit_6 : maximum_candies_safety_wit_6.
Proof. solve_vc. Qed.

Lemma proof_of_maximum_candies_safety_wit_8 : maximum_candies_safety_wit_8.
Proof. solve_vc. Qed.

Lemma proof_of_maximum_candies_safety_wit_9 : maximum_candies_safety_wit_9.
Proof. solve_vc. Qed.

Lemma proof_of_maximum_candies_safety_wit_11 : maximum_candies_safety_wit_11.
Proof. solve_vc. Qed.

Lemma proof_of_maximum_candies_safety_wit_12 : maximum_candies_safety_wit_12.
Proof. solve_vc. Qed.

Lemma proof_of_maximum_candies_safety_wit_13 : maximum_candies_safety_wit_13.
Proof. solve_vc. Qed.

Lemma proof_of_maximum_candies_safety_wit_15 : maximum_candies_safety_wit_15.
Proof. solve_vc. Qed.

Lemma proof_of_maximum_candies_safety_wit_16 : maximum_candies_safety_wit_16.
Proof. solve_vc. Qed.

Lemma proof_of_maximum_candies_safety_wit_19 : maximum_candies_safety_wit_19.
Proof. solve_vc. Qed.

Lemma proof_of_maximum_candies_safety_wit_21 : maximum_candies_safety_wit_21.
Proof. solve_vc. Qed.

Lemma proof_of_maximum_candies_safety_wit_22 : maximum_candies_safety_wit_22.
Proof. solve_vc. Qed.

Lemma proof_of_maximum_candies_safety_wit_24 : maximum_candies_safety_wit_24.
Proof. solve_vc. Qed.

Lemma proof_of_maximum_candies_partial_solve_wit_1 : maximum_candies_partial_solve_wit_1.
Proof.
  unfold maximum_candies_partial_solve_wit_1.
  solve_array_vc.
Qed.

Lemma proof_of_maximum_candies_partial_solve_wit_2 : maximum_candies_partial_solve_wit_2.
Proof.
  unfold maximum_candies_partial_solve_wit_2.
  solve_array_vc.
Qed.

Lemma proof_of_maximum_candies_partial_solve_wit_3 : maximum_candies_partial_solve_wit_3.
Proof.
  unfold maximum_candies_partial_solve_wit_3.
  solve_array_vc.
Qed.

Lemma proof_of_maximum_candies_partial_solve_wit_4 : maximum_candies_partial_solve_wit_4.
Proof.
  unfold maximum_candies_partial_solve_wit_4.
  solve_array_vc.
Qed.

Lemma proof_of_sort_prices_safety_wit_8 : sort_prices_safety_wit_8.
Proof. Unfold; intros; repeat apply _derivable1_andp_intros; apply dump_spatial_left; lia || int_auto. Qed.

Lemma proof_of_sort_prices_safety_wit_10 : sort_prices_safety_wit_10.
Proof. Unfold; intros; repeat apply _derivable1_andp_intros; apply dump_spatial_left; lia || int_auto. Qed.

Lemma proof_of_sort_prices_safety_wit_12 : sort_prices_safety_wit_12.
Proof. Unfold; intros; repeat apply _derivable1_andp_intros; apply dump_spatial_left; lia || int_auto. Qed.

Lemma proof_of_sort_prices_safety_wit_14 : sort_prices_safety_wit_14.
Proof. Unfold; intros; repeat apply _derivable1_andp_intros; apply dump_spatial_left; lia || int_auto. Qed.

Lemma proof_of_sort_prices_safety_wit_16 : sort_prices_safety_wit_16.
Proof. Unfold; intros; repeat apply _derivable1_andp_intros; apply dump_spatial_left; lia || int_auto. Qed.

Lemma proof_of_sort_prices_safety_wit_18 : sort_prices_safety_wit_18.
Proof. Unfold; intros; repeat apply _derivable1_andp_intros; apply dump_spatial_left; lia || int_auto. Qed.

Lemma proof_of_sort_prices_safety_wit_20 : sort_prices_safety_wit_20.
Proof. Unfold; intros; repeat apply _derivable1_andp_intros; apply dump_spatial_left; lia || int_auto. Qed.

Lemma proof_of_sort_prices_safety_wit_22 : sort_prices_safety_wit_22.
Proof. Unfold; intros; repeat apply _derivable1_andp_intros; apply dump_spatial_left; lia || int_auto. Qed.

Lemma proof_of_sort_prices_safety_wit_24 : sort_prices_safety_wit_24.
Proof. Unfold; intros; repeat apply _derivable1_andp_intros; apply dump_spatial_left; lia || int_auto. Qed.

Lemma proof_of_maximum_candies_safety_wit_5 : maximum_candies_safety_wit_5.
Proof. Unfold; intros; repeat apply _derivable1_andp_intros; apply dump_spatial_left; lia || int_auto. Qed.

Lemma proof_of_maximum_candies_safety_wit_7 : maximum_candies_safety_wit_7.
Proof. Unfold; intros; repeat apply _derivable1_andp_intros; apply dump_spatial_left; lia || int_auto. Qed.

Lemma proof_of_maximum_candies_safety_wit_23 : maximum_candies_safety_wit_23.
Proof. Unfold; intros; repeat apply _derivable1_andp_intros; apply dump_spatial_left; lia || int_auto. Qed.

Lemma proof_of_maximum_candies_safety_wit_25 : maximum_candies_safety_wit_25.
Proof. Unfold; intros; repeat apply _derivable1_andp_intros; apply dump_spatial_left; lia || int_auto. Qed.
