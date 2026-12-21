From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.NOIP.y2005.P1051 Require Import p1051_goal.
From SimpleC.EE.LLM_bench.NOIP.y2005.P1051 Require Import p1051_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2005.P1051.p1051_lib.
Local Open Scope sac.

Lemma proof_of_scholarship_amount_return_wit_1_split_goal_1 : scholarship_amount_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold scholarship.
  repeat match goal with
  | |- context [Z.ltb ?x ?y] =>
      first [replace (Z.ltb x y) with true by (symmetry; apply Z.ltb_lt; lia)
            |replace (Z.ltb x y) with false by (symmetry; apply Z.ltb_ge; lia)]
  | |- context [Z.eqb ?x ?y] =>
      first [replace (Z.eqb x y) with true by (symmetry; apply Z.eqb_eq; lia)
            |replace (Z.eqb x y) with false by (symmetry; apply Z.eqb_neq; lia)]
  end.
  reflexivity.
Qed.

Lemma proof_of_scholarship_amount_return_wit_1 : scholarship_amount_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_scholarship_amount_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_scholarship_amount_return_wit_2_split_goal_1 : scholarship_amount_return_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold scholarship.
  repeat match goal with
  | |- context [Z.ltb ?x ?y] =>
      first [replace (Z.ltb x y) with true by (symmetry; apply Z.ltb_lt; lia)
            |replace (Z.ltb x y) with false by (symmetry; apply Z.ltb_ge; lia)]
  | |- context [Z.eqb ?x ?y] =>
      first [replace (Z.eqb x y) with true by (symmetry; apply Z.eqb_eq; lia)
            |replace (Z.eqb x y) with false by (symmetry; apply Z.eqb_neq; lia)]
  end.
  reflexivity.
Qed.

Lemma proof_of_scholarship_amount_return_wit_2 : scholarship_amount_return_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_scholarship_amount_return_wit_2_split_goal_1.
Qed.

Lemma proof_of_scholarship_amount_return_wit_3_split_goal_1 : scholarship_amount_return_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold scholarship.
  repeat match goal with
  | |- context [Z.ltb ?x ?y] =>
      first [replace (Z.ltb x y) with true by (symmetry; apply Z.ltb_lt; lia)
            |replace (Z.ltb x y) with false by (symmetry; apply Z.ltb_ge; lia)]
  | |- context [Z.eqb ?x ?y] =>
      first [replace (Z.eqb x y) with true by (symmetry; apply Z.eqb_eq; lia)
            |replace (Z.eqb x y) with false by (symmetry; apply Z.eqb_neq; lia)]
  end.
  reflexivity.
Qed.

Lemma proof_of_scholarship_amount_return_wit_3 : scholarship_amount_return_wit_3.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_scholarship_amount_return_wit_3_split_goal_1.
Qed.

Lemma proof_of_scholarship_amount_return_wit_4_split_goal_1 : scholarship_amount_return_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold scholarship.
  repeat match goal with
  | |- context [Z.ltb ?x ?y] =>
      first [replace (Z.ltb x y) with true by (symmetry; apply Z.ltb_lt; lia)
            |replace (Z.ltb x y) with false by (symmetry; apply Z.ltb_ge; lia)]
  | |- context [Z.eqb ?x ?y] =>
      first [replace (Z.eqb x y) with true by (symmetry; apply Z.eqb_eq; lia)
            |replace (Z.eqb x y) with false by (symmetry; apply Z.eqb_neq; lia)]
  end.
  reflexivity.
Qed.

Lemma proof_of_scholarship_amount_return_wit_4 : scholarship_amount_return_wit_4.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_scholarship_amount_return_wit_4_split_goal_1.
Qed.

Lemma proof_of_scholarship_amount_return_wit_5_split_goal_1 : scholarship_amount_return_wit_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold scholarship.
  repeat match goal with
  | |- context [Z.ltb ?x ?y] =>
      first [replace (Z.ltb x y) with true by (symmetry; apply Z.ltb_lt; lia)
            |replace (Z.ltb x y) with false by (symmetry; apply Z.ltb_ge; lia)]
  | |- context [Z.eqb ?x ?y] =>
      first [replace (Z.eqb x y) with true by (symmetry; apply Z.eqb_eq; lia)
            |replace (Z.eqb x y) with false by (symmetry; apply Z.eqb_neq; lia)]
  end.
  reflexivity.
Qed.

Lemma proof_of_scholarship_amount_return_wit_5 : scholarship_amount_return_wit_5.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_scholarship_amount_return_wit_5_split_goal_1.
Qed.

Lemma proof_of_scholarship_amount_return_wit_6_split_goal_1 : scholarship_amount_return_wit_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold scholarship.
  repeat match goal with
  | |- context [Z.ltb ?x ?y] =>
      first [replace (Z.ltb x y) with true by (symmetry; apply Z.ltb_lt; lia)
            |replace (Z.ltb x y) with false by (symmetry; apply Z.ltb_ge; lia)]
  | |- context [Z.eqb ?x ?y] =>
      first [replace (Z.eqb x y) with true by (symmetry; apply Z.eqb_eq; lia)
            |replace (Z.eqb x y) with false by (symmetry; apply Z.eqb_neq; lia)]
  end.
  reflexivity.
Qed.

Lemma proof_of_scholarship_amount_return_wit_6 : scholarship_amount_return_wit_6.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_scholarship_amount_return_wit_6_split_goal_1.
Qed.

Lemma proof_of_scholarship_amount_return_wit_7_split_goal_1 : scholarship_amount_return_wit_7_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold scholarship.
  repeat match goal with
  | |- context [Z.ltb ?a ?b] =>
      let H := fresh "Hlt" in
      destruct (Z.ltb a b) eqn:H;
      [apply Z.ltb_lt in H | apply Z.ltb_ge in H]; try lia
  | |- context [Z.eqb ?a ?b] =>
      let H := fresh "Heq" in
      destruct (Z.eqb a b) eqn:H;
      [apply Z.eqb_eq in H | apply Z.eqb_neq in H]; try lia
  end;
  cbn [andb]; lia.
Qed.

Lemma proof_of_scholarship_amount_return_wit_7 : scholarship_amount_return_wit_7.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_scholarship_amount_return_wit_7_split_goal_1.
Qed.

Lemma proof_of_scholarship_amount_return_wit_8_split_goal_1 : scholarship_amount_return_wit_8_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold scholarship.
  repeat match goal with
  | |- context [Z.ltb ?a ?b] =>
      let H := fresh "Hlt" in
      destruct (Z.ltb a b) eqn:H;
      [apply Z.ltb_lt in H | apply Z.ltb_ge in H]; try lia
  | |- context [Z.eqb ?a ?b] =>
      let H := fresh "Heq" in
      destruct (Z.eqb a b) eqn:H;
      [apply Z.eqb_eq in H | apply Z.eqb_neq in H]; try lia
  end;
  cbn [andb]; lia.
Qed.

Lemma proof_of_scholarship_amount_return_wit_8 : scholarship_amount_return_wit_8.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_scholarship_amount_return_wit_8_split_goal_1.
Qed.

Lemma proof_of_scholarship_amount_return_wit_9_split_goal_1 : scholarship_amount_return_wit_9_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold scholarship.
  repeat match goal with
  | |- context [Z.ltb ?a ?b] =>
      let H := fresh "Hlt" in
      destruct (Z.ltb a b) eqn:H;
      [apply Z.ltb_lt in H | apply Z.ltb_ge in H]; try lia
  | |- context [Z.eqb ?a ?b] =>
      let H := fresh "Heq" in
      destruct (Z.eqb a b) eqn:H;
      [apply Z.eqb_eq in H | apply Z.eqb_neq in H]; try lia
  end;
  cbn [andb]; lia.
Qed.

Lemma proof_of_scholarship_amount_return_wit_9 : scholarship_amount_return_wit_9.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_scholarship_amount_return_wit_9_split_goal_1.
Qed.

Lemma proof_of_scholarship_amount_return_wit_10_split_goal_1 : scholarship_amount_return_wit_10_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold scholarship.
  repeat match goal with
  | |- context [Z.ltb ?a ?b] =>
      let H := fresh "Hlt" in
      destruct (Z.ltb a b) eqn:H;
      [apply Z.ltb_lt in H | apply Z.ltb_ge in H]; try lia
  | |- context [Z.eqb ?a ?b] =>
      let H := fresh "Heq" in
      destruct (Z.eqb a b) eqn:H;
      [apply Z.eqb_eq in H | apply Z.eqb_neq in H]; try lia
  end;
  cbn [andb]; lia.
Qed.

Lemma proof_of_scholarship_amount_return_wit_10 : scholarship_amount_return_wit_10.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_scholarship_amount_return_wit_10_split_goal_1.
Qed.

Lemma proof_of_scholarship_amount_return_wit_11_split_goal_1 : scholarship_amount_return_wit_11_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold scholarship.
  repeat match goal with
  | |- context [Z.ltb ?a ?b] =>
      let H := fresh "Hlt" in
      destruct (Z.ltb a b) eqn:H;
      [apply Z.ltb_lt in H | apply Z.ltb_ge in H]; try lia
  | |- context [Z.eqb ?a ?b] =>
      let H := fresh "Heq" in
      destruct (Z.eqb a b) eqn:H;
      [apply Z.eqb_eq in H | apply Z.eqb_neq in H]; try lia
  end;
  cbn [andb]; lia.
Qed.

Lemma proof_of_scholarship_amount_return_wit_11 : scholarship_amount_return_wit_11.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_scholarship_amount_return_wit_11_split_goal_1.
Qed.

Lemma proof_of_scholarship_amount_return_wit_12_split_goal_1 : scholarship_amount_return_wit_12_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold scholarship.
  repeat match goal with
  | |- context [Z.ltb ?a ?b] =>
      let H := fresh "Hlt" in
      destruct (Z.ltb a b) eqn:H;
      [apply Z.ltb_lt in H | apply Z.ltb_ge in H]; try lia
  | |- context [Z.eqb ?a ?b] =>
      let H := fresh "Heq" in
      destruct (Z.eqb a b) eqn:H;
      [apply Z.eqb_eq in H | apply Z.eqb_neq in H]; try lia
  end;
  cbn [andb]; lia.
Qed.

Lemma proof_of_scholarship_amount_return_wit_12 : scholarship_amount_return_wit_12.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_scholarship_amount_return_wit_12_split_goal_1.
Qed.

Lemma proof_of_scholarship_amount_return_wit_13_split_goal_1 : scholarship_amount_return_wit_13_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold scholarship.
  repeat match goal with
  | |- context [Z.ltb ?x ?y] =>
      let H := fresh "Hlt" in
      destruct (Z.ltb x y) eqn:H;
        [apply Z.ltb_lt in H | apply Z.ltb_ge in H]; try lia
  | |- context [Z.eqb ?x ?y] =>
      let H := fresh "Heq" in
      destruct (Z.eqb x y) eqn:H;
        [apply Z.eqb_eq in H | apply Z.eqb_neq in H]; try lia
  end;
    cbn [andb]; lia.
Qed.

Lemma proof_of_scholarship_amount_return_wit_13 : scholarship_amount_return_wit_13.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_scholarship_amount_return_wit_13_split_goal_1.
Qed.

Lemma proof_of_scholarship_amount_return_wit_14_split_goal_1 : scholarship_amount_return_wit_14_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold scholarship.
  repeat match goal with
  | |- context [Z.ltb ?x ?y] =>
      let H := fresh "Hlt" in
      destruct (Z.ltb x y) eqn:H;
        [apply Z.ltb_lt in H | apply Z.ltb_ge in H]; try lia
  | |- context [Z.eqb ?x ?y] =>
      let H := fresh "Heq" in
      destruct (Z.eqb x y) eqn:H;
        [apply Z.eqb_eq in H | apply Z.eqb_neq in H]; try lia
  end;
    cbn [andb]; lia.
Qed.

Lemma proof_of_scholarship_amount_return_wit_14 : scholarship_amount_return_wit_14.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_scholarship_amount_return_wit_14_split_goal_1.
Qed.

Lemma proof_of_scholarship_amount_return_wit_15_split_goal_1 : scholarship_amount_return_wit_15_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold scholarship.
  repeat match goal with
  | |- context [Z.ltb ?x ?y] =>
      let H := fresh "Hlt" in
      destruct (Z.ltb x y) eqn:H;
        [apply Z.ltb_lt in H | apply Z.ltb_ge in H]; try lia
  | |- context [Z.eqb ?x ?y] =>
      let H := fresh "Heq" in
      destruct (Z.eqb x y) eqn:H;
        [apply Z.eqb_eq in H | apply Z.eqb_neq in H]; try lia
  end;
    cbn [andb]; lia.
Qed.

Lemma proof_of_scholarship_amount_return_wit_15 : scholarship_amount_return_wit_15.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_scholarship_amount_return_wit_15_split_goal_1.
Qed.

Lemma proof_of_scholarship_amount_return_wit_16_split_goal_1 : scholarship_amount_return_wit_16_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold scholarship.
  repeat match goal with
  | |- context [Z.ltb ?x ?y] =>
      let H := fresh "Hlt" in
      destruct (Z.ltb x y) eqn:H;
        [apply Z.ltb_lt in H | apply Z.ltb_ge in H]; try lia
  | |- context [Z.eqb ?x ?y] =>
      let H := fresh "Heq" in
      destruct (Z.eqb x y) eqn:H;
        [apply Z.eqb_eq in H | apply Z.eqb_neq in H]; try lia
  end;
    cbn [andb]; lia.
Qed.

Lemma proof_of_scholarship_amount_return_wit_16 : scholarship_amount_return_wit_16.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_scholarship_amount_return_wit_16_split_goal_1.
Qed.

Lemma proof_of_scholarship_amount_return_wit_17_split_goal_1 : scholarship_amount_return_wit_17_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold scholarship.
  repeat match goal with
  | |- context [Z.ltb ?x ?y] =>
      let H := fresh "Hlt" in
      destruct (Z.ltb x y) eqn:H;
        [apply Z.ltb_lt in H | apply Z.ltb_ge in H]; try lia
  | |- context [Z.eqb ?x ?y] =>
      let H := fresh "Heq" in
      destruct (Z.eqb x y) eqn:H;
        [apply Z.eqb_eq in H | apply Z.eqb_neq in H]; try lia
  end;
    cbn [andb]; lia.
Qed.

Lemma proof_of_scholarship_amount_return_wit_17 : scholarship_amount_return_wit_17.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_scholarship_amount_return_wit_17_split_goal_1.
Qed.

Lemma proof_of_scholarship_amount_return_wit_18_split_goal_1 : scholarship_amount_return_wit_18_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold scholarship.
  repeat match goal with
  | |- context [Z.ltb ?x ?y] =>
      let H := fresh "Hlt" in
      destruct (Z.ltb x y) eqn:H;
        [apply Z.ltb_lt in H | apply Z.ltb_ge in H]; try lia
  | |- context [Z.eqb ?x ?y] =>
      let H := fresh "Heq" in
      destruct (Z.eqb x y) eqn:H;
        [apply Z.eqb_eq in H | apply Z.eqb_neq in H]; try lia
  end;
    cbn [andb]; lia.
Qed.

Lemma proof_of_scholarship_amount_return_wit_18 : scholarship_amount_return_wit_18.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_scholarship_amount_return_wit_18_split_goal_1.
Qed.

Lemma proof_of_scholarship_amount_return_wit_19_split_goal_1 : scholarship_amount_return_wit_19_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold scholarship.
  repeat match goal with
  | |- context [Z.ltb ?x ?y] =>
      let H := fresh in destruct (Z.ltb x y) eqn:H;
        [apply Z.ltb_lt in H | apply Z.ltb_ge in H]; try lia
  | |- context [Z.eqb ?x ?y] =>
      let H := fresh in destruct (Z.eqb x y) eqn:H;
        [apply Z.eqb_eq in H | apply Z.eqb_neq in H]; try lia
  end;
  cbn [andb]; lia.
Qed.

Lemma proof_of_scholarship_amount_return_wit_19 : scholarship_amount_return_wit_19.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_scholarship_amount_return_wit_19_split_goal_1.
Qed.

Lemma proof_of_scholarship_amount_return_wit_20_split_goal_1 : scholarship_amount_return_wit_20_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold scholarship.
  repeat match goal with
  | |- context [Z.ltb ?x ?y] =>
      let H := fresh in destruct (Z.ltb x y) eqn:H;
        [apply Z.ltb_lt in H | apply Z.ltb_ge in H]; try lia
  | |- context [Z.eqb ?x ?y] =>
      let H := fresh in destruct (Z.eqb x y) eqn:H;
        [apply Z.eqb_eq in H | apply Z.eqb_neq in H]; try lia
  end;
  cbn [andb]; lia.
Qed.

Lemma proof_of_scholarship_amount_return_wit_20 : scholarship_amount_return_wit_20.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_scholarship_amount_return_wit_20_split_goal_1.
Qed.

Lemma proof_of_scholarship_amount_return_wit_21_split_goal_1 : scholarship_amount_return_wit_21_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold scholarship.
  repeat match goal with
  | |- context [Z.ltb ?x ?y] =>
      let H := fresh in destruct (Z.ltb x y) eqn:H;
        [apply Z.ltb_lt in H | apply Z.ltb_ge in H]; try lia
  | |- context [Z.eqb ?x ?y] =>
      let H := fresh in destruct (Z.eqb x y) eqn:H;
        [apply Z.eqb_eq in H | apply Z.eqb_neq in H]; try lia
  end;
  cbn [andb]; lia.
Qed.

Lemma proof_of_scholarship_amount_return_wit_21 : scholarship_amount_return_wit_21.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_scholarship_amount_return_wit_21_split_goal_1.
Qed.

Lemma proof_of_scholarship_amount_return_wit_22_split_goal_1 : scholarship_amount_return_wit_22_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold scholarship.
  repeat match goal with
  | |- context [Z.ltb ?x ?y] =>
      let H := fresh in destruct (Z.ltb x y) eqn:H;
        [apply Z.ltb_lt in H | apply Z.ltb_ge in H]; try lia
  | |- context [Z.eqb ?x ?y] =>
      let H := fresh in destruct (Z.eqb x y) eqn:H;
        [apply Z.eqb_eq in H | apply Z.eqb_neq in H]; try lia
  end;
  cbn [andb]; lia.
Qed.

Lemma proof_of_scholarship_amount_return_wit_22 : scholarship_amount_return_wit_22.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_scholarship_amount_return_wit_22_split_goal_1.
Qed.

Lemma proof_of_scholarship_amount_return_wit_23_split_goal_1 : scholarship_amount_return_wit_23_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold scholarship.
  repeat match goal with
  | |- context [Z.ltb ?x ?y] =>
      let H := fresh in destruct (Z.ltb x y) eqn:H;
        [apply Z.ltb_lt in H | apply Z.ltb_ge in H]; try lia
  | |- context [Z.eqb ?x ?y] =>
      let H := fresh in destruct (Z.eqb x y) eqn:H;
        [apply Z.eqb_eq in H | apply Z.eqb_neq in H]; try lia
  end;
  cbn [andb]; lia.
Qed.

Lemma proof_of_scholarship_amount_return_wit_23 : scholarship_amount_return_wit_23.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_scholarship_amount_return_wit_23_split_goal_1.
Qed.

Lemma proof_of_scholarship_amount_return_wit_24_split_goal_1 : scholarship_amount_return_wit_24_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold scholarship.
  repeat match goal with
  | |- context [Z.ltb ?x ?y] =>
      let H := fresh in destruct (Z.ltb x y) eqn:H;
        [apply Z.ltb_lt in H | apply Z.ltb_ge in H]; try lia
  | |- context [Z.eqb ?x ?y] =>
      let H := fresh in destruct (Z.eqb x y) eqn:H;
        [apply Z.eqb_eq in H | apply Z.eqb_neq in H]; try lia
  end;
  cbn [andb]; lia.
Qed.

Lemma proof_of_scholarship_amount_return_wit_24 : scholarship_amount_return_wit_24.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_scholarship_amount_return_wit_24_split_goal_1.
Qed.

Lemma proof_of_scholarship_amount_return_wit_25_split_goal_1 : scholarship_amount_return_wit_25_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold scholarship.
  repeat match goal with
  | |- context [Z.ltb ?x ?y] =>
      first [replace (Z.ltb x y) with true by (symmetry; apply Z.ltb_lt; lia)
            | replace (Z.ltb x y) with false by (symmetry; apply Z.ltb_ge; lia)]
  | |- context [Z.eqb ?x ?y] =>
      first [replace (Z.eqb x y) with true by (symmetry; apply Z.eqb_eq; lia)
            | replace (Z.eqb x y) with false by (symmetry; apply Z.eqb_neq; lia)]
  end.
  cbn [andb].
  lia.
Qed.

Lemma proof_of_scholarship_amount_return_wit_25 : scholarship_amount_return_wit_25.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_scholarship_amount_return_wit_25_split_goal_1.
Qed.

Lemma proof_of_scholarship_amount_return_wit_26_split_goal_1 : scholarship_amount_return_wit_26_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold scholarship.
  repeat match goal with
  | |- context [Z.ltb ?x ?y] =>
      first [replace (Z.ltb x y) with true by (symmetry; apply Z.ltb_lt; lia)
            | replace (Z.ltb x y) with false by (symmetry; apply Z.ltb_ge; lia)]
  | |- context [Z.eqb ?x ?y] =>
      first [replace (Z.eqb x y) with true by (symmetry; apply Z.eqb_eq; lia)
            | replace (Z.eqb x y) with false by (symmetry; apply Z.eqb_neq; lia)]
  end.
  cbn [andb].
  lia.
Qed.

Lemma proof_of_scholarship_amount_return_wit_26 : scholarship_amount_return_wit_26.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_scholarship_amount_return_wit_26_split_goal_1.
Qed.

Lemma proof_of_scholarship_amount_return_wit_27_split_goal_1 : scholarship_amount_return_wit_27_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold scholarship.
  repeat match goal with
  | |- context [Z.ltb ?x ?y] =>
      first [replace (Z.ltb x y) with true by (symmetry; apply Z.ltb_lt; lia)
            | replace (Z.ltb x y) with false by (symmetry; apply Z.ltb_ge; lia)]
  | |- context [Z.eqb ?x ?y] =>
      first [replace (Z.eqb x y) with true by (symmetry; apply Z.eqb_eq; lia)
            | replace (Z.eqb x y) with false by (symmetry; apply Z.eqb_neq; lia)]
  end.
  cbn [andb].
  lia.
Qed.

Lemma proof_of_scholarship_amount_return_wit_27 : scholarship_amount_return_wit_27.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_scholarship_amount_return_wit_27_split_goal_1.
Qed.

Lemma proof_of_scholarship_amount_return_wit_28_split_goal_1 : scholarship_amount_return_wit_28_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold scholarship.
  repeat match goal with
  | |- context [Z.ltb ?x ?y] =>
      first [replace (Z.ltb x y) with true by (symmetry; apply Z.ltb_lt; lia)
            | replace (Z.ltb x y) with false by (symmetry; apply Z.ltb_ge; lia)]
  | |- context [Z.eqb ?x ?y] =>
      first [replace (Z.eqb x y) with true by (symmetry; apply Z.eqb_eq; lia)
            | replace (Z.eqb x y) with false by (symmetry; apply Z.eqb_neq; lia)]
  end.
  cbn [andb].
  lia.
Qed.

Lemma proof_of_scholarship_amount_return_wit_28 : scholarship_amount_return_wit_28.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_scholarship_amount_return_wit_28_split_goal_1.
Qed.

Lemma proof_of_scholarship_amount_return_wit_29_split_goal_1 : scholarship_amount_return_wit_29_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold scholarship.
  repeat match goal with
  | |- context [Z.ltb ?x ?y] =>
      first [replace (Z.ltb x y) with true by (symmetry; apply Z.ltb_lt; lia)
            | replace (Z.ltb x y) with false by (symmetry; apply Z.ltb_ge; lia)]
  | |- context [Z.eqb ?x ?y] =>
      first [replace (Z.eqb x y) with true by (symmetry; apply Z.eqb_eq; lia)
            | replace (Z.eqb x y) with false by (symmetry; apply Z.eqb_neq; lia)]
  end.
  cbn [andb].
  lia.
Qed.

Lemma proof_of_scholarship_amount_return_wit_29 : scholarship_amount_return_wit_29.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_scholarship_amount_return_wit_29_split_goal_1.
Qed.

Lemma proof_of_scholarship_amount_return_wit_30_split_goal_1 : scholarship_amount_return_wit_30_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold scholarship.
  repeat match goal with
  | |- context [Z.ltb ?x ?y] =>
      first [replace (Z.ltb x y) with true by (symmetry; apply Z.ltb_lt; lia)
            | replace (Z.ltb x y) with false by (symmetry; apply Z.ltb_ge; lia)]
  | |- context [Z.eqb ?x ?y] =>
      first [replace (Z.eqb x y) with true by (symmetry; apply Z.eqb_eq; lia)
            | replace (Z.eqb x y) with false by (symmetry; apply Z.eqb_neq; lia)]
  end.
  cbn [andb].
  lia.
Qed.

Lemma proof_of_scholarship_amount_return_wit_30 : scholarship_amount_return_wit_30.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_scholarship_amount_return_wit_30_split_goal_1.
Qed.

Lemma proof_of_scholarship_amount_return_wit_31_split_goal_1 : scholarship_amount_return_wit_31_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold scholarship.
  repeat match goal with
  | |- context [Z.ltb ?a ?b] =>
      let H := fresh in
      destruct (Z.ltb a b) eqn:H;
      [apply Z.ltb_lt in H | apply Z.ltb_ge in H]; try lia
  | |- context [Z.eqb ?a ?b] =>
      let H := fresh in
      destruct (Z.eqb a b) eqn:H;
      [apply Z.eqb_eq in H | apply Z.eqb_neq in H]; try lia
  end;
  cbn [andb]; lia.
Qed.

Lemma proof_of_scholarship_amount_return_wit_31 : scholarship_amount_return_wit_31.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_scholarship_amount_return_wit_31_split_goal_1.
Qed.

Lemma proof_of_scholarship_amount_return_wit_32_split_goal_1 : scholarship_amount_return_wit_32_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold scholarship.
  repeat match goal with
  | |- context [Z.ltb ?a ?b] =>
      let H := fresh in
      destruct (Z.ltb a b) eqn:H;
      [apply Z.ltb_lt in H | apply Z.ltb_ge in H]; try lia
  | |- context [Z.eqb ?a ?b] =>
      let H := fresh in
      destruct (Z.eqb a b) eqn:H;
      [apply Z.eqb_eq in H | apply Z.eqb_neq in H]; try lia
  end;
  cbn [andb]; lia.
Qed.

Lemma proof_of_scholarship_amount_return_wit_32 : scholarship_amount_return_wit_32.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_scholarship_amount_return_wit_32_split_goal_1.
Qed.

Lemma proof_of_scholarship_amount_return_wit_33_split_goal_1 : scholarship_amount_return_wit_33_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold scholarship.
  repeat match goal with
  | |- context [Z.ltb ?a ?b] =>
      let H := fresh in
      destruct (Z.ltb a b) eqn:H;
      [apply Z.ltb_lt in H | apply Z.ltb_ge in H]; try lia
  | |- context [Z.eqb ?a ?b] =>
      let H := fresh in
      destruct (Z.eqb a b) eqn:H;
      [apply Z.eqb_eq in H | apply Z.eqb_neq in H]; try lia
  end;
  cbn [andb]; lia.
Qed.

Lemma proof_of_scholarship_amount_return_wit_33 : scholarship_amount_return_wit_33.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_scholarship_amount_return_wit_33_split_goal_1.
Qed.

Lemma proof_of_scholarship_summary_entail_wit_1 : scholarship_summary_entail_wit_1.
Proof.
  aggressive_pre_process.
  all: apply dump_spatial_left; first [assumption | reflexivity | lia].
Qed.

Lemma proof_of_scholarship_summary_entail_wit_2_1_split_goal_1 : scholarship_summary_entail_wit_2_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  replace (0 + retval) with retval by lia.
  apply single_student_summary__summary_transition; [lia |].
  unfold row_scholarship.
  match goal with
  | H : retval = scholarship (Znth _ (Znth ?i rows ?d) _) _ _ _ _ |- _ =>
      rewrite (Znth_indep rows i d nil) in H by lia;
      replace i with 0 in H by lia;
      exact H
  end.
Qed.

Lemma proof_of_scholarship_summary_entail_wit_2_1 : scholarship_summary_entail_wit_2_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_scholarship_summary_entail_wit_2_1_split_goal_1.
Qed.

Lemma proof_of_scholarship_summary_entail_wit_2_2_split_goal_1 : scholarship_summary_entail_wit_2_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  eapply replace_winner__summary_transition; [lia | eassumption | | lia].
  unfold row_scholarship.
  match goal with
  | H : retval = scholarship (Znth _ (Znth i rows ?d) _) _ _ _ _ |- _ =>
      rewrite (Znth_indep rows i d nil) in H by lia; exact H
  end.
Qed.

Lemma proof_of_scholarship_summary_entail_wit_2_2 : scholarship_summary_entail_wit_2_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_scholarship_summary_entail_wit_2_2_split_goal_1.
Qed.

Lemma proof_of_scholarship_summary_entail_wit_2_3_split_goal_1 : scholarship_summary_entail_wit_2_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  assert (Hzero : retval = 0) by lia.
  replace (0 + retval) with 0 by lia.
  apply single_student_summary__summary_transition; [lia |].
  unfold row_scholarship.
  match goal with
  | H : retval = scholarship (Znth _ (Znth ?i rows ?d) _) _ _ _ _ |- _ =>
      rewrite (Znth_indep rows i d nil) in H by lia;
      replace i with 0 in H by lia;
      rewrite <- H; symmetry; exact Hzero
  end.
Qed.

Lemma proof_of_scholarship_summary_entail_wit_2_3 : scholarship_summary_entail_wit_2_3.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_scholarship_summary_entail_wit_2_3_split_goal_1.
Qed.

Lemma proof_of_scholarship_summary_entail_wit_2_4_split_goal_1 : scholarship_summary_entail_wit_2_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  eapply keep_winner__summary_transition; [lia | eassumption | | lia].
  unfold row_scholarship.
  match goal with
  | H : retval = scholarship (Znth _ (Znth i rows ?d) _) _ _ _ _ |- _ =>
      rewrite (Znth_indep rows i d nil) in H by lia; exact H
  end.
Qed.

Lemma proof_of_scholarship_summary_entail_wit_2_4 : scholarship_summary_entail_wit_2_4.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_scholarship_summary_entail_wit_2_4_split_goal_1.
Qed.

Lemma proof_of_scholarship_summary_return_wit_1_split_goal_1 : scholarship_summary_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace count with i by lia.
  assumption.
Qed.

Lemma proof_of_scholarship_summary_return_wit_1 : scholarship_summary_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_scholarship_summary_return_wit_1_split_goal_1.
Qed.
