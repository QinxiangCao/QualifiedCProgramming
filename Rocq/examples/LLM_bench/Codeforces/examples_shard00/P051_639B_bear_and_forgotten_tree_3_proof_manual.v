From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard00 Require Import P051_639B_bear_and_forgotten_tree_3_goal.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard00 Require Import P051_639B_bear_and_forgotten_tree_3_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P051_639B_bear_and_forgotten_tree_3_lib.
Local Open Scope sac.

Lemma proof_of_solver_entail_wit_1_1_split_goal_1 : solver_entail_wit_1_1_split_goal_1.
Proof. LLM_pre_process ltac:(lia || int_auto). unfold Feasible. lia. Qed.

Lemma proof_of_solver_entail_wit_1_1 : solver_entail_wit_1_1.
Proof. aggressive_pre_process. Goal_apply proof_of_solver_entail_wit_1_1_split_goal_1. Qed.

Lemma proof_of_solver_entail_wit_1_2_split_goal_1 : solver_entail_wit_1_2_split_goal_1.
Proof. LLM_pre_process ltac:(lia || int_auto). unfold Feasible. lia. Qed.

Lemma proof_of_solver_entail_wit_1_2 : solver_entail_wit_1_2.
Proof. aggressive_pre_process. Goal_apply proof_of_solver_entail_wit_1_2_split_goal_1. Qed.

Lemma proof_of_solver_entail_wit_2_split_goal_1 : solver_entail_wit_2_split_goal_1.
Proof. LLM_pre_process ltac:(lia || int_auto). Qed.

Lemma proof_of_solver_entail_wit_2_split_goal_2 : solver_entail_wit_2_split_goal_2.
Proof. LLM_pre_process ltac:(lia || int_auto). Qed.

Lemma proof_of_solver_entail_wit_2_split_goal_3 : solver_entail_wit_2_split_goal_3.
Proof. LLM_pre_process ltac:(lia || int_auto). Qed.

Lemma proof_of_solver_entail_wit_2 : solver_entail_wit_2.
Proof. aggressive_pre_process. Goal_apply proof_of_solver_entail_wit_2_split_goal_1. Goal_apply proof_of_solver_entail_wit_2_split_goal_2. Goal_apply proof_of_solver_entail_wit_2_split_goal_3. Qed.

Lemma proof_of_solver_entail_wit_3_split_goal_1 : solver_entail_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct (Z_lt_ge_dec k count) as [Hlt|Hge].
  - rewrite !app_Znth1 by lia.
    match goal with Hcanon : forall j : Z, _ -> CanonicalEndpoints _ _ j _ _ |- _ => apply Hcanon; lia end.
  - assert (k = count) by lia. subst k.
    rewrite !app_Znth2 by lia.
    repeat match goal with Hlen : Zlength ?xs = ?size |- context[Zlength ?xs] => rewrite Hlen end.
    rewrite Z.sub_diag, !Znth0_cons.
    unfold CanonicalEndpoints, CanonicalParent.
    repeat match goal with |- context[if ?cond then _ else _] => destruct cond end; split; lia.
Qed.

Lemma proof_of_solver_entail_wit_3_split_goal_2 : solver_entail_wit_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_app, Zlength_cons, Zlength_nil.
  lia.
Qed.

Lemma proof_of_solver_entail_wit_3_split_goal_3 : solver_entail_wit_3_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_app, Zlength_cons, Zlength_nil.
  lia.
Qed.



Lemma proof_of_solver_entail_wit_3 : solver_entail_wit_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_3_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_3_split_goal_2.
  - Goal_apply proof_of_solver_entail_wit_3_split_goal_3.
Qed.



Lemma proof_of_solver_entail_wit_5_1_split_goal_1 : solver_entail_wit_5_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct (Z_lt_ge_dec k count) as [Hlt|Hge].
  - rewrite !app_Znth1 by lia.
    match goal with Hcanon : forall j : Z, _ -> CanonicalEndpoints _ _ j _ _ |- _ => apply Hcanon; lia end.
  - assert (k = count) by lia. subst k.
    rewrite !app_Znth2 by lia.
    repeat match goal with Hlen : Zlength ?xs = ?size |- context[Zlength ?xs] => rewrite Hlen end.
    rewrite Z.sub_diag, !Znth0_cons.
    unfold CanonicalEndpoints, CanonicalParent.
    repeat match goal with |- context[if ?cond then _ else _] => destruct cond end; split; lia.
Qed.

Lemma proof_of_solver_entail_wit_5_1_split_goal_2 : solver_entail_wit_5_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_app, Zlength_cons, Zlength_nil.
  lia.
Qed.

Lemma proof_of_solver_entail_wit_5_1_split_goal_3 : solver_entail_wit_5_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_app, Zlength_cons, Zlength_nil.
  lia.
Qed.



Lemma proof_of_solver_entail_wit_5_1 : solver_entail_wit_5_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_5_1_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_5_1_split_goal_2.
  - Goal_apply proof_of_solver_entail_wit_5_1_split_goal_3.
Qed.

Lemma proof_of_solver_entail_wit_5_2_split_goal_1 : solver_entail_wit_5_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct (Z_lt_ge_dec k count) as [Hlt|Hge].
  - rewrite !app_Znth1 by lia.
    match goal with Hcanon : forall j : Z, _ -> CanonicalEndpoints _ _ j _ _ |- _ => apply Hcanon; lia end.
  - assert (k = count) by lia. subst k.
    rewrite !app_Znth2 by lia.
    repeat match goal with Hlen : Zlength ?xs = ?size |- context[Zlength ?xs] => rewrite Hlen end.
    rewrite Z.sub_diag, !Znth0_cons.
    unfold CanonicalEndpoints, CanonicalParent.
    repeat match goal with |- context[if ?cond then _ else _] => destruct cond end; split; lia.
Qed.

Lemma proof_of_solver_entail_wit_5_2_split_goal_2 : solver_entail_wit_5_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_app, Zlength_cons, Zlength_nil.
  lia.
Qed.

Lemma proof_of_solver_entail_wit_5_2_split_goal_3 : solver_entail_wit_5_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_app, Zlength_cons, Zlength_nil.
  lia.
Qed.



Lemma proof_of_solver_entail_wit_5_2 : solver_entail_wit_5_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_5_2_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_5_2_split_goal_2.
  - Goal_apply proof_of_solver_entail_wit_5_2_split_goal_3.
Qed.



Lemma proof_of_solver_entail_wit_6_2_split_goal_1 : solver_entail_wit_6_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_solver_entail_wit_6_2 : solver_entail_wit_6_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_solver_entail_wit_6_2_split_goal_1.
Qed.

Lemma proof_of_solver_entail_wit_7_1_split_goal_1 : solver_entail_wit_7_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct (Z_lt_ge_dec k count) as [Hlt|Hge].
  - rewrite !app_Znth1 by lia.
    match goal with Hcanon : forall j : Z, _ -> CanonicalEndpoints _ _ j _ _ |- _ => apply Hcanon; lia end.
  - assert (k = count) by lia. subst k.
    rewrite !app_Znth2 by lia.
    repeat match goal with Hlen : Zlength ?xs = ?size |- context[Zlength ?xs] => rewrite Hlen end.
    rewrite Z.sub_diag, !Znth0_cons.
    unfold CanonicalEndpoints, CanonicalParent.
    repeat match goal with |- context[if ?cond then _ else _] => destruct cond end; split; lia.
Qed.

Lemma proof_of_solver_entail_wit_7_1_split_goal_2 : solver_entail_wit_7_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_app, Zlength_cons, Zlength_nil.
  lia.
Qed.

Lemma proof_of_solver_entail_wit_7_1_split_goal_3 : solver_entail_wit_7_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_app, Zlength_cons, Zlength_nil.
  lia.
Qed.



Lemma proof_of_solver_entail_wit_7_1 : solver_entail_wit_7_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_7_1_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_7_1_split_goal_2.
  - Goal_apply proof_of_solver_entail_wit_7_1_split_goal_3.
Qed.

Lemma proof_of_solver_entail_wit_7_2_split_goal_1 : solver_entail_wit_7_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct (Z_lt_ge_dec k count) as [Hlt|Hge].
  - rewrite !app_Znth1 by lia.
    match goal with Hcanon : forall j : Z, _ -> CanonicalEndpoints _ _ j _ _ |- _ => apply Hcanon; lia end.
  - assert (k = count) by lia. subst k.
    rewrite !app_Znth2 by lia.
    repeat match goal with Hlen : Zlength ?xs = ?size |- context[Zlength ?xs] => rewrite Hlen end.
    rewrite Z.sub_diag, !Znth0_cons.
    unfold CanonicalEndpoints, CanonicalParent.
    repeat match goal with |- context[if ?cond then _ else _] => destruct cond end; split; lia.
Qed.

Lemma proof_of_solver_entail_wit_7_2_split_goal_2 : solver_entail_wit_7_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_app, Zlength_cons, Zlength_nil.
  lia.
Qed.

Lemma proof_of_solver_entail_wit_7_2_split_goal_3 : solver_entail_wit_7_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_app, Zlength_cons, Zlength_nil.
  lia.
Qed.



Lemma proof_of_solver_entail_wit_7_2 : solver_entail_wit_7_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_7_2_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_7_2_split_goal_2.
  - Goal_apply proof_of_solver_entail_wit_7_2_split_goal_3.
Qed.

Lemma proof_of_solver_return_wit_1 : solver_return_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hcount : count = n - 1) by lia.
  assert (Hpre : Pre n d h) by (unfold Pre; lia).
  pose proof (canonical_endpoint_arrays_realize_spec__constructive_returns
    n d h eu_data ev_data Hpre ltac:(assumption)
    ltac:(lia) ltac:(lia) ltac:(intros k Hk; apply PreH17; lia))
    as [Hspec [Hlen Hcoords]].
  assert (Hcoords' : forall i, 0 <= i < Zlength (combine eu_data ev_data) ->
    Znth i eu_data 0 = fst (Znth i (combine eu_data ev_data) inhabitant) /\
    Znth i ev_data 0 = snd (Znth i (combine eu_data ev_data) inhabitant)).
  { intros i Hi.
    rewrite (Znth_indep (combine eu_data ev_data) i inhabitant (0, 0) Hi).
    apply Hcoords. exact Hi. }
  Exists (combine eu_data ev_data) eu_data ev_data.
  split_pure_spatial.
  - rewrite Hlen, <- Hcount. unfold IntArray.full, IntArray.seg, store_array.
    replace (n - 1) with count by lia.
    rewrite !IntArray.undef_seg_empty.
    LLM_pre_process ltac:(lia || int_auto).
  - split_pures; dump_pre_spatial; auto; lia.
Qed.

Lemma proof_of_solver_return_wit_2 : solver_return_wit_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hcount : count = n - 1) by lia.
  assert (Hpre : Pre n d h) by (unfold Pre; lia).
  pose proof (canonical_endpoint_arrays_realize_spec__constructive_returns
    n d h eu_data ev_data Hpre ltac:(assumption)
    ltac:(lia) ltac:(lia) ltac:(intros k Hk; apply PreH17; lia))
    as [Hspec [Hlen Hcoords]].
  assert (Hcoords' : forall i, 0 <= i < Zlength (combine eu_data ev_data) ->
    Znth i eu_data 0 = fst (Znth i (combine eu_data ev_data) inhabitant) /\
    Znth i ev_data 0 = snd (Znth i (combine eu_data ev_data) inhabitant)).
  { intros i Hi.
    rewrite (Znth_indep (combine eu_data ev_data) i inhabitant (0, 0) Hi).
    apply Hcoords. exact Hi. }
  Exists (combine eu_data ev_data) eu_data ev_data.
  split_pure_spatial.
  - rewrite Hlen, <- Hcount. unfold IntArray.full, IntArray.seg, store_array.
    replace (n - 1) with count by lia.
    rewrite !IntArray.undef_seg_empty.
    LLM_pre_process ltac:(lia || int_auto).
  - split_pures; dump_pre_spatial; auto; lia.
Qed.

Lemma proof_of_solver_return_wit_3 : solver_return_wit_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Left.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. unfold Spec. right. split; [reflexivity|].
      intros e Htree.
      pose proof (valid_remembered_tree_diameter_le_twice_height
        n d h e Htree). lia.
Qed.

Lemma proof_of_solver_return_wit_4 : solver_return_wit_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Left.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. unfold Spec. right. split; [reflexivity|].
      intros e Htree. rewrite PreH2 in Htree.
      pose proof (valid_remembered_tree_diameter_one_size_bound__infeasible_returns
        n h e Htree). lia.
Qed.

