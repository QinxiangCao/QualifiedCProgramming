From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard00 Require Import P059_1468J_road_reform_goal.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard00 Require Import P059_1468J_road_reform_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_lib.
Local Open Scope sac.

Lemma proof_of_solver_safety_wit_5_split_goal_1 : solver_safety_wit_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (road_weight__safety_allocation n k roads i inhabitant PreH3 ltac:(lia)) as Hw.
  destruct PreH3 as (_ & Hk & _).
  int_auto; lia.
Qed.

Lemma proof_of_solver_safety_wit_5_split_goal_2 : solver_safety_wit_5_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_solver_safety_wit_5 : solver_safety_wit_5.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_5_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_5_split_goal_2.
Qed.

Lemma proof_of_solver_safety_wit_6_split_goal_1 : solver_safety_wit_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (road_weight__safety_allocation n k roads i inhabitant PreH3 ltac:(lia)) as Hw.
  destruct PreH3 as (_ & Hk & _).
  int_auto; lia.
Qed.

Lemma proof_of_solver_safety_wit_6_split_goal_2 : solver_safety_wit_6_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_solver_safety_wit_6 : solver_safety_wit_6.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_6_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_6_split_goal_2.
Qed.

Lemma proof_of_solver_safety_wit_25_split_goal_1 : solver_safety_wit_25_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (sorted_weight__safety_allocation n k roads sorted_roads sorted_raw order i inhabitant PreH19 PreH32 ltac:(lia)) as Hw.
  int_auto; lia.
Qed.

Lemma proof_of_solver_safety_wit_25_split_goal_2 : solver_safety_wit_25_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_solver_safety_wit_25 : solver_safety_wit_25.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_25_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_25_split_goal_2.
Qed.

Lemma proof_of_solver_entail_wit_1_split_goal_1 : solver_entail_wit_1_split_goal_1.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 unfold ClosestRoadPrefix. left. split; reflexivity.
Qed.

Lemma proof_of_solver_entail_wit_1_split_goal_spatial : solver_entail_wit_1_split_goal_spatial.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 unfold sublist. simpl. unfold EdgeArray.full at 3. unfold store_array. simpl store_array_rec.
 replace (retval + 0 * sizeof_front_end_type (FET_alias "anonymous struct 1")) with retval by ring.
 replace (m - 0) with m by lia.
 repeat rewrite Z.add_0_r.
 Intros.
 try split_pure_spatial; try cancel; try (split_pures; dump_pre_spatial; auto).
Qed.

Lemma proof_of_solver_entail_wit_1 : solver_entail_wit_1.
Proof.
 aggressive_pre_process.
 Goal_apply proof_of_solver_entail_wit_1_split_goal_spatial.
 Goal_apply proof_of_solver_entail_wit_1_split_goal_1.
Qed.

Lemma proof_of_solver_entail_wit_2 : solver_entail_wit_2.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 sep_apply (edge_array_access__edge_access_exit input m roads i inhabitant ltac:(lia)).
 sep_apply (edge_undef_head__edge_access_exit (e+i*sizeof_front_end_type (FET_alias "anonymous struct 1")) (m-i) ltac:(lia)).
 unfold store_road_edge, undef_road_edge, RoadU, RoadV, RoadW.
 destruct (Znth i roads inhabitant) as [[u v] w]. simpl.
 replace (e + i * sizeof_front_end_type (FET_alias "anonymous struct 1") + 0 * sizeof_front_end_type (FET_alias "anonymous struct 1")) with (e + i * sizeof_front_end_type (FET_alias "anonymous struct 1")) by ring.
 replace (e + (i+1) * sizeof_front_end_type (FET_alias "anonymous struct 1")) with (e + i * sizeof_front_end_type (FET_alias "anonymous struct 1") + sizeof_front_end_type (FET_alias "anonymous struct 1")) by ring.
 repeat rewrite Z.add_0_r.
 Intros.
 try split_pure_spatial; try cancel; try (split_pures; dump_pre_spatial; auto).
Qed.

Lemma proof_of_solver_entail_wit_3_1_split_goal_1 : solver_entail_wit_3_1_split_goal_1.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 dump_pre_spatial.
 assert (Hi : 0 <= i < Zlength roads) by lia.
 rewrite (Znth_indep roads i inhabitant (0,0,0) Hi) in *.
 pose proof (road_bound__copy_minimum n k roads i (0,0,0) PreH10 Hi) as Hw.
 assert (Hk : 1 <= k <= 1000000000) by (unfold Pre in PreH10; tauto).
 pose proof (closest_step__copy_minimum k roads i closest (Z.abs (RoadW (Znth i roads (0,0,0))-k)) ltac:(lia) PreH13 eq_refl) as Hstep.
 unfold RoadW in *. destruct (Znth i roads (0,0,0)) as [[u v] w]. simpl in *.
 rewrite Z.abs_eq in Hstep by lia. specialize (Hstep ltac:(lia)).
 rewrite Z.min_r in Hstep by lia.
 exact Hstep.
Qed.

Lemma proof_of_solver_entail_wit_3_1_split_goal_2 : solver_entail_wit_3_1_split_goal_2.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 dump_pre_spatial. unfold Pre in *. intuition lia.
Qed.

Lemma proof_of_solver_entail_wit_3_1_split_goal_3 : solver_entail_wit_3_1_split_goal_3.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 dump_pre_spatial. unfold Pre in *. intuition lia.
Qed.

Lemma proof_of_solver_entail_wit_3_1_split_goal_4 : solver_entail_wit_3_1_split_goal_4.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 dump_pre_spatial. unfold Pre in *. intuition lia.
Qed.

Lemma proof_of_solver_entail_wit_3_1_split_goal_5 : solver_entail_wit_3_1_split_goal_5.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 dump_pre_spatial. unfold Pre in *. intuition lia.
Qed.

Lemma proof_of_solver_entail_wit_3_1_split_goal_6 : solver_entail_wit_3_1_split_goal_6.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 dump_pre_spatial. unfold Pre in *. intuition lia.
Qed.

Lemma proof_of_solver_entail_wit_3_1_split_goal_spatial : solver_entail_wit_3_1_split_goal_spatial.
Proof.
LLM_pre_process ltac:(lia || int_auto).
 assert (Hi : 0 <= i < Zlength roads) by lia.
 rewrite (Znth_indep roads i inhabitant (0,0,0) Hi) in *.
 pose proof (edge_fold__copy_minimum input i (Znth i roads (0,0,0))) as Hfold1. cbn zeta in Hfold1. sep_apply Hfold1.
 pose proof (edge_fold__copy_minimum e i (Znth i roads (0,0,0))) as Hfold2. cbn zeta in Hfold2. sep_apply Hfold2.
 unfold EdgeArray.missing_i, EdgeArray.full.
 sep_apply (store_array_missing_i_merge_to_array _ store_road_edge input i m (Znth i roads (0,0,0)) roads ltac:(lia)).
 rewrite replace_Znth_Znth by lia.
 unfold store_array.
 sep_apply (append_rec__copy_minimum (sublist 0 i roads) e 0 i (Znth i roads (0,0,0))).
 rewrite (sublist_split 0 (i+1) i roads) by lia.
 rewrite (sublist_single (0,0,0) i roads) by lia.
 replace (m-i-1) with (m-(i+1)) by lia.
 cancel.
Qed.

Lemma proof_of_solver_entail_wit_3_1 : solver_entail_wit_3_1.
Proof.
aggressive_pre_process.
 Goal_apply proof_of_solver_entail_wit_3_1_split_goal_spatial.
 Goal_apply proof_of_solver_entail_wit_3_1_split_goal_1.
 Goal_apply proof_of_solver_entail_wit_3_1_split_goal_2.
 Goal_apply proof_of_solver_entail_wit_3_1_split_goal_3.
 Goal_apply proof_of_solver_entail_wit_3_1_split_goal_4.
 Goal_apply proof_of_solver_entail_wit_3_1_split_goal_5.
 Goal_apply proof_of_solver_entail_wit_3_1_split_goal_6.
Qed.

Lemma proof_of_solver_entail_wit_3_2_split_goal_1 : solver_entail_wit_3_2_split_goal_1.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 dump_pre_spatial.
 assert (Hi : 0 <= i < Zlength roads) by lia.
 rewrite (Znth_indep roads i inhabitant (0,0,0) Hi) in *.
 pose proof (road_bound__copy_minimum n k roads i (0,0,0) PreH10 Hi) as Hw.
 assert (Hk : 1 <= k <= 1000000000) by (unfold Pre in PreH10; tauto).
 pose proof (closest_step__copy_minimum k roads i closest (Z.abs (RoadW (Znth i roads (0,0,0))-k)) ltac:(lia) PreH13 eq_refl) as Hstep.
 unfold RoadW in *. destruct (Znth i roads (0,0,0)) as [[u v] w]. simpl in *.
 rewrite Z.abs_neq in Hstep by lia. specialize (Hstep ltac:(lia)).
 rewrite Z.min_r in Hstep by lia.
 replace (-(w-k)) with (k-w) in Hstep by lia.
 exact Hstep.
Qed.

Lemma proof_of_solver_entail_wit_3_2_split_goal_2 : solver_entail_wit_3_2_split_goal_2.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 dump_pre_spatial. unfold Pre in *. intuition lia.
Qed.

Lemma proof_of_solver_entail_wit_3_2_split_goal_3 : solver_entail_wit_3_2_split_goal_3.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 dump_pre_spatial. unfold Pre in *. intuition lia.
Qed.

Lemma proof_of_solver_entail_wit_3_2_split_goal_4 : solver_entail_wit_3_2_split_goal_4.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 dump_pre_spatial. unfold Pre in *. intuition lia.
Qed.

Lemma proof_of_solver_entail_wit_3_2_split_goal_5 : solver_entail_wit_3_2_split_goal_5.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 dump_pre_spatial. unfold Pre in *. intuition lia.
Qed.

Lemma proof_of_solver_entail_wit_3_2_split_goal_6 : solver_entail_wit_3_2_split_goal_6.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 dump_pre_spatial. unfold Pre in *. intuition lia.
Qed.

Lemma proof_of_solver_entail_wit_3_2_split_goal_spatial : solver_entail_wit_3_2_split_goal_spatial.
Proof.
LLM_pre_process ltac:(lia || int_auto).
 assert (Hi : 0 <= i < Zlength roads) by lia.
 rewrite (Znth_indep roads i inhabitant (0,0,0) Hi) in *.
 pose proof (edge_fold__copy_minimum input i (Znth i roads (0,0,0))) as Hfold1. cbn zeta in Hfold1. sep_apply Hfold1.
 pose proof (edge_fold__copy_minimum e i (Znth i roads (0,0,0))) as Hfold2. cbn zeta in Hfold2. sep_apply Hfold2.
 unfold EdgeArray.missing_i, EdgeArray.full.
 sep_apply (store_array_missing_i_merge_to_array _ store_road_edge input i m (Znth i roads (0,0,0)) roads ltac:(lia)).
 rewrite replace_Znth_Znth by lia.
 unfold store_array.
 sep_apply (append_rec__copy_minimum (sublist 0 i roads) e 0 i (Znth i roads (0,0,0))).
 rewrite (sublist_split 0 (i+1) i roads) by lia.
 rewrite (sublist_single (0,0,0) i roads) by lia.
 replace (m-i-1) with (m-(i+1)) by lia.
 cancel.
Qed.

Lemma proof_of_solver_entail_wit_3_2 : solver_entail_wit_3_2.
Proof.
aggressive_pre_process.
 Goal_apply proof_of_solver_entail_wit_3_2_split_goal_spatial.
 Goal_apply proof_of_solver_entail_wit_3_2_split_goal_1.
 Goal_apply proof_of_solver_entail_wit_3_2_split_goal_2.
 Goal_apply proof_of_solver_entail_wit_3_2_split_goal_3.
 Goal_apply proof_of_solver_entail_wit_3_2_split_goal_4.
 Goal_apply proof_of_solver_entail_wit_3_2_split_goal_5.
 Goal_apply proof_of_solver_entail_wit_3_2_split_goal_6.
Qed.

Lemma proof_of_solver_entail_wit_3_3_split_goal_1 : solver_entail_wit_3_3_split_goal_1.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 dump_pre_spatial.
 assert (Hi : 0 <= i < Zlength roads) by lia.
 rewrite (Znth_indep roads i inhabitant (0,0,0) Hi) in *.
 pose proof (road_bound__copy_minimum n k roads i (0,0,0) PreH10 Hi) as Hw.
 assert (Hk : 1 <= k <= 1000000000) by (unfold Pre in PreH10; tauto).
 pose proof (closest_step__copy_minimum k roads i closest (Z.abs (RoadW (Znth i roads (0,0,0))-k)) ltac:(lia) PreH13 eq_refl) as Hstep.
 unfold RoadW in *. destruct (Znth i roads (0,0,0)) as [[u v] w]. simpl in *.
 rewrite Z.abs_eq in Hstep by lia. specialize (Hstep ltac:(lia)).
 rewrite Z.min_l in Hstep by lia.
 exact Hstep.
Qed.

Lemma proof_of_solver_entail_wit_3_3_split_goal_2 : solver_entail_wit_3_3_split_goal_2.
Proof.
 LLM_pre_process ltac:(lia || int_auto). dump_pre_spatial.
 eapply closest_nonnegative__copy_minimum; eauto.
Qed.

Lemma proof_of_solver_entail_wit_3_3_split_goal_3 : solver_entail_wit_3_3_split_goal_3.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 dump_pre_spatial. unfold Pre in *. intuition lia.
Qed.

Lemma proof_of_solver_entail_wit_3_3_split_goal_4 : solver_entail_wit_3_3_split_goal_4.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 dump_pre_spatial. unfold Pre in *. intuition lia.
Qed.

Lemma proof_of_solver_entail_wit_3_3_split_goal_5 : solver_entail_wit_3_3_split_goal_5.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 dump_pre_spatial. unfold Pre in *. intuition lia.
Qed.

Lemma proof_of_solver_entail_wit_3_3_split_goal_6 : solver_entail_wit_3_3_split_goal_6.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 dump_pre_spatial. unfold Pre in *. intuition lia.
Qed.

Lemma proof_of_solver_entail_wit_3_3_split_goal_7 : solver_entail_wit_3_3_split_goal_7.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 dump_pre_spatial. unfold Pre in *. intuition lia.
Qed.

Lemma proof_of_solver_entail_wit_3_3_split_goal_spatial : solver_entail_wit_3_3_split_goal_spatial.
Proof.
LLM_pre_process ltac:(lia || int_auto).
 assert (Hi : 0 <= i < Zlength roads) by lia.
 rewrite (Znth_indep roads i inhabitant (0,0,0) Hi) in *.
 pose proof (edge_fold__copy_minimum input i (Znth i roads (0,0,0))) as Hfold1. cbn zeta in Hfold1. sep_apply Hfold1.
 pose proof (edge_fold__copy_minimum e i (Znth i roads (0,0,0))) as Hfold2. cbn zeta in Hfold2. sep_apply Hfold2.
 unfold EdgeArray.missing_i, EdgeArray.full.
 sep_apply (store_array_missing_i_merge_to_array _ store_road_edge input i m (Znth i roads (0,0,0)) roads ltac:(lia)).
 rewrite replace_Znth_Znth by lia.
 unfold store_array.
 sep_apply (append_rec__copy_minimum (sublist 0 i roads) e 0 i (Znth i roads (0,0,0))).
 rewrite (sublist_split 0 (i+1) i roads) by lia.
 rewrite (sublist_single (0,0,0) i roads) by lia.
 replace (m-i-1) with (m-(i+1)) by lia.
 cancel.
Qed.

Lemma proof_of_solver_entail_wit_3_3 : solver_entail_wit_3_3.
Proof.
aggressive_pre_process.
 Goal_apply proof_of_solver_entail_wit_3_3_split_goal_spatial.
 Goal_apply proof_of_solver_entail_wit_3_3_split_goal_1.
 Goal_apply proof_of_solver_entail_wit_3_3_split_goal_2.
 Goal_apply proof_of_solver_entail_wit_3_3_split_goal_3.
 Goal_apply proof_of_solver_entail_wit_3_3_split_goal_4.
 Goal_apply proof_of_solver_entail_wit_3_3_split_goal_5.
 Goal_apply proof_of_solver_entail_wit_3_3_split_goal_6.
 Goal_apply proof_of_solver_entail_wit_3_3_split_goal_7.
Qed.

Lemma proof_of_solver_entail_wit_3_4_split_goal_1 : solver_entail_wit_3_4_split_goal_1.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 dump_pre_spatial.
 assert (Hi : 0 <= i < Zlength roads) by lia.
 rewrite (Znth_indep roads i inhabitant (0,0,0) Hi) in *.
 pose proof (road_bound__copy_minimum n k roads i (0,0,0) PreH10 Hi) as Hw.
 assert (Hk : 1 <= k <= 1000000000) by (unfold Pre in PreH10; tauto).
 pose proof (closest_step__copy_minimum k roads i closest (Z.abs (RoadW (Znth i roads (0,0,0))-k)) ltac:(lia) PreH13 eq_refl) as Hstep.
 unfold RoadW in *. destruct (Znth i roads (0,0,0)) as [[u v] w]. simpl in *.
 rewrite Z.abs_neq in Hstep by lia. specialize (Hstep ltac:(lia)).
 rewrite Z.min_l in Hstep by lia.
 replace (-(w-k)) with (k-w) in Hstep by lia.
 exact Hstep.
Qed.

Lemma proof_of_solver_entail_wit_3_4_split_goal_2 : solver_entail_wit_3_4_split_goal_2.
Proof.
 LLM_pre_process ltac:(lia || int_auto). dump_pre_spatial.
 eapply closest_nonnegative__copy_minimum; eauto.
Qed.

Lemma proof_of_solver_entail_wit_3_4_split_goal_3 : solver_entail_wit_3_4_split_goal_3.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 dump_pre_spatial. unfold Pre in *. intuition lia.
Qed.

Lemma proof_of_solver_entail_wit_3_4_split_goal_4 : solver_entail_wit_3_4_split_goal_4.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 dump_pre_spatial. unfold Pre in *. intuition lia.
Qed.

Lemma proof_of_solver_entail_wit_3_4_split_goal_5 : solver_entail_wit_3_4_split_goal_5.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 dump_pre_spatial. unfold Pre in *. intuition lia.
Qed.

Lemma proof_of_solver_entail_wit_3_4_split_goal_6 : solver_entail_wit_3_4_split_goal_6.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 dump_pre_spatial. unfold Pre in *. intuition lia.
Qed.

Lemma proof_of_solver_entail_wit_3_4_split_goal_7 : solver_entail_wit_3_4_split_goal_7.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 dump_pre_spatial. unfold Pre in *. intuition lia.
Qed.

Lemma proof_of_solver_entail_wit_3_4_split_goal_spatial : solver_entail_wit_3_4_split_goal_spatial.
Proof.
LLM_pre_process ltac:(lia || int_auto).
 assert (Hi : 0 <= i < Zlength roads) by lia.
 rewrite (Znth_indep roads i inhabitant (0,0,0) Hi) in *.
 pose proof (edge_fold__copy_minimum input i (Znth i roads (0,0,0))) as Hfold1. cbn zeta in Hfold1. sep_apply Hfold1.
 pose proof (edge_fold__copy_minimum e i (Znth i roads (0,0,0))) as Hfold2. cbn zeta in Hfold2. sep_apply Hfold2.
 unfold EdgeArray.missing_i, EdgeArray.full.
 sep_apply (store_array_missing_i_merge_to_array _ store_road_edge input i m (Znth i roads (0,0,0)) roads ltac:(lia)).
 rewrite replace_Znth_Znth by lia.
 unfold store_array.
 sep_apply (append_rec__copy_minimum (sublist 0 i roads) e 0 i (Znth i roads (0,0,0))).
 rewrite (sublist_split 0 (i+1) i roads) by lia.
 rewrite (sublist_single (0,0,0) i roads) by lia.
 replace (m-i-1) with (m-(i+1)) by lia.
 cancel.
Qed.

Lemma proof_of_solver_entail_wit_3_4 : solver_entail_wit_3_4.
Proof.
aggressive_pre_process.
 Goal_apply proof_of_solver_entail_wit_3_4_split_goal_spatial.
 Goal_apply proof_of_solver_entail_wit_3_4_split_goal_1.
 Goal_apply proof_of_solver_entail_wit_3_4_split_goal_2.
 Goal_apply proof_of_solver_entail_wit_3_4_split_goal_3.
 Goal_apply proof_of_solver_entail_wit_3_4_split_goal_4.
 Goal_apply proof_of_solver_entail_wit_3_4_split_goal_5.
 Goal_apply proof_of_solver_entail_wit_3_4_split_goal_6.
 Goal_apply proof_of_solver_entail_wit_3_4_split_goal_7.
Qed.

Lemma proof_of_solver_entail_wit_4_split_goal_1 : solver_entail_wit_4_split_goal_1.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 dump_pre_spatial.
 replace m with i by lia. assumption.
Qed.

Lemma proof_of_solver_entail_wit_4_split_goal_2 : solver_entail_wit_4_split_goal_2.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 dump_pre_spatial.
 destruct PreH12 as [[Hz _]|[Hpos [j [[Hj Hmin] Heq]]]]; [lia|].
 change (0 <= j < i) in Hj.
 pose proof (edge_bounds__edge_access_exit n k roads j (0,0,0) PreH6 ltac:(lia)) as Hb.
 unfold RoadW in Heq. destruct (Znth j roads (0,0,0)) as [[u v] w]. simpl in *.
 subst closest. apply Z.abs_le. lia.
Qed.

Lemma proof_of_solver_entail_wit_4_split_goal_spatial : solver_entail_wit_4_split_goal_spatial.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 assert (i = m) by lia. subst i. rewrite sublist_self by lia.
 replace (m-m) with 0 by lia.
 unfold EdgeArray.undef_full, store_undef_array. simpl store_undef_array_rec.
 repeat rewrite Z.add_0_r.
 Intros.
 try split_pure_spatial; try cancel; try (split_pures; dump_pre_spatial; auto).
Qed.

Lemma proof_of_solver_entail_wit_4 : solver_entail_wit_4.
Proof.
 aggressive_pre_process.
 Goal_apply proof_of_solver_entail_wit_4_split_goal_spatial.
 Goal_apply proof_of_solver_entail_wit_4_split_goal_1.
 Goal_apply proof_of_solver_entail_wit_4_split_goal_2.
Qed.

Lemma proof_of_solver_entail_wit_5_split_goal_1 : solver_entail_wit_5_split_goal_1.
Proof.
LLM_pre_process ltac:(lia).
Qed.

Lemma proof_of_solver_entail_wit_5_split_goal_2 : solver_entail_wit_5_split_goal_2.
Proof.
LLM_pre_process ltac:(reflexivity).
Qed.

Lemma proof_of_solver_entail_wit_5 : solver_entail_wit_5.
Proof.
  aggressive_pre_process.
  - apply derivable1_andp_elim1.
  - apply dump_spatial_left. lia.
  - apply dump_spatial_left. reflexivity.
Qed.

Lemma proof_of_solver_entail_wit_6_split_goal_1 : solver_entail_wit_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto); try tauto; try (repeat split; eauto; try lia).
  destruct (Z_lt_ge_dec j i).
  - rewrite app_Znth1 by lia. apply PreH16. lia.
  - assert (j = i) by lia. subst j.
    rewrite app_Znth2 by lia. rewrite PreH15, Z.sub_diag, Znth0_cons. reflexivity.
Qed.

Lemma proof_of_solver_entail_wit_6_split_goal_2 : solver_entail_wit_6_split_goal_2.
Proof.
LLM_pre_process ltac:(lia).
 rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
Qed.

Lemma proof_of_solver_entail_wit_6 : solver_entail_wit_6.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_6_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_6_split_goal_2.
Qed.

Lemma proof_of_solver_entail_wit_7 : solver_entail_wit_7.
Proof.
LLM_pre_process ltac:(lia).
assert (i = n) by lia. subst i.
assert (Hlen : Zlength initialized_parents = n) by lia.
rewrite Hlen, IntArray.undef_seg_empty.
Exists sorted_roads sorted_raw order initialized_parents.

split_pure_spatial; [cancel (EdgeArray.full input m roads); cancel (EdgeArray.full e m sorted_roads); cancel|].
split_pures; dump_pre_spatial; auto; try lia.
- intros j Hj. rewrite PreH16 by lia. lia.
- apply identity_dsu__initial_states; auto. intros x Hx. apply PreH16. lia.
Qed.

Lemma proof_of_solver_entail_wit_8 : solver_entail_wit_8.
Proof.
LLM_pre_process ltac:(lia).
Exists sorted_roads sorted_raw order initialized_parents (@nil Z).
split_pure_spatial; [cancel (EdgeArray.full input m roads); cancel (EdgeArray.full e m sorted_roads); cancel|].
split_pures; dump_pre_spatial; auto; try lia.
- unfold Pre in PreH6. lia.
- unfold Pre in PreH6. lia.
- intros j Hj. specialize (PreH12 j Hj). tauto.
- eapply empty_kruskal__initial_states; eauto.
Qed.

Lemma proof_of_solver_entail_wit_9_split_goal_1 : solver_entail_wit_9_split_goal_1.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 dump_pre_spatial.
 pose proof (sorted_bounds__edge_access_exit n k roads sorted_roads sorted_raw order i inhabitant PreH7 PreH20 ltac:(lia)). lia.
Qed.

Lemma proof_of_solver_entail_wit_9_split_goal_2 : solver_entail_wit_9_split_goal_2.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 dump_pre_spatial.
 pose proof (sorted_bounds__edge_access_exit n k roads sorted_roads sorted_raw order i inhabitant PreH7 PreH20 ltac:(lia)). lia.
Qed.

Lemma proof_of_solver_entail_wit_9_split_goal_3 : solver_entail_wit_9_split_goal_3.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 dump_pre_spatial.
 pose proof (sorted_bounds__edge_access_exit n k roads sorted_roads sorted_raw order i inhabitant PreH7 PreH20 ltac:(lia)). lia.
Qed.

Lemma proof_of_solver_entail_wit_9_split_goal_4 : solver_entail_wit_9_split_goal_4.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 dump_pre_spatial.
 pose proof (sorted_bounds__edge_access_exit n k roads sorted_roads sorted_raw order i inhabitant PreH7 PreH20 ltac:(lia)). lia.
Qed.

Lemma proof_of_solver_entail_wit_9_split_goal_spatial : solver_entail_wit_9_split_goal_spatial.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 sep_apply (edge_array_access__edge_access_exit e m sorted_roads i inhabitant ltac:(lia)).
 unfold store_road_edge, RoadU, RoadV, RoadW.
 destruct (Znth i sorted_roads inhabitant) as [[u v] w]. simpl. sepcon_assoc_change. cancel.
Qed.











Lemma proof_of_solver_entail_wit_9 : solver_entail_wit_9.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_9_split_goal_spatial.
  - Goal_apply proof_of_solver_entail_wit_9_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_9_split_goal_2.
  - Goal_apply proof_of_solver_entail_wit_9_split_goal_3.
  - Goal_apply proof_of_solver_entail_wit_9_split_goal_4.
Qed.

Lemma proof_of_solver_entail_wit_10_1 : solver_entail_wit_10_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof PreH32 as Hsort.
  destruct Hsort as [Hlen [_ [_ [Hidx _]]]].
  assert (Hi : 0<=i<Zlength sorted_roads) by lia.
  pose proof (Znth_indep sorted_roads i inhabitant (0,0,0) Hi) as Hdefault.
  rewrite Hdefault in *.
  pose proof PreH14 as [_ [Hmiddle [HrootA HfixA]]].
  pose proof PreH8 as [Hmiddle' [Hafter [HrootB HfixB]]].
  pose proof (root_transport__kruskal_transition _ _ _ _ _ _ _ Hmiddle Hafter PreH7 HrootA) as HrootA'.
  pose proof (sorted_index_valid__kruskal_transition _ _ _ _ _ PreH32 Hi) as Hq.
  rewrite (Hidx i Hi) in HrootA',HrootB.
  assert (HrootAA : ParentRoot parents_after_2 (RoadU (Znth (Znth i order 0) roads (0,0,0))-1) retval).
  { destruct (Znth (Znth i order 0) roads (0,0,0)) as [[u v] w]. exact HrootA'. }
  assert (HrootBB : ParentRoot parents_after_2 (RoadV (Znth (Znth i order 0) roads (0,0,0))-1) retval_2).
  { destruct (Znth (Znth i order 0) roads (0,0,0)) as [[u v] w]. exact HrootB. }
  assert (Hdis : ~EdgeEndpointsConnected roads selected (Znth i order 0)).
  { unfold EdgeEndpointsConnected.
    replace (RoadU (Znth (Znth i order 0) roads (0,0,0))) with
      (RoadU (Znth (Znth i order 0) roads (0,0,0))-1+1) by lia.
    replace (RoadV (Znth (Znth i order 0) roads (0,0,0))) with
      (RoadV (Znth (Znth i order 0) roads (0,0,0))-1+1) by lia.
    eapply roots_disconnected__kruskal_transition; eauto. }
  pose proof (dsu_union__kruskal_transition _ _ _ _ _ _ _ Hafter Hq HrootAA HrootBB PreH2) as Hnewdsu.
  pose proof (kruskal_add__kruskal_transition _ _ _ _ _ _ _ _ _ PreH19 PreH39 Hi Hdis) as Hnext.
  assert (Hnewlen : Zlength (replace_Znth retval retval_2 parents_after_2)=n).
  { rewrite ListLib.Zlength_replace_Znth. exact PreH5. }
  assert (Hnewrange : forall j, 0<=j<n -> 0<=Znth j (replace_Znth retval retval_2 parents_after_2) 0<n).
  { intros j Hj. destruct (Z.eq_dec j retval) as [Heq|Hneq].
    - subst j. rewrite Znth_replace_Znth_Same by lia. lia.
    - rewrite Znth_replace_Znth_Diff by lia. apply PreH6. exact Hj. }
  pose proof (kruskal_prefix_accumulator _ _ _ _ _ _ _ _ _ Hnext) as Hnewsum.
  pose proof (kruskal_prefix_extendable _ _ _ _ _ _ _ _ _ Hnext) as [Hnewnd [Hnewvalid _]].
  pose proof (excess_bound__kruskal_transition _ _ _ _ _ PreH19 Hnewnd Hnewvalid Hnewsum) as Hbounds.
  pose proof (kruskal_prefix_cardinality _ _ _ _ _ _ _ _ _ Hnext) as Hcard.
  rewrite Hcard in Hbounds.
  assert (Hcost : Z.max 0 (RoadW (Znth i sorted_roads (0,0,0))-k)=snd (Znth i sorted_roads (0,0,0))-k).
  { destruct (Znth i sorted_roads (0,0,0)) as [[u v] w]. cbn [RoadW] in *. apply Z.max_r. lia. }
  rewrite Hcost in Hnext,Hbounds.
  Exists sorted_roads sorted_raw order (replace_Znth retval retval_2 parents_after_2) (Znth i order 0::selected).
  split_pure_spatial.
  - cancel (IntArray.full p n (replace_Znth retval retval_2 parents_after_2)).
    cancel (EdgeArray.full input m roads).
    sep_apply_r_atomic (edge_close__kruskal_transition e i m sorted_roads (0,0,0) ltac:(lia)).
    unfold store_road_edge, RoadU, RoadV, RoadW.
    destruct (Znth i sorted_roads (0,0,0)) as [[u v] w]. cbn. repeat progress cancel.
  - split_pures; dump_pre_spatial; first [assumption | lia].
Qed.

Lemma proof_of_solver_entail_wit_10_2 : solver_entail_wit_10_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof PreH32 as Hsort.
  destruct Hsort as [Hlen [_ [_ [Hidx _]]]].
  assert (Hi : 0<=i<Zlength sorted_roads) by lia.
  pose proof (Znth_indep sorted_roads i inhabitant (0,0,0) Hi) as Hdefault.
  rewrite Hdefault in *.
  pose proof PreH14 as [_ [Hmiddle [HrootA HfixA]]].
  pose proof PreH8 as [Hmiddle' [Hafter [HrootB HfixB]]].
  pose proof (root_transport__kruskal_transition _ _ _ _ _ _ _ Hmiddle Hafter PreH7 HrootA) as HrootA'.
  pose proof (sorted_index_valid__kruskal_transition _ _ _ _ _ PreH32 Hi) as Hq.
  rewrite (Hidx i Hi) in HrootA',HrootB.
  assert (HrootAA : ParentRoot parents_after_2 (RoadU (Znth (Znth i order 0) roads (0,0,0))-1) retval).
  { destruct (Znth (Znth i order 0) roads (0,0,0)) as [[u v] w]. exact HrootA'. }
  assert (HrootBB : ParentRoot parents_after_2 (RoadV (Znth (Znth i order 0) roads (0,0,0))-1) retval_2).
  { destruct (Znth (Znth i order 0) roads (0,0,0)) as [[u v] w]. exact HrootB. }
  assert (Hdis : ~EdgeEndpointsConnected roads selected (Znth i order 0)).
  { unfold EdgeEndpointsConnected.
    replace (RoadU (Znth (Znth i order 0) roads (0,0,0))) with
      (RoadU (Znth (Znth i order 0) roads (0,0,0))-1+1) by lia.
    replace (RoadV (Znth (Znth i order 0) roads (0,0,0))) with
      (RoadV (Znth (Znth i order 0) roads (0,0,0))-1+1) by lia.
    eapply roots_disconnected__kruskal_transition; eauto. }
  pose proof (dsu_union__kruskal_transition _ _ _ _ _ _ _ Hafter Hq HrootAA HrootBB PreH2) as Hnewdsu.
  pose proof (kruskal_add__kruskal_transition _ _ _ _ _ _ _ _ _ PreH19 PreH39 Hi Hdis) as Hnext.
  assert (Hnewlen : Zlength (replace_Znth retval retval_2 parents_after_2)=n).
  { rewrite ListLib.Zlength_replace_Znth. exact PreH5. }
  assert (Hnewrange : forall j, 0<=j<n -> 0<=Znth j (replace_Znth retval retval_2 parents_after_2) 0<n).
  { intros j Hj. destruct (Z.eq_dec j retval) as [Heq|Hneq].
    - subst j. rewrite Znth_replace_Znth_Same by lia. lia.
    - rewrite Znth_replace_Znth_Diff by lia. apply PreH6. exact Hj. }
  pose proof (kruskal_prefix_accumulator _ _ _ _ _ _ _ _ _ Hnext) as Hnewsum.
  pose proof (kruskal_prefix_extendable _ _ _ _ _ _ _ _ _ Hnext) as [Hnewnd [Hnewvalid _]].
  pose proof (excess_bound__kruskal_transition _ _ _ _ _ PreH19 Hnewnd Hnewvalid Hnewsum) as Hbounds.
  pose proof (kruskal_prefix_cardinality _ _ _ _ _ _ _ _ _ Hnext) as Hcard.
  rewrite Hcard in Hbounds.
  assert (Hcost : Z.max 0 (RoadW (Znth i sorted_roads (0,0,0))-k)=0).
  { destruct (Znth i sorted_roads (0,0,0)) as [[u v] w]. cbn [RoadW] in *. cbn in PreH1. apply Z.max_l. lia. }
  rewrite Hcost, Z.add_0_r in Hnext,Hbounds.
  Exists sorted_roads sorted_raw order (replace_Znth retval retval_2 parents_after_2) (Znth i order 0::selected).
  split_pure_spatial.
  - cancel (IntArray.full p n (replace_Znth retval retval_2 parents_after_2)).
    cancel (EdgeArray.full input m roads).
    sep_apply_r_atomic (edge_close__kruskal_transition e i m sorted_roads (0,0,0) ltac:(lia)).
    unfold store_road_edge, RoadU, RoadV, RoadW.
    destruct (Znth i sorted_roads (0,0,0)) as [[u v] w]. cbn. repeat progress cancel.
  - split_pures; dump_pre_spatial; first [assumption | lia].
Qed.

Lemma proof_of_solver_entail_wit_10_3 : solver_entail_wit_10_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (find_connected__kruskal_transition _ _ _ _ _ _ _ PreH13) as Hleft.
  pose proof (find_connected__kruskal_transition _ _ _ _ _ _ _ PreH7) as Hright.
  replace (fst (fst (Znth i sorted_roads inhabitant)) - 1 + 1) with
    (fst (fst (Znth i sorted_roads inhabitant))) in Hleft by lia.
  replace (snd (fst (Znth i sorted_roads inhabitant)) - 1 + 1) with
    (snd (fst (Znth i sorted_roads inhabitant))) in Hright by lia.
  pose proof PreH31 as Hsort.
  destruct Hsort as [Hlen [_ [_ [Hidx _]]]].
  assert (Hi : 0 <= i < Zlength sorted_roads) by lia.
  pose proof (Znth_indep sorted_roads i inhabitant (0,0,0) Hi) as Hdefault.
  assert (Hconn : EdgeEndpointsConnected roads selected (Znth i order 0)).
  { unfold EdgeEndpointsConnected. rewrite <- (Hidx i Hi), <- Hdefault.
    unfold RoadU, RoadV. destruct (Znth i sorted_roads inhabitant) as [[u v] w].
    cbn in Hleft,Hright. unfold RoadConnected in *.
    transitivity_nn (retval+1); [exact Hleft|].
    rewrite PreH1. apply connected_sym__kruskal_transition. exact Hright. }
  pose proof (kruskal_skip__kruskal_transition _ _ _ _ _ _ _ _ _ PreH38 Hconn) as Hnext.
  pose proof (proj1 (proj2 PreH7)) as Hdsu.
  Exists sorted_roads sorted_raw order parents_after_2 selected.
  split_pure_spatial.
  - cancel (IntArray.full p n parents_after_2).
    cancel (EdgeArray.full input m roads).
    sep_apply_r_atomic (edge_close__kruskal_transition e i m sorted_roads inhabitant ltac:(lia)).
    unfold store_road_edge, RoadU, RoadV, RoadW.
    destruct (Znth i sorted_roads inhabitant) as [[u v] w]. cbn. repeat progress cancel.
  - split_pures; dump_pre_spatial; first [assumption | lia].
Qed.

Lemma proof_of_solver_entail_wit_11_1 : solver_entail_wit_11_1.
Proof.
  LLM_pre_process ltac:(lia).
  assert (Hused : used = n - 1).
  { eapply prefix_complete__final_result; [eassumption| |lia]. assert (Hi : i = Zlength roads) by lia. rewrite <- Hi. eassumption. }
  assert (Hencoding : RoadEncoding sorted_roads sorted_raw).
  { unfold RoadSortResult in *; tauto. }
  assert (Hminimum : MinimumExcessForest n k roads selected (n-1) sum).
  { rewrite <- Hused. unfold KruskalPrefixState in *; tauto. }
  assert (Hclosest : ClosestRoadPrefix k roads (Zlength roads) closest).
  { match goal with H : m = Zlength roads |- _ => rewrite <- H end; assumption. }
  destruct (reform_optimum__final_result n k roads selected sum closest
    ltac:(assumption) Hclosest Hminimum ltac:(lia)) as [Hpositive Hzero].
  destruct (Z.eq_dec sum 0) as [Hz|Hnz].
  - Right. Exists i. rewrite IntArray.undef_seg_empty.
    split_pure_spatial.
    + cancel (EdgeArray.full input m roads).
      cancel (EdgeArray.full e m sorted_roads).
      cancel.
    + split_pures; dump_pre_spatial; auto; lia.
  - Left. Exists i. rewrite IntArray.undef_seg_empty.
    split_pure_spatial.
    + cancel (EdgeArray.full input m roads).
      cancel (EdgeArray.full e m sorted_roads).
      cancel.
    + split_pures; dump_pre_spatial; auto; lia.
Qed.

Lemma proof_of_solver_entail_wit_11_2 : solver_entail_wit_11_2.
Proof.
  LLM_pre_process ltac:(lia).
  assert (Hused : used = n - 1).
  { lia. }
  assert (Hencoding : RoadEncoding sorted_roads sorted_raw).
  { unfold RoadSortResult in *; tauto. }
  assert (Hminimum : MinimumExcessForest n k roads selected (n-1) sum).
  { rewrite <- Hused. unfold KruskalPrefixState in *; tauto. }
  assert (Hclosest : ClosestRoadPrefix k roads (Zlength roads) closest).
  { match goal with H : m = Zlength roads |- _ => rewrite <- H end; assumption. }
  destruct (reform_optimum__final_result n k roads selected sum closest
    ltac:(assumption) Hclosest Hminimum ltac:(lia)) as [Hpositive Hzero].
  destruct (Z.eq_dec sum 0) as [Hz|Hnz].
  - Right. Exists i. rewrite IntArray.undef_seg_empty.
    split_pure_spatial.
    + cancel (EdgeArray.full input m roads).
      cancel (EdgeArray.full e m sorted_roads).
      cancel.
    + split_pures; dump_pre_spatial; auto; lia.
  - Left. Exists i. rewrite IntArray.undef_seg_empty.
    split_pure_spatial.
    + cancel (EdgeArray.full input m roads).
      cancel (EdgeArray.full e m sorted_roads).
      cancel.
    + split_pures; dump_pre_spatial; auto; lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_1_pure_split_goal_1 : solver_partial_solve_wit_1_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  unfold EdgeAllocationSize. apply unsigned_last_nbits_eq. exact PreH9.
Qed.

Lemma proof_of_solver_partial_solve_wit_1_pure : solver_partial_solve_wit_1_pure.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_solver_partial_solve_wit_1_pure_split_goal_1.
Qed.

Lemma proof_of_solver_partial_solve_wit_2_pure_split_goal_1 : solver_partial_solve_wit_2_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  unfold EdgeAllocationSize. ring.
Qed.

Lemma proof_of_solver_partial_solve_wit_2_pure : solver_partial_solve_wit_2_pure.
Proof.
  unfold solver_partial_solve_wit_2_pure.
  right.
  exact proof_of_solver_partial_solve_wit_2_pure_split_goal_1.
Qed.



Lemma proof_of_solver_partial_solve_wit_6_pure_split_goal_1 : solver_partial_solve_wit_6_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial. exact (proj1 (proj2 PreH28)).
Qed.



Lemma proof_of_solver_partial_solve_wit_6_pure : solver_partial_solve_wit_6_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_6_pure_split_goal_1.
Qed.

Lemma proof_of_solver_partial_solve_wit_8_pure_split_goal_1 : solver_partial_solve_wit_8_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto). dump_pre_spatial. unfold RoadSortResult in *. intuition lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_8_pure : solver_partial_solve_wit_8_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_8_pure_split_goal_1.
Qed.

Lemma proof_of_solver_partial_solve_wit_9_pure_split_goal_1 : solver_partial_solve_wit_9_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto). dump_pre_spatial. unfold RoadSortResult in *. intuition lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_9_pure : solver_partial_solve_wit_9_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_9_pure_split_goal_1.
Qed.

Lemma proof_of_solver_partial_solve_wit_10_pure_split_goal_1 : solver_partial_solve_wit_10_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto). dump_pre_spatial. unfold Pre in *. intuition lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_10_pure : solver_partial_solve_wit_10_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_10_pure_split_goal_1.
Qed.

Lemma proof_of_solver_partial_solve_wit_11_pure_split_goal_1 : solver_partial_solve_wit_11_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto). dump_pre_spatial. unfold Pre in *. intuition lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_11_pure : solver_partial_solve_wit_11_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_11_pure_split_goal_1.
Qed.
