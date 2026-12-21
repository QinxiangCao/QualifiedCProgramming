From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Import P086_639D_bear_and_contribution_goal.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Import P086_639D_bear_and_contribution_c_program.
#[local] Existing Instance P086_639D_bear_and_contribution_c_program.ProgramCEnv | 0.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Import P086_639D_bear_and_contribution_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P086_639D_bear_and_contribution_lib.
Local Open Scope sac.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Import P086_639D_bear_and_contribution_proof_manual5.

Lemma proof_of_solver_entail_wit_9_1 : solver_entail_wit_9_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hall := tie_cost_from_sweep__solver_sweep_value contributions sh ct cb
                    st sb hl n k b c W j i hsum).
  destruct Hall as [Hks [Hsv [Htc [Hlo Hhi]]]]; try assumption.
  Exists sh ct cb st sb hl.
  split_pure_spatial.
  - repeat cancel.
  - split_pures; dump_pre_spatial;
      first [ assumption | lia | reflexivity ].
Qed.

Lemma proof_of_solver_entail_wit_9_2 : solver_entail_wit_9_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst hsize.
  assert (Hall := tie_cost_from_sweep__solver_sweep_value contributions sh ct cb
                    st sb hl n k b c W j i hsum).
  destruct Hall as [Hks [Hsv [Htc [Hlo Hhi]]]]; try assumption.
  Exists sh ct cb st sb hl.
  split_pure_spatial.
  - repeat cancel.
  - split_pures; dump_pre_spatial;
      first [ assumption | lia | reflexivity ].
Qed.

Lemma proof_of_solver_entail_wit_9_3 : solver_entail_wit_9_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hall := tie_cost_from_sweep__solver_sweep_value contributions sh ct cb
                    st sb hl n k b c W j i hsum).
  destruct Hall as [Hks [Hsv [Htc [Hlo Hhi]]]]; try assumption.
  Exists sh ct cb st sb hl.
  split_pure_spatial.
  - repeat cancel.
  - split_pures; dump_pre_spatial;
      first [ assumption | lia | reflexivity ].
Qed.

Lemma proof_of_solver_entail_wit_9_4 : solver_entail_wit_9_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst hsize.
  assert (Hall := tie_cost_from_sweep__solver_sweep_value contributions sh ct cb
                    st sb hl n k b c W j i hsum).
  destruct Hall as [Hks [Hsv [Htc [Hlo Hhi]]]]; try assumption.
  Exists sh ct cb st sb hl.
  split_pure_spatial.
  - repeat cancel.
  - split_pures; dump_pre_spatial;
      first [ assumption | lia | reflexivity ].
Qed.

Lemma proof_of_solver_entail_wit_10_1 : solver_entail_wit_10_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hnew : SweepBest contributions k b c j st sb W (i + 1) total).
  { unfold SweepBest.
    apply (best_state_step__solver_best_update
             (SweepSet contributions k b c j st sb W i)
             (SweepSet contributions k b c j st sb W (i + 1))
             best total).
    - exact PreH44.
    - apply (sweep_set_step__solver_best_update contributions k b c
               j st sb W i total); [ lia | exact PreH42 ].
    - lia.
    - left; lia. }
  destruct (Z_lt_le_dec k (i + 1)) as [Hcase | Hcase].
  - Left.
    Exists sh ct cb st sb hl.
    split_pure_spatial.
    + cancel (Int64Array.full values n contributions).
      cancel (Int64Array.full shifted n sh).
      cancel (Int64Array.full cand_t n st).
      cancel (Int64Array.full cand_base n sb).
      cancel (Int64Array.full heap n hl).
    + split_pures; dump_pre_spatial; first [ assumption | lia | tauto ].
  - Right.
    Exists sh ct cb st sb hl.
    split_pure_spatial.
    + cancel (Int64Array.full values n contributions).
      cancel (Int64Array.full shifted n sh).
      cancel (Int64Array.full cand_t n st).
      cancel (Int64Array.full cand_base n sb).
      cancel (Int64Array.full heap n hl).
    + split_pures; dump_pre_spatial; first [ assumption | lia | tauto ].
Qed.

Lemma proof_of_solver_entail_wit_10_2 : solver_entail_wit_10_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hnew : SweepBest contributions k b c j st sb W (i + 1) total).
  { unfold SweepBest.
    apply (best_state_step__solver_best_update
             (SweepSet contributions k b c j st sb W i)
             (SweepSet contributions k b c j st sb W (i + 1))
             best total).
    - exact PreH46.
    - apply (sweep_set_step__solver_best_update contributions k b c
               j st sb W i total); [ lia | exact PreH44 ].
    - lia.
    - right; lia. }
  destruct (Z_lt_le_dec k (i + 1)) as [Hcase | Hcase].
  - Left.
    Exists sh ct cb st sb hl.
    split_pure_spatial.
    + cancel (Int64Array.full values n contributions).
      cancel (Int64Array.full shifted n sh).
      cancel (Int64Array.full cand_t n st).
      cancel (Int64Array.full cand_base n sb).
      cancel (Int64Array.full heap n hl).
    + split_pures; dump_pre_spatial; first [ assumption | lia | tauto ].
  - Right.
    Exists sh ct cb st sb hl.
    split_pure_spatial.
    + cancel (Int64Array.full values n contributions).
      cancel (Int64Array.full shifted n sh).
      cancel (Int64Array.full cand_t n st).
      cancel (Int64Array.full cand_base n sb).
      cancel (Int64Array.full heap n hl).
    + split_pures; dump_pre_spatial; first [ assumption | lia | tauto ].
Qed.

Lemma proof_of_solver_entail_wit_10_3 : solver_entail_wit_10_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hnew : SweepBest contributions k b c j st sb W (i + 1) best).
  { unfold SweepBest.
    apply (best_state_keep__solver_best_update
             (SweepSet contributions k b c j st sb W i)
             (SweepSet contributions k b c j st sb W (i + 1))
             best total).
    - exact PreH46.
    - apply (sweep_set_step__solver_best_update contributions k b c
               j st sb W i total); [ lia | exact PreH44 ].
    - lia.
    - lia. }
  destruct (Z_lt_le_dec k (i + 1)) as [Hcase | Hcase].
  - Left.
    Exists sh ct cb st sb hl.
    split_pure_spatial.
    + cancel (Int64Array.full values n contributions).
      cancel (Int64Array.full shifted n sh).
      cancel (Int64Array.full cand_t n st).
      cancel (Int64Array.full cand_base n sb).
      cancel (Int64Array.full heap n hl).
    + split_pures; dump_pre_spatial; first [ assumption | lia | tauto ].
  - Right.
    Exists sh ct cb st sb hl.
    split_pure_spatial.
    + cancel (Int64Array.full values n contributions).
      cancel (Int64Array.full shifted n sh).
      cancel (Int64Array.full cand_t n st).
      cancel (Int64Array.full cand_base n sb).
      cancel (Int64Array.full heap n hl).
    + split_pures; dump_pre_spatial; first [ assumption | lia | tauto ].
Qed.

Lemma proof_of_solver_entail_wit_10_4 : solver_entail_wit_10_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hnew : SweepBest contributions k b c j st sb W (i + 1) best).
  { unfold SweepBest.
    apply (best_state_same__solver_best_update
             (SweepSet contributions k b c j st sb W i)
             (SweepSet contributions k b c j st sb W (i + 1))
             best).
    - apply (sweep_set_stall__solver_best_update contributions k b c
               j st sb W i).
      lia.
    - exact PreH41. }
  Exists sh ct cb st sb hl hsize.
  split_pure_spatial.
  - cancel ((( &( "hsize" ) )) # Int |-> hsize).
      cancel (Int64Array.full values n contributions).
      cancel (Int64Array.full shifted n sh).
      cancel (Int64Array.full cand_t n st).
      cancel (Int64Array.full cand_base n sb).
      cancel (Int64Array.full heap n hl).
  - split_pures; dump_pre_spatial; first [ assumption | lia | tauto ].
Qed.

Lemma proof_of_solver_entail_wit_10_5 : solver_entail_wit_10_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hnew : SweepBest contributions k b c j st sb W (i + 1) best).
  { unfold SweepBest.
    apply (best_state_same__solver_best_update
             (SweepSet contributions k b c j st sb W i)
             (SweepSet contributions k b c j st sb W (i + 1))
             best).
    - apply (sweep_set_stall__solver_best_update contributions k b c
               j st sb W i).
      lia.
    - exact PreH40. }
  Exists sh ct cb st sb hl hsize.
  split_pure_spatial.
  - cancel ((( &( "hsize" ) )) # Int |-> hsize).
      cancel (Int64Array.full values n contributions).
      cancel (Int64Array.full shifted n sh).
      cancel (Int64Array.full cand_t n st).
      cancel (Int64Array.full cand_base n sb).
      cancel (Int64Array.full heap n hl).
  - split_pures; dump_pre_spatial; first [ assumption | lia | tauto ].
Qed.

Lemma proof_of_solver_entail_wit_11_1_split_goal_1 : solver_entail_wit_11_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hi : i = n) by lia.
  rewrite Hi in PreH40.
  apply (residue_best_of_sweep_best__solver_residue_rollup contributions sh ct cb
           st sb n k b c j W best); auto; try lia.
Qed.





Lemma proof_of_solver_entail_wit_11_1 : solver_entail_wit_11_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_11_1_split_goal_1.
Qed.

Lemma proof_of_solver_entail_wit_11_2_split_goal_1 : solver_entail_wit_11_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hi : i = n) by lia.
  rewrite Hi in PreH41.
  apply (residue_best_of_sweep_best__solver_residue_rollup contributions sh ct cb
           st sb n k b c j W best); auto; try lia.
Qed.





Lemma proof_of_solver_entail_wit_11_2 : solver_entail_wit_11_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_11_2_split_goal_1.
Qed.

Lemma proof_of_solver_entail_wit_11_3_split_goal_1 : solver_entail_wit_11_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hi : i = n) by lia.
  rewrite Hi in PreH39.
  unfold SweepBest, BestState in PreH39.
  destruct PreH39 as [[_ Hnone] | [Hge _]]; [| lia].
  exfalso.
  destruct (sweep_set_inhabited__solver_residue_rollup contributions st sb
              k b c j W n ltac:(lia) ltac:(lia) ltac:(lia)) as [v Hv].
  exact (Hnone v Hv).
Qed.





Lemma proof_of_solver_entail_wit_11_3 : solver_entail_wit_11_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_11_3_split_goal_1.
Qed.

Lemma proof_of_solver_entail_wit_11_4_split_goal_1 : solver_entail_wit_11_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hi : i = n) by lia.
  rewrite Hi in PreH40.
  unfold SweepBest, BestState in PreH40.
  destruct PreH40 as [[_ Hnone] | [Hge _]]; [| lia].
  exfalso.
  destruct (sweep_set_inhabited__solver_residue_rollup contributions st sb
              k b c j W n ltac:(lia) ltac:(lia) ltac:(lia)) as [v Hv].
  exact (Hnone v Hv).
Qed.





Lemma proof_of_solver_entail_wit_11_4 : solver_entail_wit_11_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_11_4_split_goal_1.
Qed.

Lemma proof_of_solver_entail_wit_12_1_split_goal_1 : solver_entail_wit_12_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (Hj : j = 5) by lia.
  subst j.
  unfold ResidueBest, BestState in PreH24.
  destruct PreH24 as [[Hm1 Hm2] | [Hm1 Hm2]]; [lia |].
  unfold Spec.
  refine (min_value_of_subset_ext__solver_final_spec _ _ _ _ Hm2).
  intros v.
  apply tie_cost_residue_cover__solver_final_spec.
Qed.

Lemma proof_of_solver_entail_wit_12_1_split_goal_spatial : solver_entail_wit_12_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply_l_atomic (Int64Array.full_to_full_shape shifted n sh).
  sep_apply_l_atomic (Int64Array.full_to_full_shape cand_t n ct).
  sep_apply_l_atomic (Int64Array.full_to_full_shape cand_base n cb).
  sep_apply_l_atomic (Int64Array.full_to_full_shape heap n hl).
  cancel (Int64Array.full_shape shifted n).
  cancel (Int64Array.full_shape cand_t n).
  cancel (Int64Array.full_shape cand_base n).
  cancel (Int64Array.full_shape heap n).
Qed.

Lemma proof_of_solver_entail_wit_12_1 : solver_entail_wit_12_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_12_1_split_goal_spatial.
  - Goal_apply proof_of_solver_entail_wit_12_1_split_goal_1.
Qed.

Lemma proof_of_solver_entail_wit_12_2_split_goal_1 : solver_entail_wit_12_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (Hj : j = 5) by lia.
  subst j.
  unfold ResidueBest, BestState in PreH23.
  destruct PreH23 as [[Hm1 Hm2] | [Hm1 Hm2]]; [| lia].
  exfalso.
  destruct (tie_cost_inhabited__solver_final_spec contributions k b c)
    as [v Hv]; try lia.
  apply (Hm2 v).
  apply (proj2 (tie_cost_residue_cover__solver_final_spec contributions k b c v)).
  exact Hv.
Qed.

Lemma proof_of_solver_entail_wit_12_2_split_goal_spatial : solver_entail_wit_12_2_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply_l_atomic (Int64Array.full_to_full_shape shifted n sh).
  sep_apply_l_atomic (Int64Array.full_to_full_shape cand_t n ct).
  sep_apply_l_atomic (Int64Array.full_to_full_shape cand_base n cb).
  sep_apply_l_atomic (Int64Array.full_to_full_shape heap n hl).
  cancel (Int64Array.full_shape shifted n).
  cancel (Int64Array.full_shape cand_t n).
  cancel (Int64Array.full_shape cand_base n).
  cancel (Int64Array.full_shape heap n).
Qed.

Lemma proof_of_solver_entail_wit_12_2 : solver_entail_wit_12_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_12_2_split_goal_spatial.
  - Goal_apply proof_of_solver_entail_wit_12_2_split_goal_1.
Qed.
