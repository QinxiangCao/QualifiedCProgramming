From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard00 Require Import P063_1977C_nikita_and_lcm_goal.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard00 Require Import P063_1977C_nikita_and_lcm_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_lib.
Local Open Scope sac.

Lemma proof_of_solver_entail_wit_11_2_split_goal_1 : solver_entail_wit_11_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(assumption).
  specialize (PreH36 i_2 ltac:(lia)).
  destruct PreH36 as [Hvalue_pos _].
  pose proof (positive_divisor_le__divisor_scan
    (Znth i_2 sorted 0) d Hvalue_pos PreH23 PreH4) as [Hdiv _].
  eapply divisor_scan_step_dividing__divisor_scan.
  - exact PreH27.
  - exact PreH23.
  - exact Hvalue_pos.
  - exact Hdiv.
  - exact PreH3.
  - exact PreH41.
  - right. split; [exact PreH5 | reflexivity].
Qed.

Lemma proof_of_solver_entail_wit_11_2 : solver_entail_wit_11_2.
Proof.
  LLM_pre_process ltac:(first [assumption |
    (solve [eapply (proof_of_solver_entail_wit_11_2_split_goal_1 input_values n original copied finished_i sorted retval a mx a_2 mx_2 i all a_3 mx_3 all_2 q ans a_4 mx_4 all_3 q_2 z ans_2 a_5 mx_5 all_4 q_3 z_2 d ans_3 i_2 present count l retval_2); first [eassumption | reflexivity | lia]]) | lia]).
Qed.
