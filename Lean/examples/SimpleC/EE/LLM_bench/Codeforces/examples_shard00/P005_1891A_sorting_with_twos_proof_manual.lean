import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P005_1891A_sorting_with_twos_goal

set_option maxHeartbeats 1000000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P005_1891A_sorting_with_twos_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]
open AUXLib
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P005_1891A_sorting_with_twos_lib

theorem proof_of_is_power_of_two_return_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P005_1891A_sorting_with_twos_goal.is_power_of_two_return_wit_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P005_1891A_sorting_with_twos_goal.is_power_of_two_return_wit_1
  right
  intro x PreH1 PreH2 PreH3 PreH4 state hh
  refine ⟨?_,hh.2⟩
  rintro ⟨m,hm,he⟩
  apply PreH1
  rw [he]
  exact pow_land_pred_zero m hm

theorem proof_of_is_power_of_two_return_wit_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P005_1891A_sorting_with_twos_goal.is_power_of_two_return_wit_2 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P005_1891A_sorting_with_twos_goal.is_power_of_two_return_wit_2
  right
  intro x PreH1 PreH2 PreH3 PreH4 state hh
  obtain ⟨m,hm,he⟩ := (land_pred_power_iff x ⟨PreH3,PreH4⟩).mp PreH1
  exact ⟨⟨m,hm,he,Int.le_refl x⟩,hh.2⟩

theorem proof_of_solver_entail_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P005_1891A_sorting_with_twos_goal.solver_entail_wit_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P005_1891A_sorting_with_twos_goal.solver_entail_wit_1
  right
  intro input n PreH1 PreH2 PreH3 PreH4 state hh
  refine ⟨?_,hh.2⟩
  intro k hk
  omega

theorem proof_of_solver_entail_wit_2_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P005_1891A_sorting_with_twos_goal.solver_entail_wit_2_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P005_1891A_sorting_with_twos_goal.solver_entail_wit_2_1
  right
  intro input n i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 state hh
  refine ⟨?_,hh.2⟩
  intro k hk
  by_cases hki : k<i
  · exact PreH9 k ⟨hk.1,hki⟩
  · have he : k=i := by omega
    subst k;exact Or.inl PreH1

theorem proof_of_solver_entail_wit_2_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P005_1891A_sorting_with_twos_goal.solver_entail_wit_2_2 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P005_1891A_sorting_with_twos_goal.solver_entail_wit_2_2
  right
  intro input n i retval PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 state hh
  refine ⟨?_,hh.2⟩
  intro k hk
  by_cases hki : k<i
  · exact PreH12 k ⟨hk.1,hki⟩
  · have he : k=i := by omega
    subst k
    obtain ⟨m,hm,he,hb⟩ := PreH3
    exact Or.inr ⟨m,hm,he,by omega⟩

theorem proof_of_solver_return_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P005_1891A_sorting_with_twos_goal.solver_return_wit_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P005_1891A_sorting_with_twos_goal.solver_return_wit_1
  right
  intro input n i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 state hh
  refine ⟨⟨Or.inr rfl,?_,?_⟩,hh.2⟩
  · intro he
    apply sorting_prefix_reachable_monotone input (by omega)
    have he : i=Zlength input := by omega
    rw [←he];exact PreH8
  · intro hr;rfl

theorem proof_of_solver_return_wit_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P005_1891A_sorting_with_twos_goal.solver_return_wit_2 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P005_1891A_sorting_with_twos_goal.solver_return_wit_2
  right
  intro input n i retval PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 state hh
  refine ⟨⟨Or.inl rfl,?_,?_⟩,hh.2⟩
  · intro he;omega
  · intro hr
    exact False.elim (descent_refutes_reachable_mono input i PreH3 (by omega) PreH4 hr)

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P005_1891A_sorting_with_twos_proof_manual
