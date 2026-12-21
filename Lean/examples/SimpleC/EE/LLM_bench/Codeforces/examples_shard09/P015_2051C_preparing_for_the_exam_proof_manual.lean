import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P015_2051C_preparing_for_the_exam_goal
set_option maxHeartbeats 200000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P015_2051C_preparing_for_the_exam_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]
open AUXLib SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P015_2051C_preparing_for_the_exam_lib

theorem proof_of_solver_entail_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P015_2051C_preparing_for_the_exam_goal.solver_entail_wit_1 := by
  right
  intro missing known_questions known_flags n m PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 state hh
  have hs : UnknownPrefixSummary n known_questions 1 0 0 := by
    refine ⟨by omega,Or.inl ⟨rfl,?_⟩⟩
    intro q hq;omega
  exact ⟨hs,hh.2⟩

theorem proof_of_solver_entail_wit_2_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P015_2051C_preparing_for_the_exam_goal.solver_entail_wit_2_1 := by
  right
  intro missing known_questions known_flags n m q unknown only PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 state hh
  have hk : ¬known_questions q := by
    rcases PreH18.2 q ⟨PreH11,PreH2⟩ with ⟨hk,hnz⟩ | ⟨hn,hz⟩
    · exact False.elim (hnz PreH1)
    · exact hn
  exact ⟨unknown_step n known_questions q unknown only ⟨PreH11,PreH2⟩ PreH17 hk,hh.2⟩

theorem proof_of_solver_entail_wit_2_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P015_2051C_preparing_for_the_exam_goal.solver_entail_wit_2_2 := by
  right
  intro missing known_questions known_flags n m q unknown only PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 state hh
  have hk : known_questions q := by
    rcases PreH18.2 q ⟨PreH11,PreH2⟩ with ⟨hk,hnz⟩ | ⟨hn,hz⟩
    · exact hk
    · exact False.elim (PreH1 hz)
  exact ⟨known_step n known_questions q unknown only ⟨PreH11,PreH2⟩ PreH17 hk,hh.2⟩

theorem proof_of_solver_entail_wit_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P015_2051C_preparing_for_the_exam_goal.solver_entail_wit_3 := by
  right
  intro missing known_questions known_flags n m q unknown only PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 state hh
  have he : q=n+1 := by omega
  rw [he] at PreH16
  have hp : ResultPrefix n missing known_questions 0 [] [] := by
    refine ⟨rfl,rfl,?_,.nil⟩
    unfold Spec
    rw [Zsublist_nil missing 0 0 (by omega)]
    exact .nil
  exact ⟨[],(show (0:Int)≤0 from by omega),(show 0≤Zlength missing from by omega),
    (show unknown≤n from by omega),PreH16,hp,hh.2⟩

theorem proof_of_solver_entail_wit_4_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P015_2051C_preparing_for_the_exam_goal.solver_entail_wit_4_1 := by
  right
  intro missing known_questions known_flags n m out result_bytes i unknown only PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 state hh
  have hs : CanPass n (Znth i missing 0) known_questions := by
    rw [PreH2] at PreH19
    rw [PreH1]
    exact pass_only n known_questions only PreH19
  have hp := result_prefix_extend n missing known_questions i out result_bytes 1 49 (by omega) PreH20 (Or.inl ⟨rfl,hs⟩) (Or.inr ⟨rfl,rfl⟩)
  exact ⟨out++[1],(show 0≤i+1 from by omega),(show i+1≤Zlength missing from by omega),hp,hh.2⟩

theorem proof_of_solver_entail_wit_4_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P015_2051C_preparing_for_the_exam_goal.solver_entail_wit_4_2 := by
  right
  intro missing known_questions known_flags n m out result_bytes i unknown only PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 state hh
  have hs : CanPass n (Znth i missing 0) known_questions := by
    rw [PreH1] at PreH17
    exact pass_all n known_questions only (Znth i missing 0) PreH17
  have hp := result_prefix_extend n missing known_questions i out result_bytes 1 49 (by omega) PreH18 (Or.inl ⟨rfl,hs⟩) (Or.inr ⟨rfl,rfl⟩)
  exact ⟨out++[1],(show 0≤i+1 from by omega),(show i+1≤Zlength missing from by omega),hp,hh.2⟩

theorem proof_of_solver_entail_wit_4_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P015_2051C_preparing_for_the_exam_goal.solver_entail_wit_4_3 := by
  right
  intro missing known_questions known_flags n m out result_bytes i unknown only PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 state hh
  have hs : ¬CanPass n (Znth i missing 0) known_questions :=
    fail_many n known_questions unknown only (Znth i missing 0) (by omega) PreH18
  have hp := result_prefix_extend n missing known_questions i out result_bytes 0 48 (by omega) PreH19 (Or.inr ⟨rfl,hs⟩) (Or.inl ⟨rfl,rfl⟩)
  exact ⟨out++[0],(show 0≤i+1 from by omega),(show i+1≤Zlength missing from by omega),hp,hh.2⟩

theorem proof_of_solver_entail_wit_4_4 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P015_2051C_preparing_for_the_exam_goal.solver_entail_wit_4_4 := by
  right
  intro missing known_questions known_flags n m out result_bytes i unknown only PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 state hh
  have hs : ¬CanPass n (Znth i missing 0) known_questions := by
    rw [PreH2] at PreH19
    exact fail_other n known_questions only (Znth i missing 0) PreH1 PreH19
  have hp := result_prefix_extend n missing known_questions i out result_bytes 0 48 (by omega) PreH20 (Or.inr ⟨rfl,hs⟩) (Or.inl ⟨rfl,rfl⟩)
  exact ⟨out++[0],(show 0≤i+1 from by omega),(show i+1≤Zlength missing from by omega),hp,hh.2⟩

theorem proof_of_solver_return_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P015_2051C_preparing_for_the_exam_goal.solver_return_wit_1 := by
  right
  intro missing known_questions known_flags n m res out result_bytes i unknown only PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 state hh
  have hi : i=m := by omega
  subst i
  have hs := result_prefix_finish n missing known_questions m out result_bytes PreH9 PreH17
  exact ⟨out,result_bytes++[0],hs.1,hs.2,hh⟩

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P015_2051C_preparing_for_the_exam_proof_manual
