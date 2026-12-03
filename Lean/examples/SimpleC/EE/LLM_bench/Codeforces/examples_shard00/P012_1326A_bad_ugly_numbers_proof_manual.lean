import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P012_1326A_bad_ugly_numbers_goal
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P012_1326A_bad_ugly_numbers_proof_manual
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P012_1326A_bad_ugly_numbers_goal SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P012_1326A_bad_ugly_numbers_lib
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
private noncomputable abbrev charArray := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray

private theorem nth_append_left (xs ys : List Int) (i : Int)
    (hi : 0 ≤ i ∧ i < Zlength xs) : Znth i (xs ++ ys) 0 = Znth i xs 0 := by
  exact ListLib.app_Znth1 0 xs ys i hi

theorem proof_of_solver_entail_wit_1 : solver_entail_wit_1 := by
  right
  intro n_pre out_pre PreH1 PreH2 PreH3
  Exists [50]
  have hs : (((out_pre+0*sizeof(CHAR)) # Char |-> (50 : Int)) |-- charArray.seg out_pre 0 1 [(50 : Int)]) := charArray.seg_single out_pre 0 (50 : Int)
  sep_apply hs
  split_pure_spatial
  · cancel
  · split_pures <;> dump_pre_spatial
    all_goals solve | omega | rfl | intro k hk; omega

theorem proof_of_solver_entail_wit_2_split_goal_1 : solver_entail_wit_2_split_goal_1 := by
  intro n_pre chars_2 i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8
  intro k hk
  by_cases h : k < i
  · rw [nth_append_left chars_2 [51] k (by omega)]
    exact PreH8 k (by omega)
  · have he : k = Zlength chars_2 := by omega
    rw [he, app_Znth2 0 chars_2 [51] (Zlength chars_2) (Int.le_refl _)]
    simp only [Int.sub_self]
    rfl


theorem proof_of_solver_entail_wit_2_split_goal_2 : solver_entail_wit_2_split_goal_2 := by
  intro n_pre chars_2 i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8
  rw [nth_append_left chars_2 [51] 0 (by omega)]
  exact PreH7


theorem proof_of_solver_entail_wit_2 : solver_entail_wit_2 := by
  right
  intro n_pre chars_2 i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8
  split_pure_spatial
  · cancel
  · split_pures <;> dump_pre_spatial
    all_goals first
      | (simp only [Zlength_app, Zlength_cons, Zlength_nil]; omega)
      | exact proof_of_solver_entail_wit_2_split_goal_1 n_pre chars_2 i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8
      | exact proof_of_solver_entail_wit_2_split_goal_2 n_pre chars_2 i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8

theorem proof_of_solver_return_wit_1 : solver_return_wit_1 := by
  left
  intro n_pre out_pre chars_2 i_2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8
  have he : i_2=n_pre := by omega
  have hbad : BadUglyDigits n_pre (chars_2.map (fun c => c-48)) := by
    apply two_then_threes_bad_ugly__spec_results n_pre _ PreH2
    · rw [Zlength_map_Z__spec_results];omega
    · rw [Znth_map_inbounds_Z__spec_results _ chars_2 0 0 0 (by omega)]
      omega
    · intro k hk
      rw [Znth_map_inbounds_Z__spec_results _ chars_2 k 0 0 (by omega)]
      have hh := PreH8 k (by omega)
      omega
  have hspec : Spec n_pre (Some (chars_2.map (fun c => c-48))) := Or.inl ⟨_,rfl,hbad⟩
  refine Automation.exp_right_rule (CRules := SacContext.rules) (chars_2.map (fun c => c-48)) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) chars_2 ?_
  sep_apply (charArray.seg_to_full out_pre 0 (i_2+1) (chars_2++[0]))
  simp only [Int.zero_mul,Int.add_zero,Int.sub_zero]
  split_pure_spatial
  · rw [PreH6];cancel
  · split_pures <;> dump_pre_spatial
    all_goals solve
      | exact hspec
      | simp only [Zlength_map_Z__spec_results]
      | rw [Zlength_map_Z__spec_results];omega
      | intro j hj
        rw [Zlength_map_Z__spec_results] at hj
        rw [Znth_map_inbounds_Z__spec_results _ chars_2 j 0 0 hj]
        omega

theorem proof_of_solver_return_wit_2 : solver_return_wit_2 := by
  intro n_pre out_pre PreH1 PreH2 PreH3
  Left
  split_pure_spatial
  · cancel
  · split_pures <;> dump_pre_spatial
    · rfl
    · refine Or.inr ⟨rfl,?_⟩
      rw [PreH1]
      exact no_bad_ugly_length_one__spec_results

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P012_1326A_bad_ugly_numbers_proof_manual
