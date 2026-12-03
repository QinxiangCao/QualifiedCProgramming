import SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_goal
import SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_proof_auto

import SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs1_proof_manual
import SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs2_proof_manual
import SimpleC.EE.LLM_bench.Algorithms.kosaraju.transpose_final
import SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_schedule_step
import SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_phase2_initial

set_option maxHeartbeats 300000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_proof_manual

open AUXLib SumLib Kosaraju SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic MonadLib MonadLib.MonadErr
open scoped SimpleC SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩



theorem proof_of_transpose_safety_wit_5 : SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_goal.transpose_safety_wit_5 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_goal.transpose_safety_wit_5
  left
  intro g fadj_col_l fadj_row_l radj_col_l pos_l n fadj_col fadj_row radj_col radj_row pos rr_m m j v PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21
  change (naive_C_Rules.IntArray.full radj_row (n + 1) rr_m)
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "fadj_col" ) )) # Ptr |-> (fadj_col))
  ** ((( &( "fadj_row" ) )) # Ptr |-> (fadj_row))
  ** ((( &( "radj_col" ) )) # Ptr |-> (radj_col))
  ** ((( &( "radj_row" ) )) # Ptr |-> (radj_row))
  ** ((( &( "pos" ) )) # Ptr |-> (pos))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** (naive_C_Rules.IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (naive_C_Rules.IntArray.full fadj_row (n + 1) fadj_row_l)
  ** (naive_C_Rules.IntArray.full radj_col (m_of (fadj_row_l)) radj_col_l)
  ** (naive_C_Rules.IntArray.full pos n pos_l)
|--
  “ (((Znth v rr_m (0 : Int)) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth v rr_m (0 : Int)) + 1)) ”
  have := PreH21 v ⟨PreH7,PreH8⟩
  entailer! <;> unfold INT_MAX INT_MIN <;> omega

theorem proof_of_transpose_entail_wit_1 : SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_goal.transpose_entail_wit_1 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_goal.transpose_entail_wit_1
  left
  intro g fadj_col_l fadj_row_l radj_col_l radj_row_l pos_l n m fadj_col fadj_row radj_col radj_row pos PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13
  change (naive_C_Rules.IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (naive_C_Rules.IntArray.full fadj_row (n + 1) fadj_row_l)
  ** (naive_C_Rules.IntArray.full radj_col (m_of (fadj_row_l)) radj_col_l)
  ** (naive_C_Rules.IntArray.full radj_row (n + 1) radj_row_l)
  ** (naive_C_Rules.IntArray.full pos n pos_l)
|--
  EX rr_m : (List Int),
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2147483646) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m = (m_of (fadj_row_l))) ” &&
  “ (m <= 2147483646) ” &&
  “ (csr_wf2_core g fadj_col_l fadj_row_l) ” &&
  “ ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int)) ” &&
  “ (csr2_faithful g fadj_col_l fadj_row_l) ” &&
  “ (AdjGraphValid g) ” &&
  “ ((adj_verts (g)) = n) ” &&
  “ (((@Zlength Int) (radj_col_l)) = m) ” &&
  “ (((@Zlength Int) (pos_l)) = n) ” &&
  “ (((@Zlength Int) (rr_m)) = (n + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (0 : Int))) -> (((@Znth Int) (k) (rr_m) ((0 : Int))) = (0 : Int))) ”
  &&  (naive_C_Rules.IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (naive_C_Rules.IntArray.full fadj_row (n + 1) fadj_row_l)
  ** (naive_C_Rules.IntArray.full radj_col (m_of (fadj_row_l)) radj_col_l)
  ** (naive_C_Rules.IntArray.full radj_row (n + 1) rr_m)
  ** (naive_C_Rules.IntArray.full pos n pos_l)
  refine Automation.exp_right_rule (CRules := SacContext.rules) (radj_row_l) ?_
  entailer!

theorem proof_of_transpose_entail_wit_2 : SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_goal.transpose_entail_wit_2 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_goal.transpose_entail_wit_2
  left
  intro g fadj_col_l fadj_row_l radj_col_l pos_l n fadj_col fadj_row radj_col radj_row pos rr_m v m PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17
  change (naive_C_Rules.IntArray.full radj_row (n + 1) ((@replace_Znth Int) (v) ((0 : Int)) (rr_m)))
  ** (naive_C_Rules.IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (naive_C_Rules.IntArray.full fadj_row (n + 1) fadj_row_l)
  ** (naive_C_Rules.IntArray.full radj_col (m_of (fadj_row_l)) radj_col_l)
  ** (naive_C_Rules.IntArray.full pos n pos_l)
|--
  EX rr_m_2 : (List Int),
  “ ((0 : Int) <= (v + 1)) ” &&
  “ ((v + 1) <= n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2147483646) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m = (m_of (fadj_row_l))) ” &&
  “ (m <= 2147483646) ” &&
  “ (csr_wf2_core g fadj_col_l fadj_row_l) ” &&
  “ ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int)) ” &&
  “ (csr2_faithful g fadj_col_l fadj_row_l) ” &&
  “ (AdjGraphValid g) ” &&
  “ ((adj_verts (g)) = n) ” &&
  “ (((@Zlength Int) (radj_col_l)) = m) ” &&
  “ (((@Zlength Int) (pos_l)) = n) ” &&
  “ (((@Zlength Int) (rr_m_2)) = (n + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (v + 1))) -> (((@Znth Int) (k) (rr_m_2) ((0 : Int))) = (0 : Int))) ”
  &&  (naive_C_Rules.IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (naive_C_Rules.IntArray.full fadj_row (n + 1) fadj_row_l)
  ** (naive_C_Rules.IntArray.full radj_col (m_of (fadj_row_l)) radj_col_l)
  ** (naive_C_Rules.IntArray.full radj_row (n + 1) rr_m_2)
  ** (naive_C_Rules.IntArray.full pos n pos_l)
  have hz : ∀k,0≤k ∧ k<v+1 → Znth k (replace_Znth v 0 rr_m) 0=0 := by
    intro k hk
    by_cases he:k=v
    · subst k; exact Znth_replace_Znth_Same 0 rr_m v 0 (by omega)
    · rw [Znth_replace_Znth_Diff 0 rr_m v k 0 (by omega) (by omega) (Ne.symm he)]
      exact PreH17 k ⟨hk.1,by omega⟩
  have hl := Zlength_replace_Znth rr_m v (0:Int)
  refine Automation.exp_right_rule (CRules := SacContext.rules) (replace_Znth v 0 rr_m) ?_
  entailer!

theorem proof_of_transpose_entail_wit_3 : SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_goal.transpose_entail_wit_3 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_goal.transpose_entail_wit_3
  left
  intro g fadj_col_l fadj_row_l radj_col_l pos_l n fadj_col fadj_row radj_col radj_row pos rr_m v m PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17
  change (naive_C_Rules.IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (naive_C_Rules.IntArray.full fadj_row (n + 1) fadj_row_l)
  ** (naive_C_Rules.IntArray.full radj_col (m_of (fadj_row_l)) radj_col_l)
  ** (naive_C_Rules.IntArray.full radj_row (n + 1) rr_m)
  ** (naive_C_Rules.IntArray.full pos n pos_l)
|--
  EX rr_m_2 : (List Int),
  “ ((0 : Int) <= m) ” &&
  “ (m = (m_of (fadj_row_l))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2147483646) ” &&
  “ (m <= 2147483646) ” &&
  “ (csr_wf2_core g fadj_col_l fadj_row_l) ” &&
  “ ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int)) ” &&
  “ (csr2_faithful g fadj_col_l fadj_row_l) ” &&
  “ (AdjGraphValid g) ” &&
  “ ((adj_verts (g)) = n) ” &&
  “ (((@Zlength Int) (radj_col_l)) = m) ” &&
  “ (((@Zlength Int) (pos_l)) = n) ” &&
  “ (((@Zlength Int) (rr_m_2)) = (n + 1)) ” &&
  “ (transpose_count_ready n (0 : Int) rr_m_2) ” &&
  “ (transpose_count_values n (0 : Int) fadj_col_l rr_m_2) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= ((@Znth Int) (k) (rr_m_2) ((0 : Int)))) ∧ (((@Znth Int) (k) (rr_m_2) ((0 : Int))) <= (0 : Int)))) ”
  &&  (naive_C_Rules.IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (naive_C_Rules.IntArray.full fadj_row (n + 1) fadj_row_l)
  ** (naive_C_Rules.IntArray.full radj_col (m_of (fadj_row_l)) radj_col_l)
  ** (naive_C_Rules.IntArray.full radj_row (n + 1) rr_m_2)
  ** (naive_C_Rules.IntArray.full pos n pos_l)
  have hz : ∀k,0≤k ∧ k<n → Znth k rr_m 0=0 := fun k hk => PreH17 k ⟨hk.1,by omega⟩
  have hc := transpose_count_ready_zero hz
  have hv := transpose_count_values_zero (col:=fadj_col_l) hz
  have hb : ∀k,0≤k ∧ k<n → 0≤Znth k rr_m 0 ∧ Znth k rr_m 0≤0 := by
    intro k hk; rw [hz k hk]; exact ⟨le_refl _,le_refl _⟩
  refine Automation.exp_right_rule (CRules := SacContext.rules) (rr_m) ?_
  entailer!

theorem proof_of_transpose_entail_wit_4 : SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_goal.transpose_entail_wit_4 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_goal.transpose_entail_wit_4
  left
  intro g fadj_col_l fadj_row_l radj_col_l pos_l n fadj_col fadj_row radj_col radj_row pos rr_m m j PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19
  change (naive_C_Rules.IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (naive_C_Rules.IntArray.full fadj_row (n + 1) fadj_row_l)
  ** (naive_C_Rules.IntArray.full radj_col (m_of (fadj_row_l)) radj_col_l)
  ** (naive_C_Rules.IntArray.full radj_row (n + 1) rr_m)
  ** (naive_C_Rules.IntArray.full pos n pos_l)
|--
  “ ((0 : Int) <= m) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < (m_of (fadj_row_l))) ” &&
  “ (m = (m_of (fadj_row_l))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2147483646) ” &&
  “ ((0 : Int) <= (Znth j fadj_col_l (0 : Int))) ” &&
  “ ((Znth j fadj_col_l (0 : Int)) < n) ” &&
  “ ((Znth j fadj_col_l (0 : Int)) = ((@Znth Int) (j) (fadj_col_l) ((0 : Int)))) ” &&
  “ (m <= 2147483646) ” &&
  “ (csr_wf2_core g fadj_col_l fadj_row_l) ” &&
  “ ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int)) ” &&
  “ (csr2_faithful g fadj_col_l fadj_row_l) ” &&
  “ (AdjGraphValid g) ” &&
  “ ((adj_verts (g)) = n) ” &&
  “ (((@Zlength Int) (radj_col_l)) = m) ” &&
  “ (((@Zlength Int) (pos_l)) = n) ” &&
  “ (((@Zlength Int) (rr_m)) = (n + 1)) ” &&
  “ (transpose_count_ready n j rr_m) ” &&
  “ (transpose_count_values n j fadj_col_l rr_m) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= ((@Znth Int) (k) (rr_m) ((0 : Int)))) ∧ (((@Znth Int) (k) (rr_m) ((0 : Int))) <= j))) ”
  &&  (naive_C_Rules.IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (naive_C_Rules.IntArray.full fadj_row (n + 1) fadj_row_l)
  ** (naive_C_Rules.IntArray.full radj_col (m_of (fadj_row_l)) radj_col_l)
  ** (naive_C_Rules.IntArray.full radj_row (n + 1) rr_m)
  ** (naive_C_Rules.IntArray.full pos n pos_l)
  have hv := PreH9.2.2.2.2.2.1 j ⟨PreH4,by omega⟩
  change 0≤Znth j fadj_col_l 0 ∧ Znth j fadj_col_l 0<g.adj_verts at hv
  entailer!


theorem proof_of_transpose_entail_wit_5 : SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_goal.transpose_entail_wit_5 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_goal.transpose_entail_wit_5
  left
  intro g fadj_col_l fadj_row_l radj_col_l pos_l n fadj_col fadj_row radj_col radj_row pos rr_m m j v PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21
  change (naive_C_Rules.IntArray.full radj_row (n + 1) ((@replace_Znth Int) (v) (((Znth v rr_m (0 : Int)) + 1)) (rr_m)))
  ** (naive_C_Rules.IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (naive_C_Rules.IntArray.full fadj_row (n + 1) fadj_row_l)
  ** (naive_C_Rules.IntArray.full radj_col (m_of (fadj_row_l)) radj_col_l)
  ** (naive_C_Rules.IntArray.full pos n pos_l)
|--
  EX rr_m_2 : (List Int),
  “ ((0 : Int) <= m) ” &&
  “ (m = (m_of (fadj_row_l))) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= m) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2147483646) ” &&
  “ (m <= 2147483646) ” &&
  “ (csr_wf2_core g fadj_col_l fadj_row_l) ” &&
  “ ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int)) ” &&
  “ (csr2_faithful g fadj_col_l fadj_row_l) ” &&
  “ (AdjGraphValid g) ” &&
  “ ((adj_verts (g)) = n) ” &&
  “ (((@Zlength Int) (radj_col_l)) = m) ” &&
  “ (((@Zlength Int) (pos_l)) = n) ” &&
  “ (((@Zlength Int) (rr_m_2)) = (n + 1)) ” &&
  “ (transpose_count_ready n (j + 1) rr_m_2) ” &&
  “ (transpose_count_values n (j + 1) fadj_col_l rr_m_2) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= ((@Znth Int) (k) (rr_m_2) ((0 : Int)))) ∧ (((@Znth Int) (k) (rr_m_2) ((0 : Int))) <= (j + 1)))) ”
  &&  (naive_C_Rules.IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (naive_C_Rules.IntArray.full fadj_row (n + 1) fadj_row_l)
  ** (naive_C_Rules.IntArray.full radj_col (m_of (fadj_row_l)) radj_col_l)
  ** (naive_C_Rules.IntArray.full radj_row (n + 1) rr_m_2)
  ** (naive_C_Rules.IntArray.full pos n pos_l)
  have hc := transpose_count_ready_step ⟨PreH7,PreH8⟩ (by omega) PreH19
  have hv := transpose_count_values_step PreH20 ⟨PreH7,PreH8⟩ (by omega) PreH2 PreH9.symm
  have hl := Zlength_replace_Znth rr_m v (Znth v rr_m 0+1)
  have hb : ∀k,0≤k ∧ k<n → 0≤Znth k (replace_Znth v (Znth v rr_m 0+1) rr_m) 0 ∧
      Znth k (replace_Znth v (Znth v rr_m 0+1) rr_m) 0≤j+1 := by
    intro k hk
    by_cases he:k=v
    · subst k
      rw [Znth_replace_Znth_Same 0 rr_m v _ (by omega)]
      have := PreH21 v ⟨PreH7,PreH8⟩; omega
    · rw [Znth_replace_Znth_Diff 0 rr_m v k _ (by omega) (by omega) (Ne.symm he)]
      have := PreH21 k hk; omega
  refine Automation.exp_right_rule (CRules := SacContext.rules) (replace_Znth v (Znth v rr_m 0+1) rr_m) ?_
  entailer!

theorem proof_of_transpose_entail_wit_6 : SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_goal.transpose_entail_wit_6 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_goal.transpose_entail_wit_6
  left
  intro g fadj_col_l fadj_row_l radj_col_l pos_l n fadj_col fadj_row radj_col radj_row pos rr_m m j PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19
  change (naive_C_Rules.IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (naive_C_Rules.IntArray.full fadj_row (n + 1) fadj_row_l)
  ** (naive_C_Rules.IntArray.full radj_col (m_of (fadj_row_l)) radj_col_l)
  ** (naive_C_Rules.IntArray.full radj_row (n + 1) rr_m)
  ** (naive_C_Rules.IntArray.full pos n pos_l)
|--
  EX rr_m_2 : (List Int), EX pos_m : (List Int), EX cnt_m : (List Int),
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2147483646) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m = (m_of (fadj_row_l))) ” &&
  “ (m <= 2147483646) ” &&
  “ (csr_wf2_core g fadj_col_l fadj_row_l) ” &&
  “ ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int)) ” &&
  “ (csr2_faithful g fadj_col_l fadj_row_l) ” &&
  “ (AdjGraphValid g) ” &&
  “ ((adj_verts (g)) = n) ” &&
  “ (((@Zlength Int) (radj_col_l)) = m) ” &&
  “ (((@Zlength Int) (pos_m)) = n) ” &&
  “ (transpose_prefix_inv n m (0 : Int) (0 : Int) rr_m_2 cnt_m) ” &&
  “ (transpose_count_values n m fadj_col_l cnt_m) ” &&
  “ (transpose_prefix_offsets n (0 : Int) rr_m_2 pos_m cnt_m) ” &&
  “ (((@Zlength Int) (rr_m_2)) = (n + 1)) ” &&
  “ (((0 : Int) < (0 : Int)) -> ((csr_lo ((0 : Int)) (rr_m_2)) = (0 : Int))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (((0 : Int) < n) -> (((0 : Int) + ((@Znth Int) ((0 : Int)) (rr_m_2) ((0 : Int)))) <= m)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= ((@Znth Int) (k) (rr_m_2) ((0 : Int)))) ∧ (((@Znth Int) (k) (rr_m_2) ((0 : Int))) <= m))) ”
  &&  (naive_C_Rules.IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (naive_C_Rules.IntArray.full fadj_row (n + 1) fadj_row_l)
  ** (naive_C_Rules.IntArray.full radj_col (m_of (fadj_row_l)) radj_col_l)
  ** (naive_C_Rules.IntArray.full radj_row (n + 1) rr_m_2)
  ** (naive_C_Rules.IntArray.full pos n pos_m)
  have he:j=m := by omega
  subst j
  have hp:=transpose_count_ready_prefix_start PreH17
  have ho:=transpose_prefix_offsets_start (n:=n) (rr:=rr_m) (pos:=pos_l) (cnt:=rr_m) (by omega) (by omega) (fun _ _ => rfl)
  have hb:=PreH19 0 ⟨by omega,by omega⟩
  refine Automation.exp_right_rule (CRules := SacContext.rules) (rr_m) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (pos_l) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (rr_m) ?_
  entailer!

theorem proof_of_transpose_entail_wit_7 : SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_goal.transpose_entail_wit_7 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_goal.transpose_entail_wit_7
  left
  intro g fadj_col_l fadj_row_l radj_col_l n fadj_col fadj_row radj_col radj_row pos rr_m pos_m cnt_m v m sum PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24
  change (naive_C_Rules.IntArray.full pos n ((@replace_Znth Int) (v) (sum) (pos_m)))
  ** (naive_C_Rules.IntArray.full radj_row (n + 1) ((@replace_Znth Int) (v) (sum) (rr_m)))
  ** (naive_C_Rules.IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (naive_C_Rules.IntArray.full fadj_row (n + 1) fadj_row_l)
  ** (naive_C_Rules.IntArray.full radj_col (m_of (fadj_row_l)) radj_col_l)
|--
  EX rr_m_2 : (List Int), EX pos_m_2 : (List Int), EX cnt_m_2 : (List Int),
  “ ((0 : Int) <= (v + 1)) ” &&
  “ ((v + 1) <= n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2147483646) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m = (m_of (fadj_row_l))) ” &&
  “ (m <= 2147483646) ” &&
  “ (csr_wf2_core g fadj_col_l fadj_row_l) ” &&
  “ ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int)) ” &&
  “ (csr2_faithful g fadj_col_l fadj_row_l) ” &&
  “ (AdjGraphValid g) ” &&
  “ ((adj_verts (g)) = n) ” &&
  “ (((@Zlength Int) (radj_col_l)) = m) ” &&
  “ (((@Zlength Int) (pos_m_2)) = n) ” &&
  “ (transpose_prefix_inv n m (v + 1) (sum + (Znth v rr_m (0 : Int))) rr_m_2 cnt_m_2) ” &&
  “ (transpose_count_values n m fadj_col_l cnt_m_2) ” &&
  “ (transpose_prefix_offsets n (v + 1) rr_m_2 pos_m_2 cnt_m_2) ” &&
  “ (((@Zlength Int) (rr_m_2)) = (n + 1)) ” &&
  “ (((0 : Int) < (v + 1)) -> ((csr_lo ((0 : Int)) (rr_m_2)) = (0 : Int))) ” &&
  “ ((0 : Int) <= (sum + (Znth v rr_m (0 : Int)))) ” &&
  “ ((sum + (Znth v rr_m (0 : Int))) <= m) ” &&
  “ (((v + 1) < n) -> (((sum + (Znth v rr_m (0 : Int))) + ((@Znth Int) ((v + 1)) (rr_m_2) ((0 : Int)))) <= m)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= ((@Znth Int) (k) (rr_m_2) ((0 : Int)))) ∧ (((@Znth Int) (k) (rr_m_2) ((0 : Int))) <= m))) ”
  &&  (naive_C_Rules.IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (naive_C_Rules.IntArray.full fadj_row (n + 1) fadj_row_l)
  ** (naive_C_Rules.IntArray.full radj_col (m_of (fadj_row_l)) radj_col_l)
  ** (naive_C_Rules.IntArray.full radj_row (n + 1) rr_m_2)
  ** (naive_C_Rules.IntArray.full pos n pos_m_2)
  have hp:=transpose_prefix_inv_step ⟨PreH2,PreH1⟩ (by omega) PreH16
  have ho:=transpose_prefix_offsets_step PreH18 ⟨PreH2,PreH1⟩ PreH16.2.1
  have hz:=transpose_prefix_zero ⟨PreH2,PreH1⟩ (by omega) PreH16 PreH20
  have hb:=transpose_prefix_entry_bounds ⟨PreH2,PreH1⟩ (by omega) ⟨PreH21,PreH22⟩ PreH24
  have hs:=transpose_prefix_inv_sum_bounds ⟨by omega,by omega⟩ hp
  have hnext: v+1<n → sum+Znth v rr_m 0+Znth (v+1) (replace_Znth v sum rr_m) 0≤m :=
    fun h => transpose_prefix_inv_next_bound ⟨by omega,h⟩ hp
  have hlr:=Zlength_replace_Znth rr_m v sum
  have hlp:=Zlength_replace_Znth pos_m v sum
  refine Automation.exp_right_rule (CRules := SacContext.rules) (replace_Znth v sum rr_m) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (replace_Znth v sum pos_m) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (cnt_m) ?_
  entailer!

theorem proof_of_transpose_entail_wit_8 : SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_goal.transpose_entail_wit_8 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_goal.transpose_entail_wit_8
  left
  intro g fadj_col_l fadj_row_l radj_col_l n fadj_col fadj_row radj_col radj_row pos rr_m pos_m cnt_m v m sum PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24
  change (naive_C_Rules.IntArray.full radj_row (n + 1) ((@replace_Znth Int) (n) (sum) (rr_m)))
  ** (naive_C_Rules.IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (naive_C_Rules.IntArray.full fadj_row (n + 1) fadj_row_l)
  ** (naive_C_Rules.IntArray.full radj_col (m_of (fadj_row_l)) radj_col_l)
  ** (naive_C_Rules.IntArray.full pos n pos_m)
|--
  EX rc_m : (List Int), EX rr_m_2 : (List Int), EX pos_m_2 : (List Int),
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2147483646) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m = (m_of (fadj_row_l))) ” &&
  “ (m <= 2147483646) ” &&
  “ (sum = m) ” &&
  “ (((@Zlength Int) (rc_m)) = (m_of (fadj_row_l))) ” &&
  “ (((@Zlength Int) (radj_col_l)) = m) ” &&
  “ (((@Zlength Int) (pos_m_2)) = n) ” &&
  “ (((@Zlength Int) (rr_m_2)) = (n + 1)) ” &&
  “ ((csr_lo ((0 : Int)) (rr_m_2)) = (0 : Int)) ” &&
  “ (csr_wf2_core g fadj_col_l fadj_row_l) ” &&
  “ ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int)) ” &&
  “ (csr2_faithful g fadj_col_l fadj_row_l) ” &&
  “ (AdjGraphValid g) ” &&
  “ ((adj_verts (g)) = n) ” &&
  “ (transpose_scatter_inv n m (csr_lo ((0 : Int)) (fadj_row_l)) fadj_col_l rr_m_2 pos_m_2) ” &&
  “ (transpose_scatter_rows n m fadj_col_l rr_m_2) ” &&
  “ (transpose_scatter_contents g n (csr_lo ((0 : Int)) (fadj_row_l)) fadj_row_l fadj_col_l rr_m_2 rc_m) ”
  &&  (naive_C_Rules.IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (naive_C_Rules.IntArray.full fadj_row (n + 1) fadj_row_l)
  ** (naive_C_Rules.IntArray.full radj_col (m_of (fadj_row_l)) rc_m)
  ** (naive_C_Rules.IntArray.full radj_row (n + 1) rr_m_2)
  ** (naive_C_Rules.IntArray.full pos n pos_m_2)
  have he:v=n := by omega
  subst v
  have hs:sum=m := PreH16.2.1.trans PreH16.1
  subst sum
  have hp:=transpose_prefix_end PreH4 PreH19 PreH16 PreH17 PreH18
  have hsc:=transpose_scatter_inv_from_prefix PreH6 hp.1 PreH17 hp.2
  have hlen:(Zlength (replace_Znth n m rr_m))=n+1 := (Zlength_replace_Znth rr_m n m).trans PreH19
  have hend:=Znth_replace_Znth_Same 0 rr_m n m (by omega)
  have hrows:=transpose_scatter_rows_from_prefix hlen hend hp.1 PreH17 hp.2
  have hz:csr_lo 0 (replace_Znth n m rr_m)=0 := by
    unfold csr_lo
    rw [Znth_replace_Znth_Diff 0 rr_m n 0 m (by omega) (by omega) (by omega)]
    exact PreH20 (by omega)
  have hcontent:=transpose_scatter_contents_start g n fadj_row_l fadj_col_l (replace_Znth n m rr_m) radj_col_l
  rw [←PreH10] at hsc hcontent
  refine Automation.exp_right_rule (CRules := SacContext.rules) (radj_col_l) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (replace_Znth n m rr_m) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (pos_m) ?_
  entailer!

theorem proof_of_transpose_entail_wit_9 : SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_goal.transpose_entail_wit_9 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_goal.transpose_entail_wit_9
  left
  intro g fadj_col_l fadj_row_l radj_col_l n fadj_col fadj_row radj_col radj_row pos rc_m rr_m pos_m u m sum PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22
  change (naive_C_Rules.IntArray.full fadj_row (n + 1) fadj_row_l)
  ** (naive_C_Rules.IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (naive_C_Rules.IntArray.full radj_col (m_of (fadj_row_l)) rc_m)
  ** (naive_C_Rules.IntArray.full radj_row (n + 1) rr_m)
  ** (naive_C_Rules.IntArray.full pos n pos_m)
|--
  EX rc_m_2 : (List Int), EX rr_m_2 : (List Int), EX pos_m_2 : (List Int),
  “ ((0 : Int) <= u) ” &&
  “ (u < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2147483646) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m = (m_of (fadj_row_l))) ” &&
  “ (m <= 2147483646) ” &&
  “ (sum = m) ” &&
  “ (((@Zlength Int) (rc_m_2)) = (m_of (fadj_row_l))) ” &&
  “ (((@Zlength Int) (radj_col_l)) = m) ” &&
  “ (((@Zlength Int) (pos_m_2)) = n) ” &&
  “ ((csr_lo ((0 : Int)) (rr_m_2)) = (0 : Int)) ” &&
  “ (csr_wf2_core g fadj_col_l fadj_row_l) ” &&
  “ ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int)) ” &&
  “ (csr2_faithful g fadj_col_l fadj_row_l) ” &&
  “ (AdjGraphValid g) ” &&
  “ ((adj_verts (g)) = n) ” &&
  “ (((@Zlength Int) (radj_col_l)) = m) ” &&
  “ (((@Zlength Int) (pos_m_2)) = n) ” &&
  “ ((Znth u fadj_row_l (0 : Int)) = (csr_lo (u) (fadj_row_l))) ” &&
  “ ((Znth (u + 1) fadj_row_l (0 : Int)) = (csr_hi (u) (fadj_row_l))) ” &&
  “ ((0 : Int) <= (Znth u fadj_row_l (0 : Int))) ” &&
  “ ((Znth u fadj_row_l (0 : Int)) <= (Znth u fadj_row_l (0 : Int))) ” &&
  “ ((Znth u fadj_row_l (0 : Int)) <= (Znth (u + 1) fadj_row_l (0 : Int))) ” &&
  “ ((Znth (u + 1) fadj_row_l (0 : Int)) <= (m_of (fadj_row_l))) ” &&
  “ (transpose_scatter_inv n m (Znth u fadj_row_l (0 : Int)) fadj_col_l rr_m_2 pos_m_2) ” &&
  “ (transpose_scatter_rows n m fadj_col_l rr_m_2) ” &&
  “ (transpose_scatter_contents g n (Znth u fadj_row_l (0 : Int)) fadj_row_l fadj_col_l rr_m_2 rc_m_2) ”
  &&  (naive_C_Rules.IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (naive_C_Rules.IntArray.full fadj_row (n + 1) fadj_row_l)
  ** (naive_C_Rules.IntArray.full radj_col (m_of (fadj_row_l)) rc_m_2)
  ** (naive_C_Rules.IntArray.full radj_row (n + 1) rr_m_2)
  ** (naive_C_Rules.IntArray.full pos n pos_m_2)
  have hu:adj_vvalid g u := ⟨PreH2,by omega⟩
  have hlo:=PreH15.2.2.2.1 u hu
  have hhi:=PreH15.2.2.2.2.1 u hu
  have hle:=PreH15.2.2.2.2.2.2.1 u hu
  refine Automation.exp_right_rule (CRules := SacContext.rules) (rc_m) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (rr_m) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (pos_m) ?_
  entailer!

theorem proof_of_transpose_entail_wit_10 : SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_goal.transpose_entail_wit_10 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_goal.transpose_entail_wit_10
  left
  intro g fadj_col_l fadj_row_l radj_col_l n fadj_col fadj_row radj_col radj_row pos rc_m rr_m pos_m u m sum lo hi j PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29
  change (naive_C_Rules.IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (naive_C_Rules.IntArray.full fadj_row (n + 1) fadj_row_l)
  ** (naive_C_Rules.IntArray.full radj_col (m_of (fadj_row_l)) rc_m)
  ** (naive_C_Rules.IntArray.full radj_row (n + 1) rr_m)
  ** (naive_C_Rules.IntArray.full pos n pos_m)
|--
  EX rc_m_2 : (List Int), EX rr_m_2 : (List Int), EX pos_m_2 : (List Int),
  “ ((0 : Int) <= j) ” &&
  “ (j < hi) ” &&
  “ ((0 : Int) <= (Znth j fadj_col_l (0 : Int))) ” &&
  “ ((Znth j fadj_col_l (0 : Int)) < n) ” &&
  “ ((Znth j fadj_col_l (0 : Int)) = ((@Znth Int) (j) (fadj_col_l) ((0 : Int)))) ” &&
  “ ((0 : Int) <= u) ” &&
  “ (u < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2147483646) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m = (m_of (fadj_row_l))) ” &&
  “ (m <= 2147483646) ” &&
  “ (sum = m) ” &&
  “ (((@Zlength Int) (rc_m_2)) = (m_of (fadj_row_l))) ” &&
  “ (((@Zlength Int) (radj_col_l)) = m) ” &&
  “ (((@Zlength Int) (pos_m_2)) = n) ” &&
  “ ((csr_lo ((0 : Int)) (rr_m_2)) = (0 : Int)) ” &&
  “ (csr_wf2_core g fadj_col_l fadj_row_l) ” &&
  “ ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int)) ” &&
  “ (csr2_faithful g fadj_col_l fadj_row_l) ” &&
  “ (AdjGraphValid g) ” &&
  “ ((adj_verts (g)) = n) ” &&
  “ (lo = (csr_lo (u) (fadj_row_l))) ” &&
  “ (hi = (csr_hi (u) (fadj_row_l))) ” &&
  “ ((0 : Int) <= lo) ” &&
  “ (lo <= j) ” &&
  “ (j <= hi) ” &&
  “ (hi <= (m_of (fadj_row_l))) ” &&
  “ (transpose_scatter_inv n m j fadj_col_l rr_m_2 pos_m_2) ” &&
  “ (transpose_scatter_rows n m fadj_col_l rr_m_2) ” &&
  “ (transpose_scatter_contents g n j fadj_row_l fadj_col_l rr_m_2 rc_m_2) ”
  &&  (naive_C_Rules.IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (naive_C_Rules.IntArray.full fadj_row (n + 1) fadj_row_l)
  ** (naive_C_Rules.IntArray.full radj_col (m_of (fadj_row_l)) rc_m_2)
  ** (naive_C_Rules.IntArray.full radj_row (n + 1) rr_m_2)
  ** (naive_C_Rules.IntArray.full pos n pos_m_2)
  have hv:=PreH14.2.2.2.2.2.1 j ⟨by omega,by omega⟩
  change 0≤Znth j fadj_col_l 0 ∧ Znth j fadj_col_l 0<g.adj_verts at hv
  refine Automation.exp_right_rule (CRules := SacContext.rules) (rc_m) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (rr_m) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (pos_m) ?_
  entailer!

theorem proof_of_transpose_entail_wit_11 : SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_goal.transpose_entail_wit_11 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_goal.transpose_entail_wit_11
  left
  intro g fadj_col_l fadj_row_l radj_col_l n fadj_col fadj_row radj_col radj_row pos rc_m rr_m pos_m j hi v u m sum lo PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31
  change (naive_C_Rules.IntArray.full pos n pos_m)
  ** (naive_C_Rules.IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (naive_C_Rules.IntArray.full fadj_row (n + 1) fadj_row_l)
  ** (naive_C_Rules.IntArray.full radj_col (m_of (fadj_row_l)) rc_m)
  ** (naive_C_Rules.IntArray.full radj_row (n + 1) rr_m)
|--
  EX rc_m_2 : (List Int), EX rr_m_2 : (List Int), EX pos_m_2 : (List Int),
  “ ((0 : Int) <= j) ” &&
  “ (j < hi) ” &&
  “ ((0 : Int) <= (Znth v pos_m (0 : Int))) ” &&
  “ ((Znth v pos_m (0 : Int)) < (m_of (fadj_row_l))) ” &&
  “ ((Znth v pos_m (0 : Int)) = ((@Znth Int) (v) (pos_m_2) ((0 : Int)))) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v < n) ” &&
  “ (v = ((@Znth Int) (j) (fadj_col_l) ((0 : Int)))) ” &&
  “ ((0 : Int) <= u) ” &&
  “ (u < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2147483646) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m = (m_of (fadj_row_l))) ” &&
  “ (m <= 2147483646) ” &&
  “ (sum = m) ” &&
  “ (((@Zlength Int) (rc_m_2)) = (m_of (fadj_row_l))) ” &&
  “ (((@Zlength Int) (radj_col_l)) = m) ” &&
  “ (((@Zlength Int) (pos_m_2)) = n) ” &&
  “ ((csr_lo ((0 : Int)) (rr_m_2)) = (0 : Int)) ” &&
  “ (csr_wf2_core g fadj_col_l fadj_row_l) ” &&
  “ ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int)) ” &&
  “ (csr2_faithful g fadj_col_l fadj_row_l) ” &&
  “ (AdjGraphValid g) ” &&
  “ ((adj_verts (g)) = n) ” &&
  “ (lo = (csr_lo (u) (fadj_row_l))) ” &&
  “ (hi = (csr_hi (u) (fadj_row_l))) ” &&
  “ ((0 : Int) <= lo) ” &&
  “ (lo <= j) ” &&
  “ (j <= hi) ” &&
  “ (hi <= (m_of (fadj_row_l))) ” &&
  “ (transpose_scatter_inv n m j fadj_col_l rr_m_2 pos_m_2) ” &&
  “ (transpose_scatter_rows n m fadj_col_l rr_m_2) ” &&
  “ (transpose_scatter_contents g n j fadj_row_l fadj_col_l rr_m_2 rc_m_2) ”
  &&  (naive_C_Rules.IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (naive_C_Rules.IntArray.full fadj_row (n + 1) fadj_row_l)
  ** (naive_C_Rules.IntArray.full radj_col (m_of (fadj_row_l)) rc_m_2)
  ** (naive_C_Rules.IntArray.full radj_row (n + 1) rr_m_2)
  ** (naive_C_Rules.IntArray.full pos n pos_m_2)
  have hb:=transpose_scatter_inv_current_bound PreH29 ⟨PreH3,PreH4⟩ ⟨PreH1,by omega⟩ PreH5.symm
  refine Automation.exp_right_rule (CRules := SacContext.rules) (rc_m) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (rr_m) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (pos_m) ?_
  entailer!

theorem proof_of_transpose_entail_wit_12 : SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_goal.transpose_entail_wit_12 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_goal.transpose_entail_wit_12
  left
  intro g fadj_col_l fadj_row_l radj_col_l n fadj_col fadj_row radj_col radj_row pos rc_m rr_m pos_m j hi p v u m sum lo PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34
  change (naive_C_Rules.IntArray.full pos n ((@replace_Znth Int) (v) ((p + 1)) (pos_m)))
  ** (naive_C_Rules.IntArray.full radj_col (m_of (fadj_row_l)) ((@replace_Znth Int) (p) (u) (rc_m)))
  ** (naive_C_Rules.IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (naive_C_Rules.IntArray.full fadj_row (n + 1) fadj_row_l)
  ** (naive_C_Rules.IntArray.full radj_row (n + 1) rr_m)
|--
  EX rc_m_2 : (List Int), EX rr_m_2 : (List Int), EX pos_m_2 : (List Int),
  “ ((0 : Int) <= u) ” &&
  “ (u < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2147483646) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m = (m_of (fadj_row_l))) ” &&
  “ (m <= 2147483646) ” &&
  “ (sum = m) ” &&
  “ (((@Zlength Int) (rc_m_2)) = (m_of (fadj_row_l))) ” &&
  “ (((@Zlength Int) (radj_col_l)) = m) ” &&
  “ (((@Zlength Int) (pos_m_2)) = n) ” &&
  “ ((csr_lo ((0 : Int)) (rr_m_2)) = (0 : Int)) ” &&
  “ (csr_wf2_core g fadj_col_l fadj_row_l) ” &&
  “ ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int)) ” &&
  “ (csr2_faithful g fadj_col_l fadj_row_l) ” &&
  “ (AdjGraphValid g) ” &&
  “ ((adj_verts (g)) = n) ” &&
  “ (((@Zlength Int) (radj_col_l)) = m) ” &&
  “ (((@Zlength Int) (pos_m_2)) = n) ” &&
  “ (lo = (csr_lo (u) (fadj_row_l))) ” &&
  “ (hi = (csr_hi (u) (fadj_row_l))) ” &&
  “ ((0 : Int) <= lo) ” &&
  “ (lo <= (j + 1)) ” &&
  “ ((j + 1) <= hi) ” &&
  “ (hi <= (m_of (fadj_row_l))) ” &&
  “ (transpose_scatter_inv n m (j + 1) fadj_col_l rr_m_2 pos_m_2) ” &&
  “ (transpose_scatter_rows n m fadj_col_l rr_m_2) ” &&
  “ (transpose_scatter_contents g n (j + 1) fadj_row_l fadj_col_l rr_m_2 rc_m_2) ”
  &&  (naive_C_Rules.IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (naive_C_Rules.IntArray.full fadj_row (n + 1) fadj_row_l)
  ** (naive_C_Rules.IntArray.full radj_col (m_of (fadj_row_l)) rc_m_2)
  ** (naive_C_Rules.IntArray.full radj_row (n + 1) rr_m_2)
  ** (naive_C_Rules.IntArray.full pos n pos_m_2)
  have hc:=transpose_scatter_contents_step PreH32 PreH33 PreH34 (by omega)
    (fun a b t ha hb hat hbt => csr_row_owner PreH21 ⟨ha.1,by omega⟩ ⟨hb.1,by omega⟩ hat hbt)
    ⟨PreH9,PreH10⟩ ⟨PreH6,PreH7⟩ ⟨PreH1,by omega⟩ ⟨by omega,by omega⟩ PreH8.symm
  have hi:=transpose_scatter_inv_step PreH32 ⟨PreH6,PreH7⟩ ⟨PreH1,by omega⟩ PreH8.symm
  rw [←PreH5] at hc hi
  have hlc:=Zlength_replace_Znth rc_m p u
  have hlp:=Zlength_replace_Znth pos_m v (p+1)
  refine Automation.exp_right_rule (CRules := SacContext.rules) (replace_Znth p u rc_m) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (rr_m) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (replace_Znth v (p+1) pos_m) ?_
  entailer!

theorem proof_of_transpose_entail_wit_13 : SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_goal.transpose_entail_wit_13 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_goal.transpose_entail_wit_13
  left
  intro g fadj_col_l fadj_row_l radj_col_l n fadj_col fadj_row radj_col radj_row pos rc_m rr_m pos_m u m sum lo hi j PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29
  change (naive_C_Rules.IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (naive_C_Rules.IntArray.full fadj_row (n + 1) fadj_row_l)
  ** (naive_C_Rules.IntArray.full radj_col (m_of (fadj_row_l)) rc_m)
  ** (naive_C_Rules.IntArray.full radj_row (n + 1) rr_m)
  ** (naive_C_Rules.IntArray.full pos n pos_m)
|--
  EX rc_m_2 : (List Int), EX rr_m_2 : (List Int), EX pos_m_2 : (List Int),
  “ ((0 : Int) <= (u + 1)) ” &&
  “ ((u + 1) <= n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2147483646) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m = (m_of (fadj_row_l))) ” &&
  “ (m <= 2147483646) ” &&
  “ (sum = m) ” &&
  “ (((@Zlength Int) (rc_m_2)) = (m_of (fadj_row_l))) ” &&
  “ (((@Zlength Int) (radj_col_l)) = m) ” &&
  “ (((@Zlength Int) (pos_m_2)) = n) ” &&
  “ (((@Zlength Int) (rr_m_2)) = (n + 1)) ” &&
  “ ((csr_lo ((0 : Int)) (rr_m_2)) = (0 : Int)) ” &&
  “ (csr_wf2_core g fadj_col_l fadj_row_l) ” &&
  “ ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int)) ” &&
  “ (csr2_faithful g fadj_col_l fadj_row_l) ” &&
  “ (AdjGraphValid g) ” &&
  “ ((adj_verts (g)) = n) ” &&
  “ (transpose_scatter_inv n m (csr_lo ((u + 1)) (fadj_row_l)) fadj_col_l rr_m_2 pos_m_2) ” &&
  “ (transpose_scatter_rows n m fadj_col_l rr_m_2) ” &&
  “ (transpose_scatter_contents g n (csr_lo ((u + 1)) (fadj_row_l)) fadj_row_l fadj_col_l rr_m_2 rc_m_2) ”
  &&  (naive_C_Rules.IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (naive_C_Rules.IntArray.full fadj_row (n + 1) fadj_row_l)
  ** (naive_C_Rules.IntArray.full radj_col (m_of (fadj_row_l)) rc_m_2)
  ** (naive_C_Rules.IntArray.full radj_row (n + 1) rr_m_2)
  ** (naive_C_Rules.IntArray.full pos n pos_m_2)
  have he:j=csr_lo (u+1) fadj_row_l := by change j=csr_hi u fadj_row_l; omega
  rw [he] at PreH27 PreH29
  have hl:=PreH28.1
  refine Automation.exp_right_rule (CRules := SacContext.rules) (rc_m) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (rr_m) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (pos_m) ?_
  entailer!

theorem proof_of_transpose_return_wit_1 : SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_goal.transpose_return_wit_1 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_goal.transpose_return_wit_1
  left
  intro g fadj_col_l fadj_row_l radj_col_l n fadj_col fadj_row radj_col radj_row pos rc_m rr_m pos_m u m sum PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22
  change (naive_C_Rules.IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (naive_C_Rules.IntArray.full fadj_row (n + 1) fadj_row_l)
  ** (naive_C_Rules.IntArray.full radj_col (m_of (fadj_row_l)) rc_m)
  ** (naive_C_Rules.IntArray.full radj_row (n + 1) rr_m)
  ** (naive_C_Rules.IntArray.full pos n pos_m)
|--
  EX radj_col_l_ : (List Int), EX radj_row_l_ : (List Int), EX pos_l_ : (List Int),
  “ (transpose_spec g fadj_col_l fadj_row_l radj_col_l_ radj_row_l_ n) ”
  &&  (naive_C_Rules.IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (naive_C_Rules.IntArray.full fadj_row (n + 1) fadj_row_l)
  ** (naive_C_Rules.IntArray.full radj_col (m_of (fadj_row_l)) radj_col_l_)
  ** (naive_C_Rules.IntArray.full radj_row (n + 1) radj_row_l_)
  ** (naive_C_Rules.IntArray.full pos n pos_l_)
  have he:u=n := by omega
  subst u
  have hs:=transpose_spec_from_completed PreH4 PreH7 PreH10 PreH13 PreH14 PreH15 PreH17 PreH19 PreH20 PreH21 PreH22
  refine Automation.exp_right_rule (CRules := SacContext.rules) (rc_m) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (rr_m) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (pos_m) ?_
  entailer!

theorem proof_of_kosaraju_entail_wit_1 : SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_goal.kosaraju_entail_wit_1 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_goal.kosaraju_entail_wit_1
  left
  intro g fadj_col_l fadj_row_l sid_l n fadj_col fadj_row sid retval l retval_2 l_2 retval_3 l_3 retval_4 l_4 retval_5 l_5 retval_6 l_6 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14
  change (naive_C_Rules.IntArray.full retval_6 n l_6)
  ** (naive_C_Rules.IntArray.full retval_5 n l_5)
  ** (naive_C_Rules.IntArray.full retval_4 n l_4)
  ** (naive_C_Rules.IntArray.full retval_3 n l_3)
  ** (naive_C_Rules.IntArray.full retval_2 (n + 1) l_2)
  ** (naive_C_Rules.IntArray.full retval (Znth n fadj_row_l (0 : Int)) l)
  ** (naive_C_Rules.IntArray.full fadj_row (n + 1) fadj_row_l)
  ** (naive_C_Rules.IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (naive_C_Rules.IntArray.full sid n sid_l)
|--
  EX radj_col_l0 : (List Int), EX radj_row_l0 : (List Int), EX pos_l0 : (List Int), EX vis1_l0 : (List Int), EX fin_l0 : (List Int), EX vis2_l0 : (List Int),
  “ ((Znth n fadj_row_l (0 : Int)) = (m_of (fadj_row_l))) ” &&
  “ ((0 : Int) = (0 : Int)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2147483646) ” &&
  “ (((@Zlength Int) (sid_l)) = n) ” &&
  “ (((@Zlength Int) (vis2_l0)) = n) ” &&
  “ (((@Zlength Int) (radj_col_l0)) = (m_of (fadj_row_l))) ” &&
  “ (((@Zlength Int) (radj_row_l0)) = (n + 1)) ” &&
  “ (((@Zlength Int) (pos_l0)) = n) ” &&
  “ (((@Zlength Int) (vis1_l0)) = n) ” &&
  “ (((@Zlength Int) (fin_l0)) = n) ” &&
  “ (csr2_faithful g fadj_col_l fadj_row_l) ” &&
  “ (AdjGraphValid g) ” &&
  “ ((adj_verts (g)) = n) ” &&
  “ (csr_wf2_core g fadj_col_l fadj_row_l) ” &&
  “ ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int)) ”
  &&  (naive_C_Rules.IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (naive_C_Rules.IntArray.full fadj_row (n + 1) fadj_row_l)
  ** (naive_C_Rules.IntArray.full sid n sid_l)
  ** (naive_C_Rules.IntArray.full retval (m_of (fadj_row_l)) radj_col_l0)
  ** (naive_C_Rules.IntArray.full retval_2 (n + 1) radj_row_l0)
  ** (naive_C_Rules.IntArray.full retval_3 n pos_l0)
  ** (naive_C_Rules.IntArray.full retval_4 n vis1_l0)
  ** (naive_C_Rules.IntArray.full retval_5 n fin_l0)
  ** (naive_C_Rules.IntArray.full retval_6 n vis2_l0)
  have he:Znth n fadj_row_l 0=m_of fadj_row_l := by
    unfold m_of; rw [PreH11.2.1,PreH13,show n+1-1=n by omega]
  prop_apply (naive_C_Rules.IntArray.full_Zlength sid n sid_l)
  pureIntros
  refine Automation.exp_right_rule (CRules := SacContext.rules) (l) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (l_2) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (l_3) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (l_4) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (l_5) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (l_6) ?_
  entailer!
  rw [he]
  entailer!

theorem proof_of_kosaraju_entail_wit_2 : SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_goal.kosaraju_entail_wit_2 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_goal.kosaraju_entail_wit_2
  left
  intro g fadj_col_l fadj_row_l sid_l n fadj_col fadj_row sid radj_col_l0 radj_row_l0 pos_l0 vis1_l0 fin_l0 vis2_l0 m timer radj_col radj_row pos vis1 fin vis2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16
  change (naive_C_Rules.IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (naive_C_Rules.IntArray.full fadj_row (n + 1) fadj_row_l)
  ** (naive_C_Rules.IntArray.full sid n sid_l)
  ** (naive_C_Rules.IntArray.full radj_col (m_of (fadj_row_l)) radj_col_l0)
  ** (naive_C_Rules.IntArray.full radj_row (n + 1) radj_row_l0)
  ** (naive_C_Rules.IntArray.full pos n pos_l0)
  ** (naive_C_Rules.IntArray.full vis1 n vis1_l0)
  ** (naive_C_Rules.IntArray.full fin n fin_l0)
  ** (naive_C_Rules.IntArray.full vis2 n vis2_l0)
|--
  EX vm : (List Int), EX vm2 : (List Int),
  “ (m = (m_of (fadj_row_l))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2147483646) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (timer = (0 : Int)) ” &&
  “ (((@Zlength Int) (sid_l)) = n) ” &&
  “ (((@Zlength Int) (fin_l0)) = n) ” &&
  “ (((@Zlength Int) (vm)) = n) ” &&
  “ (((@Zlength Int) (vm2)) = n) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < (0 : Int))) -> (((@Znth Int) (i) (vm) ((0 : Int))) = (0 : Int))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < (0 : Int))) -> (((@Znth Int) (i) (vm2) ((0 : Int))) = (0 : Int))) ” &&
  “ (csr2_faithful g fadj_col_l fadj_row_l) ” &&
  “ (AdjGraphValid g) ” &&
  “ ((adj_verts (g)) = n) ” &&
  “ (csr_wf2_core g fadj_col_l fadj_row_l) ” &&
  “ ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int)) ”
  &&  (naive_C_Rules.IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (naive_C_Rules.IntArray.full fadj_row (n + 1) fadj_row_l)
  ** (naive_C_Rules.IntArray.full sid n sid_l)
  ** (naive_C_Rules.IntArray.full radj_col m radj_col_l0)
  ** (naive_C_Rules.IntArray.full radj_row (n + 1) radj_row_l0)
  ** (naive_C_Rules.IntArray.full pos n pos_l0)
  ** (naive_C_Rules.IntArray.full vis1 n vm)
  ** (naive_C_Rules.IntArray.full fin n fin_l0)
  ** (naive_C_Rules.IntArray.full vis2 n vm2)
  refine Automation.exp_right_rule (CRules := SacContext.rules) (vis1_l0) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (vis2_l0) ?_
  entailer!
  rw [PreH1]
  entailer!

theorem proof_of_kosaraju_entail_wit_3 : SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_goal.kosaraju_entail_wit_3 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_goal.kosaraju_entail_wit_3
  left
  intro g fadj_col_l fadj_row_l sid_l n fadj_col fadj_row sid radj_col_l0 radj_row_l0 pos_l0 fin_l0 vm vm2 m u timer radj_col radj_row pos vis1 fin vis2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18
  change (naive_C_Rules.IntArray.full vis2 n ((@replace_Znth Int) (u) ((0 : Int)) (vm2)))
  ** (naive_C_Rules.IntArray.full vis1 n ((@replace_Znth Int) (u) ((0 : Int)) (vm)))
  ** (naive_C_Rules.IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (naive_C_Rules.IntArray.full fadj_row (n + 1) fadj_row_l)
  ** (naive_C_Rules.IntArray.full sid n sid_l)
  ** (naive_C_Rules.IntArray.full radj_col m radj_col_l0)
  ** (naive_C_Rules.IntArray.full radj_row (n + 1) radj_row_l0)
  ** (naive_C_Rules.IntArray.full pos n pos_l0)
  ** (naive_C_Rules.IntArray.full fin n fin_l0)
|--
  EX vm_2 : (List Int), EX vm2_2 : (List Int),
  “ (m = (m_of (fadj_row_l))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2147483646) ” &&
  “ ((0 : Int) <= (u + 1)) ” &&
  “ ((u + 1) <= n) ” &&
  “ (timer = (0 : Int)) ” &&
  “ (((@Zlength Int) (sid_l)) = n) ” &&
  “ (((@Zlength Int) (fin_l0)) = n) ” &&
  “ (((@Zlength Int) (vm_2)) = n) ” &&
  “ (((@Zlength Int) (vm2_2)) = n) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < (u + 1))) -> (((@Znth Int) (i) (vm_2) ((0 : Int))) = (0 : Int))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < (u + 1))) -> (((@Znth Int) (i) (vm2_2) ((0 : Int))) = (0 : Int))) ” &&
  “ (csr2_faithful g fadj_col_l fadj_row_l) ” &&
  “ (AdjGraphValid g) ” &&
  “ ((adj_verts (g)) = n) ” &&
  “ (csr_wf2_core g fadj_col_l fadj_row_l) ” &&
  “ ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int)) ”
  &&  (naive_C_Rules.IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (naive_C_Rules.IntArray.full fadj_row (n + 1) fadj_row_l)
  ** (naive_C_Rules.IntArray.full sid n sid_l)
  ** (naive_C_Rules.IntArray.full radj_col m radj_col_l0)
  ** (naive_C_Rules.IntArray.full radj_row (n + 1) radj_row_l0)
  ** (naive_C_Rules.IntArray.full pos n pos_l0)
  ** (naive_C_Rules.IntArray.full vis1 n vm_2)
  ** (naive_C_Rules.IntArray.full fin n fin_l0)
  ** (naive_C_Rules.IntArray.full vis2 n vm2_2)
  have hz1:=prefix_zero_replace PreH10 ⟨PreH5,PreH1⟩ PreH12
  have hz2:=prefix_zero_replace PreH11 ⟨PreH5,PreH1⟩ PreH13
  have hl1:=Zlength_replace_Znth vm u (0:Int)
  have hl2:=Zlength_replace_Znth vm2 u (0:Int)
  refine Automation.exp_right_rule (CRules := SacContext.rules) (replace_Znth u 0 vm) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (replace_Znth u 0 vm2) ?_
  entailer!

theorem proof_of_kosaraju_entail_wit_4 : SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_goal.kosaraju_entail_wit_4 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_goal.kosaraju_entail_wit_4
  left
  intro g fadj_col_l fadj_row_l sid_l n fadj_col fadj_row sid radj_col_l0 radj_row_l0 pos_l0 fin_l0 vm vm2 m u timer radj_col radj_row pos vis1 fin vis2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18
  change (naive_C_Rules.IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (naive_C_Rules.IntArray.full fadj_row (n + 1) fadj_row_l)
  ** (naive_C_Rules.IntArray.full sid n sid_l)
  ** (naive_C_Rules.IntArray.full radj_col m radj_col_l0)
  ** (naive_C_Rules.IntArray.full radj_row (n + 1) radj_row_l0)
  ** (naive_C_Rules.IntArray.full pos n pos_l0)
  ** (naive_C_Rules.IntArray.full vis1 n vm)
  ** (naive_C_Rules.IntArray.full fin n fin_l0)
  ** (naive_C_Rules.IntArray.full vis2 n vm2)
|--
  EX vis1_zero : (List Int), EX vis2_zero : (List Int),
  “ (m = (m_of (fadj_row_l))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2147483646) ” &&
  “ (timer = (0 : Int)) ” &&
  “ (((@Zlength Int) (sid_l)) = n) ” &&
  “ (((@Zlength Int) (vis1_zero)) = n) ” &&
  “ (((@Zlength Int) (vis2_zero)) = n) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((@Znth Int) (i) (vis1_zero) ((0 : Int))) = (0 : Int))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((@Znth Int) (i) (vis2_zero) ((0 : Int))) = (0 : Int))) ” &&
  “ (csr2_faithful g fadj_col_l fadj_row_l) ” &&
  “ (AdjGraphValid g) ” &&
  “ ((adj_verts (g)) = n) ” &&
  “ (csr_wf2_core g fadj_col_l fadj_row_l) ” &&
  “ ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int)) ”
  &&  (naive_C_Rules.IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (naive_C_Rules.IntArray.full fadj_row (n + 1) fadj_row_l)
  ** (naive_C_Rules.IntArray.full sid n sid_l)
  ** (naive_C_Rules.IntArray.full radj_col (m_of (fadj_row_l)) radj_col_l0)
  ** (naive_C_Rules.IntArray.full radj_row (n + 1) radj_row_l0)
  ** (naive_C_Rules.IntArray.full pos n pos_l0)
  ** (naive_C_Rules.IntArray.full vis1 n vis1_zero)
  ** (naive_C_Rules.IntArray.full fin n fin_l0)
  ** (naive_C_Rules.IntArray.full vis2 n vis2_zero)
  have he:u=n := by omega
  subst u
  refine Automation.exp_right_rule (CRules := SacContext.rules) (vm) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (vm2) ?_
  entailer!
  rw [PreH2]
  entailer!

theorem proof_of_kosaraju_entail_wit_5 : SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_goal.kosaraju_entail_wit_5 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_goal.kosaraju_entail_wit_5
  left
  intro g fadj_col_l fadj_row_l sid_l n fadj_col fadj_row sid fin_l0 vis1_zero vis2_zero m timer radj_col radj_row pos vis1 fin vis2 radj_col_l_ radj_row_l_ pos_l_ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15
  change (naive_C_Rules.IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (naive_C_Rules.IntArray.full fadj_row (n + 1) fadj_row_l)
  ** (naive_C_Rules.IntArray.full radj_col (m_of (fadj_row_l)) radj_col_l_)
  ** (naive_C_Rules.IntArray.full radj_row (n + 1) radj_row_l_)
  ** (naive_C_Rules.IntArray.full pos n pos_l_)
  ** (naive_C_Rules.IntArray.full sid n sid_l)
  ** (naive_C_Rules.IntArray.full vis1 n vis1_zero)
  ** (naive_C_Rules.IntArray.full fin n fin_l0)
  ** (naive_C_Rules.IntArray.full vis2 n vis2_zero)
|--
  EX vis1_m : (List Int), EX fin_m : (List Int), EX radj_col_l : (List Int), EX radj_row_l : (List Int), EX pos_l : (List Int),
  “ (m = (m_of (fadj_row_l))) ” &&
  “ (m = (m_of (radj_row_l))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2147483646) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (((@Zlength Int) (sid_l)) = n) ” &&
  “ (((@Zlength Int) (vis1_m)) = n) ” &&
  “ (((@Zlength Int) (vis2_zero)) = n) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((@Znth Int) (i) (vis2_zero) ((0 : Int))) = (0 : Int))) ” &&
  “ (phase1_sequence_refinement g radj_col_l radj_row_l vis1_m fin_m vis1_zero fin_l0 timer n (0 : Int)) ” &&
  “ (dfs1_finish_prefix_marked fin_m vis1_m timer n) ” &&
  “ (transpose_spec g fadj_col_l fadj_row_l radj_col_l radj_row_l n) ” &&
  “ (csr2_faithful g fadj_col_l fadj_row_l) ” &&
  “ (csr_wf2_core g fadj_col_l fadj_row_l) ” &&
  “ ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int)) ” &&
  “ (AdjGraphValid g) ” &&
  “ ((adj_verts (g)) = n) ”
  &&  (naive_C_Rules.IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (naive_C_Rules.IntArray.full fadj_row (n + 1) fadj_row_l)
  ** (naive_C_Rules.IntArray.full sid n sid_l)
  ** (naive_C_Rules.IntArray.full radj_col (m_of (radj_row_l)) radj_col_l)
  ** (naive_C_Rules.IntArray.full radj_row (n + 1) radj_row_l)
  ** (naive_C_Rules.IntArray.full pos n pos_l)
  ** (naive_C_Rules.IntArray.full vis1 n vis1_m)
  ** (naive_C_Rules.IntArray.full fin n fin_m)
  ** (naive_C_Rules.IntArray.full vis2 n vis2_zero)
  subst timer
  prop_apply (naive_C_Rules.IntArray.full_Zlength fin n fin_l0)
  pureIntros
  have hflen:Zlength fin_l0=n := by assumption
  have hr:=phase1_sequence_init PreH1 PreH14 PreH7 hflen (by omega) PreH9
  have hm:=PreH1.2.2.1
  have hp:dfs1_finish_prefix_marked fin_l0 vis1_zero 0 n := by intro i hi; omega
  refine Automation.exp_right_rule (CRules := SacContext.rules) (vis1_zero) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (fin_l0) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (radj_col_l_) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (radj_row_l_) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (pos_l_) ?_
  entailer!
  rw [hm]
  entailer!

theorem proof_of_kosaraju_entail_wit_6 : SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_goal.kosaraju_entail_wit_6 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_goal.kosaraju_entail_wit_6
  left
  intro g fadj_col_l fadj_row_l sid_l n fadj_col fadj_row sid fin_l0 vis1_zero vis2_zero vis1_m fin_m radj_col_l radj_row_l pos_l m u timer radj_col radj_row pos vis1 fin vis2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20
  change (naive_C_Rules.IntArray.full vis1 n vis1_m)
  ** (naive_C_Rules.IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (naive_C_Rules.IntArray.full fadj_row (n + 1) fadj_row_l)
  ** (naive_C_Rules.IntArray.full sid n sid_l)
  ** (naive_C_Rules.IntArray.full radj_col (m_of (radj_row_l)) radj_col_l)
  ** (naive_C_Rules.IntArray.full radj_row (n + 1) radj_row_l)
  ** (naive_C_Rules.IntArray.full pos n pos_l)
  ** (naive_C_Rules.IntArray.full fin n fin_m)
  ** (naive_C_Rules.IntArray.full vis2 n vis2_zero)
|--
  “ (m = (m_of (fadj_row_l))) ” &&
  “ (m = (m_of (radj_row_l))) ” &&
  “ (((@Zlength Int) (sid_l)) = n) ” &&
  “ (((@Zlength Int) (vis2_zero)) = n) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((@Znth Int) (i) (vis2_zero) ((0 : Int))) = (0 : Int))) ” &&
  “ (transpose_spec g fadj_col_l fadj_row_l radj_col_l radj_row_l n) ” &&
  “ (csr_wf1 g radj_col_l radj_row_l vis1_m fin_m) ” &&
  “ (csr1_faithful g radj_col_l radj_row_l) ” &&
  “ ((adj_verts (g)) = n) ” &&
  “ (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m fin_m timer) ” &&
  “ (phase1_sequence_refinement g radj_col_l radj_row_l vis1_m fin_m vis1_zero fin_l0 timer n u) ” &&
  “ (dfs1_finish_prefix_marked fin_m vis1_m timer n) ” &&
  “ ((@MonadLib.safeExec KSt Unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_m) (fin_m) (timer)) ((@MonadLib.bind ( MonadLib.MonadErr.M  KSt) _ Unit Unit) ((dfs_finish (g) (u))) ((dfs_finish_scheduleK (g) ((u + 1)) (((n - u) - 1))))) ((@result_state KSt Unit) ((pre_dfs1_sequence_initial (g) (radj_col_l) (radj_row_l) (vis1_zero) (fin_l0) (n))) ((dfs_finish_schedule (g) ((0 : Int)) (n))))) ” &&
  “ ((0 : Int) <= u) ” &&
  “ (u < n) ” &&
  “ (n <= 2147483646) ” &&
  “ (((@Znth Int) (u) (vis1_m) ((0 : Int))) = (0 : Int)) ” &&
  “ ((0 : Int) <= timer) ” &&
  “ (timer <= (count_nonzero (vis1_m))) ” &&
  “ (csr2_faithful g fadj_col_l fadj_row_l) ” &&
  “ (AdjGraphValid g) ” &&
  “ (csr_wf2_core g fadj_col_l fadj_row_l) ” &&
  “ ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int)) ”
  &&  (naive_C_Rules.IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (naive_C_Rules.IntArray.full fadj_row (n + 1) fadj_row_l)
  ** (naive_C_Rules.IntArray.full sid n sid_l)
  ** (naive_C_Rules.IntArray.full radj_col (m_of (radj_row_l)) radj_col_l)
  ** (naive_C_Rules.IntArray.full radj_row (n + 1) radj_row_l)
  ** (naive_C_Rules.IntArray.full pos n pos_l)
  ** (naive_C_Rules.IntArray.full vis1 n vis1_m)
  ** (naive_C_Rules.IntArray.full fin n fin_m)
  ** (naive_C_Rules.IntArray.full vis2 n vis2_zero)
  have hr:=PreH13.1
  have hw:=hr.1
  have hf:=hr.2.1
  have ht:=hr.2.2
  have hc:=PreH13.2.1
  have hs:=finish_schedule_unvisited ⟨PreH7,PreH2⟩ PreH20 PreH1 PreH13.2.2
  entailer!


theorem proof_of_kosaraju_entail_wit_7 : SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_goal.kosaraju_entail_wit_7 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_goal.kosaraju_entail_wit_7
  left
  intro g fadj_col_l fadj_row_l sid_l n fadj_col fadj_row sid fin_l0 vis1_zero vis2_zero vis1_m fin_m radj_col_l radj_row_l pos_l m timer u radj_col radj_row pos vis1 fin vis2 vis1_l_ fin_l_ timer_v_ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33
  change (naive_C_Rules.IntArray.full radj_col (m_of (radj_row_l)) radj_col_l)
  ** (naive_C_Rules.IntArray.full radj_row (n + 1) radj_row_l)
  ** (naive_C_Rules.IntArray.full vis1 n vis1_l_)
  ** (naive_C_Rules.IntArray.full fin n fin_l_)
  ** (naive_C_Rules.IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (naive_C_Rules.IntArray.full fadj_row (n + 1) fadj_row_l)
  ** (naive_C_Rules.IntArray.full sid n sid_l)
  ** (naive_C_Rules.IntArray.full pos n pos_l)
  ** (naive_C_Rules.IntArray.full vis2 n vis2_zero)
|--
  EX vis1_m_ : (List Int), EX fin_m_ : (List Int),
  “ ((@MonadLib.safeExec KSt Unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_m_) (fin_m_) (timer_v_)) (dfs_finish_schedule (g) ((u + 1)) (((n - u) - 1))) ((@result_state KSt Unit) ((pre_dfs1_sequence_initial (g) (radj_col_l) (radj_row_l) (vis1_zero) (fin_l0) (n))) ((dfs_finish_schedule (g) ((0 : Int)) (n))))) ” &&
  “ ((adj_verts (g)) = n) ” &&
  “ (m = (m_of (fadj_row_l))) ” &&
  “ (m = (m_of (radj_row_l))) ” &&
  “ (((@Zlength Int) (sid_l)) = n) ” &&
  “ (((@Zlength Int) (vis2_zero)) = n) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((@Znth Int) (i) (vis2_zero) ((0 : Int))) = (0 : Int))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2147483646) ” &&
  “ ((0 : Int) <= u) ” &&
  “ (u < n) ” &&
  “ (phase1_sequence_refinement g radj_col_l radj_row_l vis1_m_ fin_m_ vis1_zero fin_l0 timer_v_ n (u + 1)) ” &&
  “ (dfs1_finish_prefix_marked fin_m_ vis1_m_ timer_v_ n) ” &&
  “ (transpose_spec g fadj_col_l fadj_row_l radj_col_l radj_row_l n) ” &&
  “ (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m_ fin_m_ timer_v_) ” &&
  “ (csr2_faithful g fadj_col_l fadj_row_l) ” &&
  “ (AdjGraphValid g) ” &&
  “ (csr_wf2_core g fadj_col_l fadj_row_l) ” &&
  “ ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int)) ”
  &&  (naive_C_Rules.IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (naive_C_Rules.IntArray.full fadj_row (n + 1) fadj_row_l)
  ** (naive_C_Rules.IntArray.full sid n sid_l)
  ** (naive_C_Rules.IntArray.full radj_col (m_of (radj_row_l)) radj_col_l)
  ** (naive_C_Rules.IntArray.full radj_row (n + 1) radj_row_l)
  ** (naive_C_Rules.IntArray.full pos n pos_l)
  ** (naive_C_Rules.IntArray.full vis1 n vis1_m_)
  ** (naive_C_Rules.IntArray.full fin n fin_m_)
  ** (naive_C_Rules.IntArray.full vis2 n vis2_zero)
  have hs : safeExec (pre_dfs1_sequence g radj_col_l radj_row_l vis1_l_ fin_l_ timer_v_)
      (dfs_finish_schedule g (u+1) (n-(u+1)))
      (result_state (pre_dfs1_sequence_initial g radj_col_l radj_row_l vis1_zero fin_l0 n) (dfs_finish_schedule g 0 n)) := by
    change safeExec _ (dfs_finish_schedule g (u+1) (n-u-1)) _ at PreH6
    rwa [show n-u-1=n-(u+1) by omega] at PreH6
  have hr : phase1_sequence_refinement g radj_col_l radj_row_l vis1_l_ fin_l_ vis1_zero fin_l0 timer_v_ n (u+1) :=
    ⟨PreH3,PreH8,hs⟩
  refine Automation.exp_right_rule (CRules := SacContext.rules) (vis1_l_) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (fin_l_) ?_
  entailer!

theorem proof_of_kosaraju_entail_wit_8_1 : SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_goal.kosaraju_entail_wit_8_1 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_goal.kosaraju_entail_wit_8_1
  left
  intro g fadj_col_l fadj_row_l sid_l n fadj_col fadj_row sid fin_l0 vis1_zero vis2_zero radj_col_l radj_row_l pos_l vis1_m_ fin_m_ timer_ u m radj_col radj_row pos vis1 fin vis2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19
  change (naive_C_Rules.IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (naive_C_Rules.IntArray.full fadj_row (n + 1) fadj_row_l)
  ** (naive_C_Rules.IntArray.full sid n sid_l)
  ** (naive_C_Rules.IntArray.full radj_col (m_of (radj_row_l)) radj_col_l)
  ** (naive_C_Rules.IntArray.full radj_row (n + 1) radj_row_l)
  ** (naive_C_Rules.IntArray.full pos n pos_l)
  ** (naive_C_Rules.IntArray.full vis1 n vis1_m_)
  ** (naive_C_Rules.IntArray.full fin n fin_m_)
  ** (naive_C_Rules.IntArray.full vis2 n vis2_zero)
|--
  EX vis1_m : (List Int), EX fin_m : (List Int), EX radj_col_l_2 : (List Int), EX radj_row_l_2 : (List Int), EX pos_l_2 : (List Int),
  “ (m = (m_of (fadj_row_l))) ” &&
  “ (m = (m_of (radj_row_l_2))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2147483646) ” &&
  “ ((0 : Int) <= (u + 1)) ” &&
  “ ((u + 1) <= n) ” &&
  “ (((@Zlength Int) (sid_l)) = n) ” &&
  “ (((@Zlength Int) (vis1_m)) = n) ” &&
  “ (((@Zlength Int) (vis2_zero)) = n) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((@Znth Int) (i) (vis2_zero) ((0 : Int))) = (0 : Int))) ” &&
  “ (phase1_sequence_refinement g radj_col_l_2 radj_row_l_2 vis1_m fin_m vis1_zero fin_l0 timer_ n (u + 1)) ” &&
  “ (dfs1_finish_prefix_marked fin_m vis1_m timer_ n) ” &&
  “ (transpose_spec g fadj_col_l fadj_row_l radj_col_l_2 radj_row_l_2 n) ” &&
  “ (csr2_faithful g fadj_col_l fadj_row_l) ” &&
  “ (csr_wf2_core g fadj_col_l fadj_row_l) ” &&
  “ ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int)) ” &&
  “ (AdjGraphValid g) ” &&
  “ ((adj_verts (g)) = n) ”
  &&  (naive_C_Rules.IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (naive_C_Rules.IntArray.full fadj_row (n + 1) fadj_row_l)
  ** (naive_C_Rules.IntArray.full sid n sid_l)
  ** (naive_C_Rules.IntArray.full radj_col (m_of (radj_row_l_2)) radj_col_l_2)
  ** (naive_C_Rules.IntArray.full radj_row (n + 1) radj_row_l_2)
  ** (naive_C_Rules.IntArray.full pos n pos_l_2)
  ** (naive_C_Rules.IntArray.full vis1 n vis1_m)
  ** (naive_C_Rules.IntArray.full fin n fin_m)
  ** (naive_C_Rules.IntArray.full vis2 n vis2_zero)
  have hl:=PreH15.1.2.2.1
  refine Automation.exp_right_rule (CRules := SacContext.rules) (vis1_m_) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (fin_m_) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (radj_col_l) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (radj_row_l) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (pos_l) ?_
  entailer!

theorem proof_of_kosaraju_entail_wit_8_2 : SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_goal.kosaraju_entail_wit_8_2 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_goal.kosaraju_entail_wit_8_2
  left
  intro g fadj_col_l fadj_row_l sid_l n fadj_col fadj_row sid fin_l0 vis1_zero vis2_zero vis1_m fin_m radj_col_l radj_row_l pos_l m u timer radj_col radj_row pos vis1 fin vis2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20
  change (naive_C_Rules.IntArray.full vis1 n vis1_m)
  ** (naive_C_Rules.IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (naive_C_Rules.IntArray.full fadj_row (n + 1) fadj_row_l)
  ** (naive_C_Rules.IntArray.full sid n sid_l)
  ** (naive_C_Rules.IntArray.full radj_col (m_of (radj_row_l)) radj_col_l)
  ** (naive_C_Rules.IntArray.full radj_row (n + 1) radj_row_l)
  ** (naive_C_Rules.IntArray.full pos n pos_l)
  ** (naive_C_Rules.IntArray.full fin n fin_m)
  ** (naive_C_Rules.IntArray.full vis2 n vis2_zero)
|--
  EX vis1_m_2 : (List Int), EX fin_m_2 : (List Int), EX radj_col_l_2 : (List Int), EX radj_row_l_2 : (List Int), EX pos_l_2 : (List Int),
  “ (m = (m_of (fadj_row_l))) ” &&
  “ (m = (m_of (radj_row_l_2))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2147483646) ” &&
  “ ((0 : Int) <= (u + 1)) ” &&
  “ ((u + 1) <= n) ” &&
  “ (((@Zlength Int) (sid_l)) = n) ” &&
  “ (((@Zlength Int) (vis1_m_2)) = n) ” &&
  “ (((@Zlength Int) (vis2_zero)) = n) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((@Znth Int) (i) (vis2_zero) ((0 : Int))) = (0 : Int))) ” &&
  “ (phase1_sequence_refinement g radj_col_l_2 radj_row_l_2 vis1_m_2 fin_m_2 vis1_zero fin_l0 timer n (u + 1)) ” &&
  “ (dfs1_finish_prefix_marked fin_m_2 vis1_m_2 timer n) ” &&
  “ (transpose_spec g fadj_col_l fadj_row_l radj_col_l_2 radj_row_l_2 n) ” &&
  “ (csr2_faithful g fadj_col_l fadj_row_l) ” &&
  “ (csr_wf2_core g fadj_col_l fadj_row_l) ” &&
  “ ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int)) ” &&
  “ (AdjGraphValid g) ” &&
  “ ((adj_verts (g)) = n) ”
  &&  (naive_C_Rules.IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (naive_C_Rules.IntArray.full fadj_row (n + 1) fadj_row_l)
  ** (naive_C_Rules.IntArray.full sid n sid_l)
  ** (naive_C_Rules.IntArray.full radj_col (m_of (radj_row_l_2)) radj_col_l_2)
  ** (naive_C_Rules.IntArray.full radj_row (n + 1) radj_row_l_2)
  ** (naive_C_Rules.IntArray.full pos n pos_l_2)
  ** (naive_C_Rules.IntArray.full vis1 n vis1_m_2)
  ** (naive_C_Rules.IntArray.full fin n fin_m_2)
  ** (naive_C_Rules.IntArray.full vis2 n vis2_zero)
  have hs:=finish_schedule_visited ⟨PreH7,PreH2⟩ PreH20 PreH1 PreH13.2.2
  have hr : phase1_sequence_refinement g radj_col_l radj_row_l vis1_m fin_m vis1_zero fin_l0 timer n (u+1) :=
    ⟨PreH13.1,PreH13.2.1,hs⟩
  refine Automation.exp_right_rule (CRules := SacContext.rules) (vis1_m) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (fin_m) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (radj_col_l) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (radj_row_l) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (pos_l) ?_
  entailer!

theorem proof_of_kosaraju_entail_wit_9 : SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_goal.kosaraju_entail_wit_9 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_goal.kosaraju_entail_wit_9
  left
  intro g fadj_col_l fadj_row_l sid_l n fadj_col fadj_row sid fin_l0 vis1_zero vis2_zero vis1_m fin_m radj_col_l radj_row_l pos_l m u timer radj_col radj_row pos vis1 fin vis2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19
  change (naive_C_Rules.IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (naive_C_Rules.IntArray.full fadj_row (n + 1) fadj_row_l)
  ** (naive_C_Rules.IntArray.full sid n sid_l)
  ** (naive_C_Rules.IntArray.full radj_col (m_of (radj_row_l)) radj_col_l)
  ** (naive_C_Rules.IntArray.full radj_row (n + 1) radj_row_l)
  ** (naive_C_Rules.IntArray.full pos n pos_l)
  ** (naive_C_Rules.IntArray.full vis1 n vis1_m)
  ** (naive_C_Rules.IntArray.full fin n fin_m)
  ** (naive_C_Rules.IntArray.full vis2 n vis2_zero)
|--
  EX fin_m_2 : (List Int), EX order_l : (List Int), EX vis1_m_2 : (List Int), EX vis2_m : (List Int), EX sid_m : (List Int), EX radj_col_l_2 : (List Int), EX radj_row_l_2 : (List Int),
  “ (m = (m_of (fadj_row_l))) ” &&
  “ (m = (m_of (radj_row_l_2))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2147483646) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (((@Zlength Int) (fin_m_2)) = n) ” &&
  “ (((@Zlength Int) (order_l)) = n) ” &&
  “ (((@Zlength Int) (vis1_m_2)) = n) ” &&
  “ (((@Zlength Int) (vis2_m)) = n) ” &&
  “ (((@Zlength Int) (sid_m)) = n) ” &&
  “ forall (u0 : Int), ((((0 : Int) <= u0) ∧ (u0 < n)) -> (((@Znth Int) (u0) (vis2_m) ((0 : Int))) = (0 : Int))) ” &&
  “ forall (u_2 : Int), ((((0 : Int) <= u_2) ∧ (u_2 < (0 : Int))) -> (((@Znth Int) (u_2) (order_l) ((0 : Int))) = ((@Znth Int) (((n - 1) - u_2)) (fin_m_2) ((0 : Int))))) ” &&
  “ (phase1_sequence_refinement g radj_col_l_2 radj_row_l_2 vis1_m_2 fin_m_2 vis1_zero fin_l0 timer n n) ” &&
  “ (csr2_faithful g fadj_col_l fadj_row_l) ” &&
  “ (AdjGraphValid g) ” &&
  “ ((adj_verts (g)) = n) ” &&
  “ (csr_wf2_core g fadj_col_l fadj_row_l) ” &&
  “ ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int)) ” &&
  “ (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m) ”
  &&  (naive_C_Rules.IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (naive_C_Rules.IntArray.full fadj_row (n + 1) fadj_row_l)
  ** (naive_C_Rules.IntArray.full sid n sid_m)
  ** (naive_C_Rules.IntArray.full vis2 n vis2_m)
  ** (naive_C_Rules.IntArray.full fin n fin_m_2)
  ** (naive_C_Rules.IntArray.full radj_col (m_of (radj_row_l_2)) radj_col_l_2)
  ** (naive_C_Rules.IntArray.full radj_row (n + 1) radj_row_l_2)
  ** (naive_C_Rules.IntArray.full pos n order_l)
  ** (naive_C_Rules.IntArray.full vis1 n vis1_m_2)
  have he:u=n := by omega
  subst u
  have hfl:Zlength fin_m=n := PreH12.1.1.2.2.2.1.trans PreH19
  have hw:=csr_wf2_of_core PreH16 (PreH10.trans PreH19.symm) (PreH8.trans PreH19.symm)
  prop_apply (naive_C_Rules.IntArray.full_Zlength pos n pos_l)
  pureIntros
  refine Automation.exp_right_rule (CRules := SacContext.rules) (fin_m) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (pos_l) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (vis1_m) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (vis2_zero) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (sid_l) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (radj_col_l) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (radj_row_l) ?_
  entailer!

theorem proof_of_kosaraju_entail_wit_10 : SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_goal.kosaraju_entail_wit_10 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_goal.kosaraju_entail_wit_10
  left
  intro g fadj_col_l fadj_row_l n fadj_col fadj_row sid fin_l0 vis1_zero fin_m order_l vis1_m vis2_m sid_m timer_m radj_col_l radj_row_l m i vis2 fin radj_col radj_row pos vis1 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21
  change (naive_C_Rules.IntArray.full pos n ((@replace_Znth Int) (i) ((Znth ((n - 1) - i) fin_m (0 : Int))) (order_l)))
  ** (naive_C_Rules.IntArray.full fin n fin_m)
  ** (naive_C_Rules.IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (naive_C_Rules.IntArray.full fadj_row (n + 1) fadj_row_l)
  ** (naive_C_Rules.IntArray.full sid n sid_m)
  ** (naive_C_Rules.IntArray.full vis2 n vis2_m)
  ** (naive_C_Rules.IntArray.full radj_col (m_of (radj_row_l)) radj_col_l)
  ** (naive_C_Rules.IntArray.full radj_row (n + 1) radj_row_l)
  ** (naive_C_Rules.IntArray.full vis1 n vis1_m)
|--
  EX fin_m_2 : (List Int), EX order_l_2 : (List Int), EX vis1_m_2 : (List Int), EX vis2_m_2 : (List Int), EX sid_m_2 : (List Int), EX radj_col_l_2 : (List Int), EX radj_row_l_2 : (List Int),
  “ (m = (m_of (fadj_row_l))) ” &&
  “ (m = (m_of (radj_row_l_2))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2147483646) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (((@Zlength Int) (fin_m_2)) = n) ” &&
  “ (((@Zlength Int) (order_l_2)) = n) ” &&
  “ (((@Zlength Int) (vis1_m_2)) = n) ” &&
  “ (((@Zlength Int) (vis2_m_2)) = n) ” &&
  “ (((@Zlength Int) (sid_m_2)) = n) ” &&
  “ forall (u0 : Int), ((((0 : Int) <= u0) ∧ (u0 < n)) -> (((@Znth Int) (u0) (vis2_m_2) ((0 : Int))) = (0 : Int))) ” &&
  “ forall (u : Int), ((((0 : Int) <= u) ∧ (u < (i + 1))) -> (((@Znth Int) (u) (order_l_2) ((0 : Int))) = ((@Znth Int) (((n - 1) - u)) (fin_m_2) ((0 : Int))))) ” &&
  “ (phase1_sequence_refinement g radj_col_l_2 radj_row_l_2 vis1_m_2 fin_m_2 vis1_zero fin_l0 timer_m n n) ” &&
  “ (csr2_faithful g fadj_col_l fadj_row_l) ” &&
  “ (AdjGraphValid g) ” &&
  “ ((adj_verts (g)) = n) ” &&
  “ (csr_wf2_core g fadj_col_l fadj_row_l) ” &&
  “ ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int)) ” &&
  “ (csr_wf2 g fadj_col_l fadj_row_l vis2_m_2 sid_m_2) ”
  &&  (naive_C_Rules.IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (naive_C_Rules.IntArray.full fadj_row (n + 1) fadj_row_l)
  ** (naive_C_Rules.IntArray.full sid n sid_m_2)
  ** (naive_C_Rules.IntArray.full vis2 n vis2_m_2)
  ** (naive_C_Rules.IntArray.full fin n fin_m_2)
  ** (naive_C_Rules.IntArray.full radj_col (m_of (radj_row_l_2)) radj_col_l_2)
  ** (naive_C_Rules.IntArray.full radj_row (n + 1) radj_row_l_2)
  ** (naive_C_Rules.IntArray.full pos n order_l_2)
  ** (naive_C_Rules.IntArray.full vis1 n vis1_m_2)
  have hr : ∀u,0≤u ∧ u<i+1 →
      Znth u (replace_Znth i (Znth (n-1-i) fin_m 0) order_l) 0=Znth (n-1-u) fin_m 0 := by
    intro u hu
    by_cases he:u=i
    · subst u; exact Znth_replace_Znth_Same 0 order_l i _ (by omega)
    · rw [Znth_replace_Znth_Diff 0 order_l i u _ (by omega) (by omega) (Ne.symm he)]
      exact PreH14 u ⟨hu.1,by omega⟩
  have hl:=Zlength_replace_Znth order_l i (Znth (n-1-i) fin_m 0)
  refine Automation.exp_right_rule (CRules := SacContext.rules) (fin_m) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (replace_Znth i (Znth (n-1-i) fin_m 0) order_l) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (vis1_m) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (vis2_m) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (sid_m) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (radj_col_l) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (radj_row_l) ?_
  entailer!

theorem proof_of_kosaraju_entail_wit_11 : SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_goal.kosaraju_entail_wit_11 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_goal.kosaraju_entail_wit_11
  left
  intro g fadj_col_l fadj_row_l n fadj_col fadj_row sid fin_l0 vis1_zero fin_m order_l vis1_m vis2_m sid_m timer_m radj_col_l radj_row_l m i vis2 fin radj_col radj_row pos vis1 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21
  change (naive_C_Rules.IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (naive_C_Rules.IntArray.full fadj_row (n + 1) fadj_row_l)
  ** (naive_C_Rules.IntArray.full sid n sid_m)
  ** (naive_C_Rules.IntArray.full vis2 n vis2_m)
  ** (naive_C_Rules.IntArray.full fin n fin_m)
  ** (naive_C_Rules.IntArray.full radj_col (m_of (radj_row_l)) radj_col_l)
  ** (naive_C_Rules.IntArray.full radj_row (n + 1) radj_row_l)
  ** (naive_C_Rules.IntArray.full pos n order_l)
  ** (naive_C_Rules.IntArray.full vis1 n vis1_m)
|--
  EX fin_m_2 : (List Int), EX order_l_2 : (List Int), EX vis1_m_2 : (List Int), EX vis2_m_2 : (List Int), EX sid_m_2 : (List Int), EX radj_col_l_2 : (List Int), EX radj_row_l_2 : (List Int),
  “ (m = (m_of (fadj_row_l))) ” &&
  “ (m = (m_of (radj_row_l_2))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2147483646) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (phase2_sequence_residual_refinement g fin_m_2 order_l_2 vis1_m_2 vis2_m_2 sid_m_2 timer_m n (0 : Int)) ” &&
  “ (csr2_faithful g fadj_col_l fadj_row_l) ” &&
  “ (AdjGraphValid g) ” &&
  “ ((adj_verts (g)) = n) ” &&
  “ (csr_wf2_core g fadj_col_l fadj_row_l) ” &&
  “ ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int)) ” &&
  “ (csr_wf2 g fadj_col_l fadj_row_l vis2_m_2 sid_m_2) ” &&
  “ (((0 : Int) = n) -> forall (u : Int), ((((0 : Int) <= u) ∧ (u < n)) -> forall (v : Int), ((((0 : Int) <= v) ∧ (v < n)) -> (((((@Znth Int) (u) (sid_m_2) ((0 : Int))) = ((@Znth Int) (v) (sid_m_2) ((0 : Int)))) -> (mutually_reachable g u v)) ∧ ((mutually_reachable g u v) -> (((@Znth Int) (u) (sid_m_2) ((0 : Int))) = ((@Znth Int) (v) (sid_m_2) ((0 : Int))))))))) ”
  &&  (naive_C_Rules.IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (naive_C_Rules.IntArray.full fadj_row (n + 1) fadj_row_l)
  ** (naive_C_Rules.IntArray.full sid n sid_m_2)
  ** (naive_C_Rules.IntArray.full vis2 n vis2_m_2)
  ** (naive_C_Rules.IntArray.full fin n fin_m_2)
  ** (naive_C_Rules.IntArray.full radj_col (m_of (radj_row_l_2)) radj_col_l_2)
  ** (naive_C_Rules.IntArray.full radj_row (n + 1) radj_row_l_2)
  ** (naive_C_Rules.IntArray.full pos n order_l_2)
  ** (naive_C_Rules.IntArray.full vis1 n vis1_m_2)
  have he:i=n := by omega
  subst i
  have hr:=phase2_initial PreH17 PreH18 PreH4 (by omega) PreH15 PreH9 PreH11 PreH12 PreH13 PreH14
  refine Automation.exp_right_rule (CRules := SacContext.rules) (fin_m) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (order_l) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (vis1_m) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (vis2_m) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (sid_m) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (radj_col_l) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (radj_row_l) ?_
  entailer!

theorem proof_of_kosaraju_entail_wit_12 : SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_goal.kosaraju_entail_wit_12 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_goal.kosaraju_entail_wit_12
  left
  intro g fadj_col_l fadj_row_l n fadj_col fadj_row sid fin_m order_l vis1_m vis2_m sid_m timer_m radj_col_l radj_row_l m k vis2 fin radj_col radj_row pos vis1 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15
  change (naive_C_Rules.IntArray.full pos n order_l)
  ** (naive_C_Rules.IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (naive_C_Rules.IntArray.full fadj_row (n + 1) fadj_row_l)
  ** (naive_C_Rules.IntArray.full sid n sid_m)
  ** (naive_C_Rules.IntArray.full vis2 n vis2_m)
  ** (naive_C_Rules.IntArray.full fin n fin_m)
  ** (naive_C_Rules.IntArray.full radj_col (m_of (radj_row_l)) radj_col_l)
  ** (naive_C_Rules.IntArray.full radj_row (n + 1) radj_row_l)
  ** (naive_C_Rules.IntArray.full vis1 n vis1_m)
|--
  “ (m = (m_of (fadj_row_l))) ” &&
  “ (m = (m_of (radj_row_l))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2147483646) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k < n) ” &&
  “ ((0 : Int) <= (Znth k order_l (0 : Int))) ” &&
  “ ((Znth k order_l (0 : Int)) < n) ” &&
  “ ((Znth k order_l (0 : Int)) = ((@Znth Int) (k) (order_l) ((0 : Int)))) ” &&
  “ (phase2_sequence_residual_refinement g fin_m order_l vis1_m vis2_m sid_m timer_m n k) ” &&
  “ (csr2_faithful g fadj_col_l fadj_row_l) ” &&
  “ (AdjGraphValid g) ” &&
  “ ((adj_verts (g)) = n) ” &&
  “ (csr_wf2_core g fadj_col_l fadj_row_l) ” &&
  “ ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int)) ” &&
  “ (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m) ”
  &&  (naive_C_Rules.IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (naive_C_Rules.IntArray.full fadj_row (n + 1) fadj_row_l)
  ** (naive_C_Rules.IntArray.full sid n sid_m)
  ** (naive_C_Rules.IntArray.full vis2 n vis2_m)
  ** (naive_C_Rules.IntArray.full fin n fin_m)
  ** (naive_C_Rules.IntArray.full radj_col (m_of (radj_row_l)) radj_col_l)
  ** (naive_C_Rules.IntArray.full radj_row (n + 1) radj_row_l)
  ** (naive_C_Rules.IntArray.full pos n order_l)
  ** (naive_C_Rules.IntArray.full vis1 n vis1_m)
  have hparts:=PreH8
  rcases hparts with ⟨_,_,_,_,_,_,_,hrange,_⟩
  have hb:=hrange k ⟨PreH6,PreH1⟩
  entailer!


theorem proof_of_kosaraju_entail_wit_13 : SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_goal.kosaraju_entail_wit_13 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_goal.kosaraju_entail_wit_13
  left
  intro g fadj_col_l fadj_row_l n fadj_col fadj_row sid fin_m order_l vis1_m vis2_m sid_m timer_m radj_col_l radj_row_l m k root vis2 fin radj_col radj_row pos vis1 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17
  change (naive_C_Rules.IntArray.full sid n ((@replace_Znth Int) (root) (root) (sid_m)))
  ** (naive_C_Rules.IntArray.full vis2 n vis2_m)
  ** (naive_C_Rules.IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (naive_C_Rules.IntArray.full fadj_row (n + 1) fadj_row_l)
  ** (naive_C_Rules.IntArray.full fin n fin_m)
  ** (naive_C_Rules.IntArray.full radj_col (m_of (radj_row_l)) radj_col_l)
  ** (naive_C_Rules.IntArray.full radj_row (n + 1) radj_row_l)
  ** (naive_C_Rules.IntArray.full pos n order_l)
  ** (naive_C_Rules.IntArray.full vis1 n vis1_m)
|--
  EX sid_m1 : (List Int),
  “ (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m1) ” &&
  “ (csr2_faithful g fadj_col_l fadj_row_l) ” &&
  “ (AdjGraphValid g) ” &&
  “ ((adj_verts (g)) = n) ” &&
  “ (csr_wf2_core g fadj_col_l fadj_row_l) ” &&
  “ ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int)) ” &&
  “ (m = (m_of (fadj_row_l))) ” &&
  “ (m = (m_of (radj_row_l))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2147483646) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k < n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root < n) ” &&
  “ (root = ((@Znth Int) (k) (order_l) ((0 : Int)))) ” &&
  “ (((@Znth Int) (root) (vis2_m) ((0 : Int))) = (0 : Int)) ” &&
  “ (((@Znth Int) (root) (sid_m1) ((0 : Int))) = root) ” &&
  “ (sid_m1 = ((@replace_Znth Int) (root) (root) (sid_m))) ” &&
  “ (phase2_sequence_residual_refinement g fin_m order_l vis1_m vis2_m sid_m timer_m n k) ”
  &&  (naive_C_Rules.IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (naive_C_Rules.IntArray.full fadj_row (n + 1) fadj_row_l)
  ** (naive_C_Rules.IntArray.full vis2 n vis2_m)
  ** (naive_C_Rules.IntArray.full sid n sid_m1)
  ** (naive_C_Rules.IntArray.full fin n fin_m)
  ** (naive_C_Rules.IntArray.full radj_col (m_of (radj_row_l)) radj_col_l)
  ** (naive_C_Rules.IntArray.full radj_row (n + 1) radj_row_l)
  ** (naive_C_Rules.IntArray.full pos n order_l)
  ** (naive_C_Rules.IntArray.full vis1 n vis1_m)
  have hw:=csr_wf1_fin_replace root root PreH17
  have hs:Znth root (replace_Znth root root sid_m) 0=root :=
    Znth_replace_Znth_Same 0 sid_m root root (by have := PreH17.2.2.2.1; omega)
  refine Automation.exp_right_rule (CRules := SacContext.rules) (replace_Znth root root sid_m) ?_
  entailer!

theorem proof_of_kosaraju_entail_wit_15_1 : SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_goal.kosaraju_entail_wit_15_1 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_goal.kosaraju_entail_wit_15_1
  left
  intro g fadj_col_l fadj_row_l n fadj_col fadj_row sid fin_m order_l vis1_m vis2_m sid_m timer_m radj_col_l radj_row_l sid_m1 vis2_m_ sid_m_ root m k vis2 fin radj_col radj_row pos vis1 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20
  change (naive_C_Rules.IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (naive_C_Rules.IntArray.full fadj_row (n + 1) fadj_row_l)
  ** (naive_C_Rules.IntArray.full vis2 n vis2_m_)
  ** (naive_C_Rules.IntArray.full sid n sid_m_)
  ** (naive_C_Rules.IntArray.full fin n fin_m)
  ** (naive_C_Rules.IntArray.full radj_col (m_of (radj_row_l)) radj_col_l)
  ** (naive_C_Rules.IntArray.full radj_row (n + 1) radj_row_l)
  ** (naive_C_Rules.IntArray.full pos n order_l)
  ** (naive_C_Rules.IntArray.full vis1 n vis1_m)
|--
  EX fin_m_2 : (List Int), EX order_l_2 : (List Int), EX vis1_m_2 : (List Int), EX vis2_m_2 : (List Int), EX sid_m_2 : (List Int), EX radj_col_l_2 : (List Int), EX radj_row_l_2 : (List Int),
  “ (m = (m_of (fadj_row_l))) ” &&
  “ (m = (m_of (radj_row_l_2))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2147483646) ” &&
  “ ((0 : Int) <= (k + 1)) ” &&
  “ ((k + 1) <= n) ” &&
  “ (phase2_sequence_residual_refinement g fin_m_2 order_l_2 vis1_m_2 vis2_m_2 sid_m_2 timer_m n (k + 1)) ” &&
  “ (csr2_faithful g fadj_col_l fadj_row_l) ” &&
  “ (AdjGraphValid g) ” &&
  “ ((adj_verts (g)) = n) ” &&
  “ (csr_wf2_core g fadj_col_l fadj_row_l) ” &&
  “ ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int)) ” &&
  “ (csr_wf2 g fadj_col_l fadj_row_l vis2_m_2 sid_m_2) ” &&
  “ (((k + 1) = n) -> forall (u : Int), ((((0 : Int) <= u) ∧ (u < n)) -> forall (v : Int), ((((0 : Int) <= v) ∧ (v < n)) -> (((((@Znth Int) (u) (sid_m_2) ((0 : Int))) = ((@Znth Int) (v) (sid_m_2) ((0 : Int)))) -> (mutually_reachable g u v)) ∧ ((mutually_reachable g u v) -> (((@Znth Int) (u) (sid_m_2) ((0 : Int))) = ((@Znth Int) (v) (sid_m_2) ((0 : Int))))))))) ”
  &&  (naive_C_Rules.IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (naive_C_Rules.IntArray.full fadj_row (n + 1) fadj_row_l)
  ** (naive_C_Rules.IntArray.full sid n sid_m_2)
  ** (naive_C_Rules.IntArray.full vis2 n vis2_m_2)
  ** (naive_C_Rules.IntArray.full fin n fin_m_2)
  ** (naive_C_Rules.IntArray.full radj_col (m_of (radj_row_l_2)) radj_col_l_2)
  ** (naive_C_Rules.IntArray.full radj_row (n + 1) radj_row_l_2)
  ** (naive_C_Rules.IntArray.full pos n order_l_2)
  ** (naive_C_Rules.IntArray.full vis1 n vis1_m_2)
  have hparts:=PreH20
  rcases hparts with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hfinal⟩
  refine Automation.exp_right_rule (CRules := SacContext.rules) (fin_m) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (order_l) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (vis1_m) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (vis2_m_) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (sid_m_) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (radj_col_l) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (radj_row_l) ?_
  entailer!

theorem proof_of_kosaraju_entail_wit_15_2 : SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_goal.kosaraju_entail_wit_15_2 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_goal.kosaraju_entail_wit_15_2
  left
  intro g fadj_col_l fadj_row_l n fadj_col fadj_row sid fin_m order_l vis1_m vis2_m sid_m timer_m radj_col_l radj_row_l m k root vis2 fin radj_col radj_row pos vis1 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17
  change (naive_C_Rules.IntArray.full vis2 n vis2_m)
  ** (naive_C_Rules.IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (naive_C_Rules.IntArray.full fadj_row (n + 1) fadj_row_l)
  ** (naive_C_Rules.IntArray.full sid n sid_m)
  ** (naive_C_Rules.IntArray.full fin n fin_m)
  ** (naive_C_Rules.IntArray.full radj_col (m_of (radj_row_l)) radj_col_l)
  ** (naive_C_Rules.IntArray.full radj_row (n + 1) radj_row_l)
  ** (naive_C_Rules.IntArray.full pos n order_l)
  ** (naive_C_Rules.IntArray.full vis1 n vis1_m)
|--
  EX fin_m_2 : (List Int), EX order_l_2 : (List Int), EX vis1_m_2 : (List Int), EX vis2_m_2 : (List Int), EX sid_m_2 : (List Int), EX radj_col_l_2 : (List Int), EX radj_row_l_2 : (List Int),
  “ (m = (m_of (fadj_row_l))) ” &&
  “ (m = (m_of (radj_row_l_2))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2147483646) ” &&
  “ ((0 : Int) <= (k + 1)) ” &&
  “ ((k + 1) <= n) ” &&
  “ (phase2_sequence_residual_refinement g fin_m_2 order_l_2 vis1_m_2 vis2_m_2 sid_m_2 timer_m n (k + 1)) ” &&
  “ (csr2_faithful g fadj_col_l fadj_row_l) ” &&
  “ (AdjGraphValid g) ” &&
  “ ((adj_verts (g)) = n) ” &&
  “ (csr_wf2_core g fadj_col_l fadj_row_l) ” &&
  “ ((csr_lo ((0 : Int)) (fadj_row_l)) = (0 : Int)) ” &&
  “ (csr_wf2 g fadj_col_l fadj_row_l vis2_m_2 sid_m_2) ” &&
  “ (((k + 1) = n) -> forall (u : Int), ((((0 : Int) <= u) ∧ (u < n)) -> forall (v : Int), ((((0 : Int) <= v) ∧ (v < n)) -> (((((@Znth Int) (u) (sid_m_2) ((0 : Int))) = ((@Znth Int) (v) (sid_m_2) ((0 : Int)))) -> (mutually_reachable g u v)) ∧ ((mutually_reachable g u v) -> (((@Znth Int) (u) (sid_m_2) ((0 : Int))) = ((@Znth Int) (v) (sid_m_2) ((0 : Int))))))))) ”
  &&  (naive_C_Rules.IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (naive_C_Rules.IntArray.full fadj_row (n + 1) fadj_row_l)
  ** (naive_C_Rules.IntArray.full sid n sid_m_2)
  ** (naive_C_Rules.IntArray.full vis2 n vis2_m_2)
  ** (naive_C_Rules.IntArray.full fin n fin_m_2)
  ** (naive_C_Rules.IntArray.full radj_col (m_of (radj_row_l_2)) radj_col_l_2)
  ** (naive_C_Rules.IntArray.full radj_row (n + 1) radj_row_l_2)
  ** (naive_C_Rules.IntArray.full pos n order_l_2)
  ** (naive_C_Rules.IntArray.full vis1 n vis1_m_2)
  have hr:=phase2_sequence_residual_step_from_marked PreH11 PreH10 ⟨PreH8,PreH9⟩ PreH1 ⟨PreH6,PreH7⟩
  have hparts:=hr
  rcases hparts with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hfinal⟩
  refine Automation.exp_right_rule (CRules := SacContext.rules) (fin_m) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (order_l) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (vis1_m) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (vis2_m) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (sid_m) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (radj_col_l) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (radj_row_l) ?_
  entailer!

theorem proof_of_kosaraju_entail_wit_16 : SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_goal.kosaraju_entail_wit_16 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_goal.kosaraju_entail_wit_16
  left
  intro g fadj_col_l fadj_row_l n fadj_col fadj_row sid fin_m order_l vis1_m vis2_m sid_m timer_m radj_col_l radj_row_l m k vis2 fin radj_col radj_row pos vis1 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15
  change (naive_C_Rules.IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (naive_C_Rules.IntArray.full fadj_row (n + 1) fadj_row_l)
  ** (naive_C_Rules.IntArray.full sid n sid_m)
  ** (naive_C_Rules.IntArray.full vis2 n vis2_m)
  ** (naive_C_Rules.IntArray.full fin n fin_m)
  ** (naive_C_Rules.IntArray.full radj_col (m_of (radj_row_l)) radj_col_l)
  ** (naive_C_Rules.IntArray.full radj_row (n + 1) radj_row_l)
  ** (naive_C_Rules.IntArray.full pos n order_l)
  ** (naive_C_Rules.IntArray.full vis1 n vis1_m)
|--
  EX sid_m_2 : (List Int), EX vis2_m_2 : (List Int), EX fin_m_2 : (List Int), EX order_l_2 : (List Int), EX vis1_m_2 : (List Int), EX radj_col_l_2 : (List Int), EX radj_row_l_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 2147483646) ” &&
  “ (m = (m_of (fadj_row_l))) ” &&
  “ (m = (m_of (radj_row_l_2))) ” &&
  “ forall (u : Int), ((((0 : Int) <= u) ∧ (u < n)) -> forall (v : Int), ((((0 : Int) <= v) ∧ (v < n)) -> (((((@Znth Int) (u) (sid_m_2) ((0 : Int))) = ((@Znth Int) (v) (sid_m_2) ((0 : Int)))) -> (mutually_reachable g u v)) ∧ ((mutually_reachable g u v) -> (((@Znth Int) (u) (sid_m_2) ((0 : Int))) = ((@Znth Int) (v) (sid_m_2) ((0 : Int)))))))) ”
  &&  (naive_C_Rules.IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (naive_C_Rules.IntArray.full fadj_row (n + 1) fadj_row_l)
  ** (naive_C_Rules.IntArray.full sid n sid_m_2)
  ** (naive_C_Rules.IntArray.full radj_col m radj_col_l_2)
  ** (naive_C_Rules.IntArray.full radj_row (n + 1) radj_row_l_2)
  ** (naive_C_Rules.IntArray.full pos n order_l_2)
  ** (naive_C_Rules.IntArray.full vis1 n vis1_m_2)
  ** (naive_C_Rules.IntArray.full fin n fin_m_2)
  ** (naive_C_Rules.IntArray.full vis2 n vis2_m_2)
  have hfinal:=PreH15 (by omega)
  refine Automation.exp_right_rule (CRules := SacContext.rules) (sid_m) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (vis2_m) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (fin_m) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (order_l) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (vis1_m) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (radj_col_l) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (radj_row_l) ?_
  entailer!
  rw [PreH3]
  entailer!

theorem proof_of_kosaraju_partial_solve_wit_2_pure : SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_goal.kosaraju_partial_solve_wit_2_pure := by
  unfold SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_goal.kosaraju_partial_solve_wit_2_pure
  left
  intro g fadj_col_l fadj_row_l sid_l n fadj_col fadj_row sid PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8
  change ((( &( "radj_col" ) )) # Ptr |->_)
  ** (naive_C_Rules.IntArray.full fadj_row (n + 1) fadj_row_l)
  ** ((( &( "m" ) )) # Int |-> ((Znth n fadj_row_l (0 : Int))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "fadj_col" ) )) # Ptr |-> (fadj_col))
  ** ((( &( "fadj_row" ) )) # Ptr |-> (fadj_row))
  ** ((( &( "sid" ) )) # Ptr |-> (sid))
  ** (naive_C_Rules.IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (naive_C_Rules.IntArray.full sid n sid_l)
|--
  “ ((Znth n fadj_row_l (0 : Int)) > (0 : Int)) ”
  have he:Znth n fadj_row_l 0=m_of fadj_row_l := by
    unfold m_of; rw [PreH5.2.1,PreH7,show n+1-1=n by omega]
  entailer!


theorem proof_of_kosaraju_partial_solve_wit_10_pure : SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_goal.kosaraju_partial_solve_wit_10_pure := by
  unfold SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_goal.kosaraju_partial_solve_wit_10_pure
  left
  intro g fadj_col_l fadj_row_l sid_l n fadj_col fadj_row sid radj_col_l0 radj_row_l0 pos_l0 fin_l0 vis1_zero vis2_zero m timer radj_col radj_row pos vis1 fin vis2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14
  change ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "fadj_col" ) )) # Ptr |-> (fadj_col))
  ** ((( &( "fadj_row" ) )) # Ptr |-> (fadj_row))
  ** ((( &( "sid" ) )) # Ptr |-> (sid))
  ** ((( &( "timer" ) )) # Int |-> (timer))
  ** (naive_C_Rules.IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (naive_C_Rules.IntArray.full fadj_row (n + 1) fadj_row_l)
  ** (naive_C_Rules.IntArray.full sid n sid_l)
  ** ((( &( "radj_col" ) )) # Ptr |-> (radj_col))
  ** (naive_C_Rules.IntArray.full radj_col (m_of (fadj_row_l)) radj_col_l0)
  ** ((( &( "radj_row" ) )) # Ptr |-> (radj_row))
  ** (naive_C_Rules.IntArray.full radj_row (n + 1) radj_row_l0)
  ** ((( &( "pos" ) )) # Ptr |-> (pos))
  ** (naive_C_Rules.IntArray.full pos n pos_l0)
  ** ((( &( "vis1" ) )) # Ptr |-> (vis1))
  ** (naive_C_Rules.IntArray.full vis1 n vis1_zero)
  ** ((( &( "fin" ) )) # Ptr |-> (fin))
  ** (naive_C_Rules.IntArray.full fin n fin_l0)
  ** ((( &( "vis2" ) )) # Ptr |-> (vis2))
  ** (naive_C_Rules.IntArray.full vis2 n vis2_zero)
|--
  “ (((@Zlength Int) (pos_l0)) = n) ” &&
  “ (((@Zlength Int) (radj_row_l0)) = (n + 1)) ” &&
  “ (((@Zlength Int) (radj_col_l0)) = m) ” &&
  “ (m <= 2147483646) ” &&
  “ ((0 : Int) <= m) ”
  have hmax:=PreH13.2.2.2.2.2.2.2
  have hnonneg:0≤m_of fadj_row_l := by
    rw [PreH13.2.2.1]
    exact Zlength_nonneg fadj_col_l
  prop_apply (naive_C_Rules.IntArray.full_Zlength pos n pos_l0)
  pureIntros
  prop_apply (naive_C_Rules.IntArray.full_Zlength radj_row (n+1) radj_row_l0)
  pureIntros
  prop_apply (naive_C_Rules.IntArray.full_Zlength radj_col (m_of fadj_row_l) radj_col_l0)
  pureIntros
  entailer!


theorem proof_of_kosaraju_partial_solve_wit_12_pure : SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_goal.kosaraju_partial_solve_wit_12_pure := by
  unfold SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_goal.kosaraju_partial_solve_wit_12_pure
  left
  intro g fadj_col_l fadj_row_l sid_l n fadj_col fadj_row sid fin_l0 vis1_zero vis2_zero vis1_m fin_m radj_col_l radj_row_l pos_l m timer u radj_col radj_row pos vis1 fin vis2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23
  change ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "fadj_col" ) )) # Ptr |-> (fadj_col))
  ** ((( &( "fadj_row" ) )) # Ptr |-> (fadj_row))
  ** ((( &( "sid" ) )) # Ptr |-> (sid))
  ** ((( &( "timer" ) )) # Int |-> (timer))
  ** ((( &( "u" ) )) # Int |-> (u))
  ** (naive_C_Rules.IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
  ** (naive_C_Rules.IntArray.full fadj_row (n + 1) fadj_row_l)
  ** (naive_C_Rules.IntArray.full sid n sid_l)
  ** ((( &( "radj_col" ) )) # Ptr |-> (radj_col))
  ** (naive_C_Rules.IntArray.full radj_col (m_of (radj_row_l)) radj_col_l)
  ** ((( &( "radj_row" ) )) # Ptr |-> (radj_row))
  ** (naive_C_Rules.IntArray.full radj_row (n + 1) radj_row_l)
  ** ((( &( "pos" ) )) # Ptr |-> (pos))
  ** (naive_C_Rules.IntArray.full pos n pos_l)
  ** ((( &( "vis1" ) )) # Ptr |-> (vis1))
  ** (naive_C_Rules.IntArray.full vis1 n vis1_m)
  ** ((( &( "fin" ) )) # Ptr |-> (fin))
  ** (naive_C_Rules.IntArray.full fin n fin_m)
  ** ((( &( "vis2" ) )) # Ptr |-> (vis2))
  ** (naive_C_Rules.IntArray.full vis2 n vis2_zero)
|--
  “ (timer < n) ”
  have hlen:=PreH7.2.2.1
  have hcount:=count_nonzero_replace_zero_one (l:=vis1_m) (i:=u) ⟨PreH14,by omega⟩ PreH17
  have hb:=(count_nonzero_bounds (replace_Znth u 1 vis1_m)).2
  rw [Zlength_replace_Znth] at hb
  entailer!


theorem proof_of_transpose_low_level_spec_entail_high_level_spec : SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_goal.transpose_low_level_spec_entail_high_level_spec := by
  unfold SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_goal.transpose_low_level_spec_entail_high_level_spec
  intro g fadj_col_l fadj_row_l radj_col_l radj_row_l pos_l n m fadj_col fadj_row radj_col radj_row pos
  refine Automation.exp_right_rule (CRules := SacContext.rules) g ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) fadj_col_l ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) fadj_row_l ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) radj_col_l ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) radj_row_l ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) pos_l ?_
  entailer!
  apply Automation.apply_sepcon_adjoint_rule
  Intros rc rr ps
  pureIntros
  refine Automation.exp_right_rule (CRules := SacContext.rules) rc ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) rr ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) ps ?_
  entailer!

theorem proof_of_dfs2_low_level_spec_entail_bind_spec : SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_goal.dfs2_low_level_spec_entail_bind_spec := by
  exact SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs2_proof_manual.proof_of_dfs2_low_level_spec_entail_bind_spec

theorem proof_of_dfs2_low_level_spec_entail_phase2_spec : SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_goal.dfs2_low_level_spec_entail_phase2_spec := by
  exact SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs2_proof_manual.proof_of_dfs2_low_level_spec_entail_phase2_spec

theorem proof_of_dfs2_low_level_spec_entail_high_level_spec : SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_goal.dfs2_low_level_spec_entail_high_level_spec := by
  exact SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs2_proof_manual.proof_of_dfs2_low_level_spec_entail_high_level_spec

theorem proof_of_dfs1_low_level_spec_entail_bind_spec : SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_goal.dfs1_low_level_spec_entail_bind_spec := by
  exact SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs1_proof_manual.proof_of_dfs1_low_level_spec_entail_bind_spec

theorem proof_of_dfs1_low_level_spec_entail_high_level_spec : SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_goal.dfs1_low_level_spec_entail_high_level_spec := by
  exact SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs1_proof_manual.proof_of_dfs1_low_level_spec_entail_high_level_spec


end SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_proof_manual
