import SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs2_goal
import SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs2_proof_auto


import SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs2_array_lib
import SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs2_phase2

set_option linter.unusedVariables false
set_option maxHeartbeats 300000
set_option maxRecDepth 4000

namespace SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs2_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]

open AUXLib SumLib Kosaraju SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic MonadLib MonadLib.MonadErr
open scoped SimpleC SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩

theorem proof_of_dfs2_entail_wit_1_1 : SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs2_goal.dfs2_entail_wit_1_1 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs2_goal.dfs2_entail_wit_1_1
  left
  intro g fadj_col_l fadj_row_l vis2_l sid_l root_v X root0 n0 u0 fadj_col0 fadj_row0 vis20 sid0 root u n fadj_col fadj_row vis2 sid PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.IntArray.full fadj_row (n + 1) fadj_row_l)
  ** (naive_C_Rules.IntArray.full sid n ((@replace_Znth Int) (u) ((Znth root sid_l (0 : Int))) (sid_l)))
  ** (naive_C_Rules.IntArray.full vis2 n ((@replace_Znth Int) (u) (1) (vis2_l)))
  ** ((( &( "root" ) )) # Int |-> (root))
  ** ((( &( "u" ) )) # Int |-> (u))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "fadj_col" ) )) # Ptr |-> (fadj_col))
  ** ((( &( "fadj_row" ) )) # Ptr |-> (fadj_row))
  ** ((( &( "vis2" ) )) # Ptr |-> (vis2))
  ** ((( &( "sid" ) )) # Ptr |-> (sid))
  ** (naive_C_Rules.IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
|--
  EX vis2_m : (List Int), EX sid_m : (List Int),
  “ (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m) ” &&
  “ (csr2_faithful g fadj_col_l fadj_row_l) ” &&
  “ ((adj_verts (g)) = n0) ” &&
  “ ((@MonadLib.safeExec KSt Unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_m) (sid_m) (root_v)) (dfs_scc_from (g) (fadj_col_l) (fadj_row_l) (root0) (u0) ((Znth u fadj_row_l (0 : Int)))) X) ” &&
  “ ((Znth u fadj_row_l (0 : Int)) = (csr_lo (u0) (fadj_row_l))) ” &&
  “ ((Znth (u + 1) fadj_row_l (0 : Int)) = (csr_hi (u0) (fadj_row_l))) ” &&
  “ ((0 : Int) <= (Znth u fadj_row_l (0 : Int))) ” &&
  “ ((Znth u fadj_row_l (0 : Int)) <= (Znth u fadj_row_l (0 : Int))) ” &&
  “ ((Znth u fadj_row_l (0 : Int)) <= (Znth (u + 1) fadj_row_l (0 : Int))) ” &&
  “ ((Znth (u + 1) fadj_row_l (0 : Int)) <= (m_of (fadj_row_l))) ” &&
  “ ((0 : Int) <= u0) ” &&
  “ (u0 < n0) ” &&
  “ ((0 : Int) <= root0) ” &&
  “ (root0 < n0) ” &&
  “ (n0 <= 2147483646) ” &&
  “ (((@Znth Int) (u0) (vis2_l) ((0 : Int))) = (0 : Int)) ” &&
  “ (((@Znth Int) (u0) (vis2_m) ((0 : Int))) ≠ (0 : Int)) ” &&
  “ forall (j : Int), ((((Znth u fadj_row_l (0 : Int)) <= j) ∧ (j < (Znth u fadj_row_l (0 : Int)))) -> (((@Znth Int) (((@Znth Int) (j) (fadj_col_l) ((0 : Int)))) (vis2_m) ((0 : Int))) ≠ (0 : Int))) ” &&
  “ (((@Znth Int) (root0) (vis2_m) ((0 : Int))) ≠ (0 : Int)) ” &&
  “ forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (vis2_m) ((0 : Int))) ≠ (0 : Int)))) ” &&
  “ forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (sid_m) ((0 : Int))) = ((@Znth Int) (w) (sid_l) ((0 : Int)))))) ” &&
  “ forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_m) ((0 : Int))) ≠ (0 : Int)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) = (0 : Int)) -> (((@Znth Int) (w) (sid_m) ((0 : Int))) = ((@Znth Int) (root0) (sid_l) ((0 : Int))))))) ”
  &&  ((( &( "n" ) )) # Int |-> (n0))
  ** ((( &( "u" ) )) # Int |-> (u0))
  ** ((( &( "root" ) )) # Int |-> (root0))
  ** ((( &( "fadj_col" ) )) # Ptr |-> (fadj_col0))
  ** ((( &( "fadj_row" ) )) # Ptr |-> (fadj_row0))
  ** ((( &( "vis2" ) )) # Ptr |-> (vis20))
  ** ((( &( "sid" ) )) # Ptr |-> (sid0))
  ** (naive_C_Rules.IntArray.full fadj_col0 (m_of (fadj_row_l)) fadj_col_l)
  ** (naive_C_Rules.IntArray.full fadj_row0 (n0 + 1) fadj_row_l)
  ** (naive_C_Rules.IntArray.full vis20 n0 vis2_m)
  ** (naive_C_Rules.IntArray.full sid0 n0 sid_m)
  have hu : adj_vvalid g u := ⟨PreH5,by omega⟩
  have hr : adj_vvalid g root := ⟨PreH7,by omega⟩
  have hsafe := dfs2_entry_close PreH1 PreH2 hu hr PreH4
  have hnew := csr_wf2_replace u 1 (Znth root sid_l 0) PreH1
  have hlo := PreH1.2.2.2.2.2.1 u hu
  have hhi := PreH1.2.2.2.2.2.2.1 u hu
  have hord := PreH1.2.2.2.2.2.2.2.2.1 u hu
  rcases mark_entry (PreH1.2.2.1.trans PreH3) (PreH1.2.2.2.1.trans PreH3)
    ⟨PreH5,PreH6⟩ ⟨PreH7,PreH8⟩ PreH11 (Or.inl PreH18) with ⟨hm,hrm,hmono,hold,hfresh⟩
  have hempty : ∀j,csr_lo u fadj_row_l≤j ∧ j<csr_lo u fadj_row_l →
      Znth (Znth j fadj_col_l 0) (replace_Znth u 1 vis2_l) 0≠0 := by intro j hj; omega
  subst root0 n0 u0 fadj_col0 fadj_row0 vis20 sid0
  refine Automation.exp_right_rule (CRules := SacContext.rules) (replace_Znth u 1 vis2_l) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (replace_Znth u (Znth root sid_l 0) sid_l) ?_
  entailer!


theorem proof_of_dfs2_entail_wit_1_2 : SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs2_goal.dfs2_entail_wit_1_2 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs2_goal.dfs2_entail_wit_1_2
  left
  intro g fadj_col_l fadj_row_l vis2_l sid_l root_v X root0 n0 u0 fadj_col0 fadj_row0 vis20 sid0 root u n fadj_col fadj_row vis2 sid PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.IntArray.full fadj_row (n + 1) fadj_row_l)
  ** (naive_C_Rules.IntArray.full sid n ((@replace_Znth Int) (u) ((Znth root sid_l (0 : Int))) (sid_l)))
  ** (naive_C_Rules.IntArray.full vis2 n ((@replace_Znth Int) (u) (1) (vis2_l)))
  ** ((( &( "root" ) )) # Int |-> (root))
  ** ((( &( "u" ) )) # Int |-> (u))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "fadj_col" ) )) # Ptr |-> (fadj_col))
  ** ((( &( "fadj_row" ) )) # Ptr |-> (fadj_row))
  ** ((( &( "vis2" ) )) # Ptr |-> (vis2))
  ** ((( &( "sid" ) )) # Ptr |-> (sid))
  ** (naive_C_Rules.IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l)
|--
  EX vis2_m : (List Int), EX sid_m : (List Int),
  “ (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m) ” &&
  “ (csr2_faithful g fadj_col_l fadj_row_l) ” &&
  “ ((adj_verts (g)) = n0) ” &&
  “ ((@MonadLib.safeExec KSt Unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_m) (sid_m) (root_v)) (dfs_scc_from (g) (fadj_col_l) (fadj_row_l) (root0) (u0) ((Znth u fadj_row_l (0 : Int)))) X) ” &&
  “ ((Znth u fadj_row_l (0 : Int)) = (csr_lo (u0) (fadj_row_l))) ” &&
  “ ((Znth (u + 1) fadj_row_l (0 : Int)) = (csr_hi (u0) (fadj_row_l))) ” &&
  “ ((0 : Int) <= (Znth u fadj_row_l (0 : Int))) ” &&
  “ ((Znth u fadj_row_l (0 : Int)) <= (Znth u fadj_row_l (0 : Int))) ” &&
  “ ((Znth u fadj_row_l (0 : Int)) <= (Znth (u + 1) fadj_row_l (0 : Int))) ” &&
  “ ((Znth (u + 1) fadj_row_l (0 : Int)) <= (m_of (fadj_row_l))) ” &&
  “ ((0 : Int) <= u0) ” &&
  “ (u0 < n0) ” &&
  “ ((0 : Int) <= root0) ” &&
  “ (root0 < n0) ” &&
  “ (n0 <= 2147483646) ” &&
  “ (((@Znth Int) (u0) (vis2_l) ((0 : Int))) = (0 : Int)) ” &&
  “ (((@Znth Int) (u0) (vis2_m) ((0 : Int))) ≠ (0 : Int)) ” &&
  “ forall (j : Int), ((((Znth u fadj_row_l (0 : Int)) <= j) ∧ (j < (Znth u fadj_row_l (0 : Int)))) -> (((@Znth Int) (((@Znth Int) (j) (fadj_col_l) ((0 : Int)))) (vis2_m) ((0 : Int))) ≠ (0 : Int))) ” &&
  “ (((@Znth Int) (root0) (vis2_m) ((0 : Int))) ≠ (0 : Int)) ” &&
  “ forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (vis2_m) ((0 : Int))) ≠ (0 : Int)))) ” &&
  “ forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (sid_m) ((0 : Int))) = ((@Znth Int) (w) (sid_l) ((0 : Int)))))) ” &&
  “ forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_m) ((0 : Int))) ≠ (0 : Int)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) = (0 : Int)) -> (((@Znth Int) (w) (sid_m) ((0 : Int))) = ((@Znth Int) (root0) (sid_l) ((0 : Int))))))) ”
  &&  ((( &( "n" ) )) # Int |-> (n0))
  ** ((( &( "u" ) )) # Int |-> (u0))
  ** ((( &( "root" ) )) # Int |-> (root0))
  ** ((( &( "fadj_col" ) )) # Ptr |-> (fadj_col0))
  ** ((( &( "fadj_row" ) )) # Ptr |-> (fadj_row0))
  ** ((( &( "vis2" ) )) # Ptr |-> (vis20))
  ** ((( &( "sid" ) )) # Ptr |-> (sid0))
  ** (naive_C_Rules.IntArray.full fadj_col0 (m_of (fadj_row_l)) fadj_col_l)
  ** (naive_C_Rules.IntArray.full fadj_row0 (n0 + 1) fadj_row_l)
  ** (naive_C_Rules.IntArray.full vis20 n0 vis2_m)
  ** (naive_C_Rules.IntArray.full sid0 n0 sid_m)
  have hu : adj_vvalid g u := ⟨PreH5,by omega⟩
  have hr : adj_vvalid g root := ⟨PreH7,by omega⟩
  have hsafe := dfs2_entry_close PreH1 PreH2 hu hr PreH4
  have hnew := csr_wf2_replace u 1 (Znth root sid_l 0) PreH1
  have hlo := PreH1.2.2.2.2.2.1 u hu
  have hhi := PreH1.2.2.2.2.2.2.1 u hu
  have hord := PreH1.2.2.2.2.2.2.2.2.1 u hu
  rcases mark_entry (PreH1.2.2.1.trans PreH3) (PreH1.2.2.2.1.trans PreH3)
    ⟨PreH5,PreH6⟩ ⟨PreH7,PreH8⟩ PreH11 (Or.inr PreH18) with ⟨hm,hrm,hmono,hold,hfresh⟩
  have hempty : ∀j,csr_lo u fadj_row_l≤j ∧ j<csr_lo u fadj_row_l →
      Znth (Znth j fadj_col_l 0) (replace_Znth u 1 vis2_l) 0≠0 := by intro j hj; omega
  subst root0 n0 u0 fadj_col0 fadj_row0 vis20 sid0
  refine Automation.exp_right_rule (CRules := SacContext.rules) (replace_Znth u 1 vis2_l) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (replace_Znth u (Znth root sid_l 0) sid_l) ?_
  entailer!


theorem proof_of_dfs2_entail_wit_2 : SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs2_goal.dfs2_entail_wit_2 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs2_goal.dfs2_entail_wit_2
  left
  intro g fadj_col_l fadj_row_l vis2_l sid_l root_v X root0 n0 u0 fadj_col0 fadj_row0 vis20 sid0 vis2_m sid_m i lo hi PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23
  change (naive_C_Rules.IntArray.full fadj_col0 (m_of (fadj_row_l)) fadj_col_l)
  ** (naive_C_Rules.IntArray.full fadj_row0 (n0 + 1) fadj_row_l)
  ** (naive_C_Rules.IntArray.full vis20 n0 vis2_m)
  ** (naive_C_Rules.IntArray.full sid0 n0 sid_m)
|--
  “ (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m) ” &&
  “ (csr2_faithful g fadj_col_l fadj_row_l) ” &&
  “ ((adj_verts (g)) = n0) ” &&
  “ ((@MonadLib.safeExec KSt Unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_m) (sid_m) (root_v)) (dfs_scc_from (g) (fadj_col_l) (fadj_row_l) (root0) (u0) (i)) X) ” &&
  “ (lo = (csr_lo (u0) (fadj_row_l))) ” &&
  “ (hi = (csr_hi (u0) (fadj_row_l))) ” &&
  “ ((0 : Int) <= lo) ” &&
  “ (lo <= i) ” &&
  “ (i < hi) ” &&
  “ (hi <= (m_of (fadj_row_l))) ” &&
  “ ((0 : Int) <= u0) ” &&
  “ (u0 < n0) ” &&
  “ ((0 : Int) <= root0) ” &&
  “ (root0 < n0) ” &&
  “ (n0 <= 2147483646) ” &&
  “ (((@Znth Int) (u0) (vis2_l) ((0 : Int))) = (0 : Int)) ” &&
  “ (((@Znth Int) (u0) (vis2_m) ((0 : Int))) ≠ (0 : Int)) ” &&
  “ forall (j : Int), (((lo <= j) ∧ (j < i)) -> (((@Znth Int) (((@Znth Int) (j) (fadj_col_l) ((0 : Int)))) (vis2_m) ((0 : Int))) ≠ (0 : Int))) ” &&
  “ (((@Znth Int) (root0) (vis2_m) ((0 : Int))) ≠ (0 : Int)) ” &&
  “ forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (vis2_m) ((0 : Int))) ≠ (0 : Int)))) ” &&
  “ forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (sid_m) ((0 : Int))) = ((@Znth Int) (w) (sid_l) ((0 : Int)))))) ” &&
  “ forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_m) ((0 : Int))) ≠ (0 : Int)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) = (0 : Int)) -> (((@Znth Int) (w) (sid_m) ((0 : Int))) = ((@Znth Int) (root0) (sid_l) ((0 : Int))))))) ” &&
  “ ((0 : Int) <= (Znth i fadj_col_l (0 : Int))) ” &&
  “ ((Znth i fadj_col_l (0 : Int)) < n0) ” &&
  “ ((Znth i fadj_col_l (0 : Int)) = ((@Znth Int) (i) (fadj_col_l) ((0 : Int)))) ”
  &&  (naive_C_Rules.IntArray.full fadj_col0 (m_of (fadj_row_l)) fadj_col_l)
  ** (naive_C_Rules.IntArray.full fadj_row0 (n0 + 1) fadj_row_l)
  ** (naive_C_Rules.IntArray.full vis20 n0 vis2_m)
  ** (naive_C_Rules.IntArray.full sid0 n0 sid_m)
  have hv := PreH2.2.2.2.2.2.2.2.1 i ⟨by omega,by omega⟩
  change 0≤Znth i fadj_col_l 0 ∧ Znth i fadj_col_l 0<g.adj_verts at hv
  entailer!

theorem proof_of_dfs2_entail_wit_3_1 : SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs2_goal.dfs2_entail_wit_3_1 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs2_goal.dfs2_entail_wit_3_1
  left
  intro g fadj_col_l fadj_row_l vis2_l sid_l root_v X root0 n0 u0 fadj_col0 fadj_row0 vis20 sid0 vis2_m sid_m i lo hi v vis2_l_ sid_l_ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32
  change (naive_C_Rules.IntArray.full fadj_col0 (m_of (fadj_row_l)) fadj_col_l)
  ** (naive_C_Rules.IntArray.full fadj_row0 (n0 + 1) fadj_row_l)
  ** (naive_C_Rules.IntArray.full vis20 n0 vis2_l_)
  ** (naive_C_Rules.IntArray.full sid0 n0 sid_l_)
|--
  EX vis2_m_2 : (List Int), EX sid_m_2 : (List Int),
  “ (csr_wf2 g fadj_col_l fadj_row_l vis2_m_2 sid_m_2) ” &&
  “ (csr2_faithful g fadj_col_l fadj_row_l) ” &&
  “ ((adj_verts (g)) = n0) ” &&
  “ ((@MonadLib.safeExec KSt Unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_m_2) (sid_m_2) (root_v)) (dfs_scc_from (g) (fadj_col_l) (fadj_row_l) (root0) (u0) ((i + 1))) X) ” &&
  “ (lo = (csr_lo (u0) (fadj_row_l))) ” &&
  “ (hi = (csr_hi (u0) (fadj_row_l))) ” &&
  “ ((0 : Int) <= lo) ” &&
  “ (lo <= (i + 1)) ” &&
  “ ((i + 1) <= hi) ” &&
  “ (hi <= (m_of (fadj_row_l))) ” &&
  “ ((0 : Int) <= u0) ” &&
  “ (u0 < n0) ” &&
  “ ((0 : Int) <= root0) ” &&
  “ (root0 < n0) ” &&
  “ (n0 <= 2147483646) ” &&
  “ (((@Znth Int) (u0) (vis2_l) ((0 : Int))) = (0 : Int)) ” &&
  “ (((@Znth Int) (u0) (vis2_m_2) ((0 : Int))) ≠ (0 : Int)) ” &&
  “ forall (j : Int), (((lo <= j) ∧ (j < (i + 1))) -> (((@Znth Int) (((@Znth Int) (j) (fadj_col_l) ((0 : Int)))) (vis2_m_2) ((0 : Int))) ≠ (0 : Int))) ” &&
  “ (((@Znth Int) (root0) (vis2_m_2) ((0 : Int))) ≠ (0 : Int)) ” &&
  “ forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (vis2_m_2) ((0 : Int))) ≠ (0 : Int)))) ” &&
  “ forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (sid_m_2) ((0 : Int))) = ((@Znth Int) (w) (sid_l) ((0 : Int)))))) ” &&
  “ forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_m_2) ((0 : Int))) ≠ (0 : Int)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) = (0 : Int)) -> (((@Znth Int) (w) (sid_m_2) ((0 : Int))) = ((@Znth Int) (root0) (sid_l) ((0 : Int))))))) ”
  &&  (naive_C_Rules.IntArray.full fadj_col0 (m_of (fadj_row_l)) fadj_col_l)
  ** (naive_C_Rules.IntArray.full fadj_row0 (n0 + 1) fadj_row_l)
  ** (naive_C_Rules.IntArray.full vis20 n0 vis2_m_2)
  ** (naive_C_Rules.IntArray.full sid0 n0 sid_m_2)
  subst v
  have hu := PreH5 u0 ⟨PreH18,PreH19⟩ PreH24
  have hr := PreH5 root0 ⟨PreH20,PreH21⟩ PreH26
  have hmono : ∀w,0≤w ∧ w<n0 → Znth w vis2_l 0≠0 → Znth w vis2_l_ 0≠0 := by
    intro w hw hm; exact PreH5 w hw (PreH27 w hw hm)
  have hlabel : ∀w,0≤w ∧ w<n0 → Znth w vis2_l 0≠0 → Znth w sid_l_ 0=Znth w sid_l 0 := by
    intro w hw hm; exact (PreH6 w hw (PreH27 w hw hm)).trans (PreH28 w hw hm)
  have hrootlabel : Znth root0 sid_m 0=Znth root0 sid_l 0 := by
    by_cases hz:Znth root0 vis2_l 0=0
    · exact PreH29 root0 ⟨PreH20,PreH21⟩ PreH26 hz
    · exact PreH28 root0 ⟨PreH20,PreH21⟩ hz
  have hnew : ∀w,0≤w ∧ w<n0 → Znth w vis2_l_ 0≠0 → Znth w vis2_l 0=0 →
      Znth w sid_l_ 0=Znth root0 sid_l 0 := by
    intro w hw hm hz
    by_cases hmid:Znth w vis2_m 0=0
    · exact (PreH7 w hw hm hmid).trans hrootlabel
    · exact (PreH6 w hw hmid).trans (PreH29 w hw hmid hz)
  have hprefix : ∀j,lo≤j ∧ j<i+1 → Znth (Znth j fadj_col_l 0) vis2_l_ 0≠0 := by
    intro j hj
    by_cases he:j=i
    · subst j; exact PreH4
    · have hv := PreH9.2.2.2.2.2.2.2.1 j ⟨by omega,by omega⟩
      change 0≤Znth j fadj_col_l 0 ∧ Znth j fadj_col_l 0<g.adj_verts at hv
      exact PreH5 _ ⟨hv.1,by omega⟩ (PreH25 j ⟨hj.1,by omega⟩)
  refine Automation.exp_right_rule (CRules := SacContext.rules) vis2_l_ ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) sid_l_ ?_
  entailer!

theorem proof_of_dfs2_entail_wit_3_2 : SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs2_goal.dfs2_entail_wit_3_2 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs2_goal.dfs2_entail_wit_3_2
  left
  intro g fadj_col_l fadj_row_l vis2_l sid_l root_v X root0 n0 u0 fadj_col0 fadj_row0 vis20 sid0 vis2_m sid_m i lo hi v PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26
  change (naive_C_Rules.IntArray.full vis20 n0 vis2_m)
  ** (naive_C_Rules.IntArray.full fadj_col0 (m_of (fadj_row_l)) fadj_col_l)
  ** (naive_C_Rules.IntArray.full fadj_row0 (n0 + 1) fadj_row_l)
  ** (naive_C_Rules.IntArray.full sid0 n0 sid_m)
|--
  EX vis2_m_2 : (List Int), EX sid_m_2 : (List Int),
  “ (csr_wf2 g fadj_col_l fadj_row_l vis2_m_2 sid_m_2) ” &&
  “ (csr2_faithful g fadj_col_l fadj_row_l) ” &&
  “ ((adj_verts (g)) = n0) ” &&
  “ ((@MonadLib.safeExec KSt Unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_m_2) (sid_m_2) (root_v)) (dfs_scc_from (g) (fadj_col_l) (fadj_row_l) (root0) (u0) ((i + 1))) X) ” &&
  “ (lo = (csr_lo (u0) (fadj_row_l))) ” &&
  “ (hi = (csr_hi (u0) (fadj_row_l))) ” &&
  “ ((0 : Int) <= lo) ” &&
  “ (lo <= (i + 1)) ” &&
  “ ((i + 1) <= hi) ” &&
  “ (hi <= (m_of (fadj_row_l))) ” &&
  “ ((0 : Int) <= u0) ” &&
  “ (u0 < n0) ” &&
  “ ((0 : Int) <= root0) ” &&
  “ (root0 < n0) ” &&
  “ (n0 <= 2147483646) ” &&
  “ (((@Znth Int) (u0) (vis2_l) ((0 : Int))) = (0 : Int)) ” &&
  “ (((@Znth Int) (u0) (vis2_m_2) ((0 : Int))) ≠ (0 : Int)) ” &&
  “ forall (j : Int), (((lo <= j) ∧ (j < (i + 1))) -> (((@Znth Int) (((@Znth Int) (j) (fadj_col_l) ((0 : Int)))) (vis2_m_2) ((0 : Int))) ≠ (0 : Int))) ” &&
  “ (((@Znth Int) (root0) (vis2_m_2) ((0 : Int))) ≠ (0 : Int)) ” &&
  “ forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (vis2_m_2) ((0 : Int))) ≠ (0 : Int)))) ” &&
  “ forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (sid_m_2) ((0 : Int))) = ((@Znth Int) (w) (sid_l) ((0 : Int)))))) ” &&
  “ forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_m_2) ((0 : Int))) ≠ (0 : Int)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) = (0 : Int)) -> (((@Znth Int) (w) (sid_m_2) ((0 : Int))) = ((@Znth Int) (root0) (sid_l) ((0 : Int))))))) ”
  &&  (naive_C_Rules.IntArray.full fadj_col0 (m_of (fadj_row_l)) fadj_col_l)
  ** (naive_C_Rules.IntArray.full fadj_row0 (n0 + 1) fadj_row_l)
  ** (naive_C_Rules.IntArray.full vis20 n0 vis2_m_2)
  ** (naive_C_Rules.IntArray.full sid0 n0 sid_m_2)
  subst v
  have hv : adj_vvalid g (Znth i fadj_col_l 0) := ⟨PreH24,by omega⟩
  have hs := dfs2_cursor_visited hv (by omega) PreH1 PreH5
  have hprefix : ∀j,lo≤j ∧ j<i+1 → Znth (Znth j fadj_col_l 0) vis2_m 0≠0 := by
    intro j hj
    by_cases he:j=i
    · subst j; exact PreH1
    · exact PreH19 j ⟨hj.1,by omega⟩
  refine Automation.exp_right_rule (CRules := SacContext.rules) vis2_m ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) sid_m ?_
  entailer!

theorem proof_of_dfs2_return_wit_1 : SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs2_goal.dfs2_return_wit_1 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs2_goal.dfs2_return_wit_1
  left
  intro g fadj_col_l fadj_row_l vis2_l sid_l root_v X root0 n0 u0 fadj_col0 fadj_row0 vis20 sid0 vis2_m sid_m i lo hi PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23
  change (naive_C_Rules.IntArray.full fadj_col0 (m_of (fadj_row_l)) fadj_col_l)
  ** (naive_C_Rules.IntArray.full fadj_row0 (n0 + 1) fadj_row_l)
  ** (naive_C_Rules.IntArray.full vis20 n0 vis2_m)
  ** (naive_C_Rules.IntArray.full sid0 n0 sid_m)
|--
  EX vis2_l_ : (List Int), EX sid_l_ : (List Int),
  “ (csr_wf2 g fadj_col_l fadj_row_l vis2_l_ sid_l_) ” &&
  “ ((adj_verts (g)) = n0) ” &&
  “ ((@MonadLib.safeExec KSt Unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l_) (sid_l_) (root_v)) ((@MonadLib.ret ( MonadLib.MonadErr.M  KSt) _ Unit) ( Unit.unit )) X) ” &&
  “ (((@Znth Int) (u0) (vis2_l_) ((0 : Int))) ≠ (0 : Int)) ” &&
  “ forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (vis2_l_) ((0 : Int))) ≠ (0 : Int)))) ” &&
  “ forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) ≠ (0 : Int)) -> (((@Znth Int) (w) (sid_l_) ((0 : Int))) = ((@Znth Int) (w) (sid_l) ((0 : Int)))))) ” &&
  “ forall (w : Int), ((((0 : Int) <= w) ∧ (w < n0)) -> ((((@Znth Int) (w) (vis2_l_) ((0 : Int))) ≠ (0 : Int)) -> ((((@Znth Int) (w) (vis2_l) ((0 : Int))) = (0 : Int)) -> (((@Znth Int) (w) (sid_l_) ((0 : Int))) = ((@Znth Int) (root0) (sid_l) ((0 : Int))))))) ”
  &&  (naive_C_Rules.IntArray.full fadj_col0 (m_of (fadj_row_l)) fadj_col_l)
  ** (naive_C_Rules.IntArray.full fadj_row0 (n0 + 1) fadj_row_l)
  ** (naive_C_Rules.IntArray.full vis20 n0 vis2_l_)
  ** (naive_C_Rules.IntArray.full sid0 n0 sid_l_)
  rw [dfs_scc_from_exit g fadj_col_l fadj_row_l root0 u0 i (by omega)] at PreH5
  refine Automation.exp_right_rule (CRules := SacContext.rules) vis2_m ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) sid_m ?_
  entailer!

theorem proof_of_dfs2_partial_solve_wit_13_pure : SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs2_goal.dfs2_partial_solve_wit_13_pure := by
  unfold SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs2_goal.dfs2_partial_solve_wit_13_pure
  left
  intro g fadj_col_l fadj_row_l vis2_l sid_l root_v X root0 n0 u0 fadj_col0 fadj_row0 vis20 sid0 vis2_m sid_m i lo hi v PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.IntArray.full vis20 n0 vis2_m)
  ** ((( &( "n" ) )) # Int |-> (n0))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "u" ) )) # Int |-> (u0))
  ** ((( &( "root" ) )) # Int |-> (root0))
  ** ((( &( "fadj_col" ) )) # Ptr |-> (fadj_col0))
  ** ((( &( "fadj_row" ) )) # Ptr |-> (fadj_row0))
  ** ((( &( "vis2" ) )) # Ptr |-> (vis20))
  ** ((( &( "sid" ) )) # Ptr |-> (sid0))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** (naive_C_Rules.IntArray.full fadj_col0 (m_of (fadj_row_l)) fadj_col_l)
  ** (naive_C_Rules.IntArray.full fadj_row0 (n0 + 1) fadj_row_l)
  ** (naive_C_Rules.IntArray.full sid0 n0 sid_m)
|--
  “ ((@MonadLib.safeExec KSt Unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_m) (sid_m) (root_v)) ((@MonadLib.bind ( MonadLib.MonadErr.M  KSt) _ Unit Unit) ((dfs_scc (g) (root0) (v))) ((dfs_scc_fromK (g) (fadj_col_l) (fadj_row_l) (root0) (u0) ((i + 1))))) X) ”
  subst v
  have hv : adj_vvalid g (Znth i fadj_col_l 0) := ⟨PreH24,by omega⟩
  have hs := dfs2_cursor_unvisited hv (by omega) PreH1 PreH5
  entailer!

end SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs2_proof_manual
