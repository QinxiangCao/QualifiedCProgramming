import SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs1_goal
import SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs1_proof_auto



import SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs1_proof_lib

set_option linter.unusedVariables false
set_option maxHeartbeats 300000
set_option maxRecDepth 4000

namespace SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs1_proof_manual

open AUXLib SumLib Kosaraju SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic MonadLib MonadLib.MonadErr
open scoped SimpleC SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩

theorem proof_of_dfs1_entail_wit_1 : SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs1_goal.dfs1_entail_wit_1 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs1_goal.dfs1_entail_wit_1
  left
  intro g radj_col_l radj_row_l vis1_l fin_l timer_v X u n radj_col radj_row vis1 fin timer_p PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13
  change (naive_C_Rules.IntArray.full radj_row (n + 1) radj_row_l)
  ** (naive_C_Rules.IntArray.full vis1 n ((@replace_Znth Int) (u) (1) (vis1_l)))
  ** (naive_C_Rules.IntArray.full radj_col (m_of (radj_row_l)) radj_col_l)
  ** (naive_C_Rules.IntArray.full fin n fin_l)
  ** ((timer_p) # Int |-> (timer_v))
|--
  EX vis1_m : (List Int), EX fin_m : (List Int), EX timer_m : Int,
  “ (csr_wf1 g radj_col_l radj_row_l vis1_m fin_m) ” &&
  “ (csr1_faithful g radj_col_l radj_row_l) ” &&
  “ ((adj_verts (g)) = n) ” &&
  “ (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m fin_m timer_m) ” &&
  “ (dfs1_finish_prefix_marked fin_m vis1_m timer_m n) ” &&
  “ (dfs1_active_sequence_extension g vis1_l fin_l timer_v vis1_m fin_m timer_m u) ” &&
  “ ((@MonadLib.safeExec KSt Unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_m) (fin_m) (timer_m)) (dfs_finish_from (g) (radj_col_l) (radj_row_l) (u) ((Znth u radj_row_l (0 : Int)))) X) ” &&
  “ ((Znth u radj_row_l (0 : Int)) = (csr_lo (u) (radj_row_l))) ” &&
  “ ((Znth (u + 1) radj_row_l (0 : Int)) = (csr_hi (u) (radj_row_l))) ” &&
  “ ((0 : Int) <= (Znth u radj_row_l (0 : Int))) ” &&
  “ ((Znth u radj_row_l (0 : Int)) <= (Znth u radj_row_l (0 : Int))) ” &&
  “ ((Znth u radj_row_l (0 : Int)) <= (Znth (u + 1) radj_row_l (0 : Int))) ” &&
  “ ((Znth (u + 1) radj_row_l (0 : Int)) <= (m_of (radj_row_l))) ” &&
  “ ((0 : Int) <= u) ” &&
  “ (u < n) ” &&
  “ (n <= 2147483646) ” &&
  “ ((0 : Int) <= timer_m) ” &&
  “ (timer_m <= (count_nonzero (vis1_m))) ” &&
  “ (timer_m < n) ” &&
  “ (timer_v <= timer_m) ” &&
  “ ((timer_m + 1) <= (count_nonzero (vis1_m))) ” &&
  “ (((@Znth Int) (u) (vis1_l) ((0 : Int))) = (0 : Int)) ” &&
  “ (((@Znth Int) (u) (vis1_m) ((0 : Int))) ≠ (0 : Int)) ” &&
  “ forall (w : Int), (((((0 : Int) <= w) ∧ (w < n)) ∧ (((@Znth Int) (w) (vis1_l) ((0 : Int))) ≠ (0 : Int))) -> (((@Znth Int) (w) (vis1_m) ((0 : Int))) ≠ (0 : Int))) ” &&
  “ (dfs1_active_timer_surplus vis1_l vis1_m timer_v timer_m) ”
  &&  (naive_C_Rules.IntArray.full radj_col (m_of (radj_row_l)) radj_col_l)
  ** (naive_C_Rules.IntArray.full radj_row (n + 1) radj_row_l)
  ** (naive_C_Rules.IntArray.full vis1 n vis1_m)
  ** (naive_C_Rules.IntArray.full fin n fin_m)
  ** ((timer_p) # Int |-> (timer_m))
  have hu:adj_vvalid g u := ⟨PreH7,by omega⟩
  have hsafe := dfs1_entry_close PreH1 PreH2 hu PreH6
  have hnew := csr_wf1_vis_replace u 1 PreH1
  have hready:dfs1_sequence_state_ready g radj_col_l radj_row_l (replace_Znth u 1 vis1_l) fin_l timer_v :=
    ⟨hnew,PreH2,PreH11,by omega⟩
  have hprefix := finish_prefix_mark_vis PreH5 (PreH1.2.2.1.trans PreH3) ⟨PreH7,PreH8⟩
  have hactive := active_extension_entry ⟨PreH11,by omega⟩ PreH1.2.2.1 hu PreH10 (PreH3 ▸ PreH5)
  have hcount := count_nonzero_replace_zero_one (l:=vis1_l) (i:=u) (by have h:=PreH1.2.2.1; omega) PreH10
  have hmarked := hactive.1.2.2.1
  have hmono:∀w,(0≤w ∧ w<n) ∧ Znth w vis1_l 0≠0 → Znth w (replace_Znth u 1 vis1_l) 0≠0 := by
    intro w hw; exact hactive.1.2.1 w ⟨hw.1.1,by omega⟩ hw.2
  have hsurplus:dfs1_active_timer_surplus vis1_l (replace_Znth u 1 vis1_l) timer_v timer_v := by
    intro spare hs hb; omega
  have hlo := PreH1.2.2.2.2.2.1 u hu
  have hhi := PreH1.2.2.2.2.2.2.1 u hu
  have hord := PreH1.2.2.2.2.2.2.2.2.1 u hu
  refine Automation.exp_right_rule (CRules := SacContext.rules) (replace_Znth u 1 vis1_l) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) fin_l ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) timer_v ?_
  entailer!

theorem proof_of_dfs1_entail_wit_2 : SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs1_goal.dfs1_entail_wit_2 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs1_goal.dfs1_entail_wit_2
  left
  intro g radj_col_l radj_row_l vis1_l fin_l timer_v X u n radj_col radj_row vis1 fin timer_p vis1_m fin_m timer_m i lo hi PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26
  change (naive_C_Rules.IntArray.full radj_col (m_of (radj_row_l)) radj_col_l)
  ** (naive_C_Rules.IntArray.full radj_row (n + 1) radj_row_l)
  ** (naive_C_Rules.IntArray.full vis1 n vis1_m)
  ** (naive_C_Rules.IntArray.full fin n fin_m)
  ** ((timer_p) # Int |-> (timer_m))
|--
  “ (csr_wf1 g radj_col_l radj_row_l vis1_m fin_m) ” &&
  “ (csr1_faithful g radj_col_l radj_row_l) ” &&
  “ ((adj_verts (g)) = n) ” &&
  “ (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m fin_m timer_m) ” &&
  “ (dfs1_finish_prefix_marked fin_m vis1_m timer_m n) ” &&
  “ (dfs1_active_sequence_extension g vis1_l fin_l timer_v vis1_m fin_m timer_m u) ” &&
  “ ((@MonadLib.safeExec KSt Unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_m) (fin_m) (timer_m)) (dfs_finish_from (g) (radj_col_l) (radj_row_l) (u) (i)) X) ” &&
  “ (lo = (csr_lo (u) (radj_row_l))) ” &&
  “ (hi = (csr_hi (u) (radj_row_l))) ” &&
  “ ((0 : Int) <= lo) ” &&
  “ (lo <= i) ” &&
  “ (i < hi) ” &&
  “ (hi <= (m_of (radj_row_l))) ” &&
  “ ((0 : Int) <= u) ” &&
  “ (u < n) ” &&
  “ (n <= 2147483646) ” &&
  “ ((0 : Int) <= timer_m) ” &&
  “ (timer_m <= (count_nonzero (vis1_m))) ” &&
  “ (timer_m < n) ” &&
  “ (timer_v <= timer_m) ” &&
  “ ((timer_m + 1) <= (count_nonzero (vis1_m))) ” &&
  “ (((@Znth Int) (u) (vis1_l) ((0 : Int))) = (0 : Int)) ” &&
  “ (((@Znth Int) (u) (vis1_m) ((0 : Int))) ≠ (0 : Int)) ” &&
  “ forall (w : Int), (((((0 : Int) <= w) ∧ (w < n)) ∧ (((@Znth Int) (w) (vis1_l) ((0 : Int))) ≠ (0 : Int))) -> (((@Znth Int) (w) (vis1_m) ((0 : Int))) ≠ (0 : Int))) ” &&
  “ (dfs1_active_timer_surplus vis1_l vis1_m timer_v timer_m) ” &&
  “ ((0 : Int) <= (Znth i radj_col_l (0 : Int))) ” &&
  “ ((Znth i radj_col_l (0 : Int)) < n) ” &&
  “ ((Znth i radj_col_l (0 : Int)) = ((@Znth Int) (i) (radj_col_l) ((0 : Int)))) ”
  &&  (naive_C_Rules.IntArray.full radj_col (m_of (radj_row_l)) radj_col_l)
  ** (naive_C_Rules.IntArray.full radj_row (n + 1) radj_row_l)
  ** (naive_C_Rules.IntArray.full vis1 n vis1_m)
  ** (naive_C_Rules.IntArray.full fin n fin_m)
  ** ((timer_p) # Int |-> (timer_m))
  have hv := PreH2.2.2.2.2.2.2.2.1 i ⟨by omega,by omega⟩
  change 0≤Znth i radj_col_l 0 ∧ Znth i radj_col_l 0<g.adj_verts at hv
  entailer!

theorem proof_of_dfs1_entail_wit_3_1 : SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs1_goal.dfs1_entail_wit_3_1 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs1_goal.dfs1_entail_wit_3_1
  left
  intro g radj_col_l radj_row_l vis1_l fin_l timer_v X u n radj_col radj_row vis1 fin timer_p vis1_m fin_m timer_m i lo hi v vis1_l_ fin_l_ timer_v_ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39
  change (naive_C_Rules.IntArray.full radj_col (m_of (radj_row_l)) radj_col_l)
  ** (naive_C_Rules.IntArray.full radj_row (n + 1) radj_row_l)
  ** (naive_C_Rules.IntArray.full vis1 n vis1_l_)
  ** (naive_C_Rules.IntArray.full fin n fin_l_)
  ** ((timer_p) # Int |-> (timer_v_))
|--
  EX vis1_m_2 : (List Int), EX fin_m_2 : (List Int), EX timer_m_2 : Int,
  “ (csr_wf1 g radj_col_l radj_row_l vis1_m_2 fin_m_2) ” &&
  “ (csr1_faithful g radj_col_l radj_row_l) ” &&
  “ ((adj_verts (g)) = n) ” &&
  “ (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m_2 fin_m_2 timer_m_2) ” &&
  “ (dfs1_finish_prefix_marked fin_m_2 vis1_m_2 timer_m_2 n) ” &&
  “ (dfs1_active_sequence_extension g vis1_l fin_l timer_v vis1_m_2 fin_m_2 timer_m_2 u) ” &&
  “ ((@MonadLib.safeExec KSt Unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_m_2) (fin_m_2) (timer_m_2)) (dfs_finish_from (g) (radj_col_l) (radj_row_l) (u) ((i + 1))) X) ” &&
  “ (lo = (csr_lo (u) (radj_row_l))) ” &&
  “ (hi = (csr_hi (u) (radj_row_l))) ” &&
  “ ((0 : Int) <= lo) ” &&
  “ (lo <= (i + 1)) ” &&
  “ ((i + 1) <= hi) ” &&
  “ (hi <= (m_of (radj_row_l))) ” &&
  “ ((0 : Int) <= u) ” &&
  “ (u < n) ” &&
  “ (n <= 2147483646) ” &&
  “ ((0 : Int) <= timer_m_2) ” &&
  “ (timer_m_2 <= (count_nonzero (vis1_m_2))) ” &&
  “ (timer_m_2 < n) ” &&
  “ (timer_v <= timer_m_2) ” &&
  “ ((timer_m_2 + 1) <= (count_nonzero (vis1_m_2))) ” &&
  “ (((@Znth Int) (u) (vis1_l) ((0 : Int))) = (0 : Int)) ” &&
  “ (((@Znth Int) (u) (vis1_m_2) ((0 : Int))) ≠ (0 : Int)) ” &&
  “ forall (w : Int), (((((0 : Int) <= w) ∧ (w < n)) ∧ (((@Znth Int) (w) (vis1_l) ((0 : Int))) ≠ (0 : Int))) -> (((@Znth Int) (w) (vis1_m_2) ((0 : Int))) ≠ (0 : Int))) ” &&
  “ (dfs1_active_timer_surplus vis1_l vis1_m_2 timer_v timer_m_2) ”
  &&  (naive_C_Rules.IntArray.full radj_col (m_of (radj_row_l)) radj_col_l)
  ** (naive_C_Rules.IntArray.full radj_row (n + 1) radj_row_l)
  ** (naive_C_Rules.IntArray.full vis1 n vis1_m_2)
  ** (naive_C_Rules.IntArray.full fin n fin_m_2)
  ** ((timer_p) # Int |-> (timer_m_2))
  have hu:adj_vvalid g u := ⟨PreH25,by omega⟩
  have hactive := active_extension_recurse hu PreH18 PreH4
  have hsurplus := active_surplus_recurse PreH36 PreH10
  have hslot := PreH10 1 (by omega) (by omega)
  have hcount := (count_nonzero_bounds vis1_l_).2
  have hlen := PreH1.2.2.1
  have hmarked := PreH11 u ⟨⟨PreH25,PreH26⟩,PreH34⟩
  have hmono:∀w,(0≤w ∧ w<n) ∧ Znth w vis1_l 0≠0 → Znth w vis1_l_ 0≠0 := by
    intro w hw; exact PreH11 w ⟨hw.1,PreH35 w hw⟩
  refine Automation.exp_right_rule (CRules := SacContext.rules) vis1_l_ ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) fin_l_ ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) timer_v_ ?_
  entailer!

theorem proof_of_dfs1_entail_wit_3_2 : SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs1_goal.dfs1_entail_wit_3_2 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs1_goal.dfs1_entail_wit_3_2
  left
  intro g radj_col_l radj_row_l vis1_l fin_l timer_v X u n radj_col radj_row vis1 fin timer_p vis1_m fin_m timer_m i lo hi v PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29
  change (naive_C_Rules.IntArray.full vis1 n vis1_m)
  ** (naive_C_Rules.IntArray.full radj_col (m_of (radj_row_l)) radj_col_l)
  ** (naive_C_Rules.IntArray.full radj_row (n + 1) radj_row_l)
  ** (naive_C_Rules.IntArray.full fin n fin_m)
  ** ((timer_p) # Int |-> (timer_m))
|--
  EX vis1_m_2 : (List Int), EX fin_m_2 : (List Int), EX timer_m_2 : Int,
  “ (csr_wf1 g radj_col_l radj_row_l vis1_m_2 fin_m_2) ” &&
  “ (csr1_faithful g radj_col_l radj_row_l) ” &&
  “ ((adj_verts (g)) = n) ” &&
  “ (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m_2 fin_m_2 timer_m_2) ” &&
  “ (dfs1_finish_prefix_marked fin_m_2 vis1_m_2 timer_m_2 n) ” &&
  “ (dfs1_active_sequence_extension g vis1_l fin_l timer_v vis1_m_2 fin_m_2 timer_m_2 u) ” &&
  “ ((@MonadLib.safeExec KSt Unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_m_2) (fin_m_2) (timer_m_2)) (dfs_finish_from (g) (radj_col_l) (radj_row_l) (u) ((i + 1))) X) ” &&
  “ (lo = (csr_lo (u) (radj_row_l))) ” &&
  “ (hi = (csr_hi (u) (radj_row_l))) ” &&
  “ ((0 : Int) <= lo) ” &&
  “ (lo <= (i + 1)) ” &&
  “ ((i + 1) <= hi) ” &&
  “ (hi <= (m_of (radj_row_l))) ” &&
  “ ((0 : Int) <= u) ” &&
  “ (u < n) ” &&
  “ (n <= 2147483646) ” &&
  “ ((0 : Int) <= timer_m_2) ” &&
  “ (timer_m_2 <= (count_nonzero (vis1_m_2))) ” &&
  “ (timer_m_2 < n) ” &&
  “ (timer_v <= timer_m_2) ” &&
  “ ((timer_m_2 + 1) <= (count_nonzero (vis1_m_2))) ” &&
  “ (((@Znth Int) (u) (vis1_l) ((0 : Int))) = (0 : Int)) ” &&
  “ (((@Znth Int) (u) (vis1_m_2) ((0 : Int))) ≠ (0 : Int)) ” &&
  “ forall (w : Int), (((((0 : Int) <= w) ∧ (w < n)) ∧ (((@Znth Int) (w) (vis1_l) ((0 : Int))) ≠ (0 : Int))) -> (((@Znth Int) (w) (vis1_m_2) ((0 : Int))) ≠ (0 : Int))) ” &&
  “ (dfs1_active_timer_surplus vis1_l vis1_m_2 timer_v timer_m_2) ”
  &&  (naive_C_Rules.IntArray.full radj_col (m_of (radj_row_l)) radj_col_l)
  ** (naive_C_Rules.IntArray.full radj_row (n + 1) radj_row_l)
  ** (naive_C_Rules.IntArray.full vis1 n vis1_m_2)
  ** (naive_C_Rules.IntArray.full fin n fin_m_2)
  ** ((timer_p) # Int |-> (timer_m_2))
  subst v
  have hv:adj_vvalid g (Znth i radj_col_l 0) := ⟨PreH27,by omega⟩
  have hs := dfs1_cursor_visited hv (by omega) PreH1 PreH8
  refine Automation.exp_right_rule (CRules := SacContext.rules) vis1_m ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) fin_m ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) timer_m ?_
  entailer!

theorem proof_of_dfs1_return_wit_1 : SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs1_goal.dfs1_return_wit_1 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs1_goal.dfs1_return_wit_1
  left
  intro g radj_col_l radj_row_l vis1_l fin_l timer_v X u n radj_col radj_row vis1 fin timer_p vis1_m fin_m timer_m i lo hi PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26
  change (naive_C_Rules.IntArray.full fin n ((@replace_Znth Int) (timer_m) (u) (fin_m)))
  ** (naive_C_Rules.IntArray.full radj_col (m_of (radj_row_l)) radj_col_l)
  ** (naive_C_Rules.IntArray.full radj_row (n + 1) radj_row_l)
  ** (naive_C_Rules.IntArray.full vis1 n vis1_m)
  ** ((timer_p) # Int |-> ((timer_m + 1)))
|--
  EX vis1_l_ : (List Int), EX fin_l_ : (List Int), EX timer_v_ : Int,
  “ (csr_wf1 g radj_col_l radj_row_l vis1_l_ fin_l_) ” &&
  “ ((adj_verts (g)) = n) ” &&
  “ (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_l_ fin_l_ timer_v_) ” &&
  “ (dfs1_sequence_extension g vis1_l fin_l timer_v vis1_l_ fin_l_ timer_v_ u) ” &&
  “ (dfs1_finish_prefix_marked fin_l_ vis1_l_ timer_v_ n) ” &&
  “ ((@MonadLib.safeExec KSt Unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_l_) (fin_l_) (timer_v_)) ((@MonadLib.ret ( MonadLib.MonadErr.M  KSt) _ Unit) ( Unit.unit )) X) ” &&
  “ ((0 : Int) <= timer_v_) ” &&
  “ (timer_v_ <= (count_nonzero (vis1_l_))) ” &&
  “ (timer_v <= timer_v_) ” &&
  “ (dfs1_timer_surplus_preserved vis1_l vis1_l_ timer_v timer_v_) ” &&
  “ forall (w : Int), (((((0 : Int) <= w) ∧ (w < n)) ∧ (((@Znth Int) (w) (vis1_l) ((0 : Int))) ≠ (0 : Int))) -> (((@Znth Int) (w) (vis1_l_) ((0 : Int))) ≠ (0 : Int))) ”
  &&  (naive_C_Rules.IntArray.full radj_col (m_of (radj_row_l)) radj_col_l)
  ** (naive_C_Rules.IntArray.full radj_row (n + 1) radj_row_l)
  ** (naive_C_Rules.IntArray.full vis1 n vis1_l_)
  ** (naive_C_Rules.IntArray.full fin n fin_l_)
  ** ((timer_p) # Int |-> (timer_v_))
  have hu:adj_vvalid g u := ⟨PreH15,by omega⟩
  have ht:0≤timer_m ∧ timer_m<g.adj_verts := ⟨PreH18,by omega⟩
  have hsafe := dfs1_return_close hu ht PreH7.2 (by omega) PreH8
  have hnew := csr_wf1_fin_replace timer_m u PreH2
  have hready:dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m (replace_Znth timer_m u fin_m) (timer_m+1) :=
    ⟨hnew,PreH3,by omega,by omega⟩
  have hext := active_extension_close PreH7 PreH2.2.2.2.1 ht PreH23
  have hprefix := finish_prefix_extend PreH6 (PreH2.2.2.2.1.trans PreH4) ⟨PreH18,PreH20⟩ ⟨PreH15,PreH16⟩ PreH24
  have hsurplus := active_surplus_close PreH26
  refine Automation.exp_right_rule (CRules := SacContext.rules) vis1_m ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (replace_Znth timer_m u fin_m) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (timer_m+1) ?_
  entailer!

theorem proof_of_dfs1_partial_solve_wit_6_pure : SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs1_goal.dfs1_partial_solve_wit_6_pure := by
  unfold SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs1_goal.dfs1_partial_solve_wit_6_pure
  left
  intro g radj_col_l radj_row_l vis1_l fin_l timer_v X u n radj_col radj_row vis1 fin timer_p vis1_m fin_m timer_m i lo hi v PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29
  change (naive_C_Rules.IntArray.full vis1 n vis1_m)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "u" ) )) # Int |-> (u))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "radj_col" ) )) # Ptr |-> (radj_col))
  ** ((( &( "radj_row" ) )) # Ptr |-> (radj_row))
  ** ((( &( "vis1" ) )) # Ptr |-> (vis1))
  ** ((( &( "fin" ) )) # Ptr |-> (fin))
  ** ((( &( "timer_p" ) )) # Ptr |-> (timer_p))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** (naive_C_Rules.IntArray.full radj_col (m_of (radj_row_l)) radj_col_l)
  ** (naive_C_Rules.IntArray.full radj_row (n + 1) radj_row_l)
  ** (naive_C_Rules.IntArray.full fin n fin_m)
  ** ((timer_p) # Int |-> (timer_m))
|--
  “ ((@MonadLib.safeExec KSt Unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_m) (fin_m) (timer_m)) ((@MonadLib.bind ( MonadLib.MonadErr.M  KSt) _ Unit Unit) ((dfs_finish (g) (v))) ((dfs_finish_fromK (g) (radj_col_l) (radj_row_l) (u) ((i + 1))))) X) ”
  subst v
  have hv:adj_vvalid g (Znth i radj_col_l 0) := ⟨PreH27,by omega⟩
  have hs := dfs1_cursor_unvisited hv (by omega) PreH1 PreH8
  entailer!

theorem proof_of_dfs1_low_level_spec_entail_bind_spec : SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs1_goal.dfs1_low_level_spec_entail_bind_spec := by
  unfold SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs1_goal.dfs1_low_level_spec_entail_bind_spec
  intro B g radj_col_l radj_row_l vis1_l fin_l timer_v X f u n radj_col radj_row vis1 fin timer_p
  pureIntros
  have hs:safeExec (pre_dfs1_sequence g radj_col_l radj_row_l vis1_l fin_l timer_v)
      (MonadErr.bind (dfs_finish g u) f) X := by assumption
  obtain ⟨X',hstart,hrest⟩ := safeExec_bind (dfs_finish g u) f _ X hs
  refine Automation.exp_right_rule (CRules := SacContext.rules) g ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) radj_col_l ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) radj_row_l ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) vis1_l ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) fin_l ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) timer_v ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) X' ?_
  entailer!
  apply Automation.apply_sepcon_adjoint_rule
  Intros vis' fin' clock'
  pureIntros
  have hr:safeExec (pre_dfs1_sequence g radj_col_l radj_row_l vis' fin' clock') (MonadErr.ret ()) X' := by assumption
  have hend := hrest _ () hr
  refine Automation.exp_right_rule (CRules := SacContext.rules) vis' ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) fin' ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) clock' ?_
  entailer!

theorem proof_of_dfs1_low_level_spec_entail_high_level_spec : SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs1_goal.dfs1_low_level_spec_entail_high_level_spec := by
  unfold SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs1_goal.dfs1_low_level_spec_entail_high_level_spec
  intro g radj_col_l radj_row_l vis1_l fin_l timer_v X u n radj_col radj_row vis1 fin timer_p
  pureIntros
  refine Automation.exp_right_rule (CRules := SacContext.rules) g ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) radj_col_l ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) radj_row_l ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) vis1_l ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) fin_l ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) timer_v ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) X ?_
  entailer!
  apply Automation.apply_sepcon_adjoint_rule
  Intros vis' fin' clock'
  pureIntros
  refine Automation.exp_right_rule (CRules := SacContext.rules) vis' ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) fin' ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) clock' ?_
  entailer!

end SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs1_proof_manual
