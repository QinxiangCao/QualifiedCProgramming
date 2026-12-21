import SimpleC.EE.QCP_demos_LLM.GraphField3D_goal
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
namespace SimpleC.EE.QCP_demos_LLM.GraphField3D_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
theorem proof_of_touch_graph_plane_partial_solve_wit_1_pure_split_goal_1 :
    SimpleC.EE.QCP_demos_LLM.GraphField3D_goal.touch_graph_plane_partial_solve_wit_1_pure_split_goal_1 := by
  intro cubes box layer __default PreH1 PreH2 PreH3 PreH4 PreH5
  letI : CEnv := GraphField3D_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  let base := &((box # struct "GraphBox") ->ₛ "graph")
  have hsplit : naive_C_Rules.IntArray3.full base 2 3 4 cubes |--
      naive_C_Rules.IntArray2.full (naive_C_Rules.IntArray3.plane_addr base 3 4 layer)
        3 4 (Znth layer cubes []) **
      naive_C_Rules.IntArray3.missing_i base layer 0 2 3 4 cubes :=
    naive_C_Rules.IntArray3.full_split_to_missing_i base layer 2 3 4 cubes (by omega)
  sep_apply hsplit
  prop_apply (naive_C_Rules.IntArray2.full_Zlength
    (naive_C_Rules.IntArray3.plane_addr base 3 4 layer) 3 4 (Znth layer cubes []))
  Intros_p hlen
  rw [← Znth_indep cubes layer [] __default (by omega)]
  dump_pre_spatial
  assumption

theorem proof_of_touch_graph_plane_partial_solve_wit_1_pure :
    SimpleC.EE.QCP_demos_LLM.GraphField3D_goal.touch_graph_plane_partial_solve_wit_1_pure := by
  exact Or.inr proof_of_touch_graph_plane_partial_solve_wit_1_pure_split_goal_1
end SimpleC.EE.QCP_demos_LLM.GraphField3D_proof_manual
