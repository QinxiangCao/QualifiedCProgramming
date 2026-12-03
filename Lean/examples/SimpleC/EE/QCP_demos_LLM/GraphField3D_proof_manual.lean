import SimpleC.EE.QCP_demos_LLM.GraphField3D_goal
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
namespace SimpleC.EE.QCP_demos_LLM.GraphField3D_proof_manual
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
private noncomputable abbrev proofRules : AggregateRules :=
  { naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian }
private theorem array_context_eq : proofRules.IntArray3 = naive_C_Rules.IntArray3 := rfl

theorem proof_of_touch_graph_plane_partial_solve_wit_1_pure_split_goal_1 :
    SimpleC.EE.QCP_demos_LLM.GraphField3D_goal.touch_graph_plane_partial_solve_wit_1_pure_split_goal_1 := by
  unfold SimpleC.EE.QCP_demos_LLM.GraphField3D_goal.touch_graph_plane_partial_solve_wit_1_pure_split_goal_1
  simp only [array_context_eq]
  pre_process
  sep_apply (naive_C_Rules.IntArray3.full_split_to_missing_i
    &((box # "GraphBox") ->ₛ "graph") layer 2 3 4 cubes (by omega))
  prop_apply (SimpleC.SL.Array2LibCore.Array2LibCoreSig.Array2Lib.full_Zlength naive_C_Rules.IntArray3.elementStore
    (naive_C_Rules.IntArray3.plane_addr &((box # "GraphBox") ->ₛ "graph") 3 4 layer)
    3 4 (Znth layer cubes []))
  pureIntros
  rw [← Znth_indep cubes layer [] __default (by omega)]
  entailer!

theorem proof_of_touch_graph_plane_partial_solve_wit_1_pure :
    SimpleC.EE.QCP_demos_LLM.GraphField3D_goal.touch_graph_plane_partial_solve_wit_1_pure := by
  exact Or.inr proof_of_touch_graph_plane_partial_solve_wit_1_pure_split_goal_1
end SimpleC.EE.QCP_demos_LLM.GraphField3D_proof_manual
