import SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs1_h_program_spec
import SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs1_proof_lib

set_option linter.unusedVariables false
set_option maxHeartbeats 300000
set_option maxRecDepth 4000

namespace SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs1_h_program_spec_proof

variable [programVariables : SimpleC.SL.CNotation.CEnv]

open AUXLib SumLib Kosaraju SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic MonadLib MonadLib.MonadErr
open scoped SimpleC SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩

theorem proof_of_dfs1_low_level_spec_entail_bind_spec : SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs1_h_program_spec.Specs.dfs1_low_level_spec_entail_bind_spec := by
  unfold SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs1_h_program_spec.Specs.dfs1_low_level_spec_entail_bind_spec
  intro B g radj_col_l radj_row_l vis1_l fin_l timer_v X f u n radj_col radj_row vis1 fin timer_p
  pureIntros
  let X' := fun a => weakestpre (f a) X
  Exists g
  Exists radj_col_l
  Exists radj_row_l
  Exists vis1_l
  Exists fin_l
  Exists timer_v
  Exists X'
  split_pure_spatial
  case hPure =>
    split_pures <;> dump_pre_spatial <;> try assumption
    obtain ⟨s, hp, hw⟩ := (by assumption : safeExec (pre_dfs1_sequence g radj_col_l radj_row_l vis1_l fin_l timer_v) (MonadErr.bind (dfs_finish g u) f) X)
    exact ⟨s, hp, (wp_bind (dfs_finish g u) f X s).mp hw⟩
  cancel
  apply Automation.apply_sepcon_adjoint_rule
  Intros vis' fin' clock'
  pureIntros
  Exists vis'
  Exists fin'
  Exists clock'
  split_pure_spatial
  · cancel
  · split_pures <;> dump_pre_spatial <;> try assumption
    obtain ⟨s, hp, hw⟩ := (by assumption : safeExec (pre_dfs1_sequence g radj_col_l radj_row_l vis' fin' clock') (MonadErr.ret ()) X')
    exact ⟨s, hp, (wp_ret () X' s).mp hw⟩

theorem proof_of_dfs1_low_level_spec_entail_high_level_spec : SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs1_h_program_spec.Specs.dfs1_low_level_spec_entail_high_level_spec := by
  unfold SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs1_h_program_spec.Specs.dfs1_low_level_spec_entail_high_level_spec
  intro g radj_col_l radj_row_l vis1_l fin_l timer_v X u n radj_col radj_row vis1 fin timer_p
  pureIntros
  Exists g
  Exists radj_col_l
  Exists radj_row_l
  Exists vis1_l
  Exists fin_l
  Exists timer_v
  Exists X
  split_pure_spatial
  case hPure =>
    split_pures <;> dump_pre_spatial <;> try assumption
  cancel
  apply Automation.apply_sepcon_adjoint_rule
  Intros vis' fin' clock'
  pureIntros
  Exists vis'
  Exists fin'
  Exists clock'
  split_pure_spatial
  · cancel
  · split_pures <;> dump_pre_spatial <;> try assumption

end SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs1_h_program_spec_proof
