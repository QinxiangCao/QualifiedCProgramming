import SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs2_h_program_spec
import SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs2_array_lib
import SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs2_phase2

set_option linter.unusedVariables false
set_option maxHeartbeats 300000
set_option maxRecDepth 4000

namespace SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs2_h_program_spec_proof

variable [programVariables : SimpleC.SL.CNotation.CEnv]

open AUXLib SumLib Kosaraju SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic MonadLib MonadLib.MonadErr
open scoped SimpleC SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩

theorem proof_of_dfs2_low_level_spec_entail_bind_spec : SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs2_h_program_spec.Specs.dfs2_low_level_spec_entail_bind_spec := by
  unfold SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs2_h_program_spec.Specs.dfs2_low_level_spec_entail_bind_spec
  intro B g fadj_col_l fadj_row_l vis2_l sid_l root_v root0 X f root u n fadj_col fadj_row vis2 sid
  pureIntros
  subst root0
  let X' := fun a => weakestpre (f a) X
  Exists g
  Exists fadj_col_l
  Exists fadj_row_l
  Exists vis2_l
  Exists sid_l
  Exists root_v
  Exists X'
  Exists root
  Exists n
  Exists u
  Exists fadj_col
  Exists fadj_row
  Exists vis2
  Exists sid
  asrt_simpl_pure
  apply Automation.orp_intros_right
  split_pure_spatial
  case hPure =>
    split_pures <;> dump_pre_spatial <;> first | assumption | exact True.intro | rfl | omega | skip
    obtain ⟨s, hp, hw⟩ := (by assumption : safeExec (pre_dfs2 g fadj_col_l fadj_row_l vis2_l sid_l root_v) (MonadErr.bind (dfs_scc g root u) f) X)
    exact ⟨s, hp, (wp_bind (dfs_scc g root u) f X s).mp hw⟩
  cancel
  apply Automation.apply_sepcon_adjoint_rule
  Intros vis' sid'
  pureIntros
  Exists vis'
  Exists sid'
  split_pure_spatial
  · cancel
  · split_pures <;> dump_pre_spatial <;> first | assumption | exact True.intro | rfl | omega | skip
    obtain ⟨s, hp, hw⟩ := (by assumption : safeExec (pre_dfs2 g fadj_col_l fadj_row_l vis' sid' root_v) (MonadErr.ret ()) X')
    exact ⟨s, hp, (wp_ret () X' s).mp hw⟩

theorem proof_of_dfs2_low_level_spec_entail_phase2_spec : SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs2_h_program_spec.Specs.dfs2_low_level_spec_entail_phase2_spec := by
  unfold SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs2_h_program_spec.Specs.dfs2_low_level_spec_entail_phase2_spec
  intro g fadj_col_l fadj_row_l vis1_l vis2_l sid_before_l sid_l fin_l order_l timer_v k root u n fadj_col fadj_row vis2 sid
  pureIntros
  have hueq:u=root := by assumption
  subst u
  have hres:phase2_sequence_residual_refinement g fin_l order_l vis1_l vis2_l sid_before_l timer_v n k := by assumption
  have hn:g.adj_verts=n := by assumption
  have hr:root=Znth k order_l 0 := by assumption
  have hroot:0≤root ∧ root<n := ⟨by assumption,by assumption⟩
  have hk:0≤k ∧ k<n := ⟨by assumption,by assumption⟩
  have hstart := dfs2_phase2_safe (col:=fadj_col_l) (row:=fadj_row_l) (sid:=sid_l) hres hn hr hroot hk
  Exists g
  Exists fadj_col_l
  Exists fadj_row_l
  Exists vis2_l
  Exists sid_l
  Exists root
  Exists (fun (_:Unit) s => dfs2_phase2_state_post g fin_l vis2_l sid_l n root s)
  Exists root
  Exists n
  Exists root
  Exists fadj_col
  Exists fadj_row
  Exists vis2
  Exists sid
  asrt_simpl_pure
  apply Automation.orp_intros_left
  split_pure_spatial
  case hPure =>
    split_pures <;> dump_pre_spatial <;> first | assumption | exact True.intro | rfl | omega | skip
  cancel
  apply Automation.apply_sepcon_adjoint_rule
  Intros vis' sid'
  pureIntros
  have hw:csr_wf2 g fadj_col_l fadj_row_l vis' sid' := by assumption
  have hret:safeExec (pre_dfs2 g fadj_col_l fadj_row_l vis' sid' root) (MonadErr.ret ())
      (fun _ s => dfs2_phase2_state_post g fin_l vis2_l sid_l n root s) := by assumption
  obtain ⟨hpost,hres'⟩ := dfs2_phase2_return hres hw hn (by assumption) hr hroot (by assumption) hk
    (by assumption) hret (by assumption) (by assumption) (by assumption)
  have hhigh:dfs2_high_level_post g fadj_col_l fadj_row_l vis2_l sid_l vis' sid' root root n :=
    ⟨hn,hw,by assumption,hroot,hroot,by assumption,by assumption⟩
  Exists vis'
  Exists sid'
  split_pure_spatial
  · cancel
  · split_pures <;> dump_pre_spatial <;> first | assumption | exact True.intro | rfl | omega | skip

theorem proof_of_dfs2_low_level_spec_entail_high_level_spec : SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs2_h_program_spec.Specs.dfs2_low_level_spec_entail_high_level_spec := by
  unfold SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs2_h_program_spec.Specs.dfs2_low_level_spec_entail_high_level_spec
  intro g fadj_col_l fadj_row_l vis2_l sid_l root u n fadj_col fadj_row vis2 sid
  apply Automation.orp_elim
  · pureIntros
    have hstart := dfs2_safe_true g fadj_col_l fadj_row_l vis2_l sid_l root u root
    Exists g
    Exists fadj_col_l
    Exists fadj_row_l
    Exists vis2_l
    Exists sid_l
    Exists root
    Exists (fun (_:Unit) (_:KSt) => True)
    Exists root
    Exists n
    Exists u
    Exists fadj_col
    Exists fadj_row
    Exists vis2
    Exists sid
    asrt_simpl_pure
    apply Automation.orp_intros_left
    split_pure_spatial
    case hPure =>
      split_pures <;> dump_pre_spatial <;> first | assumption | exact True.intro | rfl | omega | skip
    cancel
    apply Automation.apply_sepcon_adjoint_rule
    Intros vis' sid'
    pureIntros
    have hpost : dfs2_high_level_post g fadj_col_l fadj_row_l vis2_l sid_l vis' sid' root u n := by
      exact ⟨by assumption,by assumption,by assumption,⟨by assumption,by assumption⟩,
        ⟨by assumption,by assumption⟩,by assumption,by assumption⟩
    Exists vis'
    Exists sid'
    split_pure_spatial
    · cancel
    · split_pures <;> dump_pre_spatial <;> first | assumption | exact True.intro | rfl | omega | skip
  · pureIntros
    have hstart := dfs2_safe_true g fadj_col_l fadj_row_l vis2_l sid_l root u root
    Exists g
    Exists fadj_col_l
    Exists fadj_row_l
    Exists vis2_l
    Exists sid_l
    Exists root
    Exists (fun (_:Unit) (_:KSt) => True)
    Exists root
    Exists n
    Exists u
    Exists fadj_col
    Exists fadj_row
    Exists vis2
    Exists sid
    asrt_simpl_pure
    apply Automation.orp_intros_right
    split_pure_spatial
    case hPure =>
      split_pures <;> dump_pre_spatial <;> first | assumption | exact True.intro | rfl | omega | skip
    cancel
    apply Automation.apply_sepcon_adjoint_rule
    Intros vis' sid'
    pureIntros
    have hpost : dfs2_high_level_post g fadj_col_l fadj_row_l vis2_l sid_l vis' sid' root u n := by
      exact ⟨by assumption,by assumption,by assumption,⟨by assumption,by assumption⟩,
        ⟨by assumption,by assumption⟩,by assumption,by assumption⟩
    Exists vis'
    Exists sid'
    split_pure_spatial
    · cancel
    · split_pures <;> dump_pre_spatial <;> first | assumption | exact True.intro | rfl | omega | skip


end SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs2_h_program_spec_proof
