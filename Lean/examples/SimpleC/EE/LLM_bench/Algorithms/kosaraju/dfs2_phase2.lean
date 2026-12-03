import SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs2_proof_lib
import SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs2_reachability
import SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_phase2_step
namespace Kosaraju
open AUXLib SumLib GraphLib MonadLib MonadLib.MonadErr
set_option linter.unusedVariables false
noncomputable section

def dfs2_phase2_state_post (g:AdjGraph) (fin vis sid:List Int) (n root:Int) (s:KSt) : Prop :=
  (∀v,s.visited2 v → ¬(dfs2_phase2_state fin vis sid n).visited2 v → mutually_reachable g root v) ∧
  ∀v,mutually_reachable g root v → ¬(dfs2_phase2_state fin vis sid n).visited2 v → s.visited2 v

theorem dfs2_phase2_safe {g:AdjGraph} {col row fin order vis1 vis sid0 sid:List Int} {clock n k root:Int}
    (hres:phase2_sequence_residual_refinement g fin order vis1 vis sid0 clock n k)
    (hn:g.adj_verts=n) (hr:root=Znth k order 0) (hroot:0≤root ∧ root<n) (hk:0≤k ∧ k<n) :
    safeExec (pre_dfs2 g col row vis sid root) (dfs_scc g root root)
      (fun _ s => dfs2_phase2_state_post g fin vis sid n root s) := by
  rcases hres with ⟨hfl,hol,hvl,hvisl,hsidl,ht,hrev,hrange,hall,hkb,hphase,ho,hm,hc,hs,hl,hfinal⟩
  let s0 := dfs2_phase2_state fin vis sid n
  have hpre : pre_dfs2 g col row vis sid root s0 := by
    constructor
    · intro v hv
      change ((0≤v ∧ v<n) ∧ Znth v vis 0≠0) ↔ _
      exact and_iff_right (hn ▸ hv)
    · intro v hv; rfl
  have hclosed : ∀v,s0.visited2 v → neighbor_visited g s0 v := by
    intro v hv w hw
    exact phase2_prefix_forward_closed hn hphase ho hkb hm hc hs hl v w hv.1 hv.2 (step_rt g v w hw)
  apply safe_from_hoare hpre
  constructor
  · intro r a b he hb
    subst a
    constructor
    · intro v hvm hvold
      rcases dfs_scc_reachable g root root s0 r s0 b rfl hb v hvm with hv|hv
      · exact False.elim (hvold hv)
      · have hvbound : 0≤v ∧ v<n := by
          by_cases he:root=v
          · exact he ▸ hroot
          · exact hn ▸ (reachable_vvalid root v he hv).2
        have hz:Znth v vis 0=0 := by
          by_contra h; exact hvold ⟨hvbound,h⟩
        exact phase2_unvisited_reachable_mutual hphase ho hc hk hr hvbound hz hv
    · intro v hmut hvold
      exact dfs_scc_reachable_marked hclosed hb v hmut.1
  · exact (dfs_scc_neighbor_visited g root root s0).2

theorem dfs2_phase2_return {g:AdjGraph} {col row fin order vis1 vis sid0 sid vis' sid':List Int}
    {clock n k root rootv:Int}
    (hres:phase2_sequence_residual_refinement g fin order vis1 vis sid0 clock n k)
    (hw:csr_wf2 g col row vis' sid') (hn:g.adj_verts=n)
    (hupdate:sid=replace_Znth root root sid0) (hr:root=Znth k order 0)
    (hroot:0≤root ∧ root<n) (hz:Znth root vis 0=0) (hk:0≤k ∧ k<n)
    (hrootsid:Znth root sid 0=root)
    (hret:safeExec (pre_dfs2 g col row vis' sid' rootv) (MonadErr.ret ())
      (fun _ s => dfs2_phase2_state_post g fin vis sid n root s))
    (hmono:∀w,(0≤w ∧ w<n) → Znth w vis 0≠0 → Znth w vis' 0≠0)
    (hkeep:∀w,(0≤w ∧ w<n) → Znth w vis 0≠0 → Znth w sid' 0=Znth w sid 0)
    (hnew:∀w,(0≤w ∧ w<n) → Znth w vis' 0≠0 → Znth w vis 0=0 → Znth w sid' 0=Znth root sid 0) :
    dfs2_phase2_post g n vis sid vis' sid' root ∧
    phase2_sequence_residual_refinement g fin order vis1 vis' sid' clock n (k+1) := by
  rcases hret with ⟨s,hpre,hret⟩
  have hstate := (wp_ret _ _ s).mp hret
  have hpost : dfs2_phase2_post g n vis sid vis' sid' root := by
    refine ⟨fun w hw hm => ⟨hmono w hw hm,hkeep w hw hm⟩,?_,?_⟩
    · intro w hw hm hz'
      refine ⟨(hnew w hw hm hz').trans hrootsid,?_⟩
      apply hstate.1 w ((hpre.1 w ⟨hw.1,by omega⟩).mpr hm)
      intro hold
      exact hold.2 hz'
    · intro w hw hmut
      by_cases hm:Znth w vis 0=0
      · apply (hpre.1 w ⟨hw.1,by omega⟩).mp
        apply hstate.2 w hmut
        intro hold
        exact hold.2 hm
      · exact hmono w hw hm
  exact ⟨hpost,phase2_sequence_residual_step_from_dfs2 hres hw hn hupdate hpost hr hroot hz hk⟩
end
end Kosaraju
