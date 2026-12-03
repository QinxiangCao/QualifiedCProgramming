import SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_phase2_graph
namespace Kosaraju
open AUXLib SumLib GraphLib MonadLib MonadLib.MonadErr
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
noncomputable section

theorem sid_correct_step {g:AdjGraph} {fin order vis sid vis' sid':List Int} {n k root:Int}
    (ho:phase2_order_spec fin order n) (hk:0≤k ∧ k<n) (hr:root=Znth k order 0)
    (hm:all_order_prefix_marked n k order vis) (hc:phase2_prefix_complete g n k order vis)
    (hs:sid_correct_on_marked g n vis sid) (hl:sid_labels_in_order_prefix n k order vis sid)
    (hz:Znth root vis 0=0) (hp:dfs2_phase2_post g n vis sid vis' sid' root) :
    sid_correct_on_marked g n vis' sid' := by
  have hroot:0≤root ∧ root<n := hr ▸ ho.2.2.2.2.2.1 k hk
  have holdlabel : ∀u,(0≤u ∧ u<n) → Znth u vis 0≠0 → Znth u sid 0≠root := by
    intro u hu hum he
    rcases hl u hu hum with ⟨i,hi,hlabel⟩
    have hik := ho.2.2.2.2.2.2.2 i k ⟨hi.1,by omega⟩ hk (hlabel.symm.trans (he.trans hr))
    omega
  have holdmut : ∀u,(0≤u ∧ u<n) → Znth u vis 0≠0 → ¬mutually_reachable g u root := by
    intro u hu hum he
    exact marked_mutual_marked ho ⟨hk.1,by omega⟩ hm hc hs hl hu hroot hum he hz
  constructor
  · intro u hu hum v hv hvm
    by_cases huo:Znth u vis 0=0 <;> by_cases hvo:Znth v vis 0=0
    · have hup := hp.2.1 u hu hum huo
      have hvp := hp.2.1 v hv hvm hvo
      exact ⟨fun _ => mutual_trans (mutual_sym hup.2) hvp.2,fun _ => hup.1.trans hvp.1.symm⟩
    · have hup := hp.2.1 u hu hum huo
      have hvp := hp.1 v hv hvo
      constructor
      · intro he
        exact False.elim (holdlabel v hv hvo (hvp.2.symm.trans (he.symm.trans hup.1)))
      · intro he
        exact False.elim (holdmut v hv hvo (mutual_trans (mutual_sym he) (mutual_sym hup.2)))
    · have hup := hp.1 u hu huo
      have hvp := hp.2.1 v hv hvm hvo
      constructor
      · intro he
        exact False.elim (holdlabel u hu huo (hup.2.symm.trans (he.trans hvp.1)))
      · intro he
        exact False.elim (holdmut u hu huo (mutual_trans he (mutual_sym hvp.2)))
    · rw [(hp.1 u hu huo).2,(hp.1 v hv hvo).2]
      exact hs.1 u hu huo v hv hvo
  · intro u hu hum
    by_cases huo:Znth u vis 0=0
    · rw [(hp.2.1 u hu hum huo).1]
      have hrm := hp.2.2 root hroot (mutual_refl g root)
      exact ⟨hroot,hrm,(hp.2.1 root hroot hrm hz).1⟩
    · rw [(hp.1 u hu huo).2]
      rcases hs.2 u hu huo with ⟨hrange,hrep,hself⟩
      exact ⟨hrange,(hp.1 _ hrange hrep).1,(hp.1 _ hrange hrep).2.trans hself⟩

theorem marked_final {g:AdjGraph} {fin order vis sid:List Int} {n:Int}
    (ho:phase2_order_spec fin order n) (hm:all_order_prefix_marked n n order vis)
    (hs:sid_correct_on_marked g n vis sid) :
    ∀u,(0≤u ∧ u<n) → ∀v,(0≤v ∧ v<n) →
      (Znth u sid 0=Znth v sid 0 → mutually_reachable g u v) ∧
      (mutually_reachable g u v → Znth u sid 0=Znth v sid 0) := by
  have hall : ∀u,(0≤u ∧ u<n) → Znth u vis 0≠0 := by
    intro u hu
    rcases ho.2.2.2.2.2.2.1 u hu with ⟨i,hi,he⟩
    exact he ▸ hm i hi
  intro u hu v hv
  exact hs.1 u hu (hall u hu) v hv (hall v hv)

theorem phase2_sequence_residual_step_from_dfs2 {g:AdjGraph}
    {col row fin order vis1 vis sid0 sid vis' sid':List Int} {clock n k root:Int}
    (hres:phase2_sequence_residual_refinement g fin order vis1 vis sid0 clock n k)
    (hw:csr_wf2 g col row vis' sid') (hn:g.adj_verts=n)
    (hupdate:sid=replace_Znth root root sid0)
    (hp:dfs2_phase2_post g n vis sid vis' sid' root)
    (hr:root=Znth k order 0) (hroot:0≤root ∧ root<n) (hz:Znth root vis 0=0)
    (hk:0≤k ∧ k<n) : phase2_sequence_residual_refinement g fin order vis1 vis' sid' clock n (k+1) := by
  rcases hres with ⟨hfl,hol,hvl,hvisl,hsidl,ht,hrev,hrange,hall,hkb,hphase,ho,hm,hc,hs,hl,hfinal⟩
  have hs' : sid_correct_on_marked g n vis sid := hupdate ▸ marked_sid_update hs hsidl hroot hz
  have hl' : sid_labels_in_order_prefix n k order vis sid := hupdate ▸ marked_labels_update hl hsidl hroot hz
  have hrootmark := hp.2.2 root hroot (mutual_refl g root)
  have hmnew : all_order_prefix_marked n (k+1) order vis' := by
    intro i hi
    by_cases hi':i=k
    · subst i; exact hr ▸ hrootmark
    · exact (hp.1 _ (hrange i ⟨hi.1,by omega⟩) (hm i ⟨hi.1,by omega⟩)).1
  have hcnew : phase2_prefix_complete g n (k+1) order vis' := by
    intro i w hi hw hmut
    by_cases hi':i=k
    · subst i; exact hp.2.2 w hw (hr ▸ hmut)
    · exact (hp.1 w hw (hc i w ⟨hi.1,by omega⟩ hw hmut)).1
  have hsnew := sid_correct_step ho hk hr hm hc hs' hl' hz hp
  have hlnew : sid_labels_in_order_prefix n (k+1) order vis' sid' := by
    intro w hw hwm
    by_cases hz':Znth w vis 0=0
    · exact ⟨k,⟨hk.1,by omega⟩,(hp.2.1 w hw hwm hz').1.trans hr⟩
    · rcases hl' w hw hz' with ⟨i,hi,he⟩
      exact ⟨i,⟨hi.1,by omega⟩,(hp.1 w hw hz').2.trans he⟩
  refine ⟨hfl,hol,hvl,hw.2.2.1.trans hn,hw.2.2.2.1.trans hn,ht,hrev,hrange,hall,
    ⟨by omega,by omega⟩,hphase,ho,hmnew,hcnew,hsnew,hlnew,?_⟩
  intro he
  exact marked_final ho (he ▸ hmnew) hsnew

theorem phase2_sequence_residual_step_from_marked {g:AdjGraph}
    {fin order vis1 vis sid:List Int} {clock n k root:Int}
    (hres:phase2_sequence_residual_refinement g fin order vis1 vis sid clock n k)
    (hr:root=Znth k order 0) (hroot:0≤root ∧ root<n) (hrootmark:Znth root vis 0≠0)
    (hk:0≤k ∧ k<n) : phase2_sequence_residual_refinement g fin order vis1 vis sid clock n (k+1) := by
  rcases hres with ⟨hfl,hol,hvl,hvisl,hsidl,ht,hrev,hrange,hall,hkb,hphase,ho,hm,hc,hs,hl,hfinal⟩
  have hmnew : all_order_prefix_marked n (k+1) order vis := by
    intro i hi
    by_cases hi':i=k
    · subst i; exact hr ▸ hrootmark
    · exact hm i ⟨hi.1,by omega⟩
  have hcnew : phase2_prefix_complete g n (k+1) order vis := by
    intro i w hi hw hmut
    by_cases hi':i=k
    · subst i
      exact marked_mutual_marked ho ⟨hk.1,by omega⟩ hm hc hs hl hroot hw hrootmark (hr ▸ hmut)
    · exact hc i w ⟨hi.1,by omega⟩ hw hmut
  have hlnew : sid_labels_in_order_prefix n (k+1) order vis sid := by
    intro w hw hwm
    rcases hl w hw hwm with ⟨i,hi,he⟩
    exact ⟨i,⟨hi.1,by omega⟩,he⟩
  refine ⟨hfl,hol,hvl,hvisl,hsidl,ht,hrev,hrange,hall,⟨by omega,by omega⟩,
    hphase,ho,hmnew,hcnew,hs,hlnew,?_⟩
  intro he
  exact marked_final ho (he ▸ hmnew) hs
end
end Kosaraju
