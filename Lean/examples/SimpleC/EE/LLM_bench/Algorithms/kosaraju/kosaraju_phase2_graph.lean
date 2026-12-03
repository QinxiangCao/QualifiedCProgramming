import SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_contracts
namespace Kosaraju
open AUXLib SumLib GraphLib MonadLib MonadLib.MonadErr
set_option linter.unusedVariables false
noncomputable section

theorem mutual_refl (g:AdjGraph) (v:Int) : mutually_reachable g v v := ⟨⟨0,rfl⟩,⟨0,rfl⟩⟩
theorem mutual_sym {g:AdjGraph} {u v:Int} (h:mutually_reachable g u v) : mutually_reachable g v u := ⟨h.2,h.1⟩
theorem mutual_trans {g:AdjGraph} {u v w:Int} (h:mutually_reachable g u v)
    (h':mutually_reachable g v w) : mutually_reachable g u w :=
  ⟨reachable_trans u v w h.1 h'.1,reachable_trans w v u h'.2 h.2⟩

theorem phase2_order_index_before {fin order:List Int} {n k j root c:Int}
    (ho:phase2_order_spec fin order n) (hk:0≤k ∧ k<n) (hj:0≤j ∧ j<n)
    (hr:root=Znth k order 0) (hc:c=Znth j order 0)
    (hb:finish_sequence_position_before fin n root c) : j<k := by
  rcases ho with ⟨hlen,hvalues,hn,hcover,hrev,hrange,hcover',hn'⟩
  rcases hb with ⟨rp,cp,hrp,hcp,her,hec,hlt⟩
  have er : rp=n-1-k := hn rp (n-1-k) hrp (by omega) (her.trans (hr.trans (hrev k hk)))
  have ec : cp=n-1-j := hn cp (n-1-j) hcp (by omega) (hec.trans (hc.trans (hrev j hj)))
  omega

theorem phase2_unvisited_reachable_mutual {g:AdjGraph} {fin order vis:List Int} {n k root v:Int}
    (hphase:phase1_order_graph g fin n) (ho:phase2_order_spec fin order n)
    (hcomplete:phase2_prefix_complete g n k order vis) (hk:0≤k ∧ k<n)
    (hroot:root=Znth k order 0) (hv:0≤v ∧ v<n) (hz:Znth v vis 0=0)
    (hr:reachable g root v) : mutually_reachable g root v := by
  by_cases hback:reachable g v root
  · exact ⟨hr,hback⟩
  · have hrange : 0≤root ∧ root<n := hroot ▸ ho.2.2.2.2.2.1 k hk
    rcases hphase root v hrange hv hr hback with ⟨c,hc,hvc,hbefore⟩
    rcases ho.2.2.2.2.2.2.1 c hc with ⟨j,hj,he⟩
    have hjk := phase2_order_index_before ho hk hj hroot he.symm hbefore
    have hm := hcomplete j v ⟨hj.1,hjk⟩ hv (he ▸ mutual_sym hvc)
    exact False.elim (hm hz)

theorem marked_mutual_marked {g:AdjGraph} {fin order vis sid:List Int} {n k u v:Int}
    (ho:phase2_order_spec fin order n) (hk:0≤k ∧ k≤n)
    (hmarked:all_order_prefix_marked n k order vis)
    (hc:phase2_prefix_complete g n k order vis)
    (hs:sid_correct_on_marked g n vis sid) (hl:sid_labels_in_order_prefix n k order vis sid)
    (hu:0≤u ∧ u<n) (hv:0≤v ∧ v<n) (hm:Znth u vis 0≠0)
    (huv:mutually_reachable g u v) : Znth v vis 0≠0 := by
  rcases hl u hu hm with ⟨i,hi,he⟩
  have hir := ho.2.2.2.2.2.1 i ⟨hi.1,by omega⟩
  have him := hmarked i hi
  have hrep := hs.2 u hu hm
  have hui : mutually_reachable g u (Znth i order 0) :=
    (hs.1 u hu hm _ hir him).1 (he ▸ hrep.2.2.symm)
  exact hc i v hi hv (mutual_trans (mutual_sym hui) huv)

theorem phase2_prefix_forward_closed {g:AdjGraph} {fin order vis sid:List Int} {n k:Int}
    (hn:g.adj_verts=n) (hp:phase1_order_graph g fin n) (ho:phase2_order_spec fin order n)
    (hk:0≤k ∧ k≤n) (hm:all_order_prefix_marked n k order vis)
    (hc:phase2_prefix_complete g n k order vis) (hs:sid_correct_on_marked g n vis sid)
    (hl:sid_labels_in_order_prefix n k order vis sid) :
    ∀u v,(0≤u ∧ u<n) → Znth u vis 0≠0 → reachable g u v → (0≤v ∧ v<n) ∧ Znth v vis 0≠0 := by
  intro u v hu hum huv
  by_cases he:u=v
  · subst v; exact ⟨hu,hum⟩
  have hv : 0≤v ∧ v<n := hn ▸ (reachable_vvalid u v he huv).2
  refine ⟨hv,?_⟩
  by_contra hvz
  have hz:Znth v vis 0=0 := hvz
  rcases hl u hu hum with ⟨i,hi,hei⟩
  have hir := ho.2.2.2.2.2.1 i ⟨hi.1,by omega⟩
  have him := hm i hi
  have hrep := hs.2 u hu hum
  have hui : mutually_reachable g u (Znth i order 0) :=
    (hs.1 u hu hum _ hir him).1 (hei ▸ hrep.2.2.symm)
  have hiv := reachable_trans _ u v hui.2 huv
  have hci : phase2_prefix_complete g n i order vis := fun j w hj hw h => hc j w ⟨hj.1,by omega⟩ hw h
  have hmut := phase2_unvisited_reachable_mutual hp ho hci ⟨hi.1,by omega⟩ rfl hv hz hiv
  exact hc i v hi hv hmut hz

theorem marked_sid_update {g:AdjGraph} {vis sid:List Int} {n root value:Int}
    (hs:sid_correct_on_marked g n vis sid) (hlen:Zlength sid=n)
    (hr:0≤root ∧ root<n) (hz:Znth root vis 0=0) :
    sid_correct_on_marked g n vis (replace_Znth root value sid) := by
  have hkeep : ∀u,(0≤u ∧ u<n) → Znth u vis 0≠0 → Znth u (replace_Znth root value sid) 0=Znth u sid 0 := by
    intro u hu hm
    exact Znth_replace_Znth_Diff 0 sid root u value (by omega) (by omega)
      (by intro h; subst u; exact hm hz)
  constructor
  · intro u hu hum v hv hvm
    rw [hkeep u hu hum,hkeep v hv hvm]
    exact hs.1 u hu hum v hv hvm
  · intro u hu hum
    rw [hkeep u hu hum]
    rcases hs.2 u hu hum with ⟨hrange,hmarked,hself⟩
    exact ⟨hrange,hmarked,(hkeep _ hrange hmarked).trans hself⟩

theorem marked_labels_update {vis sid order:List Int} {n k root value:Int}
    (hl:sid_labels_in_order_prefix n k order vis sid) (hlen:Zlength sid=n)
    (hr:0≤root ∧ root<n) (hz:Znth root vis 0=0) :
    sid_labels_in_order_prefix n k order vis (replace_Znth root value sid) := by
  intro u hu hm
  rw [Znth_replace_Znth_Diff 0 sid root u value (by omega) (by omega)
    (by intro h; subst u; exact hm hz)]
  exact hl u hu hm
end
end Kosaraju
