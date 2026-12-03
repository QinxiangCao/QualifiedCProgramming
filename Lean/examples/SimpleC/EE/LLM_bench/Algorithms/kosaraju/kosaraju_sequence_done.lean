import SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_initial
import SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_phase1_order
namespace Kosaraju
open AUXLib SumLib GraphLib MonadLib MonadLib.MonadErr
noncomputable section

theorem fin_sequence_full_clock {g:AdjGraph} {fin:List Int} {clock:Int} {s:KSt}
    (hf:fin_sequence_rep g fin clock s) (hfinish:∀v,adj_vvalid g v → s.finish v≠0) :
    clock=g.adj_verts := by
  let verts := (List.range g.adj_verts.toNat).map Int.ofNat
  have hnodup:verts.Nodup := List.Pairwise.map Int.ofNat (fun _ _ hneq he => hneq (Int.ofNat.inj he)) List.nodup_range
  have hsubset:verts ⊆ fin.take clock.toNat := by
    intro v hv
    rcases List.mem_map.mp hv with ⟨i,hi,rfl⟩
    have hi':i<g.adj_verts.toNat := List.mem_range.mp hi
    have hvi:adj_vvalid g (Int.ofNat i) := by
      change 0≤Int.ofNat i ∧ Int.ofNat i<g.adj_verts
      simp only [Int.ofNat_eq_coe]; have := hf.1; omega
    rcases hf.2.2.2.2.1 _ hvi (hfinish _ hvi) with ⟨t,ht,he⟩
    apply List.mem_take_iff_getElem.mpr
    have hlen:t.toNat<fin.length := by
      have hl:=hf.2.1; have hb:=hf.1
      simp only [Zlength,Int.ofNat_eq_coe] at hl; omega
    refine ⟨t.toNat,by have hb:=hf.1; omega,?_⟩
    change fin.getD t.toNat 0=Int.ofNat i at he
    simpa only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hlen,Option.getD_some] using he
  have hlength:=List.Subperm.length_le (List.subperm_of_subset hnodup hsubset)
  change ((List.range g.adj_verts.toNat).map Int.ofNat).length≤(fin.take clock.toNat).length at hlength
  simp only [List.length_map,List.length_range,List.length_take] at hlength
  have hb:=hf.1; omega

theorem fin_sequence_prefix_nodup {g:AdjGraph} {fin:List Int} {clock:Int} {s:KSt}
    (hf:fin_sequence_rep g fin clock s) : list_prefix_no_dup clock fin := by
  intro i j hi hj he
  have hfi:=(hf.2.2.2.1 i hi).2
  have hfj:=(hf.2.2.2.1 j hj).2
  rw [he] at hfi
  omega

theorem phase1_sequence_finished {g:AdjGraph} {col row vis fin vis0 fin0:List Int} {clock n:Int}
    (hg:AdjGraphValid g) (hn:g.adj_verts=n) (hp:0≤n)
    (h:phase1_sequence_refinement g col row vis fin vis0 fin0 clock n n) :
    clock=n ∧ list_prefix_no_dup n fin ∧ fin_sequence_covers_range n fin ∧
      order_entries_in_range n fin ∧ (∀v,0≤v ∧ v<n → Znth v vis 0≠0) ∧ phase1_order_graph g fin n := by
  rcases phase1_sequence_done_state h with ⟨s,hpre,hrun⟩
  have hd:=phase1_schedule_done hg hn hp hrun
  have hfinish:∀v,adj_vvalid g v → s.finish v≠0 := fun v hv => hd.1.finished v (hd.2 v hv)
  have hclock:clock=n := (fin_sequence_full_clock hpre.2.2 hfinish).trans hn
  have hseq:=hpre.2.2
  have hcover:fin_sequence_covers_range n fin := by
    intro v hv
    have hvg:adj_vvalid g v := ⟨hv.1,by omega⟩
    rcases hseq.2.2.2.2.1 v hvg (hfinish v hvg) with ⟨i,hi,he⟩
    exact ⟨i,⟨hi.1,by omega⟩,he⟩
  refine ⟨hclock,?_,hcover,?_,?_,?_⟩
  · rw [←hclock]; exact fin_sequence_prefix_nodup hseq
  · intro i hi
    have hv:=(hseq.2.2.2.1 i ⟨hi.1,by omega⟩).1
    change 0≤Znth i fin 0 ∧ Znth i fin 0<g.adj_verts at hv
    exact ⟨hv.1,by omega⟩
  · intro v hv
    have hvg:adj_vvalid g v := ⟨hv.1,by omega⟩
    exact (hpre.1 v hvg).mp (hd.2 v hvg)
  · intro root v hroot hv hr hnr
    have hrg:adj_vvalid g root := ⟨hroot.1,by omega⟩
    have hvg:adj_vvalid g v := ⟨hv.1,by omega⟩
    rcases hd.1.ordered v root (hd.2 v hvg) (hd.2 root hrg) hr hnr with ⟨c,hmut,hlt⟩
    have hcg:adj_vvalid g c := by
      by_cases he:v=c
      · exact he ▸ hvg
      · exact (reachable_vvalid v c he hmut.1).2
    rcases hseq.2.2.2.2.1 root hrg (hfinish root hrg) with ⟨rp,hrp,her⟩
    rcases hseq.2.2.2.2.1 c hcg (hfinish c hcg) with ⟨cp,hcp,hec⟩
    change 0≤c ∧ c<g.adj_verts at hcg
    have hrtime:=(hseq.2.2.2.1 rp hrp).2
    have hctime:=(hseq.2.2.2.1 cp hcp).2
    rw [her] at hrtime
    rw [hec] at hctime
    refine ⟨c,⟨hcg.1,by omega⟩,hmut,rp,cp,⟨hrp.1,by omega⟩,⟨hcp.1,by omega⟩,her,hec,?_⟩
    omega
end
end Kosaraju
