import SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_sequence_done
import SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_phase2_step
namespace Kosaraju
open AUXLib SumLib GraphLib MonadLib MonadLib.MonadErr
noncomputable section

theorem csr_wf2_of_core {g:AdjGraph} {col row vis sid:List Int}
    (hc:csr_wf2_core g col row) (hv:Zlength vis=g.adj_verts) (hs:Zlength sid=g.adj_verts) :
    csr_wf2 g col row vis sid := ⟨hc.1,hc.2.1,hv,hs,hc.2.2⟩

theorem phase2_order_reverse {fin order:List Int} {n:Int} (hl:Zlength fin=n)
    (hv:order_entries_in_range n fin) (hd:list_prefix_no_dup n fin) (hc:fin_sequence_covers_range n fin)
    (hn:n≤2147483647) (hr:∀i,0≤i ∧ i<n → Znth i order 0=Znth (n-1-i) fin 0) :
    phase2_order_spec fin order n := by
  refine ⟨hl,?_,hd,hc,hr,?_,?_,?_⟩
  · intro i hi; have := hv i hi; omega
  · intro i hi; rw [hr i hi]; exact hv (n-1-i) ⟨by omega,by omega⟩
  · intro v hv
    rcases hc v hv with ⟨i,hi,he⟩
    refine ⟨n-1-i,⟨by omega,by omega⟩,?_⟩
    rw [hr (n-1-i) ⟨by omega,by omega⟩,show n-1-(n-1-i)=i by omega]; exact he
  · intro i j hi hj he
    rw [hr i hi,hr j hj] at he
    have h:=hd (n-1-i) (n-1-j) ⟨by omega,by omega⟩ ⟨by omega,by omega⟩ he
    omega

theorem phase2_initial {g:AdjGraph} {col row vis1 fin vis0 fin0 order vis2 sid:List Int} {clock n:Int}
    (hg:AdjGraphValid g) (hn:g.adj_verts=n) (hp:1≤n) (hmax:n≤2147483647)
    (hphase:phase1_sequence_refinement g col row vis1 fin vis0 fin0 clock n n)
    (ho:Zlength order=n) (hv:Zlength vis2=n) (hs:Zlength sid=n)
    (hz:∀v,0≤v ∧ v<n → Znth v vis2 0=0)
    (hr:∀i,0≤i ∧ i<n → Znth i order 0=Znth (n-1-i) fin 0) :
    phase2_sequence_residual_refinement g fin order vis1 vis2 sid clock n 0 := by
  have hf:=phase1_sequence_finished hg hn (by omega) hphase
  have hflen:Zlength fin=n := hphase.1.1.2.2.2.1.trans hn
  have hvlen:Zlength vis1=n := hphase.1.1.2.2.1.trans hn
  have horder:=phase2_order_reverse hflen hf.2.2.2.1 hf.2.1 hf.2.2.1 hmax hr
  refine ⟨hflen,ho,hvlen,hv,hs,⟨by omega,by have := hf.1; omega⟩,hr,horder.2.2.2.2.2.1,
    hf.2.2.2.2.1,⟨by omega,by omega⟩,hf.2.2.2.2.2,horder,?_,?_,?_,?_,?_⟩
  · intro i hi; omega
  · intro i w hi; omega
  · constructor
    · intro u hu hm; exact False.elim (hm (hz u hu))
    · intro u hu hm; exact False.elim (hm (hz u hu))
  · intro v hv hm; exact False.elim (hm (hz v hv))
  · intro h; omega
end
end Kosaraju
