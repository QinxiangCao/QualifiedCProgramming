import SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs1_schedule
import SimpleC.EE.LLM_bench.Algorithms.kosaraju.transpose_final
namespace Kosaraju
open AUXLib SumLib GraphLib MonadLib MonadLib.MonadErr
noncomputable section

theorem csr_wf1_of_transpose {g:AdjGraph} {col row rc rr vis fin:List Int} {n:Int}
    (hs:transpose_spec g col row rc rr n) (hw:csr_wf2_core g col row)
    (hv:Zlength vis=n) (hf:Zlength fin=n) : csr_wf1 g rc rr vis fin := by
  have hl:=hs.2.2.2.2.1
  have hn:=hs.1
  refine ⟨hs.2.1,hl.1,by omega,by omega,hl.2.1,?_,?_,hl.2.2.2.2.2,?_,?_⟩
  · intro u hu; exact (hl.2.2.2.1 u hu).1
  · intro u hu; exact (hl.2.2.2.1 u hu).2.2
  · intro u hu; exact (hl.2.2.2.1 u hu).2.1
  · rw [←hs.2.2.1]; exact hw.2.2.2.2.2.2.2

theorem pre_sequence_initial {g:AdjGraph} {col row vis fin:List Int} {n:Int}
    (hn:g.adj_verts=n) (hp:0≤n) (hv:Zlength vis=n) (hf:Zlength fin=n)
    (hz:∀v,0≤v ∧ v<n → Znth v vis 0=0) :
    pre_dfs1_sequence_initial g col row vis fin n init_st := by
  refine ⟨rfl,⟨?_,?_,⟨by omega,by omega⟩,by omega,rfl,?_,?_,?_⟩,hv,hz⟩
  · intro v hv
    change False ↔ Znth v vis 0≠0
    rw [hz v (hn ▸ hv)]
    exact ⟨False.elim,fun h => h rfl⟩
  · intro v hv hh; exact hh
  · intro t ht; omega
  · intro v hv hh; exact False.elim (hh rfl)
  · intro v hv; rfl

theorem phase1_sequence_init {g:AdjGraph} {col row rc rr vis fin:List Int} {n:Int}
    (hs:transpose_spec g col row rc rr n) (hw:csr_wf2_core g col row)
    (hv:Zlength vis=n) (hf:Zlength fin=n) (hp:0≤n)
    (hz:∀v,0≤v ∧ v<n → Znth v vis 0=0) :
    phase1_sequence_refinement g rc rr vis fin vis fin 0 n 0 := by
  have hpre:=pre_sequence_initial (col:=rc) (row:=rr) hs.1 hp hv hf hz
  have hn:=hs.1
  refine ⟨⟨csr_wf1_of_transpose hs hw hv hf,hs.2.2.2.2.2,by omega,by omega⟩,
    (count_nonzero_bounds vis).1,init_st,hpre.2.1,?_,?_⟩
  · simpa only [Int.sub_zero] using dfs_finish_schedule_noerr g hs.2.1 n hs.1 hp
  · intro r t hrun
    exact ⟨init_st,hpre,by simpa only [Int.sub_zero] using hrun⟩

theorem phase1_sequence_done_state {g:AdjGraph} {col row vis fin vis0 fin0:List Int} {clock n:Int}
    (h:phase1_sequence_refinement g col row vis fin vis0 fin0 clock n n) :
    ∃s,pre_dfs1_sequence g col row vis fin clock s ∧
      (dfs_finish_schedule g 0 n).nrm init_st () s := by
  rcases h.2.2 with ⟨s,hp,hs⟩
  rw [dfs_finish_schedule_done g n (n-n) (by omega)] at hs
  rcases (wp_ret _ _ s).mp hs with ⟨a,ha,hr⟩
  rw [ha.1] at hr
  exact ⟨s,hp,hr⟩
end
end Kosaraju
