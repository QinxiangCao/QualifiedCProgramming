import SimpleC.EE.LLM_bench.Algorithms.kosaraju.transpose_scatter
namespace Kosaraju
open AUXLib SumLib
noncomputable section

theorem csr_lo_mono {g:AdjGraph} {col row:List Int} (hw:csr_wf2_core g col row)
    {a b:Int} (ha:0≤a) (hab:a≤b) (hb:b≤g.adj_verts) : csr_lo a row≤csr_lo b row := by
  have step : ∀k:Nat,a+(k:Int)≤g.adj_verts → csr_lo a row≤csr_lo (a+(k:Int)) row := by
    intro k
    induction k with
    | zero => intro _; simp only [Nat.cast_zero,Int.add_zero]; exact le_refl _
    | succ k ih =>
      intro hk
      have hk' : a+(k:Int)≤g.adj_verts := by omega
      have hm := hw.2.2.2.2.2.2.1 (a+(k:Int)) ⟨by omega,by omega⟩
      change csr_lo (a+(k:Int)) row≤csr_lo (a+(k:Int)+1) row at hm
      have he:a+(↑(k+1):Int)=a+(k:Int)+1 := by omega
      rw [he]; exact le_trans (ih hk') hm
  have he:a+((b-a).toNat:Int)=b := by omega
  have h := step (b-a).toNat (by omega)
  rwa [he] at h

theorem csr_row_owner {g:AdjGraph} {col row:List Int} (hw:csr_wf2_core g col row)
    {a b t:Int} (ha:adj_vvalid g a) (hb:adj_vvalid g b)
    (hat:csr_lo a row≤t ∧ t<csr_hi a row) (hbt:csr_lo b row≤t ∧ t<csr_hi b row) : a=b := by
  change 0≤a ∧ a<g.adj_verts at ha
  change 0≤b ∧ b<g.adj_verts at hb
  by_cases he:a=b
  · exact he
  · by_cases hlt:a<b
    · have h:=csr_lo_mono hw (a:=a+1) (b:=b) (by omega) (by omega) (by omega)
      change csr_hi a row≤csr_lo b row at h
      omega
    · have h:=csr_lo_mono hw (a:=b+1) (b:=a) (by omega) (by omega) (by omega)
      change csr_hi b row≤csr_lo a row at h
      omega

theorem transpose_scatter_rows_from_prefix {n m:Int} {col rr pos cnt:List Int}
    (hl:Zlength rr=n+1) (hend:Znth n rr 0=m)
    (hp:transpose_prefix_inv n m n m rr cnt) (hc:transpose_count_values n m col cnt)
    (ho:transpose_prefix_offsets n n rr pos cnt) : transpose_scatter_rows n m col rr := by
  refine ⟨hl,?_,?_,?_⟩
  · unfold m_of; rw [hl,show n+1-1=n by omega]; exact hend
  · intro v hv
    unfold csr_hi
    rw [(ho.2.2.1 v hv).1,←hc v hv]
    have he:=sum_Z_range_extend_right 0 v (fun k => Znth k cnt 0) hv.1
    change zrange_sum_Znth 0 (v+1) cnt=zrange_sum_Znth 0 v cnt+Znth v cnt 0 at he
    by_cases hn:v+1=n
    · rw [hn,hend]; rw [hn,hp.1] at he; exact he
    · rw [(ho.2.2.1 (v+1) ⟨by omega,by omega⟩).1]; exact he
  · intro a b ha hb hab
    unfold csr_hi csr_lo
    rw [(ho.2.2.1 (a+1) ⟨by omega,by omega⟩).1,(ho.2.2.1 b hb).1]
    have he:=zrange_sum_Znth_split 0 (a+1) b cnt (by omega)
    have hn:=zrange_sum_Znth_nonneg (a+1) b cnt (fun k hk => hp.2.2.1 k ⟨by omega,by omega⟩)
    omega

theorem csr_row_cover {n j:Int} {row:List Int} (hn:0≤n)
    (hzero:csr_lo 0 row=0) (hlen:Zlength row=n+1) (hj:0≤j ∧ j<m_of row) :
    ∃u,(0≤u ∧ u<n) ∧ csr_lo u row≤j ∧ j<csr_hi u row := by
  have cover : ∀k:Nat,∀p,csr_lo 0 row≤p ∧ p<csr_lo (k:Int) row →
      ∃u,(0≤u ∧ u<(k:Int)) ∧ csr_lo u row≤p ∧ p<csr_hi u row := by
    intro k
    induction k with
    | zero => intro p hp; simp only [Nat.cast_zero] at hp; omega
    | succ k ih =>
      intro p hp
      by_cases h:p<csr_lo (k:Int) row
      · rcases ih p ⟨hp.1,h⟩ with ⟨u,hu,hup⟩
        exact ⟨u,⟨hu.1,by omega⟩,hup⟩
      · refine ⟨(k:Int),⟨by omega,by omega⟩,by omega,?_⟩
        simpa only [csr_hi,csr_lo,Nat.cast_add,Nat.cast_one] using hp.2
  have he:csr_lo n row=m_of row := by unfold csr_lo m_of; rw [hlen,show n+1-1=n by omega]
  have hn':(n.toNat:Int)=n := Int.toNat_of_nonneg hn
  have h := cover n.toNat j
  rw [hn',he,hzero] at h
  exact h hj

theorem csr1_faithful_of_transpose {g:AdjGraph} {n m:Int} {col row rr rc:List Int}
    (hn:g.adj_verts=n) (hf:csr2_faithful g col row)
    (hlo:∀u,adj_vvalid g u → 0≤csr_lo u row) (hhi:∀u,adj_vvalid g u → csr_hi u row≤m)
    (hr:transpose_scatter_rows n m col rr) (hc:transpose_scatter_contents g n m row col rr rc) :
    csr1_faithful g rc rr := by
  intro dst src hd hs
  have hd':0≤dst ∧ dst<n := hn ▸ hd
  have hs':0≤src ∧ src<n := hn ▸ hs
  constructor
  · intro hedge
    rcases (hf src dst hs hd).mp hedge with ⟨t,ht,hval⟩
    have hlo':=hlo src hs; have hhi':=hhi src hs
    rcases (hc.2 dst src hd' hs').mpr ⟨t,⟨by omega,by omega⟩,ht,hval⟩ with ⟨p,hp,hval⟩
    rw [←hr.2.2.1 dst hd'] at hp
    exact ⟨p,hp,hval⟩
  · rintro ⟨p,hp,hval⟩
    rw [hr.2.2.1 dst hd'] at hp
    rcases (hc.2 dst src hd' hs').mp ⟨p,hp,hval⟩ with ⟨t,_,ht,hcol⟩
    exact (hf src dst hs hd).mpr ⟨t,ht,hcol⟩

theorem transpose_spec_from_completed {g:AdjGraph} {n m:Int} {col row rc rr pos:List Int}
    (hn:1≤n) (hm:m=m_of row) (hcol:Zlength rc=m_of row) (hrr:Zlength rr=n+1)
    (hrzero:csr_lo 0 rr=0) (hw:csr_wf2_core g col row) (hf:csr2_faithful g col row)
    (hverts:g.adj_verts=n)
    (hi:transpose_scatter_inv n m (csr_lo n row) col rr pos)
    (hr:transpose_scatter_rows n m col rr)
    (hc:transpose_scatter_contents g n (csr_lo n row) row col rr rc) :
    transpose_spec g col row rc rr n := by
  have hend:csr_lo n row=m := by
    unfold csr_lo; rw [hm]; unfold m_of
    rw [hw.2.1,hverts,show n+1-1=n by omega]
  rw [hend] at hi hc
  have hlow:∀u,adj_vvalid g u → 0≤csr_lo u row := hw.2.2.2.1
  have hhigh:∀u,adj_vvalid g u → csr_hi u row≤m := by
    intro u hu; rw [hm]; exact hw.2.2.2.2.1 u hu
  refine ⟨hverts,hw.1,hm.symm.trans hr.2.1.symm,hf,?_,csr1_faithful_of_transpose hverts hf hlow hhigh hr hc⟩
  refine ⟨by omega,by have := hr.2.1; omega,hrzero,?_,?_,?_⟩
  · intro u hu
    have hu':0≤u ∧ u<n := hverts ▸ hu
    have hb:=hi.2.2.2 u hu'; have he:=hr.2.2.1 u hu'
    have hnn:=zrange_count_value_nonneg 0 m u col
    have hm':=hr.2.1
    unfold csr_lo; omega
  · intro u hu
    have hu':0≤u ∧ u<n := ⟨hu.1,by omega⟩
    have hv':0≤u+1 ∧ u+1<n := ⟨by omega,by omega⟩
    have hd:=hr.2.2.2 u (u+1) hu' hv' (by omega)
    have hh:=hr.2.2.1 (u+1) hv'
    have hnn:=zrange_count_value_nonneg 0 m (u+1) col
    unfold csr_lo at hd; omega
  · intro j hj
    rcases csr_row_cover (by omega : 0≤n) hrzero hrr hj with ⟨u,hu,huj⟩
    rw [hr.2.2.1 u hu] at huj
    have h:=hc.1 u j hu huj
    exact ⟨h.1,by omega⟩
end
end Kosaraju
