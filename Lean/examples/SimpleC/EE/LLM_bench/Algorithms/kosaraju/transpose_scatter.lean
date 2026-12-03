import SimpleC.EE.LLM_bench.Algorithms.kosaraju.transpose_prefix
namespace Kosaraju
open AUXLib SumLib
noncomputable section

theorem transpose_scatter_contents_start (g:AdjGraph) (n:Int) (row col rr rc:List Int) :
    transpose_scatter_contents g n 0 row col rr rc := by
  constructor
  · intro dst p hd hp
    rw [zrange_count_value_zero] at hp
    unfold csr_lo at hp
    omega
  · intro dst src hd hs
    constructor
    · rintro ⟨p,hp,_⟩
      rw [zrange_count_value_zero] at hp
      unfold csr_lo at hp
      omega
    · rintro ⟨t,ht,_⟩; omega

theorem transpose_old_slot {n m j v dst p:Int} {col rr pos:List Int}
    (hi:transpose_scatter_inv n m j col rr pos) (hr:transpose_scatter_rows n m col rr)
    (hv:0≤v ∧ v<n) (hd:0≤dst ∧ dst<n) (hj:0≤j ∧ j<m) (hit:Znth j col 0=v)
    (hp:csr_lo dst rr≤p ∧ p<Znth dst rr 0+zrange_count_value 0 j dst col) :
    (0≤p ∧ p<m) ∧ p≠Znth v pos 0 := by
  have hbd:=hi.2.2.2 dst hd
  have hm:=zrange_count_value_mono 0 j m dst col ⟨hj.1,le_of_lt hj.2⟩
  have hpos:=hi.2.2.1 v hv
  have hnn:=zrange_count_value_nonneg 0 j v col
  have he:=zrange_count_value_extend_hit 0 j v col hj.1 hit
  have hm':=zrange_count_value_mono 0 (j+1) m v col (by omega)
  have hhd:=hr.2.2.1 dst hd
  have hhv:=hr.2.2.1 v hv
  unfold csr_lo at hp
  refine ⟨⟨by omega,by omega⟩,?_⟩
  by_cases h:dst=v
  · subst dst; omega
  · by_cases hlt:dst<v
    · have hdis:=hr.2.2.2 dst v hd hv hlt
      unfold csr_lo at hdis
      omega
    · have hdis:=hr.2.2.2 v dst hv hd (by omega)
      unfold csr_lo at hdis
      omega

theorem transpose_slot_step {n m j v dst p:Int} {col rr pos:List Int}
    (hi:transpose_scatter_inv n m j col rr pos) (hv:0≤v ∧ v<n)
    (hj:0≤j) (hit:Znth j col 0=v) :
    (csr_lo dst rr≤p ∧ p<Znth dst rr 0+zrange_count_value 0 (j+1) dst col) ↔
    (csr_lo dst rr≤p ∧ p<Znth dst rr 0+zrange_count_value 0 j dst col) ∨
      (dst=v ∧ p=Znth v pos 0) := by
  rw [zrange_count_value_extend 0 j dst col hj]
  by_cases h:dst=v
  · subst dst
    rw [if_pos hit]
    have hp:=hi.2.2.1 v hv
    have hn:=zrange_count_value_nonneg 0 j v col
    unfold csr_lo
    constructor <;> intro hh
    · by_cases he:p=Znth v pos 0
      · exact Or.inr ⟨rfl,he⟩
      · exact Or.inl ⟨hh.1,by omega⟩
    · rcases hh with hh|⟨_,rfl⟩ <;> omega
  · rw [if_neg (by intro he; exact h (he.symm.trans hit)),Int.add_zero]
    exact ⟨Or.inl,fun hh => hh.elim id (fun h' => False.elim (h h'.1))⟩

theorem transpose_scatter_contents_step {g:AdjGraph} {n m j u v:Int} {row col rr pos rc:List Int}
    (hi:transpose_scatter_inv n m j col rr pos) (hr:transpose_scatter_rows n m col rr)
    (hc:transpose_scatter_contents g n j row col rr rc) (hl:m≤Zlength rc)
    (owner:∀a b t,(0≤a ∧ a<n) → (0≤b ∧ b<n) →
      (csr_lo a row≤t ∧ t<csr_hi a row) → (csr_lo b row≤t ∧ t<csr_hi b row) → a=b)
    (hu:0≤u ∧ u<n) (hv:0≤v ∧ v<n) (hj:0≤j ∧ j<m)
    (hrow:csr_lo u row≤j ∧ j<csr_hi u row) (hit:Znth j col 0=v) :
    transpose_scatter_contents g n (j+1) row col rr (replace_Znth (Znth v pos 0) u rc) := by
  have hb:=transpose_scatter_inv_current_bound hi hv hj hit
  have hidx:0≤Znth v pos 0 ∧ Znth v pos 0<Zlength rc := ⟨hb.1,by omega⟩
  have oldread : ∀dst p,(0≤dst ∧ dst<n) →
      (csr_lo dst rr≤p ∧ p<Znth dst rr 0+zrange_count_value 0 j dst col) →
      Znth p (replace_Znth (Znth v pos 0) u rc) 0=Znth p rc 0 := by
    intro dst p hd hp
    have h:=transpose_old_slot hi hr hv hd hj hit hp
    exact Znth_replace_Znth_Diff 0 rc (Znth v pos 0) p u hidx ⟨h.1.1,by omega⟩ (Ne.symm h.2)
  constructor
  · intro dst p hd hp
    rcases (transpose_slot_step hi hv hj.1 hit).mp hp with hp|⟨rfl,rfl⟩
    · rw [oldread dst p hd hp]; exact hc.1 dst p hd hp
    · rw [Znth_replace_Znth_Same 0 rc _ u hidx]; exact hu
  · intro dst src hd hs
    constructor
    · rintro ⟨p,hp,hval⟩
      rcases (transpose_slot_step hi hv hj.1 hit).mp hp with hp|⟨rfl,rfl⟩
      · rw [oldread dst p hd hp] at hval
        rcases (hc.2 dst src hd hs).mp ⟨p,hp,hval⟩ with ⟨t,ht,htrow,htcol⟩
        exact ⟨t,⟨ht.1,by omega⟩,htrow,htcol⟩
      · rw [Znth_replace_Znth_Same 0 rc _ u hidx] at hval
        subst src
        exact ⟨j,⟨hj.1,by omega⟩,hrow,hit⟩
    · rintro ⟨t,ht,htrow,htcol⟩
      by_cases he:t=j
      · subst t
        have hdst:dst=v := htcol.symm.trans hit
        have hsrc:src=u := owner src u j hs hu htrow hrow
        refine ⟨Znth v pos 0,(transpose_slot_step hi hv hj.1 hit).mpr (Or.inr ⟨hdst,rfl⟩),?_⟩
        rw [Znth_replace_Znth_Same 0 rc _ u hidx]
        exact hsrc.symm
      · rcases (hc.2 dst src hd hs).mpr ⟨t,⟨ht.1,by omega⟩,htrow,htcol⟩ with ⟨p,hp,hval⟩
        exact ⟨p,(transpose_slot_step hi hv hj.1 hit).mpr (Or.inl hp),(oldread dst p hd hp).trans hval⟩
end
end Kosaraju
