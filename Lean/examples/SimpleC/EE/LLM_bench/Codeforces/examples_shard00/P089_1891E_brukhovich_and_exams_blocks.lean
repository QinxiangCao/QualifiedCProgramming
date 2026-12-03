import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_scans

namespace CF00P089
open AUXLib
noncomputable section

theorem canonical_advance {a lengths : List Int} {lo hi : Int}
    (hp : CanonicalInteriorOneRunPrefix a lo lengths) (hle : lo ≤ hi)
    (hn : ∀ l r, InteriorOneBlock a l r → lo < r → r ≤ hi → False) :
    CanonicalInteriorOneRunPrefix a hi lengths := by
  rcases hp with ⟨starts,hl,hs,hb,hc⟩
  refine ⟨starts,hl,hs,?_,?_⟩
  · intro q hq
    have hh := hb q hq
    exact ⟨hh.1,by have := hh.2; omega⟩
  · intro l r hblock hr
    by_cases he : r ≤ lo
    · exact hc l r hblock he
    · exact (hn l r hblock (by omega) hr).elim

theorem canonical_skip_nonone {a lengths : List Int} {i : Int}
    (hp : CanonicalInteriorOneRunPrefix a i lengths) (hv : Znth i a 0 ≠ 1) :
    CanonicalInteriorOneRunPrefix a (i+1) lengths := by
  apply canonical_advance hp (by omega)
  intro l r hb hr hle
  have ho := hb.2.2.2.2 i (by have := hb.1; omega)
  exact hv ho

theorem canonical_close_leading {a lengths : List Int} {lo next : Int}
    (h : CanonicalOneRunScanState a lo next lengths) (hle : lo ≤ next) (hlo : lo ≤ 0) :
    CanonicalInteriorOneRunPrefix a next lengths := by
  apply canonical_advance h.1 hle
  intro l r hb hr hnext
  have ho := h.2 (l-1) (by have := hb.1; omega)
  exact hb.2.2.1 ho

theorem canonical_close_trailing {a lengths : List Int} {lo next : Int}
    (h : CanonicalOneRunScanState a lo next lengths) (hle : lo ≤ next) (hend : Zlength a ≤ next) :
    CanonicalInteriorOneRunPrefix a next lengths := by
  apply canonical_advance h.1 hle
  intro l r hb hr hnext
  have ho := h.2 r (by have := hb.2.1; omega)
  exact hb.2.2.2.1 ho

theorem interior_same_right {a : List Int} {l r l' : Int}
    (h : InteriorOneBlock a l r) (h' : InteriorOneBlock a l' r) : l=l' := by
  rcases lt_trichotomy l l' with hlt | he | hgt
  · have ho := h.2.2.2.2 (l'-1) (by have := h'.1; omega)
    exact (h'.2.2.1 ho).elim
  · exact he
  · have ho := h'.2.2.2.2 (l-1) (by have := h.1; omega)
    exact (h.2.2.1 ho).elim

theorem interior_same_left {a : List Int} {l r r' : Int}
    (h : InteriorOneBlock a l r) (h' : InteriorOneBlock a l r') : r=r' := by
  rcases lt_trichotomy r r' with hlt | he | hgt
  · have ho := h'.2.2.2.2 r (by have := h.1; omega)
    exact (h.2.2.2.1 ho).elim
  · exact he
  · have ho := h.2.2.2.2 r' (by have := h'.1; omega)
    exact (h'.2.2.2.1 ho).elim

theorem interior_new_closed {a : List Int} {lo next l r : Int}
    (hc : InteriorOneBlock a lo next) (hb : InteriorOneBlock a l r)
    (hr : lo < r ∧ r ≤ next) : l=lo ∧ r=next := by
  have he : r=next := by
    by_contra hn
    have ho := hc.2.2.2.2 r (by omega)
    exact hb.2.2.2.1 ho
  exact ⟨interior_same_right (he ▸ hb) hc,he⟩

end
end CF00P089
