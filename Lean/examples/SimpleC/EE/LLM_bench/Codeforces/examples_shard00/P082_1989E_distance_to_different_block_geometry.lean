import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_core

namespace CF00P082
open AUXLib MaxMinLib

def MaximalSameBlock (a : List Int) (lo hi anchor : Int) : Prop :=
  (0 ≤ lo ∧ lo ≤ anchor) ∧ (anchor < hi ∧ hi ≤ Zlength a) ∧
  (∀ q, lo ≤ q ∧ q < hi → Znth q a 0 = Znth anchor a 0) ∧
  (lo=0 ∨ Znth (lo-1) a 0 ≠ Znth anchor a 0) ∧
  (hi=Zlength a ∨ Znth hi a 0 ≠ Znth anchor a 0)

def BlockValue (n lo hi q : Int) : Int :=
  if lo=0 then hi-q else if hi=n then q-lo+1 else min (q-lo+1) (hi-q)

theorem block_outside {a : List Int} {lo hi anchor q r : Int}
    (h : MaximalSameBlock a lo hi anchor) (hq : lo ≤ q ∧ q < hi)
    (hr : Znth r a 0 ≠ Znth q a 0) : r < lo ∨ hi ≤ r := by
  by_contra hout
  apply hr
  exact (h.2.2.1 r (by omega)).trans (h.2.2.1 q hq).symm

theorem block_value_minimum {a : List Int} {lo hi anchor q : Int}
    (h : MaximalSameBlock a lo hi anchor) (hq : lo ≤ q ∧ q < hi)
    (houter : 0 < lo ∨ hi < Zlength a) :
    min_value_of_subset (· ≤ ·)
      (fun r : Int => (0 ≤ r ∧ r < Zlength a) ∧ Znth r a 0 ≠ Znth q a 0)
      (fun r => |q-r|) (BlockValue (Zlength a) lo hi q) := by
  have hlo := h.1
  have hhi := h.2.1
  have hqa := h.2.2.1 q hq
  have hleft (hl : 0 < lo) : Znth (lo-1) a 0 ≠ Znth q a 0 := by
    rw [hqa]
    rcases h.2.2.2.1 with he | he
    · omega
    · exact he
  have hright (hh : hi < Zlength a) : Znth hi a 0 ≠ Znth q a 0 := by
    rw [hqa]
    rcases h.2.2.2.2 with he | he
    · omega
    · exact he
  have make_left (hl : 0 < lo) (hv : BlockValue (Zlength a) lo hi q = q-lo+1)
      (hmin : hi < Zlength a → q-lo+1 ≤ hi-q) :
      min_value_of_subset (· ≤ ·)
        (fun r : Int => (0 ≤ r ∧ r < Zlength a) ∧ Znth r a 0 ≠ Znth q a 0)
        (fun r => |q-r|) (BlockValue (Zlength a) lo hi q) := by
    refine ⟨lo-1, ⟨⟨⟨by omega, by omega⟩, hleft hl⟩, ?_⟩, ?_⟩
    · intro r hr
      dsimp only
      rw [abs_of_nonneg (show 0 ≤ q-(lo-1) by omega)]
      rcases block_outside h hq hr.2 with hrlo | hrhi
      · rw [abs_of_nonneg (show 0 ≤ q-r by omega)]; omega
      · rw [abs_of_nonpos (show q-r ≤ 0 by omega)]
        have hm := hmin (by omega)
        omega
    · dsimp only
      rw [abs_of_nonneg (show 0 ≤ q-(lo-1) by omega), hv]; omega
  have make_right (hh : hi < Zlength a) (hv : BlockValue (Zlength a) lo hi q = hi-q)
      (hmin : 0 < lo → hi-q ≤ q-lo+1) :
      min_value_of_subset (· ≤ ·)
        (fun r : Int => (0 ≤ r ∧ r < Zlength a) ∧ Znth r a 0 ≠ Znth q a 0)
        (fun r => |q-r|) (BlockValue (Zlength a) lo hi q) := by
    refine ⟨hi, ⟨⟨⟨by omega, hh⟩, hright hh⟩, ?_⟩, ?_⟩
    · intro r hr
      dsimp only
      rw [abs_of_nonpos (show q-hi ≤ 0 by omega)]
      rcases block_outside h hq hr.2 with hrlo | hrhi
      · rw [abs_of_nonneg (show 0 ≤ q-r by omega)]
        have hm := hmin (by omega)
        omega
      · rw [abs_of_nonpos (show q-r ≤ 0 by omega)]; omega
    · dsimp only
      rw [abs_of_nonpos (show q-hi ≤ 0 by omega), hv]; omega
  by_cases hz : lo=0
  · apply make_right (by omega) (by simp only [BlockValue, hz, ite_true])
    intro hh; omega
  · by_cases he : hi=Zlength a
    · apply make_left (by omega) (by simp only [BlockValue, hz, he, ite_false, ite_true])
      intro hh; omega
    · rcases le_total (q-lo+1) (hi-q) with hl | hr
      · exact make_left (by omega) (by simp only [BlockValue, hz, he, ite_false, min_eq_left hl]) (fun _ => hl)
      · exact make_right (by omega) (by simp only [BlockValue, hz, he, ite_false, min_eq_right hr]) (fun _ => hr)

theorem minimum_value_unique {X : Int → Prop} {f : Int → Int} {u v : Int}
    (hu : min_value_of_subset (· ≤ ·) X f u) (hv : min_value_of_subset (· ≤ ·) X f v) : u=v := by
  obtain ⟨a, ⟨ha, hmin⟩, hea⟩ := hu
  obtain ⟨b, ⟨hb, hmin'⟩, heb⟩ := hv
  have h1 := hmin b hb
  have h2 := hmin' a ha
  omega

theorem distance_block_value {a b : List Int} {lo hi anchor q : Int}
    (hd : DistanceArray a b) (h : MaximalSameBlock a lo hi anchor) (hq : lo ≤ q ∧ q < hi)
    (houter : 0 < lo ∨ hi < Zlength a) : Znth q b 0 = BlockValue (Zlength a) lo hi q := by
  exact minimum_value_unique (hd.2 q (by have := h.1; have := h.2.1; omega))
    (block_value_minimum h hq houter)

theorem distance_entry_bounds {a b : List Int} {q : Int} (h : DistanceArray a b)
    (hq : 0 ≤ q ∧ q < Zlength a) : 0 < Znth q b 0 ∧ Znth q b 0 < Zlength a := by
  obtain ⟨r, ⟨⟨hr, hne⟩, _⟩, he⟩ := h.2 q hq
  have hqr : q ≠ r := by intro hh; subst r; exact hne rfl
  rw [←he]
  constructor
  · exact abs_pos.mpr (by omega)
  · rw [abs_lt]; omega

end CF00P082
