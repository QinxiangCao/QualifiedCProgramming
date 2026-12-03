import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_kept
import Mathlib.Data.Int.LeastGreatest

namespace CF09P089
open AUXLib MaxMinLib

theorem max_sound {α : Type} {P : α → Prop} {f : α → Int} {v : Int}
    (h : max_value_of_subset (· ≤ ·) P f v) : (∀ x, P x → f x ≤ v) ∧ ∃ x, P x ∧ f x=v := by
  obtain ⟨x,⟨hx,hub⟩,he⟩ := h
  exact ⟨fun y hy => he ▸ hub y hy, x,hx,he⟩

theorem max_intro {α : Type} {P : α → Prop} {f : α → Int} {v : Int}
    (hub : ∀ x, P x → f x ≤ v) (hat : ∃ x, P x ∧ f x=v) : max_value_of_subset (· ≤ ·) P f v := by
  obtain ⟨x,hx,he⟩ := hat
  exact ⟨x,⟨hx,fun y hy => he ▸ hub y hy⟩,he⟩

theorem max_exists {α : Type} {P : α → Prop} {f : α → Int} {cap : Int}
    (hub : ∀ x, P x → f x ≤ cap) (hne : ∃ x, P x) : ∃ v, max_value_of_subset (· ≤ ·) P f v := by
  obtain ⟨x,hx⟩ := hne
  obtain ⟨v,⟨y,hy,he⟩,hm⟩ := Int.exists_greatest_of_bdd (P:=fun z => ∃ x, P x ∧ f x=z)
    ⟨cap,by rintro z ⟨x,hx,rfl⟩; exact hub x hx⟩ ⟨f x,x,hx,rfl⟩
  exact ⟨v,max_intro (fun x hx => hm (f x) ⟨x,hx,rfl⟩) ⟨y,hy,he⟩⟩

theorem max_unique {α : Type} {P : α → Prop} {f : α → Int} {u v : Int}
    (hu : max_value_of_subset (· ≤ ·) P f u) (hv : max_value_of_subset (· ≤ ·) P f v) : u=v := by
  obtain ⟨hub,⟨x,hx,he⟩⟩ := max_sound hu
  obtain ⟨hvb,⟨y,hy,hf⟩⟩ := max_sound hv
  have h1 := hub y hy
  have h2 := hvb x hx
  omega

theorem keep0_to_keep1 {a s : List Int} {d : Int} (h : Keep0List a s)
    (hd : 0 ≤ d ∧ d < Zlength a) (hb : ∀ p, 0 ≤ p ∧ p < Zlength s → Znth p s 0 < d) : Keep1List a d s := by
  refine ⟨hd,h.1,?_,?_⟩
  · intro p hp
    exact ⟨h.2.1 p hp,by have := hb p hp; omega⟩
  · intro p q hp hpq hq
    have hpb := hb p (by omega)
    have hqb := hb q (by omega)
    unfold KeyShift
    rw [if_neg (by omega : ¬d < Znth p s 0),if_neg (by omega : ¬d < Znth q s 0),add_zero,add_zero]
    exact h.2.2 p q hp hpq hq

theorem keep1_to_keep0 {a s : List Int} {d : Int} (h : Keep1List a d s)
    (hb : ∀ p, 0 ≤ p ∧ p < Zlength s → Znth p s 0 < d) : Keep0List a s := by
  refine ⟨h.2.1,fun p hp => (h.2.2.1 p hp).1,?_⟩
  intro p q hp hpq hq
  have hh := h.2.2.2 p q hp hpq hq
  have hpb := hb p (by omega)
  have hqb := hb q (by omega)
  unfold KeyShift at hh
  rw [if_neg (by omega : ¬d < Znth p s 0),if_neg (by omega : ¬d < Znth q s 0),add_zero,add_zero] at hh
  exact hh

theorem keep1_nil {a : List Int} {d : Int} (hd : 0 ≤ d ∧ d < Zlength a) : Keep1List a d [] := by
  apply keep0_to_keep1 (keep0_nil a) hd
  intro p hp
  change 0 ≤ p ∧ p < 0 at hp
  omega

theorem keep0_extend {a s : List Int} {j i : Int} (h : Keep0List a s) (hlast : Znth (Zlength s-1) s 0=j)
    (hi : 0 ≤ i ∧ i < Zlength a) (hji : j < i) (hkey : KeyAt a j ≤ KeyAt a i) : Keep0List a (s++[i]) := by
  apply keep0_snoc hi h
  · intro q hq
    have hh := inc_last_bound h.1 hq hlast
    omega
  · intro q hq
    by_cases he : q=Zlength s-1
    · rw [he,hlast]; exact hkey
    · have hh := h.2.2 q (Zlength s-1) hq.1 (by omega) (by omega)
      rw [hlast] at hh
      omega

theorem keep1_extend {a s : List Int} {d j i : Int} (h : Keep1List a d s) (hlast : Znth (Zlength s-1) s 0=j)
    (hi : 0 ≤ i ∧ i < Zlength a) (hji : j < i) (hdi : d < i)
    (hkey : KeyShift a d j ≤ KeyAt a i+1) : Keep1List a d (s++[i]) := by
  apply keep1_snoc hi (by omega) h
  · intro q hq
    have hh := inc_last_bound h.2.1 hq hlast
    omega
  · intro q hq
    have hh : KeyShift a d (Znth q s 0) ≤ KeyShift a d j := by
      by_cases he : q=Zlength s-1
      · rw [he,hlast]
      · have hqk := h.2.2.2 q (Zlength s-1) hq.1 (by omega) (by omega)
        simpa only [hlast] using hqk
    unfold KeyShift
    rw [if_pos hdi]
    exact le_trans hh hkey

theorem best1_exists {a s : List Int} {i : Int}
    (hs : (∃ d, Keep1List a d s ∧ d < i) ∧ 0 < Zlength s ∧ Znth (Zlength s-1) s 0=i) :
    ∃ v, Best1EndingAt a i v := by
  apply max_exists (cap:=Zlength a) ?_ ⟨s,hs⟩
  rintro t ⟨⟨d,hd,_⟩,_,_⟩
  have hh := keep1_card_bound hd
  omega

theorem unsnoc {s : List Int} (h : 0 < Zlength s) : ∃ pre i, s=pre++[i] := by
  rcases List.eq_nil_or_concat s with he | ⟨pre,i,he⟩
  · subst s; change 0 < (0 : Int) at h; omega
  · exact ⟨pre,i,by simpa only [List.concat_eq_append] using he⟩

theorem best0_bounds {a : List Int} {i v : Int} (h : Best0EndingAt a i v) : 1 ≤ v ∧ v ≤ i+1 := by
  obtain ⟨_,⟨s,⟨hk,hp,he⟩,hlen⟩⟩ := max_sound h
  have hh := inc_gap hk.1 (i:=0) (j:=Zlength s-1) (by omega) (by omega) (by omega)
  have hb := hk.2.1 0 (by omega)
  rw [he] at hh
  omega

theorem best1_bounds {a : List Int} {i v : Int} (h : Best1EndingAt a i v) : 1 ≤ v ∧ v ≤ i+1 := by
  obtain ⟨_,⟨s,⟨⟨d,hk,_⟩,hp,he⟩,hlen⟩⟩ := max_sound h
  have hh := inc_gap hk.2.1 (i:=0) (j:=Zlength s-1) (by omega) (by omega) (by omega)
  have hb := hk.2.2.1 0 (by omega)
  rw [he] at hh
  omega

end CF09P089
