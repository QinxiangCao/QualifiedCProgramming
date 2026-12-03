import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_greedy_bounds
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_counting

namespace CF00P089
open AUXLib
noncomputable section
open Classical
set_option maxHeartbeats 500000

theorem take_shift_sum (m : Nat) : ∀ x xs, mono_nondec (x::xs) → m ≤ xs.length →
    ListLib.sum ((x::xs).take m) ≤ ListLib.sum (xs.take m) := by
  induction m with
  | zero => intro x xs hm hl; exact le_refl _
  | succ m ih =>
    intro x xs hm hl
    cases xs with
    | nil => simp only [List.length_nil] at hl; omega
    | cons y ys =>
      obtain ⟨hhead,htail⟩ := (mono_nondec_cons x (y::ys)).mp hm
      have hxy := (Forall.iff_forall_mem.mp hhead) y (List.mem_cons_self ..)
      have hs := ih y ys htail (by simp only [List.length_cons] at hl; omega)
      change x+ListLib.sum ((y::ys).take m) ≤ y+ListLib.sum (ys.take m)
      omega

theorem nodup_indices_length {qs : List Int} {n : Int}
    (hn : 0 ≤ n) (hnd : qs.Nodup) (hb : ∀ q ∈ qs, 0 ≤ q ∧ q < n) : Zlength qs ≤ n := by
  have hsub : qs.toFinset ⊆ Finset.Ico 0 n := by
    intro q hq
    exact Finset.mem_Ico.mpr (hb q (List.mem_toFinset.mp hq))
  have hc := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hnd] at hc
  have hi := Int.card_Ico_of_le 0 n hn
  change (qs.length : Int) ≤ n
  omega

theorem selected_tail_values (x : Int) (xs qs : List Int)
    (hp : ∀ q ∈ qs, 1 ≤ q) :
    qs.map (fun q => Znth q (x::xs) 0)=(qs.map (fun q => q-1)).map (fun q => Znth q xs 0) := by
  rw [List.map_map]
  apply List.map_congr_left
  intro q hq
  exact Znth_cons 0 q x xs (by have := hp q hq; omega)

theorem sorted_take_below_selected (xs : List Int) : ∀ qs : List Int,
    mono_nondec xs → qs.Nodup → (∀ q ∈ qs, 0 ≤ q ∧ q < Zlength xs) →
    ListLib.sum (xs.take qs.length) ≤ ListLib.sum (qs.map (fun q => Znth q xs 0)) := by
  induction xs with
  | nil =>
    intro qs hm hnd hb
    have he : qs=[] := by
      cases qs with
      | nil => rfl
      | cons q qs => have hh := hb q (List.mem_cons_self ..); have hz : Zlength ([] : List Int)=0 := rfl; omega
    subst qs
    exact le_refl _
  | cons x xs ih =>
    intro qs hm hnd hb
    have htail := ((mono_nondec_cons x xs).mp hm).2
    by_cases hz : (0 : Int) ∈ qs
    · let rest := qs.erase 0
      have hperm : qs.Perm (0::rest) := List.perm_cons_erase hz
      have hrnd : rest.Nodup := hnd.erase 0
      have hrzero : (0 : Int) ∉ rest := (List.nodup_cons.mp (hperm.nodup_iff.mp hnd)).1
      have hrb : ∀ q ∈ rest, 1 ≤ q ∧ q < Zlength (x::xs) := by
        intro q hq
        have hq' : q ∈ qs := List.mem_of_mem_erase hq
        have hh := hb q hq'
        have hn : q ≠ 0 := by intro he; subst q; exact hrzero hq
        omega
      let tail := rest.map (fun q => q-1)
      have htnd : tail.Nodup := List.Nodup.map (by intro q r he; dsimp only at he; omega) hrnd
      have htb : ∀ q ∈ tail, 0 ≤ q ∧ q < Zlength xs := by
        intro q hq
        obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
        have hh := hrb r hr
        rw [Zlength_cons] at hh
        omega
      have hi := ih tail htail htnd htb
      have hlen : qs.length=tail.length+1 := by
        have hh := hperm.length_eq
        simpa only [List.length_cons,List.length_map,tail] using hh
      have hvalues : ListLib.sum (qs.map (fun q => Znth q (x::xs) 0))=
          x+ListLib.sum (tail.map (fun q => Znth q xs 0)) := by
        have hh := (hperm.map (fun q => Znth q (x::xs) 0)).sum_eq
        rw [←sum_list_sum,←sum_list_sum] at hh
        rw [hh]
        change Znth 0 (x::xs) 0+ListLib.sum (rest.map (fun q => Znth q (x::xs) 0))=_
        rw [Znth0_cons,selected_tail_values x xs rest (fun q hq => (hrb q hq).1)]
      rw [hlen,hvalues]
      change x+ListLib.sum (xs.take tail.length) ≤ x+ListLib.sum (tail.map (fun q => Znth q xs 0))
      omega
    · let tail := qs.map (fun q => q-1)
      have hpos : ∀ q ∈ qs, 1 ≤ q := by
        intro q hq
        have hh := hb q hq
        have hn : q ≠ 0 := by intro he; subst q; exact hz hq
        omega
      have htnd : tail.Nodup := List.Nodup.map (by intro q r he; dsimp only at he; omega) hnd
      have htb : ∀ q ∈ tail, 0 ≤ q ∧ q < Zlength xs := by
        intro q hq
        obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
        have hh := hb r hr
        have hp := hpos r hr
        rw [Zlength_cons] at hh
        omega
      have hi := ih tail htail htnd htb
      have hlen : tail.length=qs.length := List.length_map ..
      have hbound := nodup_indices_length (Zlength_nonneg xs) htnd htb
      have hlength : qs.length ≤ xs.length := by change (tail.length : Int) ≤ (xs.length : Int) at hbound; omega
      have hs := take_shift_sum qs.length x xs hm hlength
      rw [selected_tail_values x xs qs hpos]
      rw [hlen] at hi
      exact hs.trans hi

theorem sorted_prefix_below_selected {xs qs : List Int}
    (hm : ListLib.increasing xs) (hnd : qs.Nodup) (hb : ∀ q ∈ qs, 0 ≤ q ∧ q < Zlength xs) :
    ListLib.sum (sublist 0 (Zlength qs) xs) ≤ ListLib.sum (qs.map (fun q => Znth q xs 0)) := by
  have he : sublist 0 (Zlength qs) xs=xs.take qs.length := by
    simp only [sublist,Zlength,Int.toNat_zero,List.drop_zero,Int.toNat_natCast]
    rfl
  rw [he]
  exact sorted_take_below_selected xs qs ((mono_nondec_iff_increasing xs).mpr hm) hnd hb

end
end CF00P089
