import ListLib.Base.Positional
import ListLib.General.Length
import SimpleC.SL.LeanPrinterPrelude
import AUXLib.ListLib
namespace SimpleC.EE.LLM_bench.Algorithms.decimal_digits
open AUXLib
def DecimalRowValues (rows : List (List Int)) (lengths : List Int) : List Int :=
  (List.zip rows lengths).map fun rowLength =>
    (sublist 0 rowLength.2 rowLength.1).foldl (fun value digit => 10 * value + digit) 0
end SimpleC.EE.LLM_bench.Algorithms.decimal_digits

namespace SimpleC.EE.LLM_bench.Algorithms.decimal_digits
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
private noncomputable abbrev intArray := naive_C_Rules.IntArray
private noncomputable abbrev array2 := naive_C_Rules.IntArray2

attribute [local irreducible]
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.full
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.seg
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.undef_full
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.undef_seg

theorem decimal_rows_lengths_from_map (rows : List (List Int)) (width : Int)
    (h : Forall (Eq width) (rows.map Zlength)) : Forall (fun row => Zlength row = width) rows := by
  rw [Forall.iff_forall_mem] at h ⊢
  intro row hr
  exact (h (Zlength row) (List.mem_map.mpr ⟨row, hr, rfl⟩)).symm

theorem decimal_rows_flat_length (rows : List (List Int)) (width : Int)
    (h : Forall (fun row => Zlength row = width) rows) :
    Zlength rows.flatten = Zlength rows * width := by
  induction rows with
  | nil => simp [Zlength_nil]
  | cons row rows ih =>
    have hr : Zlength row = width := h.mem (by simp)
    have ht : Forall (fun row => Zlength row = width) rows :=
      Forall.iff_forall_mem.mpr (by intro r hm; exact h.mem (by simp [hm]))
    rw [List.flatten_cons, Zlength_app, hr, ih ht, Zlength_cons]
    ring

theorem decimal_rows_flat_row (rows : List (List Int)) (width i : Int)
    (hw : 0 ≤ width) (h : Forall (fun row => Zlength row = width) rows)
    (hi : 0 ≤ i ∧ i < Zlength rows) :
    Znth i rows [] = sublist (i*width) ((i+1)*width) rows.flatten := by
  induction rows generalizing i with
  | nil => simp only [Zlength_nil] at hi; omega
  | cons row rows ih =>
    have hr : Zlength row = width := h.mem (by simp)
    have ht : Forall (fun row => Zlength row = width) rows :=
      Forall.iff_forall_mem.mpr (by intro r hm; exact h.mem (by simp [hm]))
    rw [List.flatten_cons]
    by_cases he : i = 0
    · subst i
      change row = sublist (0*width) ((0+1)*width) (row++rows.flatten)
      simp only [Int.zero_mul, Int.zero_add, Int.one_mul]
      have hsplit := ListLib.sublist_split_app_l 0 width row rows.flatten ⟨by omega, hw⟩ (by change width ≤ Zlength row; omega)
      change sublist 0 width (row++rows.flatten) = sublist 0 width row at hsplit
      rw [hsplit]
      exact (sublist_self row width hr.symm).symm
    · have hip : 0 < i := by omega
      rw [Znth_cons [] i row rows hip]
      rw [sublist_split_app_r (i*width) ((i+1)*width) width row rows.flatten hr (by constructor <;> nlinarith)]
      have hlow : i*width-width = (i-1)*width := by ring
      have hhigh : (i+1)*width-width = ((i-1)+1)*width := by ring
      rw [hlow, hhigh]
      exact ih (i-1) ht ⟨by omega, by rw [Zlength_cons] at hi; omega⟩

theorem decimal_rows_flatten (rows : List (List Int)) (x count width : Int) (hw : 0 ≤ width) :
    array2.full x count width rows |-- intArray.full x (count*width) rows.flatten := by
  exact array2.full_flatten x count width rows hw

theorem decimal_rows_unflatten (rows : List (List Int)) (x count width : Int) (hw : 0 ≤ width)
    (hr : Forall (fun row => Zlength row = width) rows) (hlen : Zlength rows = count) :
    intArray.full x (count*width) rows.flatten |-- array2.full x count width rows := by
  exact array2.full_unflatten x count width rows hlen hr hw

theorem decimal_rows_concat_unique (rows : List (List Int)) (flat : List Int) (count width : Int)
    (hw : 0 ≤ width) (hr : Forall (fun row => Zlength row = width) rows)
    (hlen : Zlength rows = count) (hflat : Zlength flat = count*width)
    (hlookup : ∀ i, 0 ≤ i ∧ i < count → Znth i rows [] = sublist (i*width) ((i+1)*width) flat) :
    flat = rows.flatten := by
  induction rows generalizing flat count with
  | nil =>
    have hc : count = 0 := by simp only [Zlength_nil] at hlen; omega
    have hf : (flat.length : Int) = 0 := by change (flat.length : Int) = count*width at hflat; simp only [hc, Int.zero_mul] at hflat; exact hflat
    have hn : flat.length = 0 := by omega
    cases flat with
    | nil => rfl
    | cons a rest => simp only [List.length_cons] at hn; omega
  | cons row rows ih =>
    have hrow : Zlength row = width := hr.mem (by simp)
    have ht : Forall (fun row => Zlength row = width) rows :=
      Forall.iff_forall_mem.mpr (by intro r hm; exact hr.mem (by simp [hm]))
    have hcount : Zlength rows = count-1 := by rw [Zlength_cons] at hlen; omega
    have hc : 1 ≤ count := by have hz := Zlength_nonneg rows; omega
    have hfirst := hlookup 0 ⟨by omega, by omega⟩
    change row = sublist (0*width) ((0+1)*width) flat at hfirst
    simp only [Int.zero_mul, Int.zero_add, Int.one_mul] at hfirst
    let tail := sublist width (count*width) flat
    have htailLen : Zlength tail = (count-1)*width := by
      have hh := ListLib.Zlength_sublist width (count*width) flat ⟨hw, by nlinarith⟩ (by change count*width ≤ Zlength flat; omega)
      change Zlength tail = count*width-width at hh
      rw [hh]
      ring
    have htailLookup : ∀ i, 0 ≤ i ∧ i < count-1 → Znth i rows [] = sublist (i*width) ((i+1)*width) tail := by
      intro i hi
      have hh := hlookup (i+1) ⟨by omega, by omega⟩
      rw [Znth_cons [] (i+1) row rows (by omega), Int.add_sub_cancel] at hh
      have hsub := ListLib.Zsublist_Zsublist ((i+1)*width) (count*width) (i*width) width flat hw
        (by constructor <;> nlinarith) (by nlinarith)
      change sublist (i*width) ((i+1)*width) tail = sublist (i*width+width) ((i+1)*width+width) flat at hsub
      have hlow : i*width+width = (i+1)*width := by ring
      have hhigh : (i+1)*width+width = ((i+1)+1)*width := by ring
      rw [hlow, hhigh] at hsub
      exact hh.trans hsub.symm
    have htail := ih tail (count-1) ht hcount htailLen htailLookup
    change sublist width (count*width) flat = rows.flatten at htail
    have hsplit := sublist_split 0 (count*width) width flat ⟨by omega, hw⟩ ⟨by nlinarith, by omega⟩
    rw [sublist_self flat (count*width) hflat.symm, ← hfirst, htail] at hsplit
    exact hsplit

end SimpleC.EE.LLM_bench.Algorithms.decimal_digits
