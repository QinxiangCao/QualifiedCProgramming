import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_enumeration
namespace CF09P093
open AUXLib SumLib
noncomputable section
local instance countSpecDecidable (p:Prop) : Decidable p := Classical.propDecidable p

theorem range_count_indicator (lo hi:Int) (p:Int → Prop) (d:∀x,Decidable (p x)) :
    SumLib.sum (fun x:Int => (lo≤x ∧ x<hi) ∧ p x) (fun _ => 1)=
    SumLib.sum (fun x:Int => lo≤x ∧ x<hi) (fun x => @ite Int (p x) (d x) 1 0) := by
  simp only [SumLib.sum,SumLib.enum,finite_Z_range',finite_Z_range]
  generalize Zrange lo hi=xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h:p x <;>
      simp only [List.filter_cons,h,decide_true,decide_false,Bool.false_eq_true,↓reduceIte,List.foldr_cons,ih,Int.zero_add]

theorem binary_list_indicator (xs:List (List Int)) (hx:∀s,s∈xs → binary s) :
    AUXLib.sum (xs.map (fun s => if Rated s then (1:Int) else 0))=
    ((xs.filter rated_bool).length:Int) := by
  induction xs with
  | nil => rfl
  | cons s xs ih =>
    have hs:=hx s List.mem_cons_self
    have htail:=ih (fun t ht => hx t (List.mem_cons_of_mem s ht))
    have hr:=rated_dec_correct hs
    by_cases h:Rated s
    · have hb:rated_bool s=true:=hr.mp h
      simp only [List.map_cons,AUXLib.sum,List.foldr_cons,if_pos h,List.filter_cons,hb,↓reduceIte,
        List.length_cons,Nat.cast_add,Nat.cast_one] at *
      omega
    · have hb:rated_bool s=false:=by cases he:rated_bool s with
                                                  | false => rfl
                                                  | true => exact False.elim (h (hr.mpr he))
      simp only [List.map_cons,AUXLib.sum,List.foldr_cons,if_neg h,List.filter_cons,hb,↓reduceIte,
        Int.zero_add] at *
      exact htail

theorem spec_of_count (n:Nat) (m out:Int) (h:out=count_rated n%m) : Spec (n:Int) m out := by
  refine ⟨all_strings n,⟨nodup_all_strings n,?_⟩,?_⟩
  · intro s
    rw [in_all_strings]
    change s.length=n ∧ binary s ↔ Zlength s=(n:Int) ∧ binary s
    simp only [Zlength,Int.ofNat_eq_coe,Nat.cast_inj]
  · rw [range_count_indicator 0 _ (fun i => Rated (Znth i (all_strings n) [])) (fun _ => inferInstance)]
    rw [←list_sum_map_as_Z_range_sum [] (fun s => if Rated s then (1:Int) else 0)]
    rw [binary_list_indicator _ (fun s hs => ((in_all_strings n s).mp hs).2)]
    exact h
end
end CF09P093
