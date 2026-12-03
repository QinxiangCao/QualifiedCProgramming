import SimpleC.SL.LeanPrinterPrelude
import SumLib.ZRange
import MaxMinLib.Interface
set_option maxHeartbeats 1000000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P001_1102A_integer_sequence_dividing_lib
open AUXLib MaxMinLib
noncomputable local instance (P : Prop) : Decidable P := Classical.propDecidable P
noncomputable def DivisionDifference (n : Int) (first : Int → Prop) (d : Int) : Prop :=
  d=Z.abs (SumLib.sum (fun x : Int => (1≤x ∧ x<n+1) ∧ first x) (fun x : Int => x)-
    SumLib.sum (fun x : Int => (1≤x ∧ x<n+1) ∧ ¬first x) (fun x : Int => x))
def Pre (n : Int) : Prop := 1≤n ∧ n≤2000000000
noncomputable def Spec (n out : Int) : Prop :=
  min_value_of_subset (·≤·) (fun candidate : (Int → Prop)×Int => DivisionDifference n candidate.1 candidate.2) Prod.snd out

theorem land_one_mod (z : Int) : Z.land z 1=z%2 := by
  have h := Z.land_ones z 1 (by omega)
  change Z.land z 1=Z.modulo z 2 at h
  rw [h]
  exact Int.fmod_eq_emod_of_nonneg _ (by omega)

theorem subset_as_indicator (low high : Int) (P : Int → Prop) (f : Int → Int) :
    SumLib.sum (fun x : Int => (low≤x ∧ x<high) ∧ P x) f =
      SumLib.sum (fun x : Int => low≤x ∧ x<high) (fun x : Int => if P x then f x else 0) := by
  classical
  simp only [SumLib.sum,SumLib.enum,SumLib.finite_Z_range',SumLib.finite_Z_range]
  generalize SumLib.Zrange low high=xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : P x <;> simp only [List.filter_cons,h,decide_true,decide_false,Bool.false_eq_true,↓reduceIte,List.foldr_cons,ih,Int.zero_add]

theorem range_partition (low high : Int) (P : Int → Prop) (f : Int → Int) :
    SumLib.sum (fun x : Int => low≤x ∧ x<high) f =
    SumLib.sum (fun x : Int => (low≤x ∧ x<high) ∧ P x) f +
    SumLib.sum (fun x : Int => (low≤x ∧ x<high) ∧ ¬P x) f := by
  rw [subset_as_indicator,subset_as_indicator,← SumLib.sum_Z_range_add]
  apply SumLib.sum_Z_range_ext
  intro x hx
  by_cases h : P x <;> simp only [h,not_true_eq_false,not_false_eq_true,↓reduceIte,Int.zero_add,Int.add_zero]

theorem consecutive_sum_formula (n : Int) (hn : 0≤n) :
    SumLib.sum (fun x : Int => 1≤x ∧ x<n+1) (fun x : Int => x)=n*(n+1)/2 := by
  obtain ⟨k,rfl⟩ := Int.eq_ofNat_of_zero_le hn
  clear hn
  induction k with
  | zero =>
    change SumLib.sum (fun x : Int => 1≤x ∧ x<1) (fun x => x)=0
    exact SumLib.sum_Z_range_empty 1 1 _ (by omega)
  | succ k ih =>
    have he : ((k+1:Nat):Int)+1=((k:Int)+1)+1 := by omega
    rw [he,SumLib.sum_Z_range_extend_right 1 ((k:Int)+1) _ (by omega),ih]
    have hp : ((k+1:Nat):Int)*(((k+1:Nat):Int)+1)=((k:Int)+1)*2+(k:Int)*((k:Int)+1) := by push_cast;ring
    rw [he] at hp
    rw [hp,Int.mul_add_ediv_right _ _ (by omega)]
    omega

theorem extend_exclude (high : Int) (P : Int → Prop) (hh : 1≤high) :
    SumLib.sum (fun x : Int => (1≤x ∧ x<high+1) ∧ (x<high ∧ P x)) (fun x : Int => x)=
    SumLib.sum (fun x : Int => (1≤x ∧ x<high) ∧ P x) (fun x : Int => x) := by
  rw [subset_as_indicator,subset_as_indicator,SumLib.sum_Z_range_extend_right 1 high _ hh]
  rw [if_neg (by omega),Int.add_zero]
  apply SumLib.sum_Z_range_ext
  intro x hx
  by_cases hp : P x <;> simp only [hx.2,hp,true_and,↓reduceIte]

theorem extend_include (high : Int) (P : Int → Prop) (hh : 1≤high) :
    SumLib.sum (fun x : Int => (1≤x ∧ x<high+1) ∧ (x=high ∨ (x<high ∧ P x))) (fun x : Int => x)=
    SumLib.sum (fun x : Int => (1≤x ∧ x<high) ∧ P x) (fun x : Int => x)+high := by
  rw [subset_as_indicator,subset_as_indicator,SumLib.sum_Z_range_extend_right 1 high _ hh]
  rw [if_pos (Or.inl rfl)]
  apply congrArg (fun total : Int => total+high)
  apply SumLib.sum_Z_range_ext
  intro x hx
  have hn : ¬x=high := by omega
  by_cases hp : P x <;> simp only [hn,hx.2,hp,false_or,true_and,↓reduceIte]

theorem subset_sum_representable (k : Nat) (s : Int)
    (hs : 0≤s ∧ s≤SumLib.sum (fun x : Int => 1≤x ∧ x<(k:Int)+1) (fun x : Int => x)) :
    ∃ P : Int → Prop, SumLib.sum (fun x : Int => (1≤x ∧ x<(k:Int)+1) ∧ P x) (fun x : Int => x)=s := by
  induction k generalizing s with
  | zero =>
    change 0≤s ∧ s≤SumLib.sum (fun x : Int => 1≤x ∧ x<1) (fun x => x) at hs
    rw [SumLib.sum_Z_range_empty 1 1 _ (by omega)] at hs
    have hz : s=0 := by omega
    refine ⟨fun _ => False,?_⟩
    rw [subset_as_indicator]
    change SumLib.sum (fun x : Int => 1≤x ∧ x<1) _=s
    rw [SumLib.sum_Z_range_empty 1 1 _ (by omega),hz]
  | succ k ih =>
    have he : ((k+1:Nat):Int)+1=((k:Int)+1)+1 := by omega
    rw [he,SumLib.sum_Z_range_extend_right 1 ((k:Int)+1) _ (by omega)] at hs
    have hlo : (k:Int)≤SumLib.sum (fun x : Int => 1≤x ∧ x<(k:Int)+1) (fun x : Int => x) := by
      have h := SumLib.sum_Z_range_lower_bound 1 ((k:Int)+1) (fun x : Int => x) 1 (by omega) (by intro x hx;exact hx.1)
      nlinarith
    by_cases hsmall : s<(k:Int)+1
    · obtain ⟨P,hP⟩ := ih s (by omega)
      refine ⟨fun x => x<(k:Int)+1 ∧ P x,?_⟩
      rw [he,extend_exclude ((k:Int)+1) P (by omega),hP]
    · obtain ⟨P,hP⟩ := ih (s-((k:Int)+1)) (by omega)
      refine ⟨fun x => x=(k:Int)+1 ∨ (x<(k:Int)+1 ∧ P x),?_⟩
      rw [he,extend_include ((k:Int)+1) P (by omega),hP]
      omega


theorem balanced_partition (n : Int) (hn : 1≤n) :
    ∃ first : Int → Prop, DivisionDifference n first (Z.land (n*(n+1)/2) 1) := by
  let total := n*(n+1)/2
  have ht : SumLib.sum (fun x : Int => 1≤x ∧ x<n+1) (fun x : Int => x)=total := consecutive_sum_formula n (by omega)
  have ht0 : 0≤total := by
    rw [←ht]
    exact SumLib.sum_nonneg _ _ (by intro x hx;change 0≤x;omega)
  have hhalf : 0≤total/2 ∧ total/2≤total := by omega
  have hncast : (n.toNat:Int)=n := by omega
  have hs : 0≤total/2 ∧ total/2≤SumLib.sum (fun x : Int => 1≤x ∧ x<(n.toNat:Int)+1) (fun x : Int => x) := by
    rw [hncast,ht]; exact hhalf
  obtain ⟨first,hfirst⟩ := subset_sum_representable n.toNat (total/2) hs
  rw [hncast] at hfirst
  have hp := range_partition 1 (n+1) first (fun x : Int => x)
  rw [ht,hfirst] at hp
  refine ⟨first,?_⟩
  unfold DivisionDifference
  rw [land_one_mod,hfirst]
  have he : total/2-SumLib.sum (fun x : Int => (1≤x ∧ x<n+1) ∧ ¬first x) (fun x : Int => x)=-(total%2) := by omega
  change total%2=Z.abs _
  rw [he,Z.abs_neg,Z.abs_eq_iff _ |>.2 (by omega)]

theorem difference_lower_bound (n : Int) (first : Int → Prop) (d : Int)
    (hn : 0≤n) (hd : DivisionDifference n first d) : Z.land (n*(n+1)/2) 1≤d := by
  let a := SumLib.sum (fun x : Int => (1≤x ∧ x<n+1) ∧ first x) (fun x : Int => x)
  let b := SumLib.sum (fun x : Int => (1≤x ∧ x<n+1) ∧ ¬first x) (fun x : Int => x)
  have hp := range_partition 1 (n+1) first (fun x : Int => x)
  rw [consecutive_sum_formula n hn] at hp
  change n*(n+1)/2=a+b at hp
  change d=Z.abs (a-b) at hd
  rw [land_one_mod,hd,hp]
  have habs := Z.abs_nonneg (a-b)
  by_cases hz : Z.abs (a-b)=0
  · have hnz : (a-b).natAbs=0 := by
      change ((a-b).natAbs:Int)=0 at hz
      omega
    have he := Int.natAbs_eq_zero.mp hnz
    omega
  · omega

theorem spec_parity_optimal__partition_parity (n : Int) (hn : 1≤n) :
    Spec n (Z.land (n*(n+1)/2) 1) := by
  obtain ⟨first,hfirst⟩ := balanced_partition n hn
  refine ⟨(first,Z.land (n*(n+1)/2) 1),⟨hfirst,?_⟩,rfl⟩
  rintro ⟨other,difference⟩ hother
  exact difference_lower_bound n other difference (by omega) hother

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P001_1102A_integer_sequence_dividing_lib
