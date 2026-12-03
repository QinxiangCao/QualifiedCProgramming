import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_lib
namespace CF09P063
open AUXLib SumLib MaxMinLib
noncomputable section
noncomputable local instance cardDecidable (P:Prop) : Decidable P := Classical.propDecidable P

theorem pair_card_nested (lo hi:Int) (P:Int×Int → Prop) :
    PairCard lo hi P=SumLib.sum (fun i:Int => lo≤i ∧ i<hi)
      (fun i => SumLib.sum (fun j:Int => lo≤j ∧ j<hi) (fun j => if P (i,j) then 1 else 0)) := by
  rw [←sum_Z_rect_nested]
  simp only [PairCard,SumLib.sum,SumLib.enum,finite_Z_rect',finite_Z_rect]
  generalize Zrect lo hi lo hi=xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h:P x <;>
      simp only [List.filter_cons,h,decide_true,decide_false,Bool.false_eq_true,↓reduceIte,List.foldr_cons,ih,Int.zero_add]

theorem pair_card_ext {lo hi:Int} {P Q:Int×Int → Prop}
    (he:∀i j,(lo≤i ∧ i<hi) → (lo≤j ∧ j<hi) → (P (i,j) ↔ Q (i,j))) : PairCard lo hi P=PairCard lo hi Q := by
  rw [pair_card_nested,pair_card_nested]
  apply sum_Z_range_ext
  intro i hi
  apply sum_Z_range_ext
  intro j hj
  rw [he i j hi hj]

theorem pair_card_extend (n:Int) (P:Int → Int → Prop) (hn:0≤n) :
    PairCard 0 (n+1) (fun ij => ij.1<ij.2 ∧ P ij.1 ij.2)=
      PairCard 0 n (fun ij => ij.1<ij.2 ∧ P ij.1 ij.2)+
      SumLib.sum (fun i:Int => 0≤i ∧ i<n) (fun i => if P i n then 1 else 0) := by
  rw [pair_card_nested,pair_card_nested,sum_Z_range_extend_right 0 n _ hn]
  dsimp only
  refine Eq.trans (congrArg (fun a:Int => _+a) (show _=0 from ?_)) ?_
  · apply sum_Z_range_eq_zero
    intro j hj
    split_ifs with hh <;> omega
  dsimp only
  rw [Int.add_zero,←SumLib.sum_add]
  apply sum_Z_range_ext
  intro i hi
  rw [sum_Z_range_extend_right 0 n _ hn]
  simp only [hi.2,true_and]

theorem pair_card_empty (lo hi:Int) (P:Int×Int → Prop) (hh:hi≤lo) : PairCard lo hi P=0 := by
  rw [pair_card_nested,sum_Z_range_empty _ _ _ hh]

theorem pair_card_nonnegative (lo hi:Int) (P:Int×Int → Prop) : 0≤PairCard lo hi P :=
  SumLib.sum_nonneg _ _ (by intro _ _; omega)

theorem nth_app_left {A:Type} (l r:List A) (d:A) (i:Int) (hi:0≤i ∧ i<Zlength l) :
    Znth i (l++r) d=Znth i l d := by
  change ListLib.Znth i (l++r) d=ListLib.Znth i l d
  exact ListLib.app_Znth1 d l r i hi

theorem nth_app_last {A:Type} (l:List A) (d x:A) : Znth (Zlength l) (l++[x]) d=x := by
  rw [app_Znth2 d l [x] (Zlength l) (le_refl _)]
  simp only [sub_self,Znth0_cons]

theorem pair_count_append {groups keys:List Int} {g k old:Int}
    (hlen:Zlength groups=Zlength keys) (hc:PairCountPrefix groups keys (Zlength groups) old) :
    PairCountPrefix (groups++[g]) (keys++[k]) (Zlength (groups++[g]))
      (old+SumLib.sum (fun i:Int => 0≤i ∧ i<Zlength groups)
        (fun i => if Znth i groups 0=g ∧ Znth i keys 0≠k then 1 else 0)) := by
  unfold PairCountPrefix at *
  have hlen':Zlength (groups++[g])=Zlength groups+1:=by simp only [Zlength_app,Zlength_cons,Zlength_nil]; omega
  rw [hlen',pair_card_extend _ (fun i j => Znth i (groups++[g]) 0=Znth j (groups++[g]) 0 ∧
    Znth i (keys++[k]) 0≠Znth j (keys++[k]) 0) (Zlength_nonneg groups)]
  have hold:PairCard 0 (Zlength groups) (fun ij => ij.1<ij.2 ∧
      Znth ij.1 (groups++[g]) 0=Znth ij.2 (groups++[g]) 0 ∧
      Znth ij.1 (keys++[k]) 0≠Znth ij.2 (keys++[k]) 0)=old := by
    rw [hc]
    apply pair_card_ext
    intro i j hi hj
    rw [nth_app_left groups [g] 0 i hi,nth_app_left groups [g] 0 j hj,
      nth_app_left keys [k] 0 i (by omega),nth_app_left keys [k] 0 j (by omega)]
  rw [hold]
  congr 1
  apply sum_Z_range_ext
  intro i hi
  rw [nth_app_left groups [g] 0 i hi,nth_app_left keys [k] 0 i (by omega),nth_app_last groups 0 g]
  rw [hlen,nth_app_last keys 0 k]
  by_cases h:Znth i groups 0=g ∧ Znth i keys 0≠k <;> simp only [h,if_pos,if_neg]
end
end CF09P063
