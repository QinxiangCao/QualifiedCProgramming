import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_card
namespace CF09P063
open AUXLib SumLib MaxMinLib
noncomputable section
noncomputable local instance countArithmeticDecidable (P:Prop) : Decidable P := Classical.propDecidable P

theorem sum_ascending_twice (lo hi:Int) (hh:lo≤hi) :
    2*SumLib.sum (fun i:Int => lo≤i ∧ i<hi) (fun i => i-lo)=(hi-lo)*(hi-lo-1) := by
  have hall:∀n:Nat,2*SumLib.sum (fun i:Int => lo≤i ∧ i<lo+(n:Int)) (fun i => i-lo)=
      (n:Int)*((n:Int)-1) := by
    intro n
    induction n with
    | zero => rw [Nat.cast_zero,Int.add_zero,sum_Z_range_empty _ _ _ (le_refl _)]; ring
    | succ n ih =>
      rw [Nat.cast_succ,←Int.add_assoc,sum_Z_range_extend_right lo (lo+(n:Int)) _ (by omega)]
      calc
        2*(SumLib.sum (fun i:Int => lo≤i ∧ i<lo+(n:Int)) (fun i => i-lo)+(lo+(n:Int)-lo)) =
            2*SumLib.sum (fun i:Int => lo≤i ∧ i<lo+(n:Int)) (fun i => i-lo)+2*(n:Int) := by ring
        _ = ((n:Int)+1)*((n:Int)+1-1) := by rw [ih]; ring
  have he:lo+((hi-lo).toNat:Int)=hi:=by omega
  have hx:=hall (hi-lo).toNat
  rw [he,Int.toNat_of_nonneg (by omega)] at hx
  exact hx

theorem unordered_card (lo hi:Int) (hh:lo≤hi) : PairCard lo hi (fun ij => ij.1<ij.2)=(hi-lo)*(hi-lo-1)/2 := by
  rw [pair_card_nested,sum_Z_rect_swap]
  have he:(SumLib.sum (fun j:Int => lo≤j ∧ j<hi)
      (fun j => SumLib.sum (fun i:Int => lo≤i ∧ i<hi) (fun i => if i<j then 1 else 0)))=
      SumLib.sum (fun j:Int => lo≤j ∧ j<hi) (fun j => j-lo) := by
    apply sum_Z_range_ext
    intro j hj
    rw [sum_Z_range_split lo j hi _ ⟨hj.1,by omega⟩]
    have hleft:(SumLib.sum (fun i:Int => lo≤i ∧ i<j) (fun i => if i<j then (1:Int) else 0))=j-lo := by
      calc
        _ = SumLib.sum (fun i:Int => lo≤i ∧ i<j) (fun _ => 1) := by
          apply sum_Z_range_ext; intro i hi; rw [if_pos hi.2]
        _ = j-lo := by rw [sum_Z_range_const _ _ _ hj.1]; ring
    have hright:(SumLib.sum (fun i:Int => j≤i ∧ i<hi) (fun i => if i<j then (1:Int) else 0))=0 := by
      apply sum_Z_range_eq_zero; intro i hi; rw [if_neg (by omega)]
    rw [hleft,hright,Int.add_zero]
  have h:=sum_ascending_twice lo hi hh
  calc
    _ = SumLib.sum (fun j:Int => lo≤j ∧ j<hi) (fun j => j-lo) := by
      apply Eq.trans ?_ he
      apply sum_Z_range_ext
      intro j hj
      apply sum_Z_range_ext
      intro i hi
      split_ifs <;> dsimp only at * <;> omega
    _ = (hi-lo)*(hi-lo-1)/2 := by omega

theorem pair_partition (lo hi:Int) (P Q:Int×Int → Prop) :
    PairCard lo hi P=PairCard lo hi (fun p => P p ∧ Q p)+PairCard lo hi (fun p => P p ∧ ¬Q p) := by
  rw [pair_card_nested,pair_card_nested,pair_card_nested,←SumLib.sum_add]
  apply sum_Z_range_ext
  intro i hi
  rw [←SumLib.sum_add]
  apply sum_Z_range_ext
  intro j hj
  by_cases hp:P (i,j) <;> by_cases hq:Q (i,j) <;> simp only [hp,hq,and_true,and_false,not_true_eq_false,not_false_eq_true,if_pos,if_neg] <;> omega

theorem unequal_card (keys:List Int) (lo hi:Int) (hh:lo≤hi) :
    PairCard lo hi (fun ij => ij.1<ij.2 ∧ Znth ij.1 keys 0≠Znth ij.2 keys 0)=
      (hi-lo)*(hi-lo-1)/2-SameKeyCountRange keys lo hi := by
  have he:=pair_partition lo hi (fun ij => ij.1<ij.2) (fun ij => Znth ij.1 keys 0=Znth ij.2 keys 0)
  rw [unordered_card lo hi hh] at he
  change (hi-lo)*(hi-lo-1)/2=SameKeyCountRange keys lo hi+
    PairCard lo hi (fun ij => ij.1<ij.2 ∧ Znth ij.1 keys 0≠Znth ij.2 keys 0) at he
  unfold SameKeyCountRange
  unfold SameKeyCountRange at he
  omega

theorem choose_two_nonnegative {n:Int} (hn:0≤n) : 0≤n*(n-1)/2 := by
  by_cases he:n=0
  · subst n; norm_num
  · exact Int.ediv_nonneg (mul_nonneg hn (by omega)) (by omega)
end
end CF09P063
