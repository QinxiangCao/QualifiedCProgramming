import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_count_sorted
namespace CF09P063
open AUXLib SumLib MaxMinLib
noncomputable section
noncomputable local instance countRunsDecidable (P:Prop) : Decidable P := Classical.propDecidable P

theorem same_key_empty (keys:List Int) (i:Int) : SameKeyCountRange keys i i=0 :=
  pair_card_empty i i _ (le_refl _)

theorem count_group_initial {g k:List Int} {i j total:Int} (h:PairCountPrefix g k i total) :
    CountGroupPhase g k i j i (total+(j-i)*(j-i-1)/2) := by
  refine ⟨total,h,?_⟩
  rw [same_key_empty,Int.sub_zero]

theorem same_key_advance {keys:List Int} {lo p q:Int} (hr:lo≤p ∧ p≤q)
    (hsep:∀x y,lo≤x ∧ x<p → p≤y ∧ y<q → Znth x keys 0≠Znth y keys 0)
    (hs:SameValueRange keys p q) :
    SameKeyCountRange keys lo q=SameKeyCountRange keys lo p+(q-p)*(q-p-1)/2 := by
  unfold SameKeyCountRange
  rw [pair_card_nested,pair_card_nested,
    rectangle_diagonal_split lo p q _ hr (by
      intro x y hx hy
      have hne:=hsep x y hx hy
      split_ifs with h <;> dsimp only at * <;> tauto) (by
      intro x y hx hy
      split_ifs with h <;> dsimp only at * <;> omega)]
  congr 1
  rw [←unordered_card p q hr.2,pair_card_nested]
  apply sum_Z_range_ext
  intro x hx
  apply sum_Z_range_ext
  intro y hy
  have he:Znth x keys 0=Znth y keys 0:=(hs x hx).trans (hs y hy).symm
  split_ifs with h1 h2 h2 <;> dsimp only at * <;> tauto

theorem count_group_advance {g k:List Int} {i j p q total:Int} (hr:0≤i ∧ i<j) (hj:j≤Zlength g)
    (hp:i≤p ∧ p≤q ∧ q≤j) (hs:ItemsIncreasing g k) (hg:SameValueRange g i j)
    (hb:RangeRunBoundary k i j p) (hk:SameValueRange k p q) (hc:CountGroupPhase g k i j p total) :
    CountGroupPhase g k i j q (total-(q-p)*(q-p-1)/2) := by
  obtain ⟨before,hbefore,ht⟩:=hc
  have ha:=same_key_advance ⟨hp.1,hp.2.1⟩ (fun x y hx hy =>
    keys_separated hs ⟨hr.1,by omega⟩ hj hg hb hx ⟨hy.1,by omega⟩) hk
  refine ⟨before,hbefore,?_⟩
  rw [ha]
  omega

theorem sum_range_nonneg_extend (lo mid hi:Int) (f:Int → Int) (hr:lo≤mid ∧ mid≤hi)
    (hf:∀i,mid≤i ∧ i<hi → 0≤f i) :
    SumLib.sum (fun i:Int => lo≤i ∧ i<mid) f≤SumLib.sum (fun i:Int => lo≤i ∧ i<hi) f := by
  rw [sum_Z_range_split lo mid hi f hr]
  have hn:=SumLib.sum_nonneg (fun i:Int => mid≤i ∧ i<hi) f hf
  omega

theorem rectangle_nonnegative_extend (lo p hi:Int) (f:Int → Int → Int) (hr:lo≤p ∧ p≤hi)
    (hf:∀x y,0≤f x y) :
    SumLib.sum (fun x:Int => lo≤x ∧ x<p) (fun x => SumLib.sum (fun y:Int => lo≤y ∧ y<p) (f x))≤
      SumLib.sum (fun x:Int => lo≤x ∧ x<hi) (fun x => SumLib.sum (fun y:Int => lo≤y ∧ y<hi) (f x)) := by
  calc
    _ ≤ SumLib.sum (fun x:Int => lo≤x ∧ x<p)
        (fun x => SumLib.sum (fun y:Int => lo≤y ∧ y<hi) (f x)) := by
      apply sum_Z_range_le
      intro x hx
      apply sum_range_nonneg_extend lo p hi _ hr
      intro y hy
      exact hf x y
    _ ≤ _ := by
      apply sum_range_nonneg_extend lo p hi _ hr
      intro x hx
      apply SumLib.sum_nonneg
      intro y hy
      exact hf x y

theorem same_key_monotone {keys:List Int} {lo p hi:Int} (hr:lo≤p ∧ p≤hi) :
    SameKeyCountRange keys lo p≤SameKeyCountRange keys lo hi := by
  unfold SameKeyCountRange
  rw [pair_card_nested,pair_card_nested]
  apply rectangle_nonnegative_extend lo p hi _ hr
  intro x y
  split_ifs <;> omega

theorem count_group_nonnegative {g k:List Int} {i j p total:Int}
    (hr:i≤p ∧ p≤j) (hc:CountGroupPhase g k i j p total) : 0≤total := by
  obtain ⟨before,hbefore,ht⟩:=hc
  have hmono:=same_key_monotone (keys:=k) hr
  have hunequal:=unequal_card k i j (by omega)
  have hold:=pair_card_nonnegative 0 i (fun ij => ij.1<ij.2 ∧ Znth ij.1 g 0=Znth ij.2 g 0 ∧ Znth ij.1 k 0≠Znth ij.2 k 0)
  have hnew:=pair_card_nonnegative i j (fun ij => ij.1<ij.2 ∧ Znth ij.1 k 0≠Znth ij.2 k 0)
  change before=PairCard 0 i (fun ij => ij.1<ij.2 ∧ Znth ij.1 g 0=Znth ij.2 g 0 ∧ Znth ij.1 k 0≠Znth ij.2 k 0) at hbefore
  omega

theorem pair_card_le {lo hi:Int} {P Q:Int×Int → Prop}
    (hf:∀i j,(lo≤i ∧ i<hi) → (lo≤j ∧ j<hi) → P (i,j) → Q (i,j)) : PairCard lo hi P≤PairCard lo hi Q := by
  rw [pair_card_nested,pair_card_nested]
  apply sum_Z_range_le
  intro i hi
  apply sum_Z_range_le
  intro j hj
  have h:=hf i j hi hj
  split_ifs <;> first | omega | tauto

theorem pair_count_bounds {g k:List Int} {n out:Int} (hn:0≤n) (hc:PairCountPrefix g k n out) :
    0≤out ∧ out≤n*(n-1)/2 := by
  rw [hc]
  refine ⟨pair_card_nonnegative _ _ _,?_⟩
  calc
    _ ≤ PairCard 0 n (fun ij => ij.1<ij.2) := pair_card_le (fun _ _ _ _ h => h.1)
    _ = n*(n-1)/2 := by rw [unordered_card 0 n hn]; simp only [Int.sub_zero]
end
end CF09P063
