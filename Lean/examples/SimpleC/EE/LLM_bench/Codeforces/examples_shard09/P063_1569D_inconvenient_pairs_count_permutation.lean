import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_card
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_heap_arrays
namespace CF09P063
open AUXLib SumLib
noncomputable section
noncomputable local instance countPermutationDecidable (P:Prop) : Decidable P := Classical.propDecidable P

def EntryRel (a b:Int×Int) : Prop := a.1=b.1 ∧ a.2≠b.2
def EntryMatches (x:Int×Int) : List (Int×Int) → Int
  | [] => 0
  | y::ys => (if EntryRel x y then 1 else 0)+EntryMatches x ys
def EntryPairs : List (Int×Int) → Int
  | [] => 0
  | x::xs => EntryMatches x xs+EntryPairs xs

theorem entry_rel_symm (a b:Int×Int) : EntryRel a b ↔ EntryRel b a := by
  unfold EntryRel
  constructor <;> rintro ⟨he,hne⟩ <;> exact ⟨he.symm,Ne.symm hne⟩

theorem entry_matches_perm (x:Int×Int) {l r:List (Int×Int)} (h:l.Perm r) :
    EntryMatches x l=EntryMatches x r := by
  induction h with
  | nil => rfl
  | cons y h ih => simp only [EntryMatches,ih]
  | swap y z l => simp only [EntryMatches]; omega
  | trans h1 h2 ih1 ih2 => exact ih1.trans ih2

theorem entry_pairs_perm {l r:List (Int×Int)} (h:l.Perm r) : EntryPairs l=EntryPairs r := by
  induction h with
  | nil => rfl
  | cons x h ih => rw [EntryPairs,EntryPairs,entry_matches_perm x h,ih]
  | swap x y l =>
    simp only [EntryPairs,EntryMatches]
    rw [entry_rel_symm y x]
    omega
  | trans h1 h2 ih1 ih2 => exact ih1.trans ih2

theorem entry_matches_sum (x:Int×Int) (l:List (Int×Int)) :
    SumLib.sum (fun i:Int => 0≤i ∧ i<Zlength l)
      (fun i => if EntryRel x (Znth i l (0,0)) then 1 else 0)=EntryMatches x l := by
  induction l with
  | nil => exact sum_Z_range_empty 0 0 _ (le_refl _)
  | cons y ys ih =>
    rw [sum_Z_range_Znth_cons (0,0) y ys (fun a => if EntryRel x a then 1 else 0),ih]
    rfl

theorem entry_pairs_card (l:List (Int×Int)) :
    PairCard 0 (Zlength l) (fun ij => ij.1<ij.2 ∧ EntryRel (Znth ij.1 l (0,0)) (Znth ij.2 l (0,0)))=
      EntryPairs l := by
  induction l with
  | nil => exact pair_card_empty 0 0 _ (le_refl _)
  | cons x xs ih =>
    rw [pair_card_nested]
    trans (SumLib.sum (fun i:Int => 0≤i ∧ i<Zlength (x::xs))
      (fun i => SumLib.sum (fun j:Int => 0≤j ∧ j<Zlength (x::xs))
        (fun j => if i<j ∧ EntryRel (Znth i (x::xs) (0,0)) (Znth j (x::xs) (0,0)) then 1 else 0)))
    · apply sum_Z_range_ext
      intro i hi
      apply sum_Z_range_ext
      intro j hj
      split_ifs <;> dsimp only at * <;> tauto
    rw [sum_Z_range_Znth_cons_indexed (0,0) x xs
      (fun i a => SumLib.sum (fun j:Int => 0≤j ∧ j<Zlength (x::xs))
        (fun j => if i<j ∧ EntryRel a (Znth j (x::xs) (0,0)) then 1 else 0))]
    have head:(SumLib.sum (fun j:Int => 0≤j ∧ j<Zlength (x::xs))
        (fun j => if (0:Int)<j ∧ EntryRel x (Znth j (x::xs) (0,0)) then 1 else 0))=EntryMatches x xs := by
      rw [sum_Z_range_Znth_cons_indexed (0,0) x xs
        (fun j a => if (0:Int)<j ∧ EntryRel x a then 1 else 0)]
      simp only [lt_self_iff_false,false_and,if_false,Int.zero_add]
      apply Eq.trans ?_ (entry_matches_sum x xs)
      apply sum_Z_range_ext
      intro j hj
      simp only [show (0:Int)<j+1 by omega,true_and]
    rw [head]
    unfold EntryPairs
    congr 1
    apply Eq.trans ?_ ih
    rw [pair_card_nested]
    apply sum_Z_range_ext
    intro i hi
    rw [sum_Z_range_Znth_cons_indexed (0,0) x xs
      (fun j a => if i+1<j ∧ EntryRel (Znth i xs (0,0)) a then 1 else 0)]
    simp only [show ¬i+1<(0:Int) by omega,false_and,if_false,Int.zero_add]
    apply sum_Z_range_ext
    intro j hj
    by_cases hij:i<j <;> by_cases hr:EntryRel (Znth i xs (0,0)) (Znth j xs (0,0)) <;>
      simp only [hij,hr,show (i+1<j+1)↔i<j by omega,true_and,false_and,and_true,and_false,if_true,if_false]

theorem pair_count_as_entry_pairs {g k:List Int} (hlen:Zlength g=Zlength k) :
    PairCountPrefix g k (Zlength g) (EntryPairs (g.zip k)) := by
  unfold PairCountPrefix
  rw [←entry_pairs_card,zip_length hlen]
  apply pair_card_ext
  intro i j hi hj
  rw [zip_nth hlen hi,zip_nth hlen hj]
  rfl

theorem pair_count_permutation {g k g' k':List Int} {out:Int}
    (hlen:Zlength g=Zlength k) (hlen':Zlength g'=Zlength k')
    (hp:ParallelPermutation g k g' k') (hc:PairCountPrefix g' k' (Zlength g') out) :
    PairCountPrefix g k (Zlength g) out := by
  have h1:=pair_count_as_entry_pairs hlen
  have h2:=pair_count_as_entry_pairs hlen'
  have he:=entry_pairs_perm hp
  unfold PairCountPrefix at *
  omega
end
end CF09P063
