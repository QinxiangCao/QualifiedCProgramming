import SimpleC.SL.LeanPrinterPrelude
import AUXLib.MonotonicList
import MaxMinLib.MaxMin
import Mathlib.Data.Set.Card

namespace CF00P089
open AUXLib MaxMinLib
noncomputable section
open Classical

def SimplifiedExams (a : List Int) (k : Int) (result : List Int) : Prop :=
  ∃ chosen : Int → Prop, (∀ i, chosen i → 0 ≤ i ∧ i < Zlength a) ∧
    (Set.ncard {i : Int | (0 ≤ i ∧ i < Zlength a) ∧ chosen i} : Int) ≤ k ∧
    Zlength result=Zlength a ∧ ∀ i, 0 ≤ i ∧ i < Zlength a →
      Znth i result 0=if chosen i then 0 else Znth i a 0
def ExamSadness (a : List Int) (sadness : Int) : Prop :=
  sadness=Set.ncard {i : Int | (0 ≤ i ∧ i < Zlength a-1) ∧ Z.gcd (Znth i a 0) (Znth (i+1) a 0)=1}
def Pre (k : Int) (a : List Int) : Prop := (1 ≤ k ∧ k ≤ Zlength a) ∧ Zlength a ≤ 100000 ∧
  Forall (fun x => 0 ≤ x ∧ x ≤ 1000000000) a
def Spec (k : Int) (a : List Int) (out : Int) : Prop := min_value_of_subset (· ≤ ·)
  (fun candidate : List Int × Int => SimplifiedExams a k candidate.1 ∧ ExamSadness candidate.1 candidate.2) Prod.snd out
def GcdResult (x y result : Int) : Prop := result=Z.gcd x y
def MinValue (x y result : Int) : Prop := result=min x y
def AllOnePrefix (a : List Int) (hi flag : Int) : Prop :=
  (flag=1 ∧ ∀ j, 0 ≤ j ∧ j < hi → Znth j a 0=1) ∨ (flag=0 ∧ ∃ j, (0 ≤ j ∧ j < hi) ∧ Znth j a 0 ≠ 1)
def AdjacentCoprime (a : List Int) (i : Int) : Prop :=
  (0 ≤ i ∧ i < Zlength a-1) ∧ Z.gcd (Znth i a 0) (Znth (i+1) a 0)=1
def CoprimeEdgePrefixCount (a : List Int) (hi count : Int) : Prop :=
  count=Set.ncard {i : Int | (0 ≤ i ∧ i < hi) ∧ AdjacentCoprime a i}
def NonOnePairCenter (a : List Int) (hi center : Int) : Prop :=
  (1 ≤ center ∧ center < hi-1) ∧ Znth (center-1) a 0 ≠ 1 ∧ Znth center a 0 ≠ 1 ∧
    Znth (center+1) a 0 ≠ 1 ∧ AdjacentCoprime a (center-1) ∧ AdjacentCoprime a center
def PairCenterSelection (a : List Int) (hi : Int) (chosen : Int → Prop) : Prop :=
  (∀ center, chosen center → NonOnePairCenter a hi center) ∧
    ∀ x y, chosen x → chosen y → x ≠ y → 2 ≤ |x-y|
def PairSavingsPrefix (a : List Int) (hi savings : Int) : Prop := max_value_of_subset (· ≤ ·)
  (fun chosen : Int → Prop => PairCenterSelection a hi chosen)
  (fun chosen => (Set.ncard {center : Int | (1 ≤ center ∧ center < hi-1) ∧ chosen center} : Int)) savings
def PairSavingsScan (a : List Int) (hi committed pending savings : Int) : Prop :=
  savings=committed+pending/2 ∧ (0 ≤ pending ∧ pending < hi) ∧ PairSavingsPrefix a hi savings
def PairRunSuffix (a : List Int) (hi pending : Int) : Prop :=
  let start := hi-pending-1
  (0 ≤ start ∧ start < hi) ∧ (∀ j, start ≤ j ∧ j < hi → Znth j a 0 ≠ 1) ∧
    (∀ j, start ≤ j ∧ j < hi-1 → AdjacentCoprime a j) ∧
    (start=0 ∨ Znth (start-1) a 0=1 ∨ ¬AdjacentCoprime a (start-1))
def InteriorOneBlock (a : List Int) (lo hi : Int) : Prop :=
  (0 < lo ∧ lo < hi) ∧ hi < Zlength a ∧ Znth (lo-1) a 0 ≠ 1 ∧ Znth hi a 0 ≠ 1 ∧
    ∀ j, lo ≤ j ∧ j < hi → Znth j a 0=1
def InteriorOneRunPrefix (a : List Int) (limit : Int) (lengths : List Int) : Prop :=
  ∃ starts, Zlength starts=Zlength lengths ∧ ListLib.increasing starts ∧
    (∀ q, 0 ≤ q ∧ q < Zlength lengths →
      InteriorOneBlock a (Znth q starts 0) (Znth q starts 0+Znth q lengths 0) ∧ Znth q starts 0+Znth q lengths 0 ≤ limit) ∧
    (∀ lo hi, InteriorOneBlock a lo hi → hi ≤ limit →
      ∃ q, (0 ≤ q ∧ q < Zlength lengths) ∧ Znth q starts 0=lo ∧ Znth q lengths 0=hi-lo)
def OneRunScanState (a : List Int) (lo next : Int) (lengths : List Int) : Prop :=
  InteriorOneRunPrefix a lo lengths ∧ ∀ j, lo ≤ j ∧ j < next → Znth j a 0=1
def GreedyBlockState (sorted : List Int) (next budget initial_sad remaining sadness : Int) : Prop :=
  (0 ≤ next ∧ next ≤ Zlength sorted) ∧ remaining=budget-ListLib.sum (sublist 0 next sorted) ∧
    sadness=initial_sad-ListLib.sum ((sublist 0 next sorted).map (fun len => len+1)) ∧
    ∀ j, 0 ≤ j ∧ j < next → Znth j sorted 0 ≤ budget-ListLib.sum (sublist 0 j sorted)
def FinalBudgetResult (remaining sadness out : Int) : Prop := out=max 0 (sadness-min remaining sadness)
def ExamOptimizationSummary (a : List Int) (base_sad pair_savings : Int) (block_lengths : List Int) : Prop :=
  ExamSadness a base_sad ∧ PairSavingsPrefix a (Zlength a) pair_savings ∧
    InteriorOneRunPrefix a (Zlength a) block_lengths ∧
    ∀ original_k sorted use next remaining sadness out,
      (1 ≤ original_k ∧ original_k ≤ Zlength a) → Permutation block_lengths sorted → ListLib.increasing sorted →
      MinValue original_k pair_savings use → GreedyBlockState sorted next (original_k-use) (base_sad-2*use) remaining sadness →
      (next=Zlength sorted ∨ remaining < Znth next sorted 0) → FinalBudgetResult remaining sadness out → Spec original_k a out
def OptimizationSafetyBounds (base_sad pair_savings : Int) (block_lengths : List Int) : Prop :=
  0 ≤ pair_savings ∧ Forall (fun len => 1 ≤ len) block_lengths ∧
    2*pair_savings+ListLib.sum (block_lengths.map (fun len => len+1)) ≤ base_sad
def JointPairBlockPrefix (a : List Int) (limit base_sad pair_savings : Int) (block_lengths : List Int) : Prop :=
  PairSavingsPrefix a (Zlength a) pair_savings ∧ InteriorOneRunPrefix a limit block_lengths ∧
    0 ≤ pair_savings ∧ Forall (fun len => 1 ≤ len) block_lengths ∧
    2*pair_savings+ListLib.sum (block_lengths.map (fun len => len+1)) ≤ base_sad ∧
    ∃ (centres : Int → Prop) (starts : List Int), PairCenterSelection a (Zlength a) centres ∧
      (Set.ncard {center : Int | (1 ≤ center ∧ center < Zlength a-1) ∧ centres center} : Int)=pair_savings ∧
      Zlength starts=Zlength block_lengths ∧ ListLib.increasing starts ∧
      (∀ q, 0 ≤ q ∧ q < Zlength block_lengths →
        InteriorOneBlock a (Znth q starts 0) (Znth q starts 0+Znth q block_lengths 0) ∧ Znth q starts 0+Znth q block_lengths 0 ≤ limit) ∧
      (∀ center q, centres center → 0 ≤ q ∧ q < Zlength block_lengths →
        center < Znth q starts 0-1 ∨ Znth q starts 0+Znth q block_lengths 0 < center)
def ExamOptimalityEvidence (a : List Int) (original_k out : Int) : Prop :=
  ∃ result, SimplifiedExams a original_k result ∧ ExamSadness result out ∧
    ∀ other other_sadness, SimplifiedExams a original_k other → ExamSadness other other_sadness → out ≤ other_sadness
def ExamJointOptimizationCertificate (a : List Int) (base_sad pair_savings : Int) (block_lengths : List Int) : Prop :=
  JointPairBlockPrefix a (Zlength a) base_sad pair_savings block_lengths ∧
    ∀ original_k sorted use next remaining sadness out,
      (1 ≤ original_k ∧ original_k ≤ Zlength a) → Permutation block_lengths sorted → ListLib.increasing sorted →
      MinValue original_k pair_savings use → GreedyBlockState sorted next (original_k-use) (base_sad-2*use) remaining sadness →
      (next=Zlength sorted ∨ remaining < Znth next sorted 0) → FinalBudgetResult remaining sadness out → ExamOptimalityEvidence a original_k out
def RestrictedSimplifiedExams (a : List Int) (limit k : Int) (result : List Int) : Prop :=
  ∃ chosen : Int → Prop, (∀ i, chosen i → 0 ≤ i ∧ i < Zlength a) ∧
    (Set.ncard {i : Int | (0 ≤ i ∧ i < Zlength a) ∧ chosen i} : Int) ≤ k ∧ Zlength result=Zlength a ∧
    (∀ i, 0 ≤ i ∧ i < Zlength a → Znth i result 0=if chosen i then 0 else Znth i a 0) ∧
    ∀ lo hi, InteriorOneBlock a lo hi → limit < hi → ∃ j, (lo ≤ j ∧ j < hi) ∧ ¬chosen j
def ExamRestrictedOptimalityEvidence (a : List Int) (limit original_k out : Int) : Prop :=
  ∃ result, SimplifiedExams a original_k result ∧ ExamSadness result out ∧
    ∀ other other_sadness, RestrictedSimplifiedExams a limit original_k other → ExamSadness other other_sadness → out ≤ other_sadness
def ExamCompetitorChargingPrefix (a : List Int) (limit base_sad pair_savings : Int) (block_lengths : List Int) : Prop :=
  ∀ original_k sorted use next remaining sadness out,
    (1 ≤ original_k ∧ original_k ≤ Zlength a) → Permutation block_lengths sorted → ListLib.increasing sorted →
    MinValue original_k pair_savings use → GreedyBlockState sorted next (original_k-use) (base_sad-2*use) remaining sadness →
    (next=Zlength sorted ∨ remaining < Znth next sorted 0) → FinalBudgetResult remaining sadness out → ExamRestrictedOptimalityEvidence a limit original_k out
def ExamBlockCollectionCertificate (a : List Int) (base_sad pair_savings : Int) (collected : List Int) : Prop :=
  ∀ future, InteriorOneRunPrefix a (Zlength a) (collected++future) → ExamJointOptimizationCertificate a base_sad pair_savings (collected++future)
def PrefixSimplifiedExams (a : List Int) (limit k : Int) (result : List Int) : Prop :=
  ∃ chosen : Int → Prop, (∀ i, chosen i → 0 ≤ i ∧ i < Zlength a) ∧ (∀ i, chosen i → i < limit) ∧
    (Set.ncard {i : Int | (0 ≤ i ∧ i < Zlength a) ∧ chosen i} : Int) ≤ k ∧ Zlength result=Zlength a ∧
    ∀ i, 0 ≤ i ∧ i < Zlength a → Znth i result 0=if chosen i then 0 else Znth i a 0
def ExamPrefixLowerBound (a : List Int) (limit base_sad pair_savings : Int) (block_lengths : List Int) : Prop :=
  limit=0 ∨ ∀ original_k sorted use next remaining sadness out,
    (1 ≤ original_k ∧ original_k ≤ Zlength a) → Permutation block_lengths sorted → ListLib.increasing sorted →
    MinValue original_k pair_savings use → GreedyBlockState sorted next (original_k-use) (base_sad-2*use) remaining sadness →
    (next=Zlength sorted ∨ remaining < Znth next sorted 0) → FinalBudgetResult remaining sadness out →
    ∀ other other_sadness, PrefixSimplifiedExams a limit original_k other → ExamSadness other other_sadness → out ≤ other_sadness
def ExamGreedyAttainability (a : List Int) (base_sad pair_savings : Int) (block_lengths : List Int) : Prop :=
  ∀ original_k sorted use next remaining sadness out,
    (1 ≤ original_k ∧ original_k ≤ Zlength a) → Permutation block_lengths sorted → ListLib.increasing sorted →
    MinValue original_k pair_savings use → GreedyBlockState sorted next (original_k-use) (base_sad-2*use) remaining sadness →
    (next=Zlength sorted ∨ remaining < Znth next sorted 0) → FinalBudgetResult remaining sadness out →
    ∃ result, SimplifiedExams a original_k result ∧ ExamSadness result out
def CanonicalInteriorOneRunPrefix (a : List Int) (limit : Int) (lengths : List Int) : Prop :=
  ∃ starts, Zlength starts=Zlength lengths ∧ mono_inc starts ∧
    (∀ q, 0 ≤ q ∧ q < Zlength lengths →
      InteriorOneBlock a (Znth q starts 0) (Znth q starts 0+Znth q lengths 0) ∧ Znth q starts 0+Znth q lengths 0 ≤ limit) ∧
    (∀ lo hi, InteriorOneBlock a lo hi → hi ≤ limit →
      ∃ q, (0 ≤ q ∧ q < Zlength lengths) ∧ Znth q starts 0=lo ∧ Znth q lengths 0=hi-lo)
def CanonicalOneRunScanState (a : List Int) (lo next : Int) (lengths : List Int) : Prop :=
  CanonicalInteriorOneRunPrefix a lo lengths ∧ ∀ j, lo ≤ j ∧ j < next → Znth j a 0=1
def CanonicalExamBlockCollectionCertificate (a : List Int) (base_sad pair_savings : Int) (collected : List Int) : Prop :=
  ∀ future, CanonicalInteriorOneRunPrefix a (Zlength a) (collected++future) → ExamJointOptimizationCertificate a base_sad pair_savings (collected++future)

end
end CF00P089
