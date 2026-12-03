import SumLib.ZRange
import SimpleC.SL.LeanPrinterPrelude
import AUXLib.MonotonicList
import MaxMinLib.MaxMin
import Mathlib.Data.Set.Card

namespace CF09P089
open AUXLib MaxMinLib
noncomputable section
open Classical

def AlmostIncreasing (a : List Int) : Prop := mono_inc a ∨ ∃ i, (0 ≤ i ∧ i < Zlength a) ∧
  mono_inc (sublist 0 i a ++ sublist (i+1) (Zlength a) a)
def DifferenceCount (a b : List Int) : Int := Set.ncard {i : Int | (0 ≤ i ∧ i < Zlength a) ∧ Znth i a 0 ≠ Znth i b 0}
def Pre (_a : List Int) : Prop := True
def Spec (a : List Int) (out : Int) : Prop := min_value_of_subset (· ≤ ·)
  (fun v => ∃ b, Zlength b=Zlength a ∧ AlmostIncreasing b ∧ v=DifferenceCount a b) (fun x => x) out

def MemberPrefix (l : List Int) (len v : Int) : Prop := ∃ k, (0 ≤ k ∧ k < len) ∧ Znth k l 0=v
def StrictIncPrefix (l : List Int) (len : Int) : Prop :=
  ∀ p q, 0 ≤ p → p < q → q < len → Znth p l 0 < Znth q l 0
def RankResult (l : List Int) (len v r : Int) : Prop :=
  (1 ≤ r ∧ r ≤ len) ∧ Znth (r-1) l 0=v ∧ ∀ k, 0 ≤ k ∧ k < r-1 → Znth k l 0 < v

def MaxBitNeg : Int := -1000000000
def MaxBitLowbit (t : Int) : Int := Z.land t (-t)
def MaxBitNodeLo (t : Int) : Int := t-MaxBitLowbit t+1
def MaxBitCovers (t target : Int) : Prop := MaxBitNodeLo t ≤ target ∧ target ≤ t
def RangeMax (m : List Int) (lo hi : Int) : Int :=
  ((SumLib.Zrange lo hi).map (fun r => Znth r m 0)).foldr max MaxBitNeg
def MaxBitRep (m bit : List Int) (nvals : Int) : Prop :=
  Zlength m=nvals+1 ∧ ∀ t, 1 ≤ t ∧ t ≤ nvals → Znth t bit 0=RangeMax m (MaxBitNodeLo t) (t+1)
def MaxBitInsert (m : List Int) (r v : Int) : List Int := replace_Znth r (max (Znth r m 0) v) m

def KeyAt (a : List Int) (i : Int) : Int := Znth i a 0-i
def KeyShift (a : List Int) (d i : Int) : Int := KeyAt a i + if d < i then 1 else 0
def KeyPrefix (a c : List Int) (k : Int) : Prop := ∀ j, 0 ≤ j ∧ j < k → Znth j c 0=KeyAt a j
def ValsRawPrefix (a vals : List Int) (k : Int) : Prop := ∀ j, 0 ≤ j ∧ j < k →
  Znth (2*j) vals 0=KeyAt a j ∧ Znth (2*j+1) vals 0=KeyAt a j+1
def DedupState (sorted cur : List Int) (uniq scanned : Int) : Prop :=
  StrictIncPrefix cur uniq ∧
  (∀ p, 0 ≤ p ∧ p < scanned → ∃ q, (0 ≤ q ∧ q < uniq) ∧ Znth q cur 0=Znth p sorted 0) ∧
  (∀ q, 0 ≤ q ∧ q < uniq → ∃ p, (0 ≤ p ∧ p < scanned) ∧ Znth q cur 0=Znth p sorted 0) ∧
  (0 < scanned → 0 < uniq ∧ Znth (uniq-1) cur 0=Znth (scanned-1) sorted 0) ∧
  (∀ p, scanned ≤ p ∧ p < Zlength sorted → Znth p cur 0=Znth p sorted 0)
def CompressedKeys (a vals : List Int) (uniq : Int) : Prop := StrictIncPrefix vals uniq ∧
  (∀ i, 0 ≤ i ∧ i < Zlength a → MemberPrefix vals uniq (KeyAt a i) ∧ MemberPrefix vals uniq (KeyAt a i+1)) ∧
  (∀ r, 0 ≤ r ∧ r < uniq → ∃ i, (0 ≤ i ∧ i < Zlength a) ∧
    (Znth r vals 0=KeyAt a i ∨ Znth r vals 0=KeyAt a i+1))

def Keep0List (a s : List Int) : Prop := mono_inc s ∧
  (∀ p, 0 ≤ p ∧ p < Zlength s → 0 ≤ Znth p s 0 ∧ Znth p s 0 < Zlength a) ∧
  (∀ p q, 0 ≤ p → p < q → q < Zlength s → KeyAt a (Znth p s 0) ≤ KeyAt a (Znth q s 0))
def Keep1List (a : List Int) (d : Int) (s : List Int) : Prop := (0 ≤ d ∧ d < Zlength a) ∧ mono_inc s ∧
  (∀ p, 0 ≤ p ∧ p < Zlength s → (0 ≤ Znth p s 0 ∧ Znth p s 0 < Zlength a) ∧ Znth p s 0 ≠ d) ∧
  (∀ p q, 0 ≤ p → p < q → q < Zlength s → KeyShift a d (Znth p s 0) ≤ KeyShift a d (Znth q s 0))
def Best0EndingAt (a : List Int) (i v : Int) : Prop := max_value_of_subset (· ≤ ·)
  (fun s : List Int => Keep0List a s ∧ 0 < Zlength s ∧ Znth (Zlength s-1) s 0=i) Zlength v
def Best1EndingAt (a : List Int) (i v : Int) : Prop := max_value_of_subset (· ≤ ·)
  (fun s : List Int => (∃ d, Keep1List a d s ∧ d < i) ∧ 0 < Zlength s ∧ Znth (Zlength s-1) s 0=i) Zlength v
def DP0Prefix (a dp : List Int) (k : Int) : Prop := ∀ j, 0 ≤ j ∧ j < k → Best0EndingAt a j (Znth j dp 0)
def ClampedPrefixMax (l : List Int) (k v : Int) : Prop := 0 ≤ v ∧
  (∀ j, 0 ≤ j ∧ j < k → Znth j l 0 ≤ v) ∧ (v=0 ∨ ∃ j, (0 ≤ j ∧ j < k) ∧ Znth j l 0=v)
def ClampedBest1Upto (a : List Int) (k v : Int) : Prop := 0 ≤ v ∧
  (∀ j w, 0 ≤ j ∧ j < k → Best1EndingAt a j w → w ≤ v) ∧
  (v=0 ∨ ∃ j w, (0 ≤ j ∧ j < k) ∧ Best1EndingAt a j w ∧ w=v)

def Bit0Model (a vals dp m : List Int) (k uniq : Int) : Prop := Zlength m=uniq+1 ∧
  ∀ r, 1 ≤ r ∧ r ≤ uniq →
    (∀ j, 0 ≤ j ∧ j < k → RankResult vals uniq (KeyAt a j) r → Znth j dp 0 ≤ Znth r m 0) ∧
    (Znth r m 0=MaxBitNeg ∨ ∃ j, (0 ≤ j ∧ j < k) ∧ RankResult vals uniq (KeyAt a j) r ∧ Znth r m 0=Znth j dp 0)
def Bit1Model (a vals m : List Int) (k uniq : Int) : Prop := Zlength m=uniq+1 ∧
  ∀ r, 1 ≤ r ∧ r ≤ uniq →
    (∀ j w, 0 ≤ j ∧ j < k → Best1EndingAt a j w → RankResult vals uniq (KeyAt a j+1) r → w ≤ Znth r m 0) ∧
    (Znth r m 0=MaxBitNeg ∨ ∃ j w, (0 ≤ j ∧ j < k) ∧ Best1EndingAt a j w ∧
      RankResult vals uniq (KeyAt a j+1) r ∧ Znth r m 0=w)

def MaxBitAddProgress (entry current : List Int) (nvals target cursor v : Int) : Prop :=
  Zlength current=Zlength entry ∧ (cursor ≤ nvals → MaxBitCovers cursor target) ∧
  ∀ t, 1 ≤ t ∧ t ≤ nvals →
    (MaxBitCovers t target ∧ t < cursor → Znth t current 0=max (Znth t entry 0) v) ∧
    (¬MaxBitCovers t target ∨ cursor ≤ t → Znth t current 0=Znth t entry 0)
def MaxBitQueryState (m : List Int) (target cursor acc : Int) : Prop := acc=RangeMax m (cursor+1) (target+1)
def RankSearchState (l : List Int) (v lo hi : Int) : Prop :=
  (∀ k, 0 ≤ k ∧ k < lo → Znth k l 0 < v) ∧ v ≤ Znth hi l 0

end
end CF09P089
