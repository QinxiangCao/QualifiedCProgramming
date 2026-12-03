import SimpleC.SL.LeanPrinterPrelude
import MaxMinLib.MaxMin
import Mathlib.Data.Set.Card

namespace CF00P082
open AUXLib MaxMinLib
noncomputable section
open Classical

def DistanceArray (a b : List Int) : Prop :=
  Zlength b = Zlength a ∧ ∀ i, 0 ≤ i ∧ i < Zlength a →
    min_value_of_subset (· ≤ ·)
      (fun j : Int => (0 ≤ j ∧ j < Zlength a) ∧ Znth j a 0 ≠ Znth i a 0)
      (fun j => |i-j|) (Znth i b 0)

def UsesEveryValue (k : Int) (a : List Int) : Prop :=
  Forall (fun x => 1 ≤ x ∧ x ≤ k) a ∧ ∀ x, 1 ≤ x ∧ x ≤ k → x ∈ a

def Pre (n k : Int) : Prop := (2 ≤ n ∧ n ≤ 200000) ∧ (2 ≤ k ∧ k ≤ min n 10)

def Spec (n k out : Int) : Prop :=
  out = (Set.ncard {b : List Int |
    (Zlength b = n ∧ Forall (fun d => 0 ≤ d ∧ d < n) b) ∧
      ∃ a, Zlength a = n ∧ UsesEveryValue k a ∧ DistanceArray a b} : Int) % 998244353

def Zmin : Int → Int → Int := min
def P082Modulus : Int := 998244353
def P082Index (k row col : Int) : Int := row * (k+1) + col
def P082Norm (x : Int) : Int := x % P082Modulus

def P082InitState (n k nextRow : Int) (dp pref : List Int) : Prop :=
  Zlength dp = (n+1)*(k+1) ∧ Zlength pref = (n+1)*(k+1) ∧
  (∀ q, 0 ≤ q ∧ q < Zlength dp →
    (0 ≤ Znth q dp 0 ∧ Znth q dp 0 < P082Modulus) ∧
    (0 ≤ Znth q pref 0 ∧ Znth q pref 0 < P082Modulus)) ∧
  (∀ row, 1 ≤ row ∧ row < nextRow →
    Znth (P082Index k row 1) dp 0 = 1 ∧ Znth (P082Index k row 1) pref 0 = row) ∧
  (∀ row, nextRow ≤ row ∧ row ≤ n →
    Znth (P082Index k row 1) dp 0 = 0 ∧ Znth (P082Index k row 1) pref 0 = 0) ∧
  (∀ row col, 0 ≤ row ∧ row ≤ n → 0 ≤ col ∧ col ≤ k →
    row = 0 ∨ col = 0 ∨ 2 ≤ col →
    Znth (P082Index k row col) dp 0 = 0 ∧ Znth (P082Index k row col) pref 0 = 0)

def P082BaseColumns (n k : Int) (dp pref : List Int) : Prop :=
  Zlength dp = (n+1)*(k+1) ∧ Zlength pref = (n+1)*(k+1) ∧
  (∀ q, 0 ≤ q ∧ q < Zlength dp →
    (0 ≤ Znth q dp 0 ∧ Znth q dp 0 < P082Modulus) ∧
    (0 ≤ Znth q pref 0 ∧ Znth q pref 0 < P082Modulus)) ∧
  (∀ row, 1 ≤ row ∧ row ≤ n →
    Znth (P082Index k row 1) dp 0 = 1 ∧ Znth (P082Index k row 1) pref 0 = row) ∧
  (∀ col, 0 ≤ col ∧ col ≤ k →
    Znth (P082Index k 0 col) dp 0 = 0 ∧ Znth (P082Index k 0 col) pref 0 = 0)

def P082RawCell (k row col : Int) (dp pref : List Int) : Int :=
  Znth (P082Index k (row-1) (col-1)) pref 0 -
    (if 3 ≤ row then Znth (P082Index k (row-2) (col-1)) dp 0 else 0) +
    (if col = k then Znth (P082Index k (row-1) k) pref 0 -
      (if 3 ≤ row then Znth (P082Index k (row-2) k) dp 0 else 0) else 0)

def P082CellEquation (k row col : Int) (dp pref : List Int) : Prop :=
  Znth (P082Index k row col) dp 0 = P082Norm (P082RawCell k row col dp pref) ∧
  Znth (P082Index k row col) pref 0 =
    P082Norm (Znth (P082Index k (row-1) col) pref 0 + Znth (P082Index k row col) dp 0)

def P082ColumnsState (n k nextCol : Int) (dp pref : List Int) : Prop :=
  P082BaseColumns n k dp pref ∧ ∀ col row,
    2 ≤ col ∧ col < nextCol → 1 ≤ row ∧ row ≤ n → P082CellEquation k row col dp pref
def P082ColumnProgress (n k col nextRow : Int) (dp pref : List Int) : Prop :=
  P082ColumnsState n k col dp pref ∧
    ∀ row, 1 ≤ row ∧ row < nextRow → P082CellEquation k row col dp pref
def P082FinalExpression (k n : Int) (dp : List Int) : Int :=
  P082Norm (Znth (P082Index k n k) dp 0 + Znth (P082Index k (n-2) (k-1)) dp 0 +
    Znth (P082Index k (n-2) k) dp 0)
def P082FinalValue (n k : Int) (dp : List Int) (out : Int) : Prop :=
  out = P082FinalExpression k n dp ∧ Spec n k out

def P082CoreCarrier (size runs : Int) (parts : List Int) : Prop :=
  Zlength parts = runs ∧ Forall (fun x => 1 ≤ x ∧ x < size+1) parts
def P082CoreComposition (size runs : Int) (parts : List Int) : Prop :=
  P082CoreCarrier size runs parts ∧ parts.foldr (·+·) 0 = size ∧
    ∀ t, 1 ≤ t ∧ t < runs → Znth t parts 0 ≠ 2
def P082ExactCoreCount (size runs : Int) : Int :=
  Set.ncard {parts | P082CoreComposition size runs parts}
def P082SumRange (lo hi : Int) (f : Int → Int) : Int :=
  ((List.range (hi+1-lo).toNat).map (fun i => f (lo+i))).sum
def P082SaturatedCoreCount (size threshold : Int) : Int :=
  P082SumRange threshold size (P082ExactCoreCount size)
def P082PrefixCoreCount (size threshold cap : Int) : Int :=
  P082SumRange 0 size (fun total => if threshold < cap then P082ExactCoreCount total threshold
    else P082SaturatedCoreCount total threshold)
def P082SemanticCell (k row col : Int) (dp pref : List Int) : Prop :=
  Znth (P082Index k row col) dp 0 = P082Norm
    (if col < k then P082ExactCoreCount row col else P082SaturatedCoreCount row k) ∧
  Znth (P082Index k row col) pref 0 = P082Norm (P082PrefixCoreCount row col k)
def P082SemanticInit (_n k nextRow : Int) (dp pref : List Int) : Prop :=
  ∀ row, 0 ≤ row ∧ row < nextRow → P082SemanticCell k row 1 dp pref
def P082SemanticColumns (n k nextCol : Int) (dp pref : List Int) : Prop :=
  ∀ col row, 1 ≤ col ∧ col < nextCol → 0 ≤ row ∧ row ≤ n → P082SemanticCell k row col dp pref
def P082SemanticProgress (n k col nextRow : Int) (dp pref : List Int) : Prop :=
  P082SemanticColumns n k col dp pref ∧
    ∀ row, 0 ≤ row ∧ row < nextRow → P082SemanticCell k row col dp pref
def P082CanonicalAnswer (n k : Int) : Int :=
  P082Norm (P082SaturatedCoreCount n k + P082ExactCoreCount (n-2) (k-1) +
    P082SaturatedCoreCount (n-2) k)
def P082CanonicalProfile (n k : Int) (parts : List Int) : Prop :=
  parts.foldr (·+·) 0 = n ∧ k ≤ Zlength parts ∧ Forall (fun x => 1 ≤ x ∧ x ≤ n) parts ∧
    ∀ t, 1 ≤ t ∧ t < Zlength parts-1 → Znth t parts 0 ≠ 2

end
end CF00P082
