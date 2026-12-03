import SimpleC.SL.LeanPrinterPrelude
import MaxMinLib.MaxMin
import Mathlib.Data.Nat.Prime.Basic
namespace CF09P082
open AUXLib MaxMinLib
noncomputable section

def Count (x:Int) (xs:List Int) : Int := Zlength (xs.filter (fun y => y=x))
def IsPositiveGcd (d:Int) (xs:List Int) : Prop :=
  0<d ∧ xs≠[] ∧ d=xs.foldr (fun x y => (Int.gcd x y:Int)) 0
def KeptAfterRemoval (a:List Int) (l r:Int) (kept:List Int) : Prop :=
  (0≤l ∧ l≤r) ∧ r≤Zlength a ∧ r-l<Zlength a ∧ kept=sublist 0 l a++sublist r (Zlength a) a
def Adjusted (kept delta result:List Int) : Prop :=
  Zlength delta=Zlength kept ∧ Forall (fun d => d = -1 ∨ d=0 ∨ d=1) delta ∧
    result=(kept.zip delta).map (fun q => q.1+q.2)
def ChangeCost (del change l r:Int) (delta:List Int) : Int :=
  (r-l)*del+Count (-1) delta*change+Count 1 delta*change
def GCDChange (a:List Int) (del change cost:Int) : Prop :=
  ∃l r:Int,∃kept delta result:List Int,KeptAfterRemoval a l r kept ∧ Adjusted kept delta result ∧
    (∃g:Int,1<g ∧ IsPositiveGcd g result) ∧ cost=ChangeCost del change l r delta
def Pre (_del _change:Int) (_a:List Int) : Prop := True
def Spec (del change:Int) (a:List Int) (out:Int) : Prop := min_value_of_subset (·≤·) (GCDChange a del change) id out
def INF : Int := 4611686018427387904
def DPValue (S:Int→Prop) (v:Int) : Prop := min_value_of_subset_with_default (·≤·) S id INF v
def PartialPlanCost (a:List Int) (del change p i l r c:Int) : Prop :=
  0≤l ∧ l≤r ∧ r≤i ∧ i≤Zlength a ∧ ∃delta result:List Int,
    Adjusted (sublist 0 l a++sublist r i a) delta result ∧ Forall (fun y => p∣y) result ∧
    c=ChangeCost del change l r delta
def PFeasiblePlan (a:List Int) (del change p c:Int) : Prop :=
  ∃l r:Int,r-l<Zlength a ∧ PartialPlanCost a del change p (Zlength a) l r c
def CostForPrime (a:List Int) (del change p out:Int) : Prop := DPValue (PFeasiblePlan a del change p) out
def Prime (p:Int) : Prop := Nat.Prime p.toNat
def AddFactorsResult (v0:Int) (fs:List Int) : Prop :=
  Forall (fun d => 2≤d ∧ d∣v0) fs ∧ (∀q:Int,Prime q → q∣v0 → q∈fs) ∧ Zlength fs≤30
def FactorsSoFar (v0 v:Int) (fs:List Int) : Prop :=
  1≤v ∧ v∣v0 ∧ Forall (fun q => 2≤q ∧ q∣v0) fs ∧ (∀q:Int,Prime q → q∣v0 → q∣v ∨ q∈fs)
def AddFactorsScan (v0 v d:Int) (fs:List Int) : Prop :=
  FactorsSoFar v0 v fs ∧ (∀q:Int,2≤q → q<d → ¬q∣v) ∧ Z.pow 2 (Zlength fs)*v≤v0
def AddFactorsExtract (v0 v d:Int) (fs:List Int) : Prop :=
  FactorsSoFar v0 v fs ∧ (∀q:Int,2≤q → q<d → ¬q∣v) ∧ 2≤d ∧ d∈fs ∧ Z.pow 2 (Zlength fs-1)*v≤v0
def AddFactorsResidual (v0 v:Int) (fs:List Int) : Prop :=
  FactorsSoFar v0 v fs ∧ (v=1 ∨ Prime v) ∧ Z.pow 2 (Zlength fs)*v≤v0
def ElemCost (change p x:Int) : Int :=
  if x%p=0 then 0 else if (x-1)%p=0 ∨ (x+1)%p=0 then change else INF
def DPKeep (a:List Int) (del change p i c:Int) : Prop := PartialPlanCost a del change p i i i c
def DPCutFresh (a:List Int) (del change p i c:Int) : Prop := PartialPlanCost a del change p i 0 i c
def DPCutAfterKeep (a:List Int) (del change p i c:Int) : Prop := ∃l:Int,1≤l ∧ l<i ∧ PartialPlanCost a del change p i l i c
def DPAfter (a:List Int) (del change p i c:Int) : Prop := ∃l r:Int,r<i ∧ PartialPlanCost a del change p i l r c
def CostForPrimeState (a:List Int) (del change p i keep cutFresh cutAfterKeep after:Int) : Prop :=
  DPValue (DPKeep a del change p i) keep ∧ DPValue (DPCutFresh a del change p i) cutFresh ∧
    DPValue (DPCutAfterKeep a del change p i) cutAfterKeep ∧ DPValue (DPAfter a del change p i) after
def CandidateCoverage (x y d:Int) (fs:List Int) : Prop :=
  Forall (fun q => 2≤q) fs ∧ (∀q e:Int,Prime q → -1≤e → e<d → (q∣x+e ∨ q∣y+e) → q∈fs)
def BestPrefixCost (a:List Int) (del change:Int) (ps:List Int) (i best:Int) : Prop :=
  DPValue (fun c => ∃j:Int,(0≤j ∧ j<i) ∧ CostForPrime a del change (Znth j ps 0) c) best
end
end CF09P082
