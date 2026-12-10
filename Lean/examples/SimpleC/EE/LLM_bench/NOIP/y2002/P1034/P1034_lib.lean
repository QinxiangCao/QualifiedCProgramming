import SimpleC.SL.LeanPrinterPrelude
import MaxMinLib.Interface
namespace SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_lib
open AUXLib MaxMinLib
def RectangleArea (r : (Int × Int) × (Int × Int)) : Int :=
  (r.1.2-r.1.1) * (r.2.2-r.2.1)
def ClosedSeparated (r s : (Int × Int) × (Int × Int)) : Prop :=
  r.1.2 < s.1.1 ∨ s.1.2 < r.1.1 ∨ r.2.2 < s.2.1 ∨ s.2.2 < r.2.1
def RectangleCover (xs ys : List Int) (k : Int) (rects : List ((Int × Int) × (Int × Int))) : Prop :=
  Zlength rects ≤ k ∧ Forall (fun r => r.1.1 ≤ r.1.2 ∧ r.2.1 ≤ r.2.2) rects ∧
  (∀ i j, (0 ≤ i ∧ i < j) → j < Zlength rects →
    ClosedSeparated (Znth i rects ((0,0),(0,0))) (Znth j rects ((0,0),(0,0)))) ∧
  (∀ i, (0 ≤ i ∧ i < Zlength xs) → ∃ r,
    r ∈ rects ∧ (r.1.1 ≤ Znth i xs 0 ∧ Znth i xs 0 ≤ r.1.2) ∧
    (r.2.1 ≤ Znth i ys 0 ∧ Znth i ys 0 ≤ r.2.2))
def Spec (xs ys : List Int) (k out : Int) : Prop :=
  min_value_of_subset (· ≤ ·) (RectangleCover xs ys k) (fun rects => AUXLib.sum (rects.map RectangleArea)) out
def GroupBound (coords labels : List Int) (len group lower out : Int) : Prop :=
  if lower = 0 then
    max_value_of_subset (· ≤ ·)
      (fun v => v = -1 ∨ ∃ i, (0 ≤ i ∧ i < len) ∧ Znth i labels 0 = group ∧ v = Znth i coords 0) (fun v => v) out
  else
    min_value_of_subset (· ≤ ·)
      (fun v => v = 501 ∨ ∃ i, (0 ≤ i ∧ i < len) ∧ Znth i labels 0 = group ∧ v = Znth i coords 0) (fun v => v) out
def GroupArea (xs ys labels : List Int) (len group area : Int) : Prop :=
  ∃ lx rx ly ty, GroupBound xs labels len group 1 lx ∧ GroupBound xs labels len group 0 rx ∧
    GroupBound ys labels len group 1 ly ∧ GroupBound ys labels len group 0 ty ∧
    ((lx > rx ∧ area = 0) ∨ (lx ≤ rx ∧ area = (rx-lx)*(ty-ly)))
def GroupSeparated (xs ys labels : List Int) (len g h : Int) : Prop :=
  ∃ lx rx ly ty hlx hrx hby hty,
    GroupBound xs labels len g 1 lx ∧ GroupBound xs labels len g 0 rx ∧
    GroupBound ys labels len g 1 ly ∧ GroupBound ys labels len g 0 ty ∧
    GroupBound xs labels len h 1 hlx ∧ GroupBound xs labels len h 0 hrx ∧
    GroupBound ys labels len h 1 hby ∧ GroupBound ys labels len h 0 hty ∧
    (lx > rx ∨ hlx > hrx ∨ ClosedSeparated ((lx,rx),(ly,ty)) ((hlx,hrx),(hby,hty)))
def GroupsArea (xs ys labels : List Int) (len groups area : Int) : Prop :=
  ∃ areas : List Int, Zlength areas = groups ∧
    (∀ g, (0 ≤ g ∧ g < groups) → GroupArea xs ys labels len g (Znth g areas 0)) ∧ area = AUXLib.sum areas
def AssignmentEvaluation (xs ys labels : List Int) (len k out : Int) : Prop :=
  (out = 250001 ∧ ∃ g h, (0 ≤ h ∧ h < g) ∧ g < k ∧ ¬ GroupSeparated xs ys labels len g h) ∨
  (GroupsArea xs ys labels len k out ∧ ∀ g h, (0 ≤ h ∧ h < g) → g < k → GroupSeparated xs ys labels len g h)
def AssignmentMinimum (xs ys labels : List Int) (pos k limit cap out : Int) : Prop :=
  min_value_of_subset (· ≤ ·)
    (fun cost => cost = cap ∨ ∃ complete : List Int,
      Zlength complete = Zlength xs ∧ Forall (fun g => 0 ≤ g ∧ g < k) complete ∧
      sublist 0 pos complete = sublist 0 pos labels ∧
      (pos = Zlength xs ∨ Znth pos complete 0 < limit) ∧
      AssignmentEvaluation xs ys complete (Zlength xs) k cost ∧ cost < cap)
    (fun cost => cost) out
end SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_lib
