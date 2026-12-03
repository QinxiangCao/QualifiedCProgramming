import SimpleC.SL.LeanPrinterPrelude
import SumLib.ZRange
import Mathlib.Data.List.Induction
import AUXLib.MonotonicList
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P058_1721D_maximum_and_lib
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Algorithms.paint_house_ii.paint_house_ii_lib
open AUXLib MaxMinLib
abbrev PaintHouseIIInf : Int := 1000000000
def PaintCostAt (costs : List (List Int)) (row color : Int) : Int := Znth color (Znth row costs []) 0
def PaintHouseIILegalColoring (k n : Int) (colors : List Int) : Prop :=
  Zlength colors=n ∧ Forall (fun color=>0≤color ∧ color<k) colors ∧ ∀ i,0≤i ∧ i<n-1 → Znth i colors (-1)≠Znth (i+1) colors (-1)
noncomputable def PaintHouseIIColoringCost (costs : List (List Int)) (n : Int) (colors : List Int) : Int :=
  SumLib.sum (fun i:Int=>0≤i ∧ i<n) (fun i=>PaintCostAt costs i (Znth i colors (-1)))
def PaintHouseIIPrefixLastColor (row : Int) (colors : List Int) (color : Int) : Prop :=
  (row=0 ∧ color= -1) ∨ (1≤row ∧ color=Znth (row-1) colors (-1))
inductive PaintHouseIIPrefixCost (costs : List (List Int)) (n k : Int) : Int → Int → Int → Prop
  | nil (hn:0≤n) : PaintHouseIIPrefixCost costs n k 0 (-1) 0
  | cons (row prev_color prev_value color value : Int) (hr:0≤row ∧ row<n) (hc:0≤color ∧ color<k)
      (hne:prev_color≠color) (hp:PaintHouseIIPrefixCost costs n k row prev_color prev_value)
      (he:value=prev_value+PaintCostAt costs row color) : PaintHouseIIPrefixCost costs n k (row+1) color value
def PaintHouseIIBestColor (costs : List (List Int)) (n k row color value : Int) : Prop :=
  PaintHouseIIPrefixCost costs n k row color value ∧ min_value_of_subset (·≤·) (fun p:Int×Int=>PaintHouseIIPrefixCost costs n k row p.1 p.2) Prod.snd value
def PaintHouseIIAlternativeMinimum (costs : List (List Int)) (n k row color value : Int) : Prop :=
  (row=0 ∧ color= -1 ∧ value=0) ∨ (1≤row ∧ min_value_of_subset (·≤·) (fun p:Int×Int=>p.1≠color ∧ PaintHouseIIPrefixCost costs n k row p.1 p.2) Prod.snd value)
def PaintHouseIIRowMinima (costs : List (List Int)) (n k row min1 min2 color : Int) : Prop :=
  (row=0 ∧ min1=0 ∧ min2=0 ∧ color= -1) ∨ (1≤row ∧ PaintHouseIIBestColor costs n k row color min1 ∧ PaintHouseIIAlternativeMinimum costs n k row color min2)
def PaintHouseIIPrevCost (costs : List (List Int)) (_k row old_min1 old_min2 old_color color : Int) : Int :=
  PaintCostAt costs row color + if color=old_color then old_min2 else old_min1
def PaintHouseIIPrevSelection (old_min1 old_min2 old_color color prev : Int) : Prop :=
  prev=if color=old_color then old_min2 else old_min1
def PaintHouseIIProcessedCandidate (costs : List (List Int)) (n k row _old_min1 _old_min2 _old_color processed color value : Int) : Prop :=
  (0≤color ∧ color<processed) ∧ PaintHouseIIPrefixCost costs n k (row+1) color value
def PaintHouseIIProcessedBestColor (costs : List (List Int)) (n k row m1 m2 old_color processed color value : Int) : Prop :=
  PaintHouseIIProcessedCandidate costs n k row m1 m2 old_color processed color value ∧
  min_value_of_subset (·≤·) (fun p:Int×Int=>PaintHouseIIProcessedCandidate costs n k row m1 m2 old_color processed p.1 p.2) Prod.snd value
def PaintHouseIIProcessedSecondBest (costs : List (List Int)) (n k row m1 m2 old_color processed color value : Int) : Prop :=
  min_value_of_subset (·≤·) (fun p:Int×Int=>p.1≠color ∧ PaintHouseIIProcessedCandidate costs n k row m1 m2 old_color processed p.1 p.2) Prod.snd value
def PaintHouseIIColorMinima (costs : List (List Int)) (n k row processed old_min1 old_min2 old_color new_min1 new_min2 new_color : Int) : Prop :=
  PaintHouseIIRowMinima costs n k row old_min1 old_min2 old_color ∧
  ((processed=0 ∧ new_min1=PaintHouseIIInf ∧ new_min2=PaintHouseIIInf ∧ new_color= -1) ∨
   (1≤processed ∧ (0≤new_color ∧ new_color<processed) ∧
    PaintHouseIIProcessedBestColor costs n k row old_min1 old_min2 old_color processed new_color new_min1 ∧
    ((processed=1 ∧ new_min2=PaintHouseIIInf) ∨ (2≤processed ∧ PaintHouseIIProcessedSecondBest costs n k row old_min1 old_min2 old_color processed new_color new_min2))))
def PaintHouseIICompletedMinima (costs : List (List Int)) (n k row old_min1 old_min2 old_color new_min1 new_min2 new_color : Int) : Prop :=
  PaintHouseIIColorMinima costs n k row k old_min1 old_min2 old_color new_min1 new_min2 new_color ∧
  PaintHouseIIRowMinima costs n k (row+1) new_min1 new_min2 new_color
noncomputable def PaintHouseIIOptimalCost (costs : List (List Int)) (n k answer : Int) : Prop :=
  min_value_of_subset (·≤·) (PaintHouseIILegalColoring k n) (PaintHouseIIColoringCost costs n) answer

theorem prefix_bounds (costs : List (List Int)) (n k row color value : Int)
    (hc:∀ r c,0≤r ∧ r<n → 0≤c ∧ c<k → 0≤PaintCostAt costs r c ∧ PaintCostAt costs r c≤10000)
    (hp:PaintHouseIIPrefixCost costs n k row color value) : (0≤row ∧ row≤n) ∧ (0≤value ∧ value≤row*10000) := by
  induction hp with
  | nil hn => exact ⟨⟨by omega,hn⟩,by omega⟩
  | cons row pc pv color value hr hcolor hne hp he ih => have hb:=hc row color hr hcolor;constructor <;> omega

theorem prefix_row_bounds (costs : List (List Int)) (n k row color value : Int)
    (hp:PaintHouseIIPrefixCost costs n k row color value) : 0≤row ∧ row≤n := by
  cases hp with
  | nil hn => exact ⟨by omega,hn⟩
  | cons r pc pv color value hr hc hne hp he => omega

theorem prefix_zero (costs : List (List Int)) (n k color value : Int)
    (hp:PaintHouseIIPrefixCost costs n k 0 color value) : color= -1 ∧ value=0 := by
  generalize hz:(0:Int)=r at hp
  cases hp with
  | nil hn => exact ⟨rfl,rfl⟩
  | cons row pc pv color value hr hc hne hp he => omega

theorem prefix_color (costs : List (List Int)) (n k row color value : Int) (hr:1≤row)
    (hp:PaintHouseIIPrefixCost costs n k row color value) : 0≤color ∧ color<k := by
  cases hp with
  | nil hn => omega
  | cons r pc pv color value hrow hc hne hp he => exact hc

theorem prefix_inv (costs : List (List Int)) (n k row color value : Int) (hr:0≤row)
    (hp:PaintHouseIIPrefixCost costs n k (row+1) color value) :
    ∃ pc pv,pc≠color ∧ PaintHouseIIPrefixCost costs n k row pc pv ∧ value=pv+PaintCostAt costs row color := by
  generalize hz:row+1=rr at hp
  cases hp with
  | nil hn => omega
  | cons r pc pv color value hrow hc hne hp he =>
    have h:r=row := by omega
    subst r
    exact ⟨pc,pv,hne,hp,he⟩

theorem prev_minimum (costs : List (List Int)) (n k row m1 m2 oc color prev : Int)
    (hr:0≤row ∧ row<n) (hc:0≤color ∧ color<k) (hm:PaintHouseIIRowMinima costs n k row m1 m2 oc)
    (hs:PaintHouseIIPrevSelection m1 m2 oc color prev) :
    (∃ pc,pc≠color ∧ PaintHouseIIPrefixCost costs n k row pc prev) ∧
    (∀ pc pv,pc≠color → PaintHouseIIPrefixCost costs n k row pc pv → prev≤pv) := by
  rcases hm with ⟨rfl,rfl,rfl,rfl⟩ | ⟨hrow,hbest,halt⟩
  · have he:prev=0 := by unfold PaintHouseIIPrevSelection at hs;rw[if_neg (by omega)] at hs;exact hs
    rw[he]
    refine ⟨⟨-1,by omega,PaintHouseIIPrefixCost.nil (costs:=costs) (n:=n) (k:=k) (by omega)⟩,?_⟩
    intro pc pv hne hp
    have hh:=prefix_zero costs n k pc pv hp
    omega
  · unfold PaintHouseIIPrevSelection at hs
    by_cases he:color=oc
    · rw[if_pos he] at hs
      subst color
      rcases halt with hbad | ⟨hrow,hh⟩
      · omega
      · rcases hh with ⟨⟨bc,bv⟩,⟨⟨hne,hp⟩,hmin⟩,hv⟩
        change bv=m2 at hv
        have he:prev=bv := hs.trans hv.symm
        refine ⟨⟨bc,hne,he ▸ hp⟩,?_⟩
        intro pc pv hne hp
        have hh:=hmin (pc,pv) ⟨hne,hp⟩
        change bv≤pv at hh
        omega
    · rw[if_neg he] at hs
      rcases hbest with ⟨hp,⟨⟨bc,bv⟩,⟨_,hmin⟩,hv⟩⟩
      change bv=m1 at hv
      refine ⟨⟨oc,Ne.symm he,hs ▸ hp⟩,?_⟩
      intro pc pv hne hp
      have hh:=hmin (pc,pv) hp
      change bv≤pv at hh
      omega

theorem next_candidate (costs : List (List Int)) (n k row m1 m2 oc color prev : Int)
    (hr:0≤row ∧ row<n) (hc:0≤color ∧ color<k) (hm:PaintHouseIIRowMinima costs n k row m1 m2 oc)
    (hs:PaintHouseIIPrevSelection m1 m2 oc color prev) : PaintHouseIIPrefixCost costs n k (row+1) color (prev+PaintCostAt costs row color) := by
  obtain ⟨pc,hne,hp⟩:=(prev_minimum costs n k row m1 m2 oc color prev hr hc hm hs).1
  exact .cons row pc prev color _ hr hc hne hp rfl

theorem next_lower_bound (costs : List (List Int)) (n k row m1 m2 oc color prev value : Int)
    (hr:0≤row ∧ row<n) (hc:0≤color ∧ color<k) (hm:PaintHouseIIRowMinima costs n k row m1 m2 oc)
    (hs:PaintHouseIIPrevSelection m1 m2 oc color prev) (hp:PaintHouseIIPrefixCost costs n k (row+1) color value) :
    prev+PaintCostAt costs row color≤value := by
  obtain ⟨pc,pv,hne,hp,he⟩:=prefix_inv costs n k row color value hr.1 hp
  have hh:=(prev_minimum costs n k row m1 m2 oc color prev hr hc hm hs).2 pc pv hne hp
  omega

def MinValue (P : Int → Int → Prop) (v : Int) : Prop := (∃ c,P c v) ∧ ∀ c w,P c w → v≤w
theorem min_value_iff (P : Int → Int → Prop) (v : Int) :
    min_value_of_subset (·≤·) (fun p:Int×Int=>P p.1 p.2) Prod.snd v ↔ MinValue P v := by
  constructor
  · rintro ⟨⟨c,w⟩,⟨hp,hm⟩,he⟩
    change w=v at he
    subst w
    exact ⟨⟨c,hp⟩,fun d u hu=>hm (d,u) hu⟩
  · rintro ⟨⟨c,hp⟩,hm⟩
    exact ⟨(c,v),⟨hp,fun p hp=>hm p.1 p.2 hp⟩,rfl⟩
def RangeCandidate (P : Int → Int → Prop) (upto c v : Int) : Prop := (0≤c ∧ c<upto) ∧ P c v
def TwoMin (P : Int → Int → Prop) (upto m1 m2 c : Int) : Prop :=
  (upto=0 ∧ m1=PaintHouseIIInf ∧ m2=PaintHouseIIInf ∧ c= -1) ∨
  (1≤upto ∧ (0≤c ∧ c<upto) ∧ P c m1 ∧
   (∀ d v,RangeCandidate P upto d v → m1≤v) ∧
   ((upto=1 ∧ m2=PaintHouseIIInf) ∨ (2≤upto ∧ MinValue (fun d v=>d≠c ∧ RangeCandidate P upto d v) m2)))

theorem two_min_new_best (P : Int → Int → Prop) (upto m1 m2 c total : Int)
    (hu:0≤upto) (ht:total<m1) (hp:P upto total) (hl:∀ v,P upto v → total≤v)
    (hm:TwoMin P upto m1 m2 c) : TwoMin P (upto+1) total m1 upto := by
  right
  refine ⟨by omega,⟨hu,by omega⟩,hp,?_,?_⟩
  · intro d v hd
    by_cases he:d=upto
    · subst d;exact hl v hd.2
    · rcases hm with hzero | ⟨hpos,hc,hp,hm,hsecond⟩
      · have hz:=hzero.1;have hb:=hd.1;omega
      · have hh:=hm d v ⟨⟨hd.1.1,by have hb:=hd.1;omega⟩,hd.2⟩;omega
  · rcases hm with ⟨rfl,rfl,hz,hc⟩ | ⟨hpos,hc,hp,hm,hsecond⟩
    · exact Or.inl ⟨rfl,rfl⟩
    · right
      refine ⟨by omega,⟨⟨c,by omega,⟨⟨hc.1,by omega⟩,hp⟩⟩,?_⟩⟩
      intro d v hd
      exact hm d v ⟨⟨hd.2.1.1,by have hh:=hd.2.1;have hn:=hd.1;omega⟩,hd.2.2⟩

theorem two_min_new_second (P : Int → Int → Prop) (upto m1 m2 c total : Int)
    (hu:0≤upto) (ht:m1≤total) (ht2:total<m2) (hp:P upto total) (hl:∀ v,P upto v → total≤v)
    (hm:TwoMin P upto m1 m2 c) : TwoMin P (upto+1) m1 total c := by
  rcases hm with ⟨hz,h1,h2,hc⟩ | ⟨hpos,hc,hpold,hm,hsecond⟩
  · omega
  · right
    refine ⟨by omega,⟨hc.1,by omega⟩,hpold,?_,Or.inr ⟨by omega,⟨⟨upto,by omega,⟨⟨hu,by omega⟩,hp⟩⟩,?_⟩⟩⟩
    · intro d v hd
      by_cases he:d=upto
      · subst d;have hh:=hl v hd.2;omega
      · exact hm d v ⟨⟨hd.1.1,by have hh:=hd.1;omega⟩,hd.2⟩
    · intro d v hd
      by_cases he:d=upto
      · subst d;exact hl v hd.2.2
      · rcases hsecond with ⟨hz,hv⟩ | ⟨h2,hsecond⟩
        · have hb:=hd.2.1;have hn:=hd.1;omega
        · have hh:=hsecond.2 d v ⟨hd.1,⟨⟨hd.2.1.1,by have hb:=hd.2.1;omega⟩,hd.2.2⟩⟩
          omega

theorem two_min_keep (P : Int → Int → Prop) (upto m1 m2 c total : Int)
    (ht:m1≤total) (ht2:m2≤total) (hcap:total<PaintHouseIIInf) (hl:∀ v,P upto v → total≤v)
    (hm:TwoMin P upto m1 m2 c) : TwoMin P (upto+1) m1 m2 c := by
  rcases hm with ⟨hz,h1,h2,hc⟩ | ⟨hpos,hc,hpold,hm,hsecond⟩
  · omega
  · rcases hsecond with ⟨hz,hv⟩ | ⟨h2,⟨⟨d,wit⟩,hmin⟩⟩
    · omega
    · right
      refine ⟨by omega,⟨hc.1,by omega⟩,hpold,?_,Or.inr ⟨by omega,⟨⟨d,wit.1,⟨⟨wit.2.1.1,by have hh:=wit.2.1;omega⟩,wit.2.2⟩⟩,?_⟩⟩⟩
      · intro e v he
        by_cases heq:e=upto
        · subst e;have hh:=hl v he.2;omega
        · exact hm e v ⟨⟨he.1.1,by have hb:=he.1;omega⟩,he.2⟩
      · intro e v he
        by_cases heq:e=upto
        · subst e;have hh:=hl v he.2.2;omega
        · exact hmin e v ⟨he.1,⟨⟨he.2.1.1,by have hb:=he.2.1;omega⟩,he.2.2⟩⟩


theorem minima_view (costs : List (List Int)) (n k row processed m1 m2 oc v1 v2 c : Int) :
    PaintHouseIIColorMinima costs n k row processed m1 m2 oc v1 v2 c ↔
    PaintHouseIIRowMinima costs n k row m1 m2 oc ∧ TwoMin (PaintHouseIIPrefixCost costs n k (row+1)) processed v1 v2 c := by
  constructor
  · rintro ⟨hr,hzero|⟨hp,hc,hbest,hsecond⟩⟩
    · exact ⟨hr,Or.inl hzero⟩
    · refine ⟨hr,Or.inr ⟨hp,hc,hbest.1.2,((min_value_iff _ _).mp hbest.2).2,?_⟩⟩
      rcases hsecond with hzero | ⟨hp,hm⟩
      · exact Or.inl hzero
      · exact Or.inr ⟨hp,(min_value_iff _ _).mp hm⟩
  · rintro ⟨hr,hzero|⟨hp,hc,hbest,hmin,hsecond⟩⟩
    · exact ⟨hr,Or.inl hzero⟩
    · refine ⟨hr,Or.inr ⟨hp,hc,⟨⟨hc,hbest⟩,(min_value_iff _ _).mpr ⟨⟨c,hc,hbest⟩,hmin⟩⟩,?_⟩⟩
      rcases hsecond with hzero | ⟨hp,hm⟩
      · exact Or.inl hzero
      · exact Or.inr ⟨hp,(min_value_iff _ _).mpr hm⟩

theorem color_update_best (costs : List (List Int)) (n k row processed m1 m2 oc v1 v2 c prev total : Int)
    (hr:0≤row ∧ row<n) (hc:0≤processed ∧ processed<k) (ht:total<v1)
    (hs:PaintHouseIIPrevSelection m1 m2 oc processed prev) (he:total=prev+PaintCostAt costs row processed)
    (hm:PaintHouseIIColorMinima costs n k row processed m1 m2 oc v1 v2 c) :
    PaintHouseIIColorMinima costs n k row (processed+1) m1 m2 oc total v1 processed := by
  obtain ⟨hd,hv⟩:=(minima_view _ _ _ _ _ _ _ _ _ _ _).mp hm
  apply (minima_view _ _ _ _ _ _ _ _ _ _ _).mpr
  refine ⟨hd,two_min_new_best _ processed v1 v2 c total hc.1 ht ?_ ?_ hv⟩
  · rw[he];exact next_candidate costs n k row m1 m2 oc processed prev hr hc hd hs
  · intro v hp;rw[he];exact next_lower_bound costs n k row m1 m2 oc processed prev v hr hc hd hs hp

theorem color_update_second (costs : List (List Int)) (n k row processed m1 m2 oc v1 v2 c prev total : Int)
    (hr:0≤row ∧ row<n) (hc:0≤processed ∧ processed<k) (ht:v1≤total) (ht2:total<v2)
    (hs:PaintHouseIIPrevSelection m1 m2 oc processed prev) (he:total=prev+PaintCostAt costs row processed)
    (hm:PaintHouseIIColorMinima costs n k row processed m1 m2 oc v1 v2 c) :
    PaintHouseIIColorMinima costs n k row (processed+1) m1 m2 oc v1 total c := by
  obtain ⟨hd,hv⟩:=(minima_view _ _ _ _ _ _ _ _ _ _ _).mp hm
  apply (minima_view _ _ _ _ _ _ _ _ _ _ _).mpr
  refine ⟨hd,two_min_new_second _ processed v1 v2 c total hc.1 ht ht2 ?_ ?_ hv⟩
  · rw[he];exact next_candidate costs n k row m1 m2 oc processed prev hr hc hd hs
  · intro v hp;rw[he];exact next_lower_bound costs n k row m1 m2 oc processed prev v hr hc hd hs hp

theorem color_keep (costs : List (List Int)) (n k row processed m1 m2 oc v1 v2 c prev total : Int)
    (hr:0≤row ∧ row<n) (hc:0≤processed ∧ processed<k) (ht:v1≤total) (ht2:v2≤total) (hcap:total<PaintHouseIIInf)
    (hs:PaintHouseIIPrevSelection m1 m2 oc processed prev) (he:total=prev+PaintCostAt costs row processed)
    (hm:PaintHouseIIColorMinima costs n k row processed m1 m2 oc v1 v2 c) :
    PaintHouseIIColorMinima costs n k row (processed+1) m1 m2 oc v1 v2 c := by
  obtain ⟨hd,hv⟩:=(minima_view _ _ _ _ _ _ _ _ _ _ _).mp hm
  apply (minima_view _ _ _ _ _ _ _ _ _ _ _).mpr
  refine ⟨hd,two_min_keep _ processed v1 v2 c total ht ht2 hcap ?_ hv⟩
  intro v hp;rw[he];exact next_lower_bound costs n k row m1 m2 oc processed prev v hr hc hd hs hp

theorem completed_row (costs : List (List Int)) (n k row m1 m2 oc v1 v2 c : Int)
    (hr:0≤row) (hk:2≤k) (hm:PaintHouseIIColorMinima costs n k row k m1 m2 oc v1 v2 c) :
    PaintHouseIICompletedMinima costs n k row m1 m2 oc v1 v2 c := by
  refine ⟨hm,Or.inr ⟨by omega,?_,?_⟩⟩
  obtain ⟨hd,hzero|⟨hp,hc,hbest,hmin,hsecond⟩⟩:=(minima_view _ _ _ _ _ _ _ _ _ _ _).mp hm
  · omega
  · refine ⟨hbest,(min_value_iff _ _).mpr ⟨⟨c,hbest⟩,?_⟩⟩
    intro d v hp
    exact hmin d v ⟨prefix_color costs n k (row+1) d v (by omega) hp,hp⟩
  · obtain ⟨hd,hzero|⟨hp,hc,hbest,hmin,hsecond⟩⟩:=(minima_view _ _ _ _ _ _ _ _ _ _ _).mp hm
    · omega
    · rcases hsecond with ⟨hz,hv⟩ | ⟨h2,⟨⟨d,hne,hd⟩,hmin⟩⟩
      · omega
      · right
        refine ⟨by omega,?_⟩
        apply (min_value_iff (fun e v=>e≠c ∧ PaintHouseIIPrefixCost costs n k (row+1) e v) v2).mpr
        refine ⟨⟨d,hne,hd.2⟩,?_⟩
        intro e v hp
        exact hmin e v ⟨hp.1,⟨prefix_color costs n k (row+1) e v (by omega) hp.2,hp.2⟩⟩


theorem snoc_length (xs : List Int) (x : Int) : Zlength (xs++[x])=Zlength xs+1 := by rw[Zlength_app,Zlength_cons,Zlength_nil];omega
theorem snoc_old (xs : List Int) (x i : Int) (hi:0≤i ∧ i<Zlength xs) : Znth i (xs++[x]) (-1)=Znth i xs (-1) := ListLib.app_Znth1 (-1) xs [x] i hi
theorem snoc_last (xs : List Int) (x : Int) : Znth (Zlength xs) (xs++[x]) (-1)=x := by
  rw[AUXLib.app_Znth2 (-1) xs [x] (Zlength xs) (by omega)]
  simp only[Int.sub_self,Znth0_cons]
theorem cost_snoc (costs : List (List Int)) (xs : List Int) (color : Int) :
    PaintHouseIIColoringCost costs (Zlength xs+1) (xs++[color])=PaintHouseIIColoringCost costs (Zlength xs) xs+PaintCostAt costs (Zlength xs) color := by
  unfold PaintHouseIIColoringCost
  rw[SumLib.sum_Z_range_extend_right 0 (Zlength xs) _ (Zlength_nonneg xs),snoc_last]
  congr 1
  apply SumLib.sum_ext
  intro i hi
  rw[snoc_old xs color i hi]
theorem legal_snoc (k row color prev : Int) (xs : List Int) (hp:PaintHouseIILegalColoring k row xs)
    (hl:PaintHouseIIPrefixLastColor row xs prev) (hc:0≤color ∧ color<k) (hne:prev≠color) :
    PaintHouseIILegalColoring k (row+1) (xs++[color]) := by
  refine ⟨by rw[snoc_length,hp.1],?_,?_⟩
  · apply Forall.iff_forall_mem.mpr
    intro x hx
    rcases List.mem_append.mp hx with hx|hx
    · exact hp.2.1.mem hx
    · have he:x=color := List.mem_singleton.mp hx;exact he ▸ hc
  · intro i hi
    have hlen:=hp.1
    rw[snoc_old xs color i ⟨hi.1,by omega⟩]
    by_cases he:i+1=row
    · rw[he,←hlen,snoc_last]
      rcases hl with ⟨hz,hp⟩ | ⟨hr,hp⟩
      · omega
      · have hh:i=row-1 := by omega
        rw[hh,←hp]
        exact hne
    · rw[snoc_old xs color (i+1) ⟨by omega,by omega⟩]
      exact hp.2.2 i ⟨hi.1,by omega⟩
theorem legal_unsnoc (k : Int) (xs : List Int) (color : Int)
    (hp:PaintHouseIILegalColoring k (Zlength xs+1) (xs++[color])) :
    PaintHouseIILegalColoring k (Zlength xs) xs ∧ (0≤color ∧ color<k) ∧
    (1≤Zlength xs → Znth (Zlength xs-1) xs (-1)≠color) := by
  refine ⟨⟨rfl,?_,?_⟩,hp.2.1.mem (List.mem_append_right xs (List.mem_singleton_self color)),?_⟩
  · exact Forall.iff_forall_mem.mpr (by intro x hx;exact hp.2.1.mem (List.mem_append_left [color] hx))
  · intro i hi
    have hh:=hp.2.2 i ⟨hi.1,by omega⟩
    rw[snoc_old xs color i ⟨hi.1,by omega⟩,snoc_old xs color (i+1) ⟨by omega,by omega⟩] at hh
    exact hh
  · intro hn
    have hh:=hp.2.2 (Zlength xs-1) ⟨by omega,by omega⟩
    rw[snoc_old xs color (Zlength xs-1) ⟨by omega,by omega⟩,Int.sub_add_cancel,snoc_last] at hh
    exact hh

theorem prefix_to_legal (costs : List (List Int)) (n k row color value : Int)
    (hp:PaintHouseIIPrefixCost costs n k row color value) :
    ∃ colors,PaintHouseIILegalColoring k row colors ∧ PaintHouseIIPrefixLastColor row colors color ∧ value=PaintHouseIIColoringCost costs row colors := by
  induction hp with
  | nil hn =>
    refine ⟨[],⟨rfl,Forall.nil,by intro i hi;omega⟩,Or.inl ⟨rfl,rfl⟩,?_⟩
    unfold PaintHouseIIColoringCost
    rw[SumLib.sum_Z_range_empty 0 0 _ (by omega)]
  | cons row pc pv color value hr hc hne hp he ih =>
    obtain ⟨colors,hlegal,hlast,hcost⟩:=ih
    refine ⟨colors++[color],legal_snoc k row color pc colors hlegal hlast hc hne,Or.inr ⟨by omega,?_⟩,?_⟩
    · rw[Int.add_sub_cancel,←hlegal.1,snoc_last]
    · rw[←hlegal.1,cost_snoc,hlegal.1,←hcost]
      exact he

theorem legal_to_prefix (costs : List (List Int)) (n k row : Int) (colors : List Int)
    (hr:0≤row ∧ row≤n) (hp:PaintHouseIILegalColoring k row colors) :
    ∃ c,PaintHouseIIPrefixLastColor row colors c ∧ PaintHouseIIPrefixCost costs n k row c (PaintHouseIIColoringCost costs row colors) := by
  induction colors using List.reverseRecOn generalizing row with
  | nil =>
    have he:row=0 := hp.1.symm
    subst row
    refine ⟨-1,Or.inl ⟨rfl,rfl⟩,?_⟩
    unfold PaintHouseIIColoringCost
    rw[SumLib.sum_Z_range_empty 0 0 _ (by omega)]
    exact .nil hr.2
  | append_singleton xs color ih =>
    have he:row=Zlength xs+1 := by rw[←hp.1,snoc_length]
    subst row
    obtain ⟨hxs,hc,hlast⟩:=legal_unsnoc k xs color hp
    obtain ⟨prev,hprev,hp⟩:=ih (Zlength xs) ⟨Zlength_nonneg xs,by omega⟩ hxs
    refine ⟨color,Or.inr ⟨by have hh:=Zlength_nonneg xs;omega,?_⟩,?_⟩
    · rw[Int.add_sub_cancel,snoc_last]
    · rw[cost_snoc]
      apply PaintHouseIIPrefixCost.cons (Zlength xs) prev _ color _ ⟨Zlength_nonneg xs,by omega⟩ hc ?_ hp rfl
      rcases hprev with ⟨hz,hp⟩ | ⟨hn,hp⟩
      · omega
      · rw[hp];exact hlast hn

theorem row_answer (costs : List (List Int)) (n k min1 min2 color : Int) (hn:1≤n)
    (hm:PaintHouseIIRowMinima costs n k n min1 min2 color) : PaintHouseIIOptimalCost costs n k min1 := by
  rcases hm with hzero | ⟨hrow,hbest,hsecond⟩
  · omega
  · obtain ⟨colors,hlegal,hlast,hcost⟩:=prefix_to_legal costs n k n color min1 hbest.1
    refine ⟨colors,⟨hlegal,?_⟩,hcost.symm⟩
    intro other hother
    obtain ⟨c,hc,hp⟩:=legal_to_prefix costs n k n other ⟨by omega,le_rfl⟩ hother
    have hh:=((min_value_iff _ _).mp hbest.2).2 c _ hp
    change PaintHouseIIColoringCost costs n colors≤PaintHouseIIColoringCost costs n other
    rw[←hcost]
    exact hh


theorem nth_mem {A : Type} (xs : List A) (i : Int) (d : A) (hi:0≤i ∧ i<Zlength xs) : Znth i xs d ∈ xs :=
  (Forall_Znth (fun x=>x ∈ xs) d xs).mp (Forall.iff_forall_mem.mpr (fun x hx=>hx)) i hi

theorem row_length (costs : List (List Int)) (k i : Int) (d : List Int)
    (hl:Forall (Eq k) (costs.map Zlength)) (hi:0≤i ∧ i<Zlength costs) : Zlength (Znth i costs d)=k := by
  have hm:Znth i costs d ∈ costs := nth_mem costs i d hi
  exact (hl.mem (List.mem_map.mpr ⟨Znth i costs d,hm,rfl⟩)).symm

theorem cost_bounds (costs : List (List Int)) (n k : Int) (hn:Zlength costs=n)
    (hl:Forall (Eq k) (costs.map Zlength)) (hlo:Forall (Forall (fun x:Int=>0≤x)) costs)
    (hhi:Forall (Forall (fun x:Int=>x≤10000)) costs) :
    ∀ r c,0≤r ∧ r<n → 0≤c ∧ c<k → 0≤PaintCostAt costs r c ∧ PaintCostAt costs r c≤10000 := by
  intro r c hr hc
  have hri:0≤r ∧ r<Zlength costs := by omega
  have hm:Znth r costs [] ∈ costs := nth_mem costs r [] hri
  have hlen:=row_length costs k r [] hl hri
  have hcm:Znth c (Znth r costs []) 0 ∈ Znth r costs [] := nth_mem _ c 0 ⟨hc.1,by omega⟩
  exact ⟨(hlo.mem hm).mem hcm,(hhi.mem hm).mem hcm⟩

theorem row_minima_bounds (costs : List (List Int)) (n k row m1 m2 c : Int)
    (hc:∀ r c,0≤r ∧ r<n → 0≤c ∧ c<k → 0≤PaintCostAt costs r c ∧ PaintCostAt costs r c≤10000)
    (hk:0<k) (hm:PaintHouseIIRowMinima costs n k row m1 m2 c) :
    (0≤m1 ∧ m1≤row*10000) ∧ (0≤m2 ∧ m2≤row*10000) ∧ (-1≤c ∧ c<k) := by
  rcases hm with ⟨rfl,rfl,rfl,rfl⟩ | ⟨hrow,hbest,hsecond⟩
  · exact ⟨by omega,by omega,by omega⟩
  · have hb:=(prefix_bounds costs n k row c m1 hc hbest.1).2
    have hcolor:=prefix_color costs n k row c m1 hrow hbest.1
    rcases hsecond with hzero | ⟨hrow,hm⟩
    · omega
    · obtain ⟨⟨d,hne,hp⟩,hle⟩:=(min_value_iff (fun d v=>d≠c ∧ PaintHouseIIPrefixCost costs n k row d v) m2).mp hm
      exact ⟨hb,(prefix_bounds costs n k row d m2 hc hp).2,⟨by omega,hcolor.2⟩⟩

theorem color_minima_bounds (costs : List (List Int)) (n k row processed m1 m2 oc v1 v2 c : Int)
    (hc:∀ r c,0≤r ∧ r<n → 0≤c ∧ c<k → 0≤PaintCostAt costs r c ∧ PaintCostAt costs r c≤10000)
    (hn:n≤10000) (hk:0<k) (hu:processed≤k)
    (hm:PaintHouseIIColorMinima costs n k row processed m1 m2 oc v1 v2 c) :
    (0≤v1 ∧ v1≤PaintHouseIIInf) ∧ (0≤v2 ∧ v2≤PaintHouseIIInf) ∧ (-1≤c ∧ c<k) := by
  obtain ⟨hd,hzero|⟨hpos,hcolor,hbest,hmin,hsecond⟩⟩:=(minima_view _ _ _ _ _ _ _ _ _ _ _).mp hm
  · rcases hzero with ⟨hz,rfl,rfl,rfl⟩;exact ⟨by decide,by decide,by omega⟩
  · have hb:=prefix_bounds costs n k (row+1) c v1 hc hbest
    have h1:0≤v1 ∧ v1≤PaintHouseIIInf := by dsimp only[PaintHouseIIInf];omega
    refine ⟨h1,?_,⟨by omega,by omega⟩⟩
    rcases hsecond with ⟨hz,rfl⟩ | ⟨h2,⟨⟨d,hne,hd⟩,hmin⟩⟩
    · exact ⟨by decide,le_rfl⟩
    · have hb:=prefix_bounds costs n k (row+1) d v2 hc hd.2
      dsimp only[PaintHouseIIInf]
      omega

end SimpleC.EE.LLM_bench.Algorithms.paint_house_ii.paint_house_ii_lib
