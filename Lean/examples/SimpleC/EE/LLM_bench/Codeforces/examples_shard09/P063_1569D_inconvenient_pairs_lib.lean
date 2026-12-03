import SimpleC.SL.LeanPrinterPrelude
import AUXLib.MonotonicList
import SumLib.ZRect
import MaxMinLib.Interface
namespace CF09P063
open AUXLib SumLib MaxMinLib
noncomputable section

def OnStreet (xs ys:List Int) (p:Int×Int) : Prop := p.1∈xs ∨ p.2∈ys
def StreetSegment (xs ys:List Int) (p q:Int×Int) : Prop :=
  (p.1=q.1 ∧ p.1∈xs) ∨ (p.2=q.2 ∧ p.2∈ys)
def Manhattan (p q:Int×Int) : Int := |p.1-q.1|+|p.2-q.2|
def StreetWalk (xs ys:List Int) (p q:Int×Int) (path:List (Int×Int)) : Prop :=
  path≠[] ∧ Znth 0 path (0,0)=p ∧ Znth (Zlength path-1) path (0,0)=q ∧
  ∀i,0≤i ∧ i<Zlength path-1 → StreetSegment xs ys (Znth i path (0,0)) (Znth (i+1) path (0,0))
def WalkLength (path:List (Int×Int)) : Int :=
  SumLib.sum (fun i:Int => 0≤i ∧ i<Zlength path-1) (fun i => Manhattan (Znth i path (0,0)) (Znth (i+1) path (0,0)))
def StreetDistance (xs ys:List Int) (p q:Int×Int) (d:Int) : Prop :=
  min_value_of_subset (·≤·) (fun v => ∃path,StreetWalk xs ys p q path ∧ v=WalkLength path) id d

def Pre (xs ys:List Int) (people:List (Int×Int)) : Prop :=
  Forall (OnStreet xs ys) people ∧ mono_inc xs ∧ mono_inc ys ∧
  Znth 0 xs 0=0 ∧ Znth (Zlength xs-1) xs 0=1000000 ∧
  Znth 0 ys 0=0 ∧ Znth (Zlength ys-1) ys 0=1000000 ∧ people.Nodup
def Inconvenient (xs ys:List Int) (p q:Int×Int) : Prop :=
  ∃d,StreetDistance xs ys p q d ∧ Manhattan p q<d

def PairCard (lo hi:Int) (P:Int×Int → Prop) : Int :=
  SumLib.sum (fun ij:Int×Int => (lo≤ij.1 ∧ ij.1<hi) ∧ (lo≤ij.2 ∧ ij.2<hi) ∧ P ij) (_finite := finite_Z_rect' lo hi lo hi P) (fun _ => 1)
def Spec (xs ys:List Int) (people:List (Int×Int)) (out:Int) : Prop :=
  out=PairCard 0 (Zlength people) (fun ij => ij.1<ij.2 ∧ Inconvenient xs ys (Znth ij.1 people (0,0)) (Znth ij.2 people (0,0)))
def StripIndex (streets:List Int) (v r:Int) : Prop :=
  (r= -1 ∧ v∈streets) ∨ ((0≤r ∧ r<Zlength streets-1) ∧ Znth r streets 0<v ∧ v<Znth (r+1) streets 0)
def ItemLe (a b:Int×Int) : Prop := a.1<b.1 ∨ (a.1=b.1 ∧ a.2≤b.2)
def ItemLe4 (g1 k1 g2 k2:Int) : Prop := g1<g2 ∨ (g1=g2 ∧ k1≤k2)
def ParallelPermutation (groups keys groups' keys':List Int) : Prop := (groups.zip keys).Perm (groups'.zip keys')
def ItemsIncreasing (groups keys:List Int) : Prop :=
  Zlength groups=Zlength keys ∧ ∀i j,0≤i ∧ i≤j ∧ j<Zlength groups →
    ItemLe (Znth i (groups.zip keys) (0,0)) (Znth j (groups.zip keys) (0,0))
def HeapParentsFromItems (groups keys:List Int) (lo hi:Int) : Prop :=
  ∀child,1≤child ∧ child≤hi → lo≤(child-1)/2 →
    ItemLe (Znth child (groups.zip keys) (0,0)) (Znth ((child-1)/2) (groups.zip keys) (0,0))
def HeapOrderedExceptAtFromItems (groups keys:List Int) (lo hi bad:Int) : Prop :=
  ∀child,1≤child ∧ child≤hi → lo≤(child-1)/2 → (child-1)/2≠bad →
    ItemLe (Znth child (groups.zip keys) (0,0)) (Znth ((child-1)/2) (groups.zip keys) (0,0))
def SelectedLargerChildItems (groups keys:List Int) (root hi child:Int) : Prop :=
  (child=2*root+1 ∨ child=2*root+2) ∧ child≤hi ∧
  (2*root+1≤hi → ItemLe (Znth (2*root+1) (groups.zip keys) (0,0)) (Znth child (groups.zip keys) (0,0))) ∧
  (2*root+2≤hi → ItemLe (Znth (2*root+2) (groups.zip keys) (0,0)) (Znth child (groups.zip keys) (0,0)))
def HeapSortItemsState (groups0 keys0 groups keys:List Int) (hi:Int) : Prop :=
  Zlength groups=Zlength groups0 ∧ Zlength keys=Zlength keys0 ∧ ParallelPermutation groups0 keys0 groups keys ∧
  HeapParentsFromItems groups keys 0 hi ∧
  ItemsIncreasing (sublist (hi+1) (Zlength groups) groups) (sublist (hi+1) (Zlength keys) keys) ∧
  ∀p q,0≤p ∧ p≤hi → hi<q ∧ q<Zlength groups →
    ItemLe (Znth p (groups.zip keys) (0,0)) (Znth q (groups.zip keys) (0,0))
def PairCountPrefix (groups keys:List Int) (hi out:Int) : Prop :=
  out=PairCard 0 hi (fun ij => ij.1<ij.2 ∧ Znth ij.1 groups 0=Znth ij.2 groups 0 ∧ Znth ij.1 keys 0≠Znth ij.2 keys 0)
def SameKeyCountRange (keys:List Int) (lo hi:Int) : Int :=
  PairCard lo hi (fun ij => ij.1<ij.2 ∧ Znth ij.1 keys 0=Znth ij.2 keys 0)
def CountGroupPhase (groups keys:List Int) (i j p total:Int) : Prop :=
  ∃before,PairCountPrefix groups keys i before ∧ total=before+(j-i)*(j-i-1)/2-SameKeyCountRange keys i p
def SameValueRange (l:List Int) (lo hi:Int) : Prop := ∀q,lo≤q ∧ q<hi → Znth q l 0=Znth lo l 0
def VerticalEntry (xs ys:List Int) (person:Int×Int) (group key:Int) : Prop :=
  StripIndex ys person.2 group ∧ 0≤group ∧ key=person.1
def HorizontalEntry (xs ys:List Int) (person:Int×Int) (group key:Int) : Prop :=
  StripIndex ys person.2 (-1) ∧ StripIndex xs person.1 group ∧ 0≤group ∧ key=person.2
def EnumeratesEntries (Entry:Int×Int → Int → Int → Prop) (people:List (Int×Int)) (done:Int) (groups keys:List Int) : Prop :=
  ∃indices:List Int,Zlength indices=Zlength groups ∧ Zlength groups=Zlength keys ∧ mono_inc indices ∧
    (∀t,0≤t ∧ t<Zlength indices → (0≤Znth t indices 0 ∧ Znth t indices 0<done) ∧
      Entry (Znth (Znth t indices 0) people (0,0)) (Znth t groups 0) (Znth t keys 0)) ∧
    ∀q,0≤q ∧ q<done → (∃group key,Entry (Znth q people (0,0)) group key) → q∈indices

def ClassifiedPrefix (xs ys:List Int) (people:List (Int×Int)) (done:Int) (vg vk hg hk:List Int) : Prop :=
  EnumeratesEntries (VerticalEntry xs ys) people done vg vk ∧ EnumeratesEntries (HorizontalEntry xs ys) people done hg hk
def ClassifiedPairCounts (xs ys:List Int) (people:List (Int×Int)) (vg vk hg hk:List Int) (out:Int) : Prop :=
  ClassifiedPrefix xs ys people (Zlength people) vg vk hg hk ∧ ∃vertical horizontal,
    PairCountPrefix vg vk (Zlength vg) vertical ∧ PairCountPrefix hg hk (Zlength hg) horizontal ∧ out=vertical+horizontal

def StreetCoordinateBounds (streets:List Int) : Prop :=
  ∀i,0≤i ∧ i<Zlength streets → 0≤Znth i streets 0 ∧ Znth i streets 0≤1000000
def PeopleCoordinateBounds (people:List (Int×Int)) : Prop :=
  ∀i,0≤i ∧ i<Zlength people → (0≤(Znth i people (0,0)).1 ∧ (Znth i people (0,0)).1≤1000000) ∧
    (0≤(Znth i people (0,0)).2 ∧ (Znth i people (0,0)).2≤1000000)
def SiftChildrenBelowParentItems (groups keys:List Int) (start hi root:Int) : Prop :=
  root=start ∨ ∀child,(child=2*root+1 ∨ child=2*root+2) → child≤hi →
    ItemLe (Znth child (groups.zip keys) (0,0)) (Znth ((root-1)/2) (groups.zip keys) (0,0))
def ValueRunBoundary (l:List Int) (i:Int) : Prop :=
  i=0 ∨ i=Zlength l ∨ ((0<i ∧ i<Zlength l) ∧ Znth (i-1) l 0≠Znth i l 0)
def RangeRunBoundary (l:List Int) (lo hi p:Int) : Prop :=
  p=lo ∨ p=hi ∨ ((lo<p ∧ p<hi) ∧ Znth (p-1) l 0≠Znth p l 0)
def ClassifiedCountsCorrect (xs ys:List Int) (people:List (Int×Int)) (done:Int) (vg vk hg hk:List Int) : Prop :=
  ∀vertical horizontal,PairCountPrefix vg vk (Zlength vg) vertical → PairCountPrefix hg hk (Zlength hg) horizontal →
    vertical+horizontal=PairCard 0 done (fun ij => ij.1<ij.2 ∧ Inconvenient xs ys (Znth ij.1 people (0,0)) (Znth ij.2 people (0,0)))
def ExtractionFrameItems (groups keys:List Int) (split:Int) : Prop :=
  ItemsIncreasing (sublist split (Zlength groups) groups) (sublist split (Zlength keys) keys) ∧
  ∀p q,0≤p ∧ p<split → split≤q ∧ q<Zlength groups → ItemLe (Znth p (groups.zip keys) (0,0)) (Znth q (groups.zip keys) (0,0))

theorem classified_full_spec {xs ys:List Int} {people:List (Int×Int)} {vg vk hg hk:List Int} {vertical horizontal:Int}
    (h:ClassifiedCountsCorrect xs ys people (Zlength people) vg vk hg hk)
    (hv:PairCountPrefix vg vk (Zlength vg) vertical) (hh:PairCountPrefix hg hk (Zlength hg) horizontal) :
    Spec xs ys people (vertical+horizontal) := h vertical horizontal hv hh
end
end CF09P063
