import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Codeforces.GraphInstances
import AUXLib.Relations
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Data.List.Nodup
import SumLib.ZRange
set_option maxHeartbeats 800000
set_option maxRecDepth 4000
set_option linter.unusedVariables false
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_lib
open AUXLib GraphLib GraphInstances
noncomputable local instance (P : Prop) : Decidable P := Classical.propDecidable P
abbrev Edge := Int×Int

def CanonicalEdge (e : Edge) : Edge := (min e.1 e.2,max e.1 e.2)

def CurrentEdgeFresh (edges : List Edge) (index : Int) : Prop :=
  0  ≤  index ∧ index  <  Zlength edges  →  let e:=Znth index edges (0,0)
    e.1 ≠ e.2 ∧ CanonicalEdge e ∉ (sublist 0 index edges).map CanonicalEdge
def AdjacencyNext (next_data : List Int) (a b : Int) : Prop :=
  (0  ≤  a ∧ a  <  Zlength next_data) ∧ b=Znth a next_data (-1)

def AdjacencySlot (head_data next_data : List Int) (u slot : Int) : Prop :=
  (0  ≤  u ∧ u  <  Zlength head_data) ∧ (0  ≤  slot ∧ slot  <  Zlength next_data) ∧
    clos_refl_trans (AdjacencyNext next_data) (Znth u head_data (-1)) slot

def AdjacencyBuildState (n : Int) (edges : List Edge) (done : Int) (head_data to_data next_data : List Int) : Prop :=
  (0  ≤  done ∧ done  ≤  Zlength edges) ∧ Zlength head_data=n ∧ Zlength to_data=2*done ∧ Zlength next_data=2*done ∧
  (∀ u,0  ≤  u ∧ u  <  n  →  Znth u head_data (-1)= -1 ∨ (0  ≤  Znth u head_data (-1) ∧ Znth u head_data (-1)  <  2*done)) ∧
  (∀ slot,0  ≤  slot ∧ slot  <  2*done  →  (0  ≤  Znth slot to_data 0 ∧ Znth slot to_data 0  <  n) ∧
    (Znth slot next_data (-1)= -1 ∨ (0  ≤  Znth slot next_data (-1) ∧ Znth slot next_data (-1)  <  slot))) ∧
  (∀ u v,(0  ≤  u ∧ u  <  n)  →  (0  ≤  v ∧ v  <  n)  → 
    (((u+1,v+1) ∈ sublist 0 done edges ∨ (v+1,u+1) ∈ sublist 0 done edges) ↔
      ∃ slot,AdjacencySlot head_data next_data u slot ∧ Znth slot to_data 0=v)) ∧
  ∀ u s t,AdjacencySlot head_data next_data u s  →  AdjacencySlot head_data next_data u t  → 
    Znth s to_data 0=Znth t to_data 0  →  s=t

def AdjacencyModel (n : Int) (edges : List Edge) (head_data to_data next_data : List Int) : Prop :=
  Zlength head_data=n ∧ Zlength to_data=2*n-2 ∧ Zlength next_data=2*n-2 ∧ Zlength edges=n-1 ∧
  (∀ u,0  ≤  u ∧ u  <  n  →  Znth u head_data (-1)= -1 ∨ (0  ≤  Znth u head_data (-1) ∧ Znth u head_data (-1)  <  2*n-2)) ∧
  (∀ slot,0  ≤  slot ∧ slot  <  2*n-2  →  (0  ≤  Znth slot to_data 0 ∧ Znth slot to_data 0  <  n) ∧
    (Znth slot next_data (-1)= -1 ∨ (0  ≤  Znth slot next_data (-1) ∧ Znth slot next_data (-1)  <  slot))) ∧
  (∀ u v,(0  ≤  u ∧ u  <  n)  →  (0  ≤  v ∧ v  <  n)  → 
    (((u+1,v+1) ∈ edges ∨ (v+1,u+1) ∈ edges) ↔ ∃ slot,AdjacencySlot head_data next_data u slot ∧ Znth slot to_data 0=v)) ∧
  ∀ u s t,AdjacencySlot head_data next_data u s  →  AdjacencySlot head_data next_data u t  → 
    Znth s to_data 0=Znth t to_data 0  →  s=t

def Degree (edges : List Edge) (v : Int) : Int := Zlength (edges.filter (fun e=>e.1==v || e.2==v))
def HedgehogGraph (edges : List Edge) : ZGraph := ⟨fun _=>True,fun x y=>(x,y) ∈ edges ∨ (y,x) ∈ edges⟩
def HedgehogPath (edges : List Edge) (u v : Int) (path : List Int) : Prop :=
  valid_vpath (P:=ZPath) (HedgehogGraph edges) u path v ∧ path.Nodup
def TreeInput (n : Int) (edges : List Edge) : Prop :=
  (1 ≤ n ∧ n ≤ 100000) ∧ Zlength edges=n-1 ∧
  List.Forall (fun e=>(1 ≤ e.1 ∧ e.1 ≤ n) ∧ (1 ≤ e.2 ∧ e.2 ≤ n) ∧ e.1≠e.2) edges ∧
  (∀ i,CurrentEdgeFresh edges i) ∧ ∀ v,1 ≤ v ∧ v ≤ n  →  ∃ path,HedgehogPath edges 1 v path
def DegreePrefix (n : Int) (edges : List Edge) (done : Int) (degrees : List Int) : Prop :=
  Zlength degrees=n ∧ ∀ v,0 ≤ v ∧ v < n  →  Znth v degrees 0=Degree (sublist 0 done edges) (v+1)
def GraphDistance (edges : List Edge) (source vertex distance : Int) : Prop :=
  ∃ path,HedgehogPath edges source vertex path ∧ distance=Zlength path-1 ∧
    ∀ other,HedgehogPath edges source vertex other  →  Zlength path ≤ Zlength other
def HedgehogVertexOK (k center vertex distance degree : Int) : Prop :=
  distance ≤ k ∧ (distance=k  →  degree=1) ∧
  (distance < k  →  (vertex=center  →  3 ≤ degree) ∧ (vertex≠center  →  4 ≤ degree))
def HedgehogLayers (n k center : Int) (edges : List Edge) : Prop :=
  (1 ≤ center ∧ center ≤ n) ∧ ∀ vertex,1 ≤ vertex ∧ vertex ≤ n  →  ∃ distance,
    GraphDistance edges center vertex distance ∧ HedgehogVertexOK k (center-1) (vertex-1) distance (Degree edges vertex)
def Spec (n k : Int) (edges : List Edge) (out : Int) : Prop :=
  (out=0 ∨ out=1) ∧ (out=1 ↔ ∃ center,HedgehogLayers n k center edges)
def BFSParentState (n : Int) (edges : List Edge) (source : Int) (parents distances : List Int) : Prop :=
  Znth source parents (-1)= -1 ∧ ∀ v,0 ≤ v ∧ v < n  →  v≠source  →  0 ≤ Znth v distances (-1)  → 
    (0 ≤ Znth v parents (-1) ∧ Znth v parents (-1) < n) ∧
    ((v+1,Znth v parents (-1)+1) ∈ edges ∨ (Znth v parents (-1)+1,v+1) ∈ edges) ∧
    Znth v distances (-1)=Znth (Znth v parents (-1)) distances (-1)+1
def BFSData (n : Int) (edges : List Edge) (source : Int) (parents distances : List Int) : Prop :=
  Zlength parents=n ∧ Zlength distances=n ∧ (0 ≤ source ∧ source < n) ∧ BFSParentState n edges source parents distances ∧
  ∀ v,0 ≤ v ∧ v < n  →  GraphDistance edges (source+1) (v+1) (Znth v distances (-1))
def BFSResult (n : Int) (edges : List Edge) (source : Int) (parents distances : List Int) (farthest : Int) : Prop :=
  BFSData n edges source parents distances ∧ (0 ≤ farthest ∧ farthest < n) ∧
  ∀ v,0 ≤ v ∧ v < n  →  Znth v distances (-1) ≤ Znth farthest distances (-1)
def BFSQueueState (n : Int) (edges : List Edge) (source processed farthest : Int)
    (queue parents distances : List Int) : Prop :=
  Zlength parents=n ∧ Zlength distances=n ∧ (0 ≤ processed ∧ processed ≤ Zlength queue) ∧
  (1 ≤ Zlength queue ∧ Zlength queue ≤ n) ∧ queue.Nodup ∧ Znth 0 queue 0=source ∧ (0 ≤ source ∧ source < n) ∧
  (0 ≤ farthest ∧ farthest < n) ∧ BFSParentState n edges source parents distances ∧
  (∀ q,0 ≤ q ∧ q < Zlength queue  →  (0 ≤ Znth q queue 0 ∧ Znth q queue 0 < n) ∧ 0 ≤ Znth (Znth q queue 0) distances (-1)) ∧
  (∀ v,0 ≤ v ∧ v < n  →  (v ∈ queue ↔ 0 ≤ Znth v distances (-1))) ∧
  (∀ q,0 ≤ q ∧ q < processed  →  Znth (Znth q queue 0) distances (-1) ≤ Znth farthest distances (-1)) ∧
  (∀ q neighbor,0 ≤ q ∧ q < processed  → 
    ((Znth q queue 0+1,neighbor+1) ∈ edges ∨ (neighbor+1,Znth q queue 0+1) ∈ edges)  →  neighbor ∈ queue) ∧
  ∀ v,0 ≤ v ∧ v < n  →  0 ≤ Znth v distances (-1)  →  GraphDistance edges (source+1) (v+1) (Znth v distances (-1))
def BFSFrontierState (n : Int) (edges : List Edge) (source vertex : Int) (distances : List Int) : Prop :=
  ∀ neighbor,0 ≤ neighbor ∧ neighbor < n  → 
    ((vertex+1,neighbor+1) ∈ edges ∨ (neighbor+1,vertex+1) ∈ edges)  →  Znth neighbor distances (-1) < 0  → 
    GraphDistance edges (source+1) (neighbor+1) (Znth vertex distances (-1)+1)
def BFSFrontierComplete (n : Int) (edges : List Edge) : Prop :=
  ∀ source processed farthest queue parents distances,
    BFSQueueState n edges source processed farthest queue parents distances  →  processed < Zlength queue  → 
    BFSFrontierState n edges source (Znth processed queue 0) distances
def AdjacencyScanState (heads tos next : List Int) (vertex cursor : Int) (queue : List Int) : Prop :=
  ∀ slot,AdjacencySlot heads next vertex slot  →  clos_refl_trans (AdjacencyNext next) cursor slot ∨ Znth slot tos 0 ∈ queue
def BFSAdjState (n : Int) (edges : List Edge) (source processed farthest : Int)
    (queue parents distances heads tos next : List Int) (vertex cursor : Int) : Prop :=
  BFSQueueState n edges source (processed-1) farthest queue parents distances ∧ (0 < processed ∧ processed ≤ Zlength queue) ∧
  vertex=Znth (processed-1) queue 0 ∧ Znth vertex distances (-1) ≤ Znth farthest distances (-1) ∧
  (-1 ≤ cursor ∧ cursor < 2*n-2) ∧ (cursor= -1 ∨ AdjacencySlot heads next vertex cursor) ∧
  (cursor≠ -1  →  0 ≤ Znth cursor tos 0 ∧ Znth cursor tos 0 < n) ∧ BFSFrontierState n edges source vertex distances ∧
  AdjacencyScanState heads tos next vertex cursor queue ∧
  (cursor= -1  →  ∀ neighbor,((vertex+1,neighbor+1) ∈ edges ∨ (neighbor+1,vertex+1) ∈ edges)  →  neighbor ∈ queue)
def AncestorAfter (parents : List Int) (start steps vertex : Int) : Prop :=
  ∃ path,Zlength path=steps+1 ∧ Znth 0 path 0=start ∧ Znth steps path 0=vertex ∧
    ∀ i,0 ≤ i ∧ i < steps  →  Znth (i+1) path 0=Znth (Znth i path 0) parents (-1)
def DecisionPrefix (n k center done ok : Int) (degrees distances : List Int) : Prop :=
  (ok=0 ∨ ok=1) ∧ (ok=1 ↔ ∀ v,0 ≤ v ∧ v < done  →  HedgehogVertexOK k center v (Znth v distances (-1)) (Znth v degrees 0))
def DiameterDecision (k : Int) (second_dist : List Int) (endpoint out : Int) : Prop :=
  (out=0 ∧ Znth endpoint second_dist 0≠2*k) ∨ (out=1 ∧ Znth endpoint second_dist 0=2*k)
def SolverDecision (n k : Int) (edges : List Edge) (second_parent second_dist : List Int) (endpoint center : Int)
    (center_parent center_dist degrees : List Int) (done out : Int) : Prop :=
  (out=0 ∧ Znth endpoint second_dist 0≠2*k) ∨ (Znth endpoint second_dist 0=2*k ∧
    AncestorAfter second_parent endpoint k center ∧ BFSData n edges center center_parent center_dist ∧
    DecisionPrefix n k center done out degrees center_dist)
def SolverCertificate (n k : Int) (edges : List Edge) (first_parent first_dist : List Int) (first_endpoint : Int)
    (second_parent second_dist : List Int) (second_endpoint center : Int) (center_parent center_dist degrees : List Int) (out : Int) : Prop :=
  BFSResult n edges 0 first_parent first_dist first_endpoint ∧
  BFSResult n edges first_endpoint second_parent second_dist second_endpoint ∧ DegreePrefix n edges (n-1) degrees ∧
  SolverDecision n k edges second_parent second_dist second_endpoint center center_parent center_dist degrees n out
def HedgehogDecisionComplete (n k : Int) (edges : List Edge) : Prop :=
  ∀ first_parent first_dist first_endpoint second_parent second_dist second_endpoint center center_parent center_dist degrees,
    BFSResult n edges 0 first_parent first_dist first_endpoint  → 
    BFSResult n edges first_endpoint second_parent second_dist second_endpoint  →  DegreePrefix n edges (n-1) degrees  → 
    SolverDecision n k edges second_parent second_dist second_endpoint center center_parent center_dist degrees n 0  → 
    ¬∃ candidate,HedgehogLayers n k candidate edges
def GraphPre (n : Int) (edges : List Edge) : Prop :=
  TreeInput n edges ∧ BFSFrontierComplete n edges ∧ ∀ k,1 ≤ k ∧ k ≤ 1000000000  →  HedgehogDecisionComplete n k edges
def Pre (n k : Int) (edges : List Edge) : Prop := (1 ≤ k ∧ k ≤ 1000000000) ∧ GraphPre n edges

theorem nth_app_left {A : Type} (xs ys : List A) (i : Int) (d : A) (hi : 0  ≤  i ∧ i  <  Zlength xs) :
    Znth i (xs++ys) d=Znth i xs d := ListLib.app_Znth1 d xs ys i hi

theorem nth_snoc {A : Type} (xs : List A) (x d : A) : Znth (Zlength xs) (xs++[x]) d=x := by
  rw[app_Znth2 d xs [x] _ (le_refl _),Int.sub_self,Znth0_cons]

def ValidHeads (heads next : List Int) : Prop := ∀ u,0  ≤  u ∧ u  <  Zlength heads  → 
  Znth u heads (-1)= -1 ∨ (0  ≤  Znth u heads (-1) ∧ Znth u heads (-1)  <  Zlength next)

def DescendingNext (next : List Int) : Prop := ∀ s,0  ≤  s ∧ s  <  Zlength next  → 
  Znth s next (-1)= -1 ∨ (0  ≤  Znth s next (-1) ∧ Znth s next (-1)  <  s)

theorem reach_old_app (next tail : List Int) (a b : Int) (h : clos_refl_trans (AdjacencyNext next) a b) :
    clos_refl_trans (AdjacencyNext (next++tail)) a b := by
  induction h using clos_refl_trans_induction_1n with
  | hrefl a => exact ⟨0,rfl⟩
  | hstep a m b hs ht ih =>
    apply clos_refl_trans_cons (y:=m) ?_ ih
    refine ⟨?_,?_⟩
    · have hb:=hs.1;have hn:=Zlength_nonneg tail;rw[Zlength_app];omega
    · rw[nth_app_left next tail a (-1) hs.1];exact hs.2

theorem reach_bounds (next : List Int) (a b : Int) (hd : DescendingNext next)
    (h : clos_refl_trans (AdjacencyNext next) a b) (ha : a= -1 ∨ (0  ≤  a ∧ a  <  Zlength next)) :
    b= -1 ∨ (0  ≤  b ∧ b  <  Zlength next) := by
  induction h using clos_refl_trans_induction_1n with
  | hrefl a => exact ha
  | hstep a m b hs ht ih =>
    apply ih
    have hb:=hd a hs.1
    rcases hb with hb|hb
    · exact Or.inl (hs.2.trans hb)
    · right;have he:=hs.2;have hb':=hs.1;omega

theorem reach_app_old (next tail : List Int) (a b : Int) (hd : DescendingNext next)
    (h : clos_refl_trans (AdjacencyNext (next++tail)) a b) (ha : a= -1 ∨ (0  ≤  a ∧ a  <  Zlength next)) :
    clos_refl_trans (AdjacencyNext next) a b := by
  induction h using clos_refl_trans_induction_1n with
  | hrefl a => exact ⟨0,rfl⟩
  | hstep a m b hs ht ih =>
    have hb : 0  ≤  a ∧ a  <  Zlength next := by have hb:=hs.1;rcases ha with ha|ha;omega;exact ha
    have he : m=Znth a next (-1) := by have he:=hs.2;rw[nth_app_left next tail a (-1) hb] at he;exact he
    apply clos_refl_trans_cons (y:=m) ⟨hb,he⟩
    apply ih
    rcases hd a hb with hm|hm
    · exact Or.inl (he.trans hm)
    · exact Or.inr (by omega)

theorem push_heads_valid (heads next : List Int) (u : Int) (hh : ValidHeads heads next)
    (hu : 0  ≤  u ∧ u  <  Zlength heads) :
    ValidHeads (replace_Znth u (Zlength next) heads) (next++[Znth u heads (-1)]) := by
  intro x hx
  rw[Zlength_replace_Znth] at hx
  by_cases he : u=x
  · subst x
    rw[Znth_replace_Znth_Same (-1) heads u (Zlength next) hu]
    right;rw[Zlength_app,Zlength_cons,Zlength_nil];exact ⟨Zlength_nonneg _,by omega⟩
  · rw[Znth_replace_Znth_Diff (-1) heads u x (Zlength next) hu hx he]
    rcases hh x hx with hz|hb
    · exact Or.inl hz
    · right;rw[Zlength_app,Zlength_cons,Zlength_nil];omega

theorem push_next_descending (heads next : List Int) (u : Int) (hh : ValidHeads heads next) (hd : DescendingNext next)
    (hu : 0  ≤  u ∧ u  <  Zlength heads) : DescendingNext (next++[Znth u heads (-1)]) := by
  intro s hs
  rw[Zlength_app,Zlength_cons,Zlength_nil] at hs
  by_cases hb : s  <  Zlength next
  · rw[nth_app_left next _ s (-1) ⟨hs.1,hb⟩];exact hd s ⟨hs.1,hb⟩
  · have he : s=Zlength next := by omega
    rw[he,nth_snoc]
    exact hh u hu

theorem slot_push (heads next : List Int) (u x slot : Int) (hh : ValidHeads heads next) (hd : DescendingNext next)
    (hu : 0  ≤  u ∧ u  <  Zlength heads) :
    AdjacencySlot (replace_Znth u (Zlength next) heads) (next++[Znth u heads (-1)]) x slot ↔
    AdjacencySlot heads next x slot ∨ (x=u ∧ slot=Zlength next) := by
  have hn : 0  ≤  Zlength next := Zlength_nonneg next
  have heq : Znth u (replace_Znth u (Zlength next) heads) (-1)=Zlength next :=
    Znth_replace_Znth_Same (-1) heads u (Zlength next) hu
  have step : AdjacencyNext (next++[Znth u heads (-1)]) (Zlength next) (Znth u heads (-1)) :=
    ⟨by rw[Zlength_app,Zlength_cons,Zlength_nil];omega,(nth_snoc next _ (-1)).symm⟩
  constructor
  · rintro ⟨hx,hs,hp⟩
    rw[Zlength_replace_Znth] at hx
    by_cases hxu : x=u
    · subst x;rw[heq] at hp
      rcases clos_refl_trans_cases Int _ hp with he|⟨m,hm,ht⟩
      · exact Or.inr ⟨rfl,he.symm⟩
      · have hm' : m=Znth u heads (-1) := hm.2.trans step.2.symm
        rw[hm'] at ht
        have hold:=reach_app_old next _ _ slot hd ht (hh u hu)
        have hslot:=reach_bounds next _ slot hd hold (hh u hu)
        exact Or.inl ⟨hu,by rcases hslot with hslot|hslot;have hb:=hs.1;omega;exact hslot,hold⟩
    · rw[Znth_replace_Znth_Diff (-1) heads u x (Zlength next) hu hx (Ne.symm hxu)] at hp
      have hold:=reach_app_old next _ _ slot hd hp (hh x hx)
      have hslot:=reach_bounds next _ slot hd hold (hh x hx)
      exact Or.inl ⟨hx,by rcases hslot with hslot|hslot;have hb:=hs.1;omega;exact hslot,hold⟩
  · rintro (⟨hx,hs,hp⟩|⟨hxu,hslot⟩)
    · refine ⟨by rw[Zlength_replace_Znth];exact hx,by rw[Zlength_app,Zlength_cons,Zlength_nil];omega,?_⟩
      by_cases he : x=u
      · subst x;rw[heq]
        exact clos_refl_trans_cons step (reach_old_app next _ _ _ hp)
      · rw[Znth_replace_Znth_Diff (-1) heads u x (Zlength next) hu hx (Ne.symm he)]
        exact reach_old_app next _ _ _ hp
    · rw[hxu,hslot]
      exact ⟨by rw[Zlength_replace_Znth];exact hu,by rw[Zlength_app,Zlength_cons,Zlength_nil];omega,
        by rw[heq];exact ⟨0,rfl⟩⟩

theorem nth_pair_first {A : Type} (xs : List A) (a b d : A) : Znth (Zlength xs) (xs++[a,b]) d=a := by
  rw[app_Znth2 d xs [a,b] _ (le_refl _),Int.sub_self,Znth0_cons]

theorem nth_pair_second {A : Type} (xs : List A) (a b d : A) : Znth (Zlength xs+1) (xs++[a,b]) d=b := by
  rw[app_Znth2 d xs [a,b] _ (by omega),show Zlength xs+1-Zlength xs=1 by omega]
  rfl

theorem slot_push_two (heads next : List Int) (u v x slot : Int) (hh : ValidHeads heads next) (hd : DescendingNext next)
    (hu : 0  ≤  u ∧ u  <  Zlength heads) (hv : 0  ≤  v ∧ v  <  Zlength heads) :
    AdjacencySlot (replace_Znth v (Zlength next+1) (replace_Znth u (Zlength next) heads))
      (next++[Znth u heads (-1),Znth v (replace_Znth u (Zlength next) heads) (-1)]) x slot ↔
    AdjacencySlot heads next x slot ∨ (x=u ∧ slot=Zlength next) ∨ (x=v ∧ slot=Zlength next+1) := by
  have h1:=push_heads_valid heads next u hh hu
  have d1:=push_next_descending heads next u hh hd hu
  have hv' : 0  ≤  v ∧ v  <  Zlength (replace_Znth u (Zlength next) heads) := by rw[Zlength_replace_Znth];exact hv
  have h2:=slot_push (replace_Znth u (Zlength next) heads) (next++[Znth u heads (-1)]) v x slot h1 d1 hv'
  have hlen : Zlength (next++[Znth u heads (-1)])=Zlength next+1 := by rw[Zlength_app,Zlength_cons,Zlength_nil];omega
  rw[hlen,List.append_assoc,slot_push heads next u x slot hh hd hu,or_assoc] at h2
  exact h2

theorem prefix_step {A : Type} (xs : List A) (d : A) (i : Int) (hi : 0  ≤  i ∧ i  <  Zlength xs) :
    sublist 0 (i+1) xs=sublist 0 i xs++[Znth i xs d] := by
  rw[sublist_split 0 (i+1) i xs (by omega) (by omega),sublist_single d i xs hi]

theorem canonical_swap (u v : Int) : CanonicalEdge (u,v)=CanonicalEdge (v,u) := by
  dsimp only[CanonicalEdge]
  rw[_root_.min_comm,_root_.max_comm]

theorem adjacency_extend (n i u v : Int) (edges : List Edge) (heads tos next : List Int) (d : Edge)
    (hi : 0  ≤  i ∧ i  <  Zlength edges) (hedge : Znth i edges d=(u+1,v+1))
    (hu : 0  ≤  u ∧ u  <  n) (hv : 0  ≤  v ∧ v  <  n) (hf : CurrentEdgeFresh edges i)
    (hs : AdjacencyBuildState n edges i heads tos next) :
    AdjacencyBuildState n edges (i+1) (replace_Znth v (2*i+1) (replace_Znth u (2*i) heads))
      (tos++[v,u]) (next++[Znth u heads (-1),Znth v (replace_Znth u (2*i) heads) (-1)]) := by
  obtain ⟨hib,hhl,htl,hnl,hh,hb,he,hunique⟩:=hs
  have hf':=hf hi
  rw[Znth_indep edges i (0,0) d hi,hedge] at hf'
  have huv : u ≠ v := by intro he;apply hf'.1;exact congrArg (fun x=>x+1) he
  have hno : ¬((u+1,v+1) ∈ sublist 0 i edges ∨ (v+1,u+1) ∈ sublist 0 i edges) := by
    rintro (h|h)
    · exact hf'.2 (List.mem_map_of_mem h)
    · apply hf'.2
      rw[canonical_swap]
      exact List.mem_map_of_mem h
  have hheads : ValidHeads heads next := by intro x hx;rw[hhl] at hx;rw[hnl];exact hh x hx
  have hdesc : DescendingNext next := by intro s hs;rw[hnl] at hs;exact (hb s hs).2
  have hu' : 0  ≤  u ∧ u  <  Zlength heads := by rw[hhl];exact hu
  have hv' : 0  ≤  v ∧ v  <  Zlength heads := by rw[hhl];exact hv
  let h1:=replace_Znth u (2*i) heads
  let h2:=replace_Znth v (2*i+1) h1
  let n2:=next++[Znth u heads (-1),Znth v h1 (-1)]
  have hn2 : Zlength n2=2*i+2 := by dsimp only[n2];rw[Zlength_app,Zlength_cons,Zlength_cons,Zlength_nil,hnl];omega
  have hh2 : Zlength h2=n := by dsimp only[h2,h1];rw[Zlength_replace_Znth,Zlength_replace_Znth,hhl]
  have hslot : ∀ x s,AdjacencySlot h2 n2 x s ↔ AdjacencySlot heads next x s ∨ (x=u ∧ s=2*i) ∨ (x=v ∧ s=2*i+1) := by
    intro x s
    have h:=slot_push_two heads next u v x s hheads hdesc hu' hv'
    rw[hnl] at h
    exact h
  have hheads2 : ValidHeads h2 n2 := by
    have hfirst:=push_heads_valid heads next u hheads hu'
    have hv1 : 0  ≤  v ∧ v  <  Zlength (replace_Znth u (Zlength next) heads) := by rw[Zlength_replace_Znth];exact hv'
    have hsecond:=push_heads_valid _ _ v hfirst hv1
    have hlen : Zlength (next++[Znth u heads (-1)])=2*i+1 := by rw[Zlength_app,Zlength_cons,Zlength_nil,hnl];omega
    rw[hlen,hnl,List.append_assoc] at hsecond
    exact hsecond
  have hdesc2 : DescendingNext n2 := by
    have hfirst:=push_heads_valid heads next u hheads hu'
    have dfirst:=push_next_descending heads next u hheads hdesc hu'
    have hv1 : 0  ≤  v ∧ v  <  Zlength (replace_Znth u (Zlength next) heads) := by rw[Zlength_replace_Znth];exact hv'
    have hsecond:=push_next_descending _ _ v hfirst dfirst hv1
    rw[hnl,List.append_assoc] at hsecond
    exact hsecond
  have hreadold : ∀ s,0  ≤  s ∧ s  <  2*i  →  Znth s (tos++[v,u]) 0=Znth s tos 0 := by
    intro s hs;exact nth_app_left tos [v,u] s 0 (by rw[htl];exact hs)
  have hreadu : Znth (2*i) (tos++[v,u]) 0=v := by rw[← htl,nth_pair_first]
  have hreadv : Znth (2*i+1) (tos++[v,u]) 0=u := by rw[← htl,nth_pair_second]
  have hpfx : sublist 0 (i+1) edges=sublist 0 i edges++[(u+1,v+1)] := by rw[prefix_step edges d i hi,hedge]
  have no_old_uv : ∀ s,AdjacencySlot heads next u s  →  Znth s tos 0 ≠ v := by
    intro s hs heq;exact hno ((he u v hu hv).mpr ⟨s,hs,heq⟩)
  have no_old_vu : ∀ s,AdjacencySlot heads next v s  →  Znth s tos 0 ≠ u := by
    intro s hs heq;exact hno (Or.symm ((he v u hv hu).mpr ⟨s,hs,heq⟩))
  change AdjacencyBuildState n edges (i+1) h2 (tos++[v,u]) n2
  refine ⟨by omega,hh2,by rw[Zlength_app,Zlength_cons,Zlength_cons,Zlength_nil,htl];omega,by omega,?_,?_,?_,?_⟩
  · intro x hx
    have h:=hheads2 x (by rw[hh2];exact hx)
    rw[hn2] at h
    convert h using 2 <;> omega
  · intro s hs
    refine ⟨?_,hdesc2 s (by rw[hn2];omega)⟩
    by_cases hsold : s  <  2*i
    · rw[hreadold s (by omega)];exact (hb s (by omega)).1
    · have hcases : s=2*i ∨ s=2*i+1 := by omega
      rcases hcases with hs|hs
      · rw[hs,hreadu];exact hv
      · rw[hs,hreadv];exact hu
  · intro x y hx hy
    rw[hpfx,List.mem_append,List.mem_singleton,List.mem_append,List.mem_singleton]
    constructor
    · rintro ((hold|hnew)|(hold|hnew))
      · obtain ⟨s,hs,hread⟩:=(he x y hx hy).mp (Or.inl hold)
        exact ⟨s,(hslot x s).mpr (Or.inl hs),(hreadold s (by have hb:=hs.2.1;rw[hnl] at hb;exact hb)).trans hread⟩
      · have hxy:=Prod.mk.inj hnew
        have hxu : x=u := by omega
        have hyv : y=v := by omega
        rw[hxu,hyv]
        exact ⟨2*i,(hslot u (2*i)).mpr (Or.inr (Or.inl ⟨rfl,rfl⟩)),hreadu⟩
      · obtain ⟨s,hs,hread⟩:=(he x y hx hy).mp (Or.inr hold)
        exact ⟨s,(hslot x s).mpr (Or.inl hs),(hreadold s (by have hb:=hs.2.1;rw[hnl] at hb;exact hb)).trans hread⟩
      · have hxy:=Prod.mk.inj hnew
        have hxv : x=v := by omega
        have hyu : y=u := by omega
        rw[hxv,hyu]
        exact ⟨2*i+1,(hslot v (2*i+1)).mpr (Or.inr (Or.inr ⟨rfl,rfl⟩)),hreadv⟩
    · rintro ⟨s,hs,hread⟩
      rcases (hslot x s).mp hs with hold|⟨hxu,hsu⟩|⟨hxv,hsv⟩
      · rw[hreadold s (by have hb:=hold.2.1;rw[hnl] at hb;exact hb)] at hread
        rcases (he x y hx hy).mpr ⟨s,hold,hread⟩ with h|h
        · exact Or.inl (Or.inl h)
        · exact Or.inr (Or.inl h)
      · rw[hsu,hreadu] at hread
        exact Or.inl (Or.inr (by rw[hxu,← hread]))
      · rw[hsv,hreadv] at hread
        exact Or.inr (Or.inr (by rw[hxv,← hread]))
  · intro x s t hs ht heq
    rcases (hslot x s).mp hs with hs|⟨hxu,hsu⟩|⟨hxv,hsv⟩ <;>
      rcases (hslot x t).mp ht with ht|⟨hxu',htu⟩|⟨hxv',htv⟩
    · rw[hreadold s (by have hb:=hs.2.1;rw[hnl] at hb;exact hb),hreadold t (by have hb:=ht.2.1;rw[hnl] at hb;exact hb)] at heq
      exact hunique x s t hs ht heq
    · rw[hreadold s (by have hb:=hs.2.1;rw[hnl] at hb;exact hb),htu,hreadu] at heq
      exact False.elim (no_old_uv s (hxu' ▸ hs) heq)
    · rw[hreadold s (by have hb:=hs.2.1;rw[hnl] at hb;exact hb),htv,hreadv] at heq
      exact False.elim (no_old_vu s (hxv' ▸ hs) heq)
    · rw[hsu,hreadu,hreadold t (by have hb:=ht.2.1;rw[hnl] at hb;exact hb)] at heq
      exact False.elim (no_old_uv t (hxu ▸ ht) heq.symm)
    · omega
    · exact False.elim (huv (hxu.symm.trans hxv'))
    · rw[hsv,hreadv,hreadold t (by have hb:=ht.2.1;rw[hnl] at hb;exact hb)] at heq
      exact False.elim (no_old_vu t (hxv ▸ ht) heq.symm)
    · exact False.elim (huv (hxu'.symm.trans hxv))
    · omega

theorem adjacency_empty (n : Int) (edges : List Edge) (heads : List Int)
    (hn : 0  ≤  n) (hl : Zlength heads=n) (hv : ∀ u,0  ≤  u ∧ u  <  n  →  Znth u heads (-1)= -1) :
    AdjacencyBuildState n edges 0 heads [] [] := by
  refine ⟨⟨le_refl _,Zlength_nonneg edges⟩,hl,rfl,rfl,fun u hu=>Or.inl (hv u hu),?_,?_,?_⟩
  · intro s hs;omega
  · intro u v hu hv
    constructor
    · change ((u+1,v+1) ∈ ([] : List Edge) ∨ (v+1,u+1) ∈ ([] : List Edge))  →  _
      intro h;rcases h with h|h <;> exact False.elim (List.not_mem_nil h)
    · rintro ⟨s,hs,_⟩;have hb:=hs.2.1;change 0  ≤  s ∧ s  <  0 at hb;omega
  · intro u s t hs;have hb:=hs.2.1;change 0  ≤  s ∧ s  <  0 at hb;omega

theorem adjacency_complete (n : Int) (edges : List Edge) (heads tos next : List Int)
    (hl : Zlength edges=n-1) (hs : AdjacencyBuildState n edges (n-1) heads tos next) :
    AdjacencyModel n edges heads tos next := by
  obtain ⟨_,hh,ht,hn,hb,hslots,he,hu⟩:=hs
  have heq : 2*(n-1)=2*n-2 := by omega
  rw[heq] at ht hn hb hslots
  rw[sublist_self edges (n-1) hl.symm] at he
  exact ⟨hh,ht,hn,hl,hb,hslots,he,hu⟩

theorem member_nth (xs : List Int) (x : Int) (hx : x ∈ xs) : ∃ i:Int,0  ≤  i ∧ i  <  Zlength xs ∧ Znth i xs 0=x := by
  obtain ⟨i,hi,he⟩:=List.mem_iff_getElem.mp hx
  refine ⟨i,by omega,?_,?_⟩
  · change (i:Int)  <  (xs.length:Int);omega
  · change xs.getD i 0=x
    rw[List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
    exact he

theorem bounded_nodup_perm (n : Int) (xs : List Int) (hn : 0  ≤  n) (hl : Zlength xs=n)
    (hd : xs.Nodup) (hb : ∀ i,0  ≤  i ∧ i  <  Zlength xs  →  0  ≤  Znth i xs 0 ∧ Znth i xs 0  <  n) :
    xs.Perm ((List.range n.toNat).map Int.ofNat) := by
  have hsub : xs ⊆ (List.range n.toNat).map Int.ofNat := by
    intro x hx
    obtain ⟨i,hi,hil,he⟩:=member_nth xs x hx
    have hb':=hb i ⟨hi,hil⟩
    rw[he] at hb'
    exact List.mem_map.mpr ⟨x.toNat,List.mem_range.mpr (by omega),by simp only[Int.ofNat_eq_coe];omega⟩
  apply (List.subperm_of_subset hd hsub).perm_of_length_le
  simp only[List.length_map,List.length_range]
  change (xs.length:Int)=n at hl
  omega

theorem bounded_nodup_complete (n : Int) (xs : List Int) (hn : 0  ≤  n) (hl : Zlength xs=n)
    (hd : xs.Nodup) (hb : ∀ i,0  ≤  i ∧ i  <  Zlength xs  →  0  ≤  Znth i xs 0 ∧ Znth i xs 0  <  n)
    (v : Int) (hv : 0  ≤  v ∧ v  <  n) : v ∈ xs := by
  apply (bounded_nodup_perm n xs hn hl hd hb).mem_iff.mpr
  exact List.mem_map.mpr ⟨v.toNat,List.mem_range.mpr (by omega),by simp only[Int.ofNat_eq_coe];omega⟩

theorem adjacency_from_minus_one (heads next : List Int) (v s : Int)
    (hh : Znth v heads (-1)= -1) (hs : AdjacencySlot heads next v s) : False := by
  have hp:=hs.2.2
  rw[hh] at hp
  rcases clos_refl_trans_cases Int (AdjacencyNext next) hp with he|⟨m,hstep,hrest⟩
  · have hb:=hs.2.1;omega
  · have hb:=hstep.1;omega

theorem nth_mem (xs : List Int) (i : Int) (hi : 0  ≤  i ∧ i  <  Zlength xs) : Znth i xs 0 ∈ xs := by
  have hin : i.toNat  <  xs.length := by change 0  ≤  i ∧ i  <  (xs.length:Int) at hi;omega
  change xs.getD i.toNat 0 ∈ xs
  rw[List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hin]
  exact List.getElem_mem hin

theorem nodup_nth_injective (xs : List Int) (i j : Int) (hn : xs.Nodup)
    (hi : 0  ≤  i ∧ i  <  Zlength xs) (hj : 0  ≤  j ∧ j  <  Zlength xs) (he : Znth i xs 0=Znth j xs 0) : i=j := by
  have hin : i.toNat  <  xs.length := by change 0  ≤  i ∧ i  <  (xs.length:Int) at hi;omega
  have hjn : j.toNat  <  xs.length := by change 0  ≤  j ∧ j  <  (xs.length:Int) at hj;omega
  change xs.getD i.toNat 0=xs.getD j.toNat 0 at he
  rw[List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hin,List.getElem?_eq_getElem hjn] at he
  have heq:=(hn.getElem_inj_iff (hi:=hin) (hj:=hjn)).mp he
  omega

theorem adjacency_slot_edge (n v s : Int) (edges : List Edge) (heads tos next : List Int)
    (ha : AdjacencyModel n edges heads tos next) (hv : 0  ≤  v ∧ v  <  n) (hs : AdjacencySlot heads next v s) :
    (v+1,Znth s tos 0+1) ∈ edges ∨ (Znth s tos 0+1,v+1) ∈ edges := by
  have hb:=hs.2.1
  rw[ha.2.2.1] at hb
  exact (ha.2.2.2.2.2.2.1 v _ hv (ha.2.2.2.2.2.1 s hb).1).mpr ⟨s,hs,rfl⟩

theorem adjacency_next_tail (next : List Int) (a b : Int) (hp : clos_refl_trans (AdjacencyNext next) a b) (hne : a ≠ b) :
    clos_refl_trans (AdjacencyNext next) (Znth a next (-1)) b := by
  rcases clos_refl_trans_cases Int (AdjacencyNext next) hp with he|⟨m,hs,hr⟩
  · exact False.elim (hne he)
  · rw[hs.2] at hr;exact hr

theorem adjacency_next_cons (next : List Int) (a b : Int) (ha : 0  ≤  a ∧ a  <  Zlength next)
    (hp : clos_refl_trans (AdjacencyNext next) (Znth a next (-1)) b) : clos_refl_trans (AdjacencyNext next) a b :=
  clos_refl_trans_cons ⟨ha,rfl⟩ hp

theorem adjacency_slot_next (heads next : List Int) (v s : Int) (hs : AdjacencySlot heads next v s)
    (hb : 0  ≤  Znth s next (-1) ∧ Znth s next (-1)  <  Zlength next) :
    AdjacencySlot heads next v (Znth s next (-1)) := ⟨hs.1,hb,clos_refl_trans_snoc hs.2.2 ⟨hs.2.1,rfl⟩⟩

theorem adjacency_reach_le (next : List Int) (a b : Int) (hd : DescendingNext next)
    (hb : 0  ≤  b) (hp : clos_refl_trans (AdjacencyNext next) a b) : b  ≤  a := by
  induction hp using clos_refl_trans_induction_1n with
  | hrefl a => omega
  | hstep a m b hs ht ih =>
    have hn:=hd a hs.1
    have he:=hs.2
    have hi:=ih hb
    rcases hn with hn|hn <;> omega

theorem adjacency_no_path_minus (next : List Int) (s : Int) (hb : 0  ≤  s)
    (hp : clos_refl_trans (AdjacencyNext next) (-1) s) : False := by
  rcases clos_refl_trans_cases Int (AdjacencyNext next) hp with he|⟨m,hs,hr⟩
  · omega
  · have h:=hs.1;omega

theorem adjacency_bounds (n : Int) (edges : List Edge) (heads tos next : List Int)
    (ha : AdjacencyModel n edges heads tos next) (q : Int) (hq : 0  ≤  q ∧ q  <  2*n-2) :
    ((0  ≤  Znth q tos 0 ∧ Znth q tos 0  <  n) ∧ -1  ≤  Znth q next 0) ∧ Znth q next 0  <  2*n-2 := by
  have hb:=ha.2.2.2.2.2.1 q hq
  have hd:=Znth_indep next q (-1) 0 (by rw[ha.2.2.1];exact hq)
  rcases hb.2 with h|h <;> exact ⟨⟨hb.1,by omega⟩,by omega⟩

theorem canonical_if (e : Edge) : CanonicalEdge e=if e.1≤e.2 then e else (e.2,e.1) := by
  unfold CanonicalEdge
  split
  · rename_i h;rw[min_eq_left h,max_eq_right h]
  · rename_i h;rw[min_eq_right (by omega),max_eq_left (by omega)]

theorem edge_endpoints_bounds (n x y : Int) (edges : List Edge) (ht : TreeInput n edges)
    (he : (x,y) ∈ edges ∨ (y,x) ∈ edges) : (1≤x ∧ x≤n) ∧ (1≤y ∧ y≤n) := by
  have hall:=Unifysl.coq_list_forall_iff_forall_mem.mp ht.2.2.1
  rcases he with he|he
  · have hb:=hall _ he;exact ⟨hb.1,hb.2.1⟩
  · have hb:=hall _ he;exact ⟨hb.2.1,hb.1⟩

theorem hedgehog_step_edge (edges : List Edge) (x y : Int) (hs : step (HedgehogGraph edges) x y) :
    (x,y) ∈ edges ∨ (y,x) ∈ edges := by
  obtain ⟨e,he⟩:=hs
  exact he.2.2.1

theorem path_members_bounds (n source target : Int) (edges : List Edge) (path : List Int)
    (ht : TreeInput n edges) (hsource : 1≤source ∧ source≤n)
    (hp : valid_vpath (P:=ZPath) (HedgehogGraph edges) source path target) :
    ∀ x,x ∈ path → 1≤x ∧ x≤n := by
  induction path generalizing source with
  | nil => intro x hx;exact False.elim (List.not_mem_nil hx)
  | cons first rest ih =>
    obtain ⟨tail,he⟩:=valid_vpath_start _ _ _ _ hp
    have he':=List.cons.inj he
    rcases he' with ⟨rfl,rfl⟩
    intro x hx
    rcases List.mem_cons.mp hx with h|h
    · rw[h];exact hsource
    · rcases valid_vpath_cons_inv _ _ _ _ hp with ⟨hr,_⟩|⟨next,hs,hp'⟩
      · rw[hr] at h;exact False.elim (List.not_mem_nil h)
      · exact ih next (edge_endpoints_bounds n _ next edges ht (hedgehog_step_edge edges _ next hs)).2 hp' x h

theorem bounded_nodup_length (n : Int) (xs : List Int) (hn : 0≤n) (hd : xs.Nodup)
    (hb : ∀ x,x ∈ xs → 0≤x ∧ x<n) : Zlength xs≤n := by
  have hsub : xs ⊆ (List.range n.toNat).map Int.ofNat := by
    intro x hx
    have hb':=hb x hx
    exact List.mem_map.mpr ⟨x.toNat,List.mem_range.mpr (by omega),by simp only[Int.ofNat_eq_coe];omega⟩
  have hle:=(List.subperm_of_subset hd hsub).length_le
  simp only[List.length_map,List.length_range] at hle
  change (xs.length:Int)≤n
  omega

theorem path_length_positive (edges : List Edge) (u v : Int) (path : List Int)
    (hp : valid_vpath (P:=ZPath) (HedgehogGraph edges) u path v) : 1≤Zlength path := by
  have hn:=valid_vpath_not_nil _ _ _ _ hp
  have hl : path.length≠0 := by intro h;exact hn (List.length_eq_zero_iff.mp h)
  change 1≤(path.length:Int)
  omega

theorem graph_distance_bounds (n source target distance : Int) (edges : List Edge) (ht : TreeInput n edges)
    (hs : 1≤source ∧ source≤n) (hd : GraphDistance edges source target distance) : 0≤distance ∧ distance<n := by
  obtain ⟨path,⟨hp,hn⟩,hlen,hmin⟩:=hd
  have hb:=path_members_bounds n source target edges path ht hs hp
  have hmapnd : (path.map (fun x=>x-1)).Nodup := hn.map (by intro x y h;dsimp only at h;omega)
  have hle:=bounded_nodup_length n (path.map (fun x=>x-1)) (by have h:=ht.1;omega) hmapnd (by
    intro x hx;obtain ⟨v,hv,he⟩:=List.mem_map.mp hx;have hb':=hb v hv;omega)
  have hpos:=path_length_positive edges source target path hp
  simp only[Zlength,List.length_map] at hle
  change (path.length:Int)≤n at hle
  change distance=(path.length:Int)-1 at hlen
  change 1≤(path.length:Int) at hpos
  omega

theorem degree_prefix_bounds (n done v : Int) (edges : List Edge) (degrees : List Int)
    (hp : DegreePrefix n edges done degrees) (hd : 0≤done ∧ done≤Zlength edges) (hv : 0≤v ∧ v<n) :
    0≤Znth v degrees 0 ∧ Znth v degrees 0≤done := by
  rw[hp.2 v hv]
  unfold Degree
  have hle:=List.length_filter_le (fun e : Edge=>e.1==v+1 || e.2==v+1) (sublist 0 done edges)
  have hl : Zlength (sublist 0 done edges)=done := by
    simp only[Zlength,sublist,Int.toNat_zero,List.drop_zero,List.length_take,Int.ofNat_eq_coe]
    change 0≤done ∧ done≤(edges.length:Int) at hd
    omega
  simp only[Zlength,Int.ofNat_eq_coe] at hl ⊢
  omega

theorem graph_distance_zero_refl (edges : List Edge) (source : Int) : GraphDistance edges source source 0 := by
  refine ⟨[source],⟨valid_vpath_empty _ _,List.nodup_singleton source⟩,rfl,?_⟩
  intro other hp
  exact path_length_positive edges source source other hp.1

theorem graph_distance_self_zero (edges : List Edge) (source d : Int) (hd : GraphDistance edges source source d) : d=0 := by
  obtain ⟨path,hp,he,hmin⟩:=hd
  have hle:=hmin [source] ⟨valid_vpath_empty _ _,List.nodup_singleton source⟩
  have hl:=path_length_positive edges source source path hp.1
  change Zlength path≤1 at hle
  omega

theorem graph_distance_positive (edges : List Edge) (source target d : Int)
    (hne : source≠target) (hd : GraphDistance edges source target d) : 0<d := by
  obtain ⟨path,hp,he,hmin⟩:=hd
  obtain ⟨rest,hpath⟩:=valid_vpath_start _ _ _ _ hp.1
  rw[hpath,Zlength_cons] at he
  cases rest with
  | nil =>
    rw[hpath] at hp
    have heq:=valid_vpath_empty_inv _ _ _ _ hp.1
    exact False.elim (hne heq.2.symm)
  | cons x xs => rw[Zlength_cons] at he;have hn:=Zlength_nonneg xs;omega

theorem degree_prefix_extend (n i u v : Int) (edges : List Edge) (degrees : List Int) (d : Edge)
    (hi : 0≤i ∧ i<Zlength edges) (he : Znth i edges d=(u+1,v+1))
    (hu : 0≤u ∧ u<n) (hv : 0≤v ∧ v<n) (hne : u≠v) (hp : DegreePrefix n edges i degrees) :
    DegreePrefix n edges (i+1)
      (replace_Znth v (Znth v (replace_Znth u (Znth u degrees 0+1) degrees) 0+1) (replace_Znth u (Znth u degrees 0+1) degrees)) := by
  refine ⟨by rw[Zlength_replace_Znth,Zlength_replace_Znth];exact hp.1,?_⟩
  intro x hx
  rw[prefix_step edges d i hi,he]
  have hdeg : Degree (sublist 0 i edges++[(u+1,v+1)]) (x+1)=Degree (sublist 0 i edges) (x+1)+(if x=u ∨ x=v then 1 else 0) := by
    unfold Degree
    rw[List.filter_append,Zlength_app]
    by_cases hxu : x=u
    · subst x;simp only[List.filter_cons,List.filter_nil,Prod.fst,Prod.snd,beq_self_eq_true,Bool.true_or,ite_true,Zlength_cons,Zlength_nil,true_or,or_true];omega
    · by_cases hxv : x=v
      · subst x;simp only[List.filter_cons,List.filter_nil,Prod.fst,Prod.snd,beq_self_eq_true,Bool.or_true,ite_true,Zlength_cons,Zlength_nil,true_or,or_true];omega
      · have hux : (u+1==x+1)=false := by apply beq_eq_false_iff_ne.mpr;omega
        have hvx : (v+1==x+1)=false := by apply beq_eq_false_iff_ne.mpr;omega
        simp only[List.filter_cons,List.filter_nil,Prod.fst,Prod.snd,hux,hvx,Bool.false_or,Bool.false_eq_true,ite_false,Zlength_nil,hxu,hxv,false_or,Int.add_zero]
  rw[hdeg,← hp.2 x hx]
  have hvu := Znth_replace_Znth_Diff 0 degrees u v (Znth u degrees 0+1) (by rw[hp.1];exact hu) (by rw[hp.1];exact hv) hne
  rw[hvu]
  by_cases hxu : x=u
  · subst x
    rw[Znth_replace_Znth_Diff 0 _ v u _ (by rw[Zlength_replace_Znth,hp.1];exact hv) (by rw[Zlength_replace_Znth,hp.1];exact hu) (Ne.symm hne),Znth_replace_Znth_Same 0 degrees u _ (by rw[hp.1];exact hu)]
    simp only[true_or,ite_true]
  · by_cases hxv : x=v
    · subst x;rw[Znth_replace_Znth_Same 0 _ v _ (by rw[Zlength_replace_Znth,hp.1];exact hv)];simp only[or_true,ite_true]
    · rw[Znth_replace_Znth_Diff 0 _ v x _ (by rw[Zlength_replace_Znth,hp.1];exact hv) (by rw[Zlength_replace_Znth,hp.1];exact hx) (Ne.symm hxv),Znth_replace_Znth_Diff 0 degrees u x _ (by rw[hp.1];exact hu) (by rw[hp.1];exact hx) (Ne.symm hxu)]
      simp only[hxu,hxv,false_or,ite_false,Int.add_zero]

theorem tree_edge_bounds (n u v : Int) (edges : List Edge) (ht : TreeInput n edges)
    (he : (u+1,v+1) ∈ edges ∨ (v+1,u+1) ∈ edges) : (0≤u ∧ u<n) ∧ (0≤v ∧ v<n) := by
  have hb:=edge_endpoints_bounds n (u+1) (v+1) edges ht he
  omega

theorem adjacency_head_facts (n v : Int) (edges : List Edge) (heads tos next : List Int)
    (ha : AdjacencyModel n edges heads tos next) (hv : 0≤v ∧ v<n) :
    (-1≤Znth v heads 0 ∧ Znth v heads 0<2*n-2) ∧
    (Znth v heads 0≠ -1 → (0≤Znth (Znth v heads 0) tos 0 ∧ Znth (Znth v heads 0) tos 0<n) ∧
      (-1≤Znth (Znth v heads 0) next 0 ∧ Znth (Znth v heads 0) next 0<2*n-2)) := by
  have hb:=ha.2.2.2.2.1 v hv
  rw[Znth_indep heads v (-1) 0 (by rw[ha.1];exact hv)] at hb
  refine ⟨by rcases hb with h|h <;> omega,?_⟩
  intro hne
  have hr : 0≤Znth v heads 0 ∧ Znth v heads 0<2*n-2 := by rcases hb with h|h;contradiction;exact h
  have ht:=adjacency_bounds n edges heads tos next ha _ hr
  exact ⟨ht.1.1,ht.1.2,ht.2⟩

theorem bfs_adj_entry (n source processed old_farthest farthest : Int) (edges : List Edge)
    (queue parents distances heads tos next : List Int) (hg : GraphPre n edges)
    (ha : AdjacencyModel n edges heads tos next) (hs : BFSQueueState n edges source processed old_farthest queue parents distances)
    (hactive : processed<Zlength queue) (hfar : 0≤farthest ∧ farthest<n)
    (hcurrent : Znth (Znth processed queue 0) distances (-1)≤Znth farthest distances (-1))
    (hprior : ∀ q,0≤q ∧ q<processed → Znth (Znth q queue 0) distances (-1)≤Znth farthest distances (-1)) :
    BFSAdjState n edges source (processed+1) farthest queue parents distances heads tos next
      (Znth processed queue 0) (Znth (Znth processed queue 0) heads 0) := by
  have hfrontier:=hg.2.1 source processed old_farthest queue parents distances hs hactive
  obtain ⟨hpl,hdl,hproc,hql,hqd,hsource,hsb,hfb,hparent,hentries,hmem,hpriorold,hclosed,hdist⟩:=hs
  have hv:=(hentries processed ⟨hproc.1,hactive⟩).1
  have hqnew : BFSQueueState n edges source processed farthest queue parents distances :=
    ⟨hpl,hdl,hproc,hql,hqd,hsource,hsb,hfar,hparent,hentries,hmem,hprior,hclosed,hdist⟩
  have hd:=Znth_indep heads (Znth processed queue 0) (-1) 0 (by rw[ha.1];exact hv)
  have hh:=ha.2.2.2.2.1 _ hv
  rw[hd] at hh
  have hshape : Znth (Znth processed queue 0) heads 0= -1 ∨ AdjacencySlot heads next (Znth processed queue 0) (Znth (Znth processed queue 0) heads 0) := by
    rcases hh with h|h
    · exact Or.inl h
    · right
      exact ⟨by rw[ha.1];exact hv,by rw[ha.2.2.1];exact h,by rw[hd];exact ⟨0,rfl⟩⟩
  refine ⟨by simpa only[Int.add_sub_cancel] using hqnew,by omega,by rw[Int.add_sub_cancel],hcurrent,?_,hshape,?_,hfrontier,?_,?_⟩
  · rcases hh with h|h <;> omega
  · intro hne;exact (adjacency_head_facts n _ edges heads tos next ha hv).2 hne |>.1
  · intro s hs
    left
    have hp:=hs.2.2
    rw[hd] at hp
    exact hp
  · intro hminus neighbor he
    have hnb:=(tree_edge_bounds n _ neighbor edges hg.1 he).2
    obtain ⟨s,hslot,_⟩:=(ha.2.2.2.2.2.2.1 _ neighbor hv hnb).mp he
    have hp:=hslot.2.2
    rw[hd,hminus] at hp
    exact False.elim (adjacency_no_path_minus next s hslot.2.1.1 hp)

theorem bfs_missing_length (n source processed farthest fresh : Int) (edges : List Edge) (queue parents distances : List Int)
    (hs : BFSQueueState n edges source processed farthest queue parents distances) (hb : 0≤fresh ∧ fresh<n)
    (hf : fresh ∉ queue) : Zlength queue<n := by
  obtain ⟨_,_,_,hl,hn,_,_,_,_,he,_⟩:=hs
  by_contra hbad
  have heq : Zlength queue=n := by omega
  exact hf (bounded_nodup_complete n queue (by omega) heq hn (fun q hq=>(he q hq).1) fresh hb)

theorem bfs_unseen_length (n source processed farthest fresh : Int) (edges : List Edge) (queue parents distances : List Int)
    (hs : BFSQueueState n edges source processed farthest queue parents distances) (hb : 0≤fresh ∧ fresh<n)
    (hf : Znth fresh distances 0<0) : Zlength queue<n := by
  apply bfs_missing_length n source processed farthest fresh edges queue parents distances hs hb
  intro hin
  have hmem:=hs.2.2.2.2.2.2.2.2.2.2.1 fresh hb
  have hpos:=hmem.mp hin
  rw[Znth_indep distances fresh (-1) 0 (by rw[hs.2.1];exact hb)] at hpos
  omega

theorem unseen_head_queue_not_full (n source processed farthest : Int) (edges : List Edge) (queue parents distances heads tos next : List Int)
    (ha : AdjacencyModel n edges heads tos next) (hs : BFSQueueState n edges source processed farthest queue parents distances)
    (hactive : processed<Zlength queue) (hh : Znth (Znth processed queue 0) heads 0≠ -1)
    (hneg : Znth (Znth (Znth (Znth processed queue 0) heads 0) tos 0) distances 0<0) : Zlength queue<n := by
  have hv:=(hs.2.2.2.2.2.2.2.2.2.1 processed ⟨hs.2.2.1.1,hactive⟩).1
  have hb:=(adjacency_head_facts n _ edges heads tos next ha hv).2 hh |>.1
  exact bfs_unseen_length n source processed farthest _ edges queue parents distances hs hb hneg

theorem bfs_queue_enqueue (n source processed farthest vertex neighbor : Int) (edges : List Edge)
    (queue parents distances : List Int)
    (hs : BFSQueueState n edges source (processed-1) farthest queue parents distances)
    (hproc : 0<processed ∧ processed≤Zlength queue) (hroom : Zlength queue<n)
    (hvb : 0≤vertex ∧ vertex<n) (hvin : vertex ∈ queue) (hnb : 0≤neighbor ∧ neighbor<n)
    (hf : neighbor ∉ queue) (he : (vertex+1,neighbor+1) ∈ edges ∨ (neighbor+1,vertex+1) ∈ edges)
    (hgraph : GraphDistance edges (source+1) (neighbor+1) (Znth vertex distances 0+1)) :
    BFSQueueState n edges source (processed-1) farthest (queue++[neighbor])
      (replace_Znth neighbor vertex parents) (replace_Znth neighbor (Znth vertex distances 0+1) distances) := by
  obtain ⟨hpl,hdl,hprocessed,hql,hqd,hsource,hsb,hfb,hparent,hentries,hmem,hprior,hclosed,hdist⟩:=hs
  have hvdist:=(hmem vertex hvb).mp hvin
  have hvdef:=Znth_indep distances vertex (-1) 0 (by rw[hdl];exact hvb)
  have hsource_mem : source ∈ queue := by rw[← hsource];exact nth_mem queue 0 (by omega)
  have hns : neighbor≠source := by intro h;exact hf (h ▸ hsource_mem)
  have hnv : neighbor≠vertex := by intro h;exact hf (h ▸ hvin)
  have hnegative : Znth neighbor distances (-1)<0 := by by_contra h;exact hf ((hmem neighbor hnb).mpr (by omega))
  have hlen : Zlength (queue++[neighbor])=Zlength queue+1 := by rw[Zlength_app,Zlength_cons,Zlength_nil];omega
  have hqne : ∀ q,0≤q ∧ q<Zlength queue → neighbor≠Znth q queue 0 := by
    intro q hq h;exact hf (h ▸ nth_mem queue q hq)
  have dist_old : ∀ x,0≤x ∧ x<n → neighbor≠x →
      Znth x (replace_Znth neighbor (Znth vertex distances 0+1) distances) (-1)=Znth x distances (-1) :=
    fun x hx hne=>Znth_replace_Znth_Diff (-1) distances neighbor x _ (by rw[hdl];exact hnb) (by rw[hdl];exact hx) hne
  have dist_new : Znth neighbor (replace_Znth neighbor (Znth vertex distances 0+1) distances) (-1)=Znth vertex distances 0+1 :=
    Znth_replace_Znth_Same (-1) distances neighbor _ (by rw[hdl];exact hnb)
  have par_old : ∀ x,0≤x ∧ x<n → neighbor≠x → Znth x (replace_Znth neighbor vertex parents) (-1)=Znth x parents (-1) :=
    fun x hx hne=>Znth_replace_Znth_Diff (-1) parents neighbor x vertex (by rw[hpl];exact hnb) (by rw[hpl];exact hx) hne
  have par_new : Znth neighbor (replace_Znth neighbor vertex parents) (-1)=vertex :=
    Znth_replace_Znth_Same (-1) parents neighbor vertex (by rw[hpl];exact hnb)
  refine ⟨by rw[Zlength_replace_Znth];exact hpl,by rw[Zlength_replace_Znth];exact hdl,
    by rw[hlen];omega,by rw[hlen];omega,?_,?_,hsb,hfb,?_,?_,?_,?_,?_,?_⟩
  · exact List.nodup_append.mpr ⟨hqd,List.nodup_singleton neighbor,fun x hx y hy heq=>hf ((List.mem_singleton.mp hy ▸ heq) ▸ hx)⟩
  · rw[nth_app_left queue [neighbor] 0 0 (by omega)];exact hsource
  · refine ⟨by rw[par_old source hsb hns];exact hparent.1,?_⟩
    intro x hx hxs hxd
    by_cases hxn : x=neighbor
    · subst x
      rw[par_new,dist_new,dist_old vertex hvb hnv]
      exact ⟨hvb,Or.symm he,by omega⟩
    · rw[dist_old x hx (Ne.symm hxn)] at hxd
      obtain ⟨hpb,hpe,hpd⟩:=hparent.2 x hx hxs hxd
      have hpne : neighbor≠Znth x parents (-1) := by
        intro heq
        have hpos:=graph_distance_positive edges (source+1) (x+1) (Znth x distances (-1)) (by omega) (hdist x hx hxd)
        have hpin:Znth x parents (-1) ∈ queue := (hmem _ hpb).mpr (by omega)
        exact hf (heq ▸ hpin)
      rw[par_old x hx (Ne.symm hxn),dist_old x hx (Ne.symm hxn),dist_old _ hpb hpne]
      exact ⟨hpb,hpe,hpd⟩
  · intro q hq
    rw[hlen] at hq
    by_cases hqold : q<Zlength queue
    · rw[nth_app_left queue [neighbor] q 0 ⟨hq.1,hqold⟩]
      have hb:=hentries q ⟨hq.1,hqold⟩
      rw[dist_old _ hb.1 (hqne q ⟨hq.1,hqold⟩)]
      exact hb
    · have heq : q=Zlength queue := by omega
      rw[heq,nth_snoc,dist_new]
      exact ⟨hnb,by omega⟩
  · intro x hx
    constructor
    · intro hin
      rcases List.mem_append.mp hin with hin|hin
      · have hne : neighbor≠x := by intro h;exact hf (h ▸ hin)
        rw[dist_old x hx hne];exact (hmem x hx).mp hin
      · have heq:=List.mem_singleton.mp hin
        rw[heq,dist_new];omega
    · intro hpos
      by_cases heq : x=neighbor
      · exact List.mem_append_right _ (List.mem_singleton.mpr heq)
      · rw[dist_old x hx (Ne.symm heq)] at hpos
        exact List.mem_append_left _ ((hmem x hx).mpr hpos)
  · intro q hq
    have hqb : 0≤q ∧ q<Zlength queue := by omega
    have hqval:=hentries q hqb
    have hfarne : neighbor≠farthest := by
      intro heq
      have hle:=hprior q hq
      rw[← heq] at hle
      omega
    rw[nth_app_left queue [neighbor] q 0 hqb,dist_old _ hqval.1 (hqne q hqb),dist_old farthest hfb hfarne]
    exact hprior q hq
  · intro q x hq he
    rw[nth_app_left queue [neighbor] q 0 (by omega)] at he
    exact List.mem_append_left _ (hclosed q x hq he)
  · intro x hx hpos
    by_cases heq : x=neighbor
    · rw[heq,dist_new];exact hgraph
    · rw[dist_old x hx (Ne.symm heq)] at hpos ⊢
      exact hdist x hx hpos

theorem adjacency_scan_advance (heads tos next : List Int) (v cursor : Int) (queue : List Int)
    (hs : AdjacencyScanState heads tos next v cursor queue) (hc : 0≤cursor ∧ cursor<Zlength next)
    (hin : Znth cursor tos 0 ∈ queue) : AdjacencyScanState heads tos next v (Znth cursor next 0) queue := by
  intro s hslot
  rcases hs s hslot with hp|hin'
  · by_cases heq : cursor=s
    · right;rw[← heq];exact hin
    · left
      have ht:=adjacency_next_tail next cursor s hp heq
      rw[Znth_indep next cursor (-1) 0 hc] at ht
      exact ht
  · exact Or.inr hin'

theorem adjacency_scan_finished (n v : Int) (edges : List Edge) (heads tos next queue : List Int)
    (ht : TreeInput n edges) (ha : AdjacencyModel n edges heads tos next) (hv : 0≤v ∧ v<n)
    (hs : AdjacencyScanState heads tos next v (-1) queue) :
    ∀ neighbor,((v+1,neighbor+1) ∈ edges ∨ (neighbor+1,v+1) ∈ edges) → neighbor ∈ queue := by
  intro neighbor he
  have hn:=(tree_edge_bounds n v neighbor edges ht he).2
  obtain ⟨s,hslot,hread⟩:=(ha.2.2.2.2.2.2.1 v neighbor hv hn).mp he
  rcases hs s hslot with hp|hin
  · exact False.elim (adjacency_no_path_minus next s hslot.2.1.1 hp)
  · rw[hread] at hin;exact hin

theorem bfs_adj_existing_advance (n source processed farthest v cursor : Int) (edges : List Edge)
    (queue parents distances heads tos next : List Int) (ht : TreeInput n edges) (ha : AdjacencyModel n edges heads tos next)
    (hs : BFSAdjState n edges source processed farthest queue parents distances heads tos next v cursor)
    (hc : cursor≠ -1) (hpos : 0≤Znth (Znth cursor tos 0) distances 0) :
    BFSAdjState n edges source processed farthest queue parents distances heads tos next v (Znth cursor next 0) := by
  obtain ⟨hqs,hproc,hv,hfar,hcb,hslot,htarget,hfrontier,hscan,hdone⟩:=hs
  have hcs:=hslot.resolve_left hc
  have hd:=Znth_indep next cursor (-1) 0 hcs.2.1
  have hnb:=htarget hc
  have dd:=Znth_indep distances (Znth cursor tos 0) (-1) 0 (by rw[hqs.2.1];exact hnb)
  have hin:=(hqs.2.2.2.2.2.2.2.2.2.2.1 _ hnb).mpr (by omega)
  have hscan':=adjacency_scan_advance heads tos next v cursor queue hscan hcs.2.1 hin
  have hvb : 0≤v ∧ v<n := by rw[hv];exact (hqs.2.2.2.2.2.2.2.2.2.1 (processed-1) (by omega)).1
  have hnext:=(ha.2.2.2.2.2.1 cursor (by have h:=hcs.2.1;rw[ha.2.2.1] at h;exact h)).2
  rw[hd] at hnext
  have hnbounds : -1≤Znth cursor next 0 ∧ Znth cursor next 0<2*n-2 := by rcases hnext with h|h <;> omega
  refine ⟨hqs,hproc,hv,hfar,hnbounds,?_,?_,hfrontier,hscan',?_⟩
  · rcases hnext with h|h
    · exact Or.inl h
    · right
      have hsnext:=adjacency_slot_next heads next v cursor hcs (by rw[hd,ha.2.2.1];omega)
      rw[hd] at hsnext;exact hsnext
  · intro hne;exact (ha.2.2.2.2.2.1 _ (by omega)).1
  · intro hminus
    rw[hminus] at hscan'
    exact adjacency_scan_finished n v edges heads tos next queue ht ha hvb hscan'

theorem bfs_adj_close (n source processed farthest v : Int) (edges : List Edge) (queue parents distances heads tos next : List Int)
    (hs : BFSAdjState n edges source processed farthest queue parents distances heads tos next v (-1)) :
    BFSQueueState n edges source processed farthest queue parents distances := by
  obtain ⟨hqs,hproc,hv,hfar,hcb,hslot,htarget,hfrontier,hscan,hdone⟩:=hs
  obtain ⟨hpl,hdl,hprocessed,hql,hqd,hsource,hsb,hfb,hparent,hentries,hmem,hprior,hclosed,hdist⟩:=hqs
  refine ⟨hpl,hdl,by omega,hql,hqd,hsource,hsb,hfb,hparent,hentries,hmem,?_,?_,hdist⟩
  · intro q hq
    by_cases hqold : q<processed-1
    · exact hprior q ⟨hq.1,hqold⟩
    · have heq : q=processed-1 := by omega
      rw[heq,← hv];exact hfar
  · intro q neighbor hq he
    by_cases hqold : q<processed-1
    · exact hclosed q neighbor ⟨hq.1,hqold⟩ he
    · have heq : q=processed-1 := by omega
      rw[heq,← hv] at he
      exact hdone rfl neighbor he

theorem bfs_adj_undiscovered_advance (n source processed farthest v cursor : Int) (edges : List Edge)
    (queue parents distances heads tos next : List Int) (ht : TreeInput n edges) (ha : AdjacencyModel n edges heads tos next)
    (hs : BFSAdjState n edges source processed farthest queue parents distances heads tos next v cursor)
    (hc : cursor≠ -1) (hnegative : Znth (Znth cursor tos 0) distances 0<0) (hroom : Zlength queue<n) :
    BFSAdjState n edges source processed farthest (queue++[Znth cursor tos 0])
      (replace_Znth (Znth cursor tos 0) v parents) (replace_Znth (Znth cursor tos 0) (Znth v distances 0+1) distances)
      heads tos next v (Znth cursor next 0) := by
  obtain ⟨hqs,hproc,hv,hfar,hcb,hslot,htarget,hfrontier,hscan,hdone⟩:=hs
  have hcs:=hslot.resolve_left hc
  have hnb:=htarget hc
  have hentries:=hqs.2.2.2.2.2.2.2.2.2.1
  have hmem:=hqs.2.2.2.2.2.2.2.2.2.2.1
  have hvb : 0≤v ∧ v<n := by rw[hv];exact (hentries (processed-1) (by omega)).1
  have hvin : v ∈ queue := by rw[hv];exact nth_mem queue (processed-1) (by omega)
  have hvdef:=Znth_indep distances v (-1) 0 (by rw[hqs.2.1];exact hvb)
  have hndef:=Znth_indep distances (Znth cursor tos 0) (-1) 0 (by rw[hqs.2.1];exact hnb)
  have hvnonneg:=(hmem v hvb).mp hvin
  have hmissing : Znth cursor tos 0 ∉ queue := by intro hin;have hn:=(hmem _ hnb).mp hin;omega
  have hneq : Znth cursor tos 0≠v := by intro heq;exact hmissing (heq ▸ hvin)
  have he:=adjacency_slot_edge n v cursor edges heads tos next ha hvb hcs
  have hgraph:=hfrontier _ hnb he (by omega)
  rw[hvdef] at hgraph
  have hnewqs:=bfs_queue_enqueue n source processed farthest v (Znth cursor tos 0) edges queue parents distances
    hqs hproc hroom hvb hvin hnb hmissing he hgraph
  have hvread : Znth v (replace_Znth (Znth cursor tos 0) (Znth v distances 0+1) distances) (-1)=Znth v distances (-1) :=
    Znth_replace_Znth_Diff (-1) distances (Znth cursor tos 0) v _ (by rw[hqs.2.1];exact hnb) (by rw[hqs.2.1];exact hvb) hneq
  have hnewfront : BFSFrontierState n edges source v (replace_Znth (Znth cursor tos 0) (Znth v distances 0+1) distances) := by
    intro x hx he hneg
    have hxn : Znth cursor tos 0≠x := by
      intro heq
      rw[← heq,Znth_replace_Znth_Same (-1) distances (Znth cursor tos 0) _ (by rw[hqs.2.1];exact hnb)] at hneg
      omega
    rw[Znth_replace_Znth_Diff (-1) distances (Znth cursor tos 0) x _ (by rw[hqs.2.1];exact hnb) (by rw[hqs.2.1];exact hx) hxn] at hneg
    rw[hvread];exact hfrontier x hx he hneg
  have hmid : BFSAdjState n edges source processed farthest (queue++[Znth cursor tos 0])
      (replace_Znth (Znth cursor tos 0) v parents) (replace_Znth (Znth cursor tos 0) (Znth v distances 0+1) distances)
      heads tos next v cursor := by
    refine ⟨hnewqs,by rw[Zlength_app,Zlength_cons,Zlength_nil];omega,?_,?_,hcb,hslot,htarget,hnewfront,?_,?_⟩
    · rw[nth_app_left queue _ (processed-1) 0 (by omega)];exact hv
    · rw[hvread]
      by_cases heq : Znth cursor tos 0=farthest
      · rw[← heq,Znth_replace_Znth_Same (-1) distances (Znth cursor tos 0) _ (by rw[hqs.2.1];exact hnb)];omega
      · rw[Znth_replace_Znth_Diff (-1) distances (Znth cursor tos 0) farthest _ (by rw[hqs.2.1];exact hnb) (by rw[hqs.2.1];exact hqs.2.2.2.2.2.2.2.1) heq]
        exact hfar
    · intro s hs
      rcases hscan s hs with hp|hin
      · exact Or.inl hp
      · exact Or.inr (List.mem_append_left _ hin)
    · intro hbad;exact False.elim (hc hbad)
  apply bfs_adj_existing_advance n source processed farthest v cursor edges _ _ _ heads tos next ht ha hmid hc
  rw[Znth_replace_Znth_Same 0 distances (Znth cursor tos 0) _ (by rw[hqs.2.1];exact hnb)]
  omega

theorem path_closed_iff (edges : List Edge) (queue path : List Int) (u v : Int)
    (hp : valid_vpath (P:=ZPath) (HedgehogGraph edges) u path v)
    (hc : ∀ x y,x-1 ∈ queue → ((x,y) ∈ edges ∨ (y,x) ∈ edges) → y-1 ∈ queue) :
    (u-1 ∈ queue ↔ v-1 ∈ queue) := by
  induction path generalizing u with
  | nil => exact False.elim (valid_vpath_not_nil _ _ _ _ hp rfl)
  | cons first rest ih =>
    obtain ⟨tail,he⟩:=valid_vpath_start _ _ _ _ hp
    have he':=List.cons.inj he
    rcases he' with ⟨rfl,rfl⟩
    rcases valid_vpath_cons_inv _ _ _ _ hp with ⟨hr,heq⟩|⟨next,hs,hp'⟩
    · rw[heq]
    · have he:=hedgehog_step_edge edges first next hs
      constructor
      · intro hin;exact (ih next hp').mp (hc first next hin he)
      · intro hin;exact hc next first ((ih next hp').mpr hin) (Or.symm he)

theorem bfs_queue_complete_result (n source processed farthest : Int) (edges : List Edge) (queue parents distances : List Int)
    (hg : GraphPre n edges) (hs : BFSQueueState n edges source processed farthest queue parents distances)
    (hdone : Zlength queue≤processed) : Zlength queue=n ∧ BFSResult n edges source parents distances farthest := by
  have hn:=hg.1.1
  have hconnected:=hg.1.2.2.2.2
  obtain ⟨hpl,hdl,hprocessed,hql,hqd,hsource,hsb,hfb,hparent,hentries,hmem,hprior,hclosed,hdist⟩:=hs
  have hsource_mem : source ∈ queue := by rw[← hsource];exact nth_mem queue 0 (by omega)
  have hc : ∀ x y,x-1 ∈ queue → ((x,y) ∈ edges ∨ (y,x) ∈ edges) → y-1 ∈ queue := by
    intro x y hx he
    obtain ⟨i,hi0,hil,hix⟩:=member_nth queue (x-1) hx
    apply hclosed i (y-1) (by omega)
    rw[hix,show x-1+1=x by omega,show y-1+1=y by omega]
    exact he
  have hroot : 0 ∈ queue := by
    obtain ⟨path,hp⟩:=hconnected (source+1) (by omega)
    have hiff:=path_closed_iff edges queue path 1 (source+1) hp.1 hc
    rw[Int.add_sub_cancel] at hiff
    exact hiff.mpr hsource_mem
  have hall : ∀ v,0≤v ∧ v<n → v ∈ queue := by
    intro v hv
    obtain ⟨path,hp⟩:=hconnected (v+1) (by omega)
    have hiff:=path_closed_iff edges queue path 1 (v+1) hp.1 hc
    rw[Int.add_sub_cancel] at hiff
    exact hiff.mp hroot
  have hlen : Zlength queue=n := by
    have hsub : ((List.range n.toNat).map Int.ofNat) ⊆ queue := by
      intro v hv
      obtain ⟨i,hi,he⟩:=List.mem_map.mp hv
      have hi':=List.mem_range.mp hi
      apply hall v
      rw[← he];simp only[Int.ofNat_eq_coe];omega
    have hnd : ((List.range n.toNat).map Int.ofNat).Nodup := List.nodup_range.map (by intro a b h;simp only[Int.ofNat_eq_coe] at h;omega)
    have hle:=(List.subperm_of_subset hnd hsub).length_le
    simp only[List.length_map,List.length_range] at hle
    change 1≤(queue.length:Int) ∧ (queue.length:Int)≤n at hql
    change (queue.length:Int)=n
    omega
  refine ⟨hlen,⟨hpl,hdl,hsb,hparent,fun v hv=>hdist v hv ((hmem v hv).mp (hall v hv))⟩,hfb,?_⟩
  intro v hv
  obtain ⟨i,hi0,hil,hiv⟩:=member_nth queue v (hall v hv)
  have hle:=hprior i (by omega)
  rw[hiv] at hle;exact hle

theorem ancestor_after_extend (parents : List Int) (start steps v : Int) (hs : 0≤steps)
    (hv : 0≤v ∧ v<Zlength parents) (ha : AncestorAfter parents start steps v) :
    AncestorAfter parents start (steps+1) (Znth v parents 0) := by
  obtain ⟨path,hl,hstart,hend,hnext⟩:=ha
  refine ⟨path++[Znth v parents 0],by rw[Zlength_app,Zlength_cons,Zlength_nil,hl];omega,?_,?_,?_⟩
  · rw[nth_app_left path _ 0 0 (by omega)];exact hstart
  · rw[← hl,nth_snoc]
  · intro i hi
    by_cases hlt : i<steps
    · rw[nth_app_left path _ (i+1) 0 (by omega),nth_app_left path _ i 0 (by omega)]
      exact hnext i ⟨hi.1,hlt⟩
    · have heq : i=steps := by omega
      rw[heq,← hl,nth_snoc,nth_app_left path _ steps 0 (by omega),hend,Znth_indep parents v 0 (-1) hv]

theorem ancestor_parent_bounds (n source endpoint k steps v out : Int) (edges : List Edge) (parents distances : List Int)
    (hr : BFSResult n edges source parents distances endpoint) (hd : DiameterDecision k distances endpoint out)
    (ho : out≠0) (hk : 1≤k) (hs : 0≤steps ∧ steps<k) (hv : 0≤v ∧ v<n)
    (ha : AncestorAfter parents endpoint steps v) : 0≤Znth v parents 0 ∧ Znth v parents 0<n := by
  have hdiam : Znth endpoint distances 0=2*k := by rcases hd with h|h;exact False.elim (ho h.1);exact h.2
  obtain ⟨⟨hpl,hdl,hsb,hparent,hdist⟩,heb,hfar⟩:=hr
  have hzero:=graph_distance_self_zero edges (source+1) (Znth source distances (-1)) (hdist source hsb)
  obtain ⟨path,hl,hstart,hend,hnext⟩:=ha
  have hchain : ∀ m : Nat,(m:Int)≤steps → (0≤Znth m path 0 ∧ Znth m path 0<n) ∧
      Znth (Znth m path 0) distances (-1)=2*k-m := by
    intro m
    induction m with
    | zero =>
      intro hm
      simp only[Nat.cast_zero,Int.sub_zero]
      rw[hstart]
      exact ⟨heb,by rw[Znth_indep distances endpoint (-1) 0 (by rw[hdl];exact heb)];omega⟩
    | succ m ih =>
      intro hm
      have hm' : (m:Int)≤steps := by omega
      obtain ⟨hmb,hmd⟩:=ih hm'
      have hne : Znth m path 0≠source := by intro he;rw[he,hzero] at hmd;omega
      have hpar:=hparent.2 (Znth m path 0) hmb hne (by omega)
      have hstep:=hnext m (by omega)
      rw[show ((m+1:Nat):Int)=(m:Int)+1 by omega,hstep]
      exact ⟨hpar.1,by have he:=hpar.2.2;omega⟩
  have hlast:=hchain steps.toNat (by omega)
  rw[Int.toNat_of_nonneg hs.1] at hlast
  rw[hend] at hlast
  have hne : v≠source := by intro he;rw[he,hzero] at hlast;omega
  have hb:=(hparent.2 v hv hne (by omega)).1
  rw[Znth_indep parents v (-1) 0 (by rw[hpl];exact hv)] at hb
  exact hb

theorem vertex_ok_internal_noncenter (k center v d degree : Int) (hd : d<k) (hv : v≠center) (hb : 4≤degree) :
    HedgehogVertexOK k center v d degree := by
  exact ⟨by omega,by intro he;omega,fun _=>⟨by intro he;contradiction,fun _=>hb⟩⟩
theorem vertex_ok_internal_center (k center v d degree : Int) (hd : d<k) (hv : v=center) (hb : 3≤degree) :
    HedgehogVertexOK k center v d degree := by
  exact ⟨by omega,by intro he;omega,fun _=>⟨fun _=>hb,by intro he;contradiction⟩⟩
theorem vertex_ok_boundary (k center v d degree : Int) (hd : d=k) (hb : degree=1) :
    HedgehogVertexOK k center v d degree := by
  exact ⟨by omega,fun _=>hb,by intro h;omega⟩
theorem vertex_bad_noncenter (k center v d degree : Int) (hd : d<k) (hv : v≠center) (hb : degree<4) :
    ¬HedgehogVertexOK k center v d degree := by
  intro h;have hle:=(h.2.2 hd).2 hv;omega

theorem solver_decision_reject_next (n k endpoint center done out : Int) (edges : List Edge) (sp sd cp cd degrees : List Int)
    (hd : 0≤done) (hbad : ¬HedgehogVertexOK k center done (Znth done cd (-1)) (Znth done degrees 0))
    (hs : SolverDecision n k edges sp sd endpoint center cp cd degrees done out) :
    SolverDecision n k edges sp sd endpoint center cp cd degrees (done+1) 0 := by
  rcases hs with hbad_diam|⟨hdiam,hancestor,hbfs,hprefix⟩
  · exact Or.inl ⟨rfl,hbad_diam.2⟩
  · right
    refine ⟨hdiam,hancestor,hbfs,Or.inl rfl,?_⟩
    constructor
    · intro he;omega
    · intro hall;exact False.elim (hbad (hall done (by omega)))

theorem solver_decision_pass (n k endpoint center done out : Int) (edges : List Edge) (sp sd cp cd degrees : List Int)
    (hd : 0≤done ∧ done<n) (ho : out≠0)
    (hs : SolverDecision n k edges sp sd endpoint center cp cd degrees done out)
    (hgood : HedgehogVertexOK k center done (Znth done cd 0) (Znth done degrees 0)) :
    SolverDecision n k edges sp sd endpoint center cp cd degrees (done+1) out := by
  rcases hs with hbad|⟨hdiam,hancestor,hbfs,hprefix⟩
  · exact False.elim (ho hbad.1)
  · right
    have hone : out=1 := hprefix.1.resolve_left ho
    rw[← Znth_indep cd done (-1) 0 (by rw[hbfs.2.1];exact hd)] at hgood
    refine ⟨hdiam,hancestor,hbfs,hprefix.1,?_⟩
    constructor
    · intro _ v hv
      by_cases hlt : v<done
      · exact hprefix.2.mp hone v ⟨hv.1,hlt⟩
      · have heq : v=done := by omega
        rw[heq];exact hgood
    · intro _;exact hone

theorem solver_decision_fail (n k endpoint center done out : Int) (edges : List Edge) (sp sd cp cd degrees : List Int)
    (hd : 0≤done ∧ done<n) (ho : out≠0)
    (hs : SolverDecision n k edges sp sd endpoint center cp cd degrees done out)
    (hbad : ¬HedgehogVertexOK k center done (Znth done cd 0) (Znth done degrees 0)) :
    SolverDecision n k edges sp sd endpoint center cp cd degrees (done+1) 0 := by
  have hlen : Zlength cd=n := by
    rcases hs with hbad|h
    · exact False.elim (ho hbad.1)
    · exact h.2.2.1.2.1
  apply solver_decision_reject_next n k endpoint center done out edges sp sd cp cd degrees hd.1 ?_ hs
  rw[Znth_indep cd done (-1) 0 (by rw[hlen];exact hd)]
  exact hbad

theorem solver_rejection_complete (n k endpoint center done : Int) (edges : List Edge) (sp sd cp cd degrees : List Int)
    (hd : done≤n) (hs : SolverDecision n k edges sp sd endpoint center cp cd degrees done 0) :
    SolverDecision n k edges sp sd endpoint center cp cd degrees n 0 := by
  rcases hs with hbad|⟨hdiam,hancestor,hbfs,hprefix⟩
  · exact Or.inl hbad
  · right
    refine ⟨hdiam,hancestor,hbfs,hprefix.1,?_⟩
    constructor
    · intro he;omega
    · intro hall;exact hprefix.2.mpr (fun v hv=>hall v (by omega))

theorem solver_certificate_spec (n k a b center out : Int) (edges : List Edge) (fp fd sp sd cp cd degrees : List Int)
    (hg : GraphPre n edges) (hk : 1≤k ∧ k≤1000000000)
    (hs : SolverCertificate n k edges fp fd a sp sd b center cp cd degrees out) : Spec n k edges out := by
  obtain ⟨hfirst,hsecond,hdegree,hdecision⟩:=hs
  by_cases ho : out=0
  · subst out
    have hnone:=hg.2.2 k hk fp fd a sp sd b center cp cd degrees hfirst hsecond hdegree hdecision
    exact ⟨Or.inl rfl,⟨by intro h;omega,fun h=>False.elim (hnone h)⟩⟩
  · rcases hdecision with hbad|⟨hdiam,hancestor,hbfs,hprefix⟩
    · exact False.elim (ho hbad.1)
    · have hone : out=1 := hprefix.1.resolve_left ho
      refine ⟨Or.inr hone,⟨?_,fun _=>hone⟩⟩
      intro _
      refine ⟨center+1,by have hb:=hbfs.2.2.1;omega,?_⟩
      intro v hv
      refine ⟨Znth (v-1) cd (-1),?_,?_⟩
      · have h:=hbfs.2.2.2.2 (v-1) (by omega)
        rw[show v-1+1=v by omega] at h;exact h
      · have h:=hprefix.2.mp hone (v-1) (by omega)
        rw[hdegree.2 (v-1) (by omega),sublist_self edges (n-1) hg.1.2.1.symm,show v-1+1=v by omega] at h
        simpa only[Int.add_sub_cancel] using h

theorem bfs_initial (n source : Int) (edges : List Edge) (parents distances : List Int)
    (hs : 0≤source ∧ source<n) (hp : Zlength parents=n) (hd : Zlength distances=n)
    (hparents : ∀ v,0≤v ∧ v<n → Znth v parents 0= -1)
    (hdistances : ∀ v,0≤v ∧ v<n → Znth v distances 0= -1) :
    BFSQueueState n edges source 0 source [source] parents (replace_Znth source 0 distances) := by
  have hreadsource : Znth source (replace_Znth source 0 distances) (-1)=0 :=
    Znth_replace_Znth_Same (-1) distances source 0 (by rw[hd];exact hs)
  have hreadother : ∀ v,0≤v ∧ v<n → v≠source → Znth v (replace_Znth source 0 distances) (-1)= -1 := by
    intro v hv hne
    rw[Znth_replace_Znth_Diff (-1) distances source v 0 (by rw[hd];exact hs) (by rw[hd];exact hv) (Ne.symm hne),Znth_indep distances v (-1) 0 (by rw[hd];exact hv)]
    exact hdistances v hv
  have hseen : ∀ v,0≤v ∧ v<n → 0≤Znth v (replace_Znth source 0 distances) (-1) → v=source := by
    intro v hv hpos
    by_contra hne
    rw[hreadother v hv hne] at hpos
    omega
  refine ⟨hp,by rw[Zlength_replace_Znth];exact hd,by change 0≤0 ∧ 0≤1;omega,
    by change 1≤1 ∧ 1≤n;omega,List.nodup_singleton source,rfl,hs,hs,?_,?_,?_,?_,?_,?_⟩
  · refine ⟨?_,?_⟩
    · rw[Znth_indep parents source (-1) 0 (by rw[hp];exact hs)];exact hparents source hs
    · intro v hv hne hpos;exact False.elim (hne (hseen v hv hpos))
  · intro q hq
    change 0≤q ∧ q<1 at hq
    have heq : q=0 := by omega
    rw[heq,Znth0_cons,hreadsource]
    exact ⟨hs,le_refl _⟩
  · intro v hv
    constructor
    · intro hin
      have heq:=List.mem_singleton.mp hin
      rw[heq,hreadsource]
    · intro hpos;exact List.mem_singleton.mpr (hseen v hv hpos)
  · intro q hq;omega
  · intro q neighbor hq;omega
  · intro v hv hpos
    rw[hseen v hv hpos,hreadsource]
    exact graph_distance_zero_refl edges (source+1)

theorem init_minus_step (n i : Int) (xs : List Int) (hl : Zlength xs=n) (hi : 0≤i ∧ i<n)
    (hs : ∀ j,0≤j ∧ j<i → Znth j xs 0= -1) :
    ∀ j,0≤j ∧ j<i+1 → Znth j (replace_Znth i (-1) xs) 0= -1 := by
  intro j hj
  by_cases he : j=i
  · rw[he,Znth_replace_Znth_Same 0 xs i (-1) (by rw[hl];exact hi)]
  · rw[Znth_replace_Znth_Diff 0 xs i j (-1) (by rw[hl];exact hi) (by rw[hl];omega) (Ne.symm he)]
    exact hs j (by omega)

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_lib
