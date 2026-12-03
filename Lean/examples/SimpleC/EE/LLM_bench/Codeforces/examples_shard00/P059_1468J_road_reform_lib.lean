import SimpleC.SL.LeanPrinterPrelude
import AUXLib.MonotonicList
import AUXLib.Relations
import SumLib.ZRange
import MaxMinLib.MaxMin
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Permutation
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_lib
open AUXLib SumLib MaxMinLib
noncomputable local instance (P : Prop) : Decidable P := Classical.propDecidable P
abbrev Road := (Int × Int) × Int
abbrev RoadU (e : Road) : Int := e.1.1
abbrev RoadV (e : Road) : Int := e.1.2
abbrev RoadW (e : Road) : Int := e.2
abbrev ztriple_1 := RoadU
abbrev ztriple_2 := RoadV
abbrev ztriple_3 := RoadW

def SelectedRoadStep (roads : List Road) (chosen : Int → Prop) (x y : Int) : Prop :=
  ∃ i,chosen i ∧ (0 ≤ i ∧ i < Zlength roads) ∧
    ((RoadU (Znth i roads ((0,0),0))=x ∧ RoadV (Znth i roads ((0,0),0))=y) ∨
     (RoadU (Znth i roads ((0,0),0))=y ∧ RoadV (Znth i roads ((0,0),0))=x))
noncomputable def RoadTree (n : Int) (roads : List Road) (chosen : Int → Prop) : Prop :=
  (∀ i,chosen i → 0 ≤ i ∧ i < Zlength roads) ∧
  SumLib.sum (fun i : Int=>(0 ≤ i ∧ i < Zlength roads) ∧ chosen i) (fun _=>1)=n-1 ∧
  ∀ v,1 ≤ v ∧ v ≤ n → clos_refl_trans (SelectedRoadStep roads chosen) 1 v
noncomputable def ReformCost (k : Int) (roads : List Road) (chosen : Int → Prop) (new_weight : Int → Int) (cost : Int) : Prop :=
  (∃ i,chosen i ∧ new_weight i=k) ∧ (∀ i,chosen i → new_weight i ≤ k) ∧
  cost=SumLib.sum (fun i : Int=>(0 ≤ i ∧ i < Zlength roads) ∧ chosen i)
    (fun i=>abs (new_weight i-RoadW (Znth i roads ((0,0),0))))
noncomputable def Pre (n k : Int) (roads : List Road) : Prop :=
  (2 ≤ n ∧ n ≤ 200000) ∧ (1 ≤ k ∧ k ≤ 1000000000) ∧ n-1 ≤ Zlength roads ∧
  List.Forall (fun e=>(1 ≤ RoadU e ∧ RoadU e ≤ n) ∧ (1 ≤ RoadV e ∧ RoadV e ≤ n) ∧
    RoadU e ≠ RoadV e ∧ (1 ≤ RoadW e ∧ RoadW e ≤ 1000000000)) roads ∧
  ∃ chosen,RoadTree n roads chosen
noncomputable def Spec (n k : Int) (roads : List Road) (out : Int) : Prop :=
  min_value_of_subset (· ≤ ·) (fun candidate : ((Int → Prop) × (Int → Int)) × Int=>
    RoadTree n roads candidate.1.1 ∧ ReformCost k roads candidate.1.1 candidate.1.2 candidate.2) Prod.snd out

def RoadEncoding (roads : List Road) (raw : List Int) : Prop :=
  Zlength raw=4*Zlength roads ∧ ∀ i,0 ≤ i ∧ i < Zlength roads →
    Znth (4*i) raw 0=RoadU (Znth i roads ((0,0),0))-1 ∧
    Znth (4*i+1) raw 0=RoadV (Znth i roads ((0,0),0))-1

def EdgeBlock (road : Road) (raw : List Int) : Prop := RoadEncoding [road] raw

def RoadWeightSorted (roads : List Road) : Prop := ListLib.increasing (roads.map RoadW)

def RoadSortResult (original sorted : List Road) (raw order : List Int) : Prop :=
  Zlength sorted=Zlength original ∧ Zlength order=Zlength original ∧
  order.Perm ((List.range (Zlength original).toNat).map Int.ofNat) ∧
  (∀ i,0 ≤ i ∧ i < Zlength sorted → Znth i sorted ((0,0),0)=Znth (Znth i order 0) original ((0,0),0)) ∧
  RoadWeightSorted sorted ∧ RoadEncoding sorted raw

def RoadCompareResult (left right : Road) (out : Int) : Prop :=
  (RoadW left < RoadW right ∧ out = -1) ∨ (RoadW left=RoadW right ∧ out=0) ∨ (RoadW right < RoadW left ∧ out=1)

def ChosenRoad (chosen : List Int) (i : Int) : Prop := i ∈ chosen

def RoadConnected (roads : List Road) (chosen : List Int) (x y : Int) : Prop :=
  clos_refl_trans (SelectedRoadStep roads (ChosenRoad chosen)) x y

def ParentStep (parents : List Int) (x y : Int) : Prop :=
  (0 ≤ x ∧ x < Zlength parents) ∧ x ≠ y ∧ y=Znth x parents 0

def ParentRoot (parents : List Int) (x root : Int) : Prop :=
  (0 ≤ x ∧ x < Zlength parents) ∧ (0 ≤ root ∧ root < Zlength parents) ∧
  clos_refl_trans (ParentStep parents) x root ∧ Znth root parents 0=root

def DSUState (n : Int) (roads : List Road) (chosen parents : List Int) : Prop :=
  Zlength parents=n ∧ chosen.Nodup ∧ (∀ i,i ∈ chosen → 0 ≤ i ∧ i < Zlength roads) ∧
  (∀ x,0 ≤ x ∧ x < n → ∃ root,ParentRoot parents x root) ∧
  ∀ x y,0 ≤ x ∧ x < n → 0 ≤ y ∧ y < n →
    (RoadConnected roads chosen (x+1) (y+1) ↔ ∃ root,ParentRoot parents x root ∧ ParentRoot parents y root)

def DSUFindResult (n : Int) (roads : List Road) (chosen before after : List Int) (x root : Int) : Prop :=
  DSUState n roads chosen before ∧ DSUState n roads chosen after ∧ ParentRoot after x root ∧ Znth root after 0=root

def FindProgress (n : Int) (roads : List Road) (chosen : List Int) (query current : Int) (parents : List Int) : Prop :=
  DSUState n roads chosen parents ∧ RoadConnected roads chosen (query+1) (current+1)

def ClosestRoadPrefix (k : Int) (roads : List Road) (processed closest : Int) : Prop :=
  (processed=0 ∧ closest=4611686018427387904) ∨
  0 < processed ∧ min_value_of_subset (· ≤ ·) (fun i : Int=>0 ≤ i ∧ i < processed)
    (fun i=>abs (RoadW (Znth i roads ((0,0),0))-k)) closest

noncomputable def ExtendableRoadForest (n : Int) (roads : List Road) (selected : List Int) : Prop :=
  selected.Nodup ∧ (∀ i,i ∈ selected → 0 ≤ i ∧ i < Zlength roads) ∧
  ∃ tree,RoadTree n roads tree ∧ ∀ i,i ∈ selected → tree i

noncomputable def SelectedExcess (k : Int) (roads : List Road) (selected : List Int) (excess : Int) : Prop :=
  excess=SumLib.sum (fun i : Int=>(0 ≤ i ∧ i < Zlength roads) ∧ i ∈ selected)
    (fun i=>max 0 (RoadW (Znth i roads ((0,0),0))-k))

noncomputable def MinimumExcessForest (n k : Int) (roads : List Road) (selected : List Int) (used excess : Int) : Prop :=
  ExtendableRoadForest n roads selected ∧ Zlength selected=used ∧ SelectedExcess k roads selected excess ∧
  ∀ other other_excess,ExtendableRoadForest n roads other → Zlength other=used →
    SelectedExcess k roads other other_excess → excess ≤ other_excess

def EdgeEndpointsConnected (roads : List Road) (selected : List Int) (edge_index : Int) : Prop :=
  RoadConnected roads selected (RoadU (Znth edge_index roads ((0,0),0))) (RoadV (Znth edge_index roads ((0,0),0)))

noncomputable def KruskalPrefixState (n k : Int) (roads sorted : List Road) (order : List Int)
    (processed : Int) (selected : List Int) (used excess : Int) : Prop :=
  (∃ raw,RoadSortResult roads sorted raw order) ∧
  (∀ edge_index,edge_index ∈ selected → ∃ j,(0 ≤ j ∧ j < processed) ∧ Znth j order 0=edge_index) ∧
  (∀ j,0 ≤ j ∧ j < processed → Znth j order 0 ∈ selected ∨ EdgeEndpointsConnected roads selected (Znth j order 0)) ∧
  MinimumExcessForest n k roads selected used excess

def DSURootsPreserved (before after : List Int) : Prop :=
  ∀ root,0 ≤ root ∧ root < Zlength before → Znth root before 0=root → Znth root after 0=root

theorem connected_refl (roads : List Road) (selected : List Int) (x : Int) : RoadConnected roads selected x x := ⟨0,rfl⟩

theorem connected_trans (roads : List Road) (selected : List Int) (x y z : Int)
    (hxy : RoadConnected roads selected x y) (hyz : RoadConnected roads selected y z) : RoadConnected roads selected x z := by
  obtain ⟨n,hn⟩:=hxy
  obtain ⟨m,hm⟩:=hyz
  exact ⟨n+m,nsteps_rel_add Int _ n m hn hm⟩

theorem connected_sym (roads : List Road) (selected : List Int) (x y : Int)
    (h : RoadConnected roads selected x y) : RoadConnected roads selected y x := by
  induction h using clos_refl_trans_induction_1n with
  | hrefl x => exact connected_refl roads selected x
  | hstep x z y hs ht ih =>
    apply clos_refl_trans_snoc ih
    obtain ⟨i,hi,hb,he⟩:=hs
    exact ⟨i,hi,hb,he.symm⟩

theorem root_self (p : List Int) (x r : Int) (hr : ParentRoot p x r) : ParentRoot p r r :=
  ⟨hr.2.1,hr.2.1,⟨0,rfl⟩,hr.2.2.2⟩

theorem fixed_reach (p : List Int) (x y : Int) (hf : Znth x p 0=x)
    (hp : clos_refl_trans (ParentStep p) x y) : y=x := by
  rcases clos_refl_trans_cases Int (ParentStep p) hp with he|⟨z,hs,ht⟩
  · exact he.symm
  · exact False.elim (hs.2.1 (hf.symm.trans hs.2.2.symm))

theorem root_unique (p : List Int) (x a b : Int) (ha : ParentRoot p x a) (hb : ParentRoot p x b) : a=b := by
  obtain ⟨n,hp⟩:=ha.2.2.1
  have hfa:=ha.2.2.2
  have hfb:=hb.2.2.2
  have hpb:=hb.2.2.1
  clear ha hb
  induction n generalizing x with
  | zero =>
    have he : x=a := hp
    subst x
    exact (fixed_reach p a b hfa hpb).symm
  | succ n ih =>
    obtain ⟨z,hs,ht⟩:=hp
    rcases clos_refl_trans_cases Int (ParentStep p) hpb with he|⟨z',hs',ht'⟩
    · subst x
      exact False.elim (hs.2.1 (hfb.symm.trans hs.2.2.symm))
    · have hz : z'=z := hs'.2.2.trans hs.2.2.symm
      subst z'
      exact ih z ht ht'

theorem find_connected (n : Int) (roads : List Road) (selected before after : List Int) (x r : Int)
    (h : DSUFindResult n roads selected before after x r) : RoadConnected roads selected (x+1) (r+1) := by
  have hs:=h.2.1
  have hr:=h.2.2.1
  exact (hs.2.2.2.2 x r (by have :=hr.1;rw[hs.1] at this;exact this)
    (by have :=hr.2.1;rw[hs.1] at this;exact this)).mpr ⟨r,hr,root_self after x r hr⟩

theorem root_transport (n : Int) (roads : List Road) (selected before after : List Int) (x r : Int)
    (hb : DSUState n roads selected before) (ha : DSUState n roads selected after)
    (hk : DSURootsPreserved before after) (hr : ParentRoot before x r) : ParentRoot after x r := by
  have hx : 0 ≤ x ∧ x < n := by have h:=hr.1;rw[hb.1] at h;exact h
  have hrr : 0 ≤ r ∧ r < n := by have h:=hr.2.1;rw[hb.1] at h;exact h
  have hc:=(hb.2.2.2.2 x r hx hrr).mpr ⟨r,hr,root_self before x r hr⟩
  obtain ⟨t,hxt,hrt⟩:=(ha.2.2.2.2 x r hx hrr).mp hc
  have hs : ParentRoot after r r :=
    ⟨by rw[ha.1];exact hrr,by rw[ha.1];exact hrr,⟨0,rfl⟩,hk r hr.2.1 hr.2.2.2⟩
  have he:=root_unique after r t r hrt hs
  exact he ▸ hxt

theorem roots_disconnected (n : Int) (roads : List Road) (selected parents : List Int) (x y a b : Int)
    (hs : DSUState n roads selected parents) (hx : ParentRoot parents x a) (hy : ParentRoot parents y b)
    (hne : a ≠ b) : ¬ RoadConnected roads selected (x+1) (y+1) := by
  intro hc
  obtain ⟨t,hxt,hyt⟩:=(hs.2.2.2.2 x y (by have h:=hx.1;rw[hs.1] at h;exact h)
    (by have h:=hy.1;rw[hs.1] at h;exact h)).mp hc
  exact hne ((root_unique parents x a t hx hxt).trans (root_unique parents y b t hy hyt).symm)

theorem connected_mono (roads : List Road) (old new : List Int) (x y : Int)
    (hsub : ∀ q,q ∈ old → q ∈ new) (h : RoadConnected roads old x y) : RoadConnected roads new x y := by
  induction h using clos_refl_trans_induction_1n with
  | hrefl x => exact connected_refl roads new x
  | hstep x z y hs ht ih =>
    obtain ⟨i,hi,hb,he⟩:=hs
    exact clos_refl_trans_cons ⟨i,hsub i hi,hb,he⟩ ih

theorem selected_connected (roads : List Road) (selected : List Int) (q : Int)
    (hq : q ∈ selected) (hb : 0 ≤ q ∧ q < Zlength roads) : EdgeEndpointsConnected roads selected q :=
  ⟨1,RoadV (Znth q roads ((0,0),0)),⟨q,hq,hb,Or.inl ⟨rfl,rfl⟩⟩,rfl⟩

theorem disconnected_fresh (roads : List Road) (selected : List Int) (q : Int)
    (hb : 0 ≤ q ∧ q < Zlength roads) (hd : ¬EdgeEndpointsConnected roads selected q) : q ∉ selected :=
  fun h=>hd (selected_connected roads selected q h hb)

theorem kruskal_skip (n k : Int) (roads sorted : List Road) (order : List Int) (i : Int) (selected : List Int) (used excess : Int)
    (hs : KruskalPrefixState n k roads sorted order i selected used excess)
    (hc : EdgeEndpointsConnected roads selected (Znth i order 0)) :
    KruskalPrefixState n k roads sorted order (i+1) selected used excess := by
  refine ⟨hs.1,?_,?_,hs.2.2.2⟩
  · intro q hq
    obtain ⟨j,hj,he⟩:=hs.2.1 q hq
    exact ⟨j,⟨hj.1,by omega⟩,he⟩
  · intro j hj
    by_cases he : j=i
    · subst j;exact Or.inr hc
    · exact hs.2.2.1 j ⟨hj.1,by omega⟩

theorem path_link (p : List Int) (a b x r : Int) (ha : 0 ≤ a ∧ a < Zlength p)
    (hf : Znth a p 0=a) (hp : clos_refl_trans (ParentStep p) x r) :
    clos_refl_trans (ParentStep (replace_Znth a b p)) x r := by
  induction hp using clos_refl_trans_induction_1n with
  | hrefl x => exact ⟨0,rfl⟩
  | hstep x z r hs ht ih =>
    have hne : a ≠ x := by intro he;subst x;exact hs.2.1 (hf.symm.trans hs.2.2.symm)
    apply clos_refl_trans_cons (y:=z) ?_ ih
    refine ⟨by rw[Zlength_replace_Znth];exact hs.1,hs.2.1,?_⟩
    rw[Znth_replace_Znth_Diff 0 p a x b ha hs.1 hne]
    exact hs.2.2

theorem root_link (p : List Int) (a b x r : Int) (ha : 0 ≤ a ∧ a < Zlength p) (hb : 0 ≤ b ∧ b < Zlength p)
    (hfa : Znth a p 0=a) (hfb : Znth b p 0=b) (hne : a ≠ b) (hr : ParentRoot p x r) :
    ParentRoot (replace_Znth a b p) x (if r=a then b else r) := by
  have hp:=path_link p a b x r ha hfa hr.2.2.1
  unfold ParentRoot
  rw[Zlength_replace_Znth]
  refine ⟨hr.1,?_⟩
  by_cases he : r=a
  · subst r
    rw[if_pos rfl]
    refine ⟨hb,clos_refl_trans_snoc hp ?_,?_⟩
    · refine ⟨by rw[Zlength_replace_Znth];exact ha,hne,?_⟩
      rw[Znth_replace_Znth_Same 0 p a b ha]
    · rw[Znth_replace_Znth_Diff 0 p a b b ha hb hne];exact hfb
  · rw[if_neg he]
    refine ⟨hr.2.1,hp,?_⟩
    rw[Znth_replace_Znth_Diff 0 p a r b ha hr.2.1 (Ne.symm he)]
    exact hr.2.2.2

theorem connected_cons_cases (roads : List Road) (selected : List Int) (q x y : Int)
    (h : RoadConnected roads (q::selected) x y) :
    RoadConnected roads selected x y ∨
    (RoadConnected roads selected x (RoadU (Znth q roads ((0,0),0))) ∧ RoadConnected roads selected (RoadV (Znth q roads ((0,0),0))) y) ∨
    (RoadConnected roads selected x (RoadV (Znth q roads ((0,0),0))) ∧ RoadConnected roads selected (RoadU (Znth q roads ((0,0),0))) y) := by
  induction h using clos_refl_trans_induction_1n with
  | hrefl x => exact Or.inl (connected_refl roads selected x)
  | hstep x z y hs ht ih =>
    obtain ⟨j,hj,hb,he⟩:=hs
    rcases List.mem_cons.mp hj with hq|hj
    · subst j
      rcases he with ⟨hx,hz⟩|⟨hz,hx⟩
      · subst x;subst z
        rcases ih with hy|⟨hu,hv⟩|⟨hv,hu⟩
        · exact Or.inr (Or.inl ⟨connected_refl roads selected _,hy⟩)
        · exact Or.inr (Or.inl ⟨connected_refl roads selected _,hv⟩)
        · exact Or.inl hu
      · subst x;subst z
        rcases ih with hy|⟨hu,hv⟩|⟨hv,hu⟩
        · exact Or.inr (Or.inr ⟨connected_refl roads selected _,hy⟩)
        · exact Or.inl hv
        · exact Or.inr (Or.inr ⟨connected_refl roads selected _,hu⟩)
    · have hxz : RoadConnected roads selected x z := ⟨1,z,⟨j,hj,hb,he⟩,rfl⟩
      rcases ih with hy|⟨hu,hv⟩|⟨hv,hu⟩
      · exact Or.inl (connected_trans roads selected x z y hxz hy)
      · exact Or.inr (Or.inl ⟨connected_trans roads selected x z _ hxz hu,hv⟩)
      · exact Or.inr (Or.inr ⟨connected_trans roads selected x z _ hxz hv,hu⟩)

theorem roots_connected (n : Int) (roads : List Road) (selected p : List Int) (x y r s : Int)
    (hs : DSUState n roads selected p) (hx : ParentRoot p x r) (hy : ParentRoot p y s) :
    RoadConnected roads selected (x+1) (y+1) ↔ r=s := by
  constructor
  · intro hc
    by_contra hne
    exact roots_disconnected n roads selected p x y r s hs hx hy hne hc
  · intro he
    subst s
    exact (hs.2.2.2.2 x y (by have h:=hx.1;rw[hs.1] at h;exact h)
      (by have h:=hy.1;rw[hs.1] at h;exact h)).mpr ⟨r,hx,hy⟩

theorem union_dsu (n : Int) (roads : List Road) (selected p : List Int) (q a b : Int)
    (hs : DSUState n roads selected p) (hq : 0 ≤ q ∧ q < Zlength roads)
    (hua : ParentRoot p (RoadU (Znth q roads ((0,0),0))-1) a)
    (hvb : ParentRoot p (RoadV (Znth q roads ((0,0),0))-1) b) (hne : a ≠ b) :
    DSUState n roads (q::selected) (replace_Znth a b p) := by
  let u:=RoadU (Znth q roads ((0,0),0))-1
  let v:=RoadV (Znth q roads ((0,0),0))-1
  have hue : RoadU (Znth q roads ((0,0),0))=u+1 := by dsimp[u];omega
  have hve : RoadV (Znth q roads ((0,0),0))=v+1 := by dsimp[v];omega
  have hfresh : q ∉ selected := by
    apply disconnected_fresh roads selected q hq
    change ¬RoadConnected roads selected _ _
    rw[hue,hve]
    exact roots_disconnected n roads selected p u v a b hs hua hvb hne
  have hlift : ∀ x r,ParentRoot p x r → ParentRoot (replace_Znth a b p) x (if r=a then b else r) :=
    fun x r hr=>root_link p a b x r hua.2.1 hvb.2.1 hua.2.2.2 hvb.2.2.2 hne hr
  have hmono : ∀ x y,RoadConnected roads selected x y → RoadConnected roads (q::selected) x y :=
    fun x y h=>connected_mono roads selected (q::selected) x y (fun j hj=>List.mem_cons.mpr (Or.inr hj)) h
  have hedge : RoadConnected roads (q::selected) (u+1) (v+1) := by
    rw[←hue,←hve]
    exact selected_connected roads (q::selected) q (List.mem_cons.mpr (Or.inl rfl)) hq
  refine ⟨by rw[Zlength_replace_Znth];exact hs.1,List.nodup_cons.mpr ⟨hfresh,hs.2.1⟩,?_,?_,?_⟩
  · intro j hj
    rcases List.mem_cons.mp hj with he|ht
    · subst j;exact hq
    · exact hs.2.2.1 j ht
  · intro x hx
    obtain ⟨r,hr⟩:=hs.2.2.2.1 x hx
    exact ⟨_,hlift x r hr⟩
  · intro x y hx hy
    obtain ⟨r,hr⟩:=hs.2.2.2.1 x hx
    obtain ⟨s,hs'⟩:=hs.2.2.2.1 y hy
    have hlr:=hlift x r hr
    have hls:=hlift y s hs'
    have hrs:=roots_connected n roads selected p x y r s hs hr hs'
    have hra:=roots_connected n roads selected p x u r a hs hr hua
    have hrb:=roots_connected n roads selected p x v r b hs hr hvb
    have hbs:=roots_connected n roads selected p v y b s hs hvb hs'
    have has:=roots_connected n roads selected p u y a s hs hua hs'
    constructor
    · intro hc
      have hcases:=connected_cons_cases roads selected q (x+1) (y+1) hc
      rw[hue,hve] at hcases
      have he : (if r=a then b else r)=(if s=a then b else s) := by
        rcases hcases with hc|⟨hru,hvs⟩|⟨hrv,hus⟩
        · rw[hrs.mp hc]
        · rw[hra.mp hru,←hbs.mp hvs,if_pos rfl,if_neg (Ne.symm hne)]
        · rw[hrb.mp hrv,←has.mp hus,if_pos rfl,if_neg (Ne.symm hne)]
      exact ⟨_,hlr,by rw[he];exact hls⟩
    · rintro ⟨t,hxt,hyt⟩
      have hrt:=root_unique (replace_Znth a b p) x _ t hlr hxt
      have hst:=root_unique (replace_Znth a b p) y _ t hls hyt
      have he : (if r=a then b else r)=(if s=a then b else s) := hrt.trans hst.symm
      by_cases hRa : r=a <;> by_cases hSa : s=a
      · exact hmono (x+1) (y+1) (hrs.mpr (hRa.trans hSa.symm))
      · rw[if_pos hRa,if_neg hSa] at he
        exact connected_trans roads (q::selected) (x+1) (u+1) (y+1) (hmono _ _ (hra.mpr hRa))
          (connected_trans roads (q::selected) (u+1) (v+1) (y+1) hedge (hmono _ _ (hbs.mpr he)))
      · rw[if_neg hRa,if_pos hSa] at he
        exact connected_trans roads (q::selected) (x+1) (v+1) (y+1) (hmono _ _ (hrb.mpr he))
          (connected_trans roads (q::selected) (v+1) (u+1) (y+1) (connected_sym roads (q::selected) _ _ hedge) (hmono _ _ (has.mpr hSa.symm)))
      · rw[if_neg hRa,if_neg hSa] at he
        exact hmono _ _ (hrs.mpr he)

def Components (n : Int) (roads : List Road) (selected reps : List Int) : Prop :=
  reps.Nodup ∧ (∀ r,r ∈ reps → 1 ≤ r ∧ r ≤ n) ∧
  (∀ x,1 ≤ x ∧ x ≤ n → ∃ r,r ∈ reps ∧ RoadConnected roads selected x r) ∧
  ∀ r s,r ∈ reps → s ∈ reps → RoadConnected roads selected r s → r=s

theorem erase_mem (L : List Int) (hn : L.Nodup) (a x : Int) : x ∈ L.erase a ↔ x ∈ L ∧ x ≠ a := by
  rw[hn.erase_eq_filter]
  simp only[List.mem_filter,bne_iff_ne]

theorem erase_length (L : List Int) (a : Int) (ha : a ∈ L) : Zlength (L.erase a)=Zlength L-1 := by
  have hl:=List.length_erase_of_mem ha
  have hp:=List.length_pos_of_mem ha
  simp only[Zlength,Int.ofNat_eq_coe]
  omega

theorem components_merge (n : Int) (roads : List Road) (selected reps : List Int) (q : Int)
    (hq : 0 ≤ q ∧ q < Zlength roads)
    (hu : 1 ≤ RoadU (Znth q roads ((0,0),0)) ∧ RoadU (Znth q roads ((0,0),0)) ≤ n)
    (hv : 1 ≤ RoadV (Znth q roads ((0,0),0)) ∧ RoadV (Znth q roads ((0,0),0)) ≤ n)
    (hc : Components n roads selected reps) :
    ∃ reps',Components n roads (q::selected) reps' ∧
      (Zlength reps-1 ≤ Zlength reps' ∧ Zlength reps' ≤ Zlength reps) ∧
      (¬EdgeEndpointsConnected roads selected q → Zlength reps'=Zlength reps-1) := by
  let u:=RoadU (Znth q roads ((0,0),0))
  let v:=RoadV (Znth q roads ((0,0),0))
  have hm : ∀ x y,RoadConnected roads selected x y → RoadConnected roads (q::selected) x y :=
    fun x y h=>connected_mono roads selected (q::selected) x y (fun j hj=>List.mem_cons.mpr (Or.inr hj)) h
  have he : RoadConnected roads (q::selected) u v := selected_connected roads (q::selected) q (List.mem_cons.mpr (Or.inl rfl)) hq
  by_cases huv : RoadConnected roads selected u v
  · refine ⟨reps,⟨hc.1,hc.2.1,?_,?_⟩,⟨by omega,le_refl _⟩,fun h=>False.elim (h huv)⟩
    · intro x hx
      obtain ⟨r,hr,hxr⟩:=hc.2.2.1 x hx
      exact ⟨r,hr,hm x r hxr⟩
    · intro r s hr hs hconn
      apply hc.2.2.2 r s hr hs
      rcases connected_cons_cases roads selected q r s hconn with hrs|⟨hru,hvs⟩|⟨hrv,hus⟩
      · exact hrs
      · exact connected_trans roads selected r u s hru (connected_trans roads selected u v s huv hvs)
      · exact connected_trans roads selected r v s hrv (connected_trans roads selected v u s (connected_sym roads selected u v huv) hus)
  · obtain ⟨a,ha,hua⟩:=hc.2.2.1 u hu
    obtain ⟨b,hb,hvb⟩:=hc.2.2.1 v hv
    have hab : a ≠ b := by
      intro hab;subst b
      exact huv (connected_trans roads selected u a v hua (connected_sym roads selected v a hvb))
    have hl:=erase_length reps a ha
    refine ⟨reps.erase a,⟨hc.1.erase a,?_,?_,?_⟩,⟨by omega,by omega⟩,fun _=>hl⟩
    · intro r hr;exact hc.2.1 r ((erase_mem reps hc.1 a r).mp hr).1
    · intro x hx
      obtain ⟨r,hr,hxr⟩:=hc.2.2.1 x hx
      by_cases hra : r=a
      · subst r
        refine ⟨b,(erase_mem reps hc.1 a b).mpr ⟨hb,Ne.symm hab⟩,?_⟩
        exact connected_trans roads (q::selected) x a b (hm x a hxr)
          (connected_trans roads (q::selected) a u b (hm a u (connected_sym roads selected u a hua))
            (connected_trans roads (q::selected) u v b he (hm v b hvb)))
      · exact ⟨r,(erase_mem reps hc.1 a r).mpr ⟨hr,hra⟩,hm x r hxr⟩
    · intro r s hr hs hconn
      have hr':=(erase_mem reps hc.1 a r).mp hr
      have hs':=(erase_mem reps hc.1 a s).mp hs
      rcases connected_cons_cases roads selected q r s hconn with hrs|⟨hru,hvs⟩|⟨hrv,hus⟩
      · exact hc.2.2.2 r s hr'.1 hs'.1 hrs
      · exact False.elim (hr'.2 (hc.2.2.2 r a hr'.1 ha (connected_trans roads selected r u a hru hua)))
      · exact False.elim (hs'.2 (hc.2.2.2 s a hs'.1 ha
          (connected_trans roads selected s u a (connected_sym roads selected u s hus) hua)))

theorem components_le (n : Int) (roads : List Road) (s1 s2 r1 r2 : List Int)
    (h1 : Components n roads s1 r1) (h2 : Components n roads s2 r2)
    (hsub : ∀ x y,RoadConnected roads s2 x y → RoadConnected roads s1 x y) : Zlength r1 ≤ Zlength r2 := by
  let f : Int → Int := fun x=>if h : 1 ≤ x ∧ x ≤ n then Classical.choose (h2.2.2.1 x h) else 0
  have hf : ∀ x,x ∈ r1 → f x ∈ r2 ∧ RoadConnected roads s2 x (f x) := by
    intro x hx
    have hb:=h1.2.1 x hx
    dsimp[f]
    rw[dif_pos hb]
    exact Classical.choose_spec (h2.2.2.1 x hb)
  have hn : (r1.map f).Nodup := by
    apply (List.nodup_map_iff_inj_on h1.1).mpr
    intro x hx y hy he
    apply h1.2.2.2 x y hx hy
    apply hsub
    exact connected_trans roads s2 x (f x) y (hf x hx).2
      (he ▸ connected_sym roads s2 y (f y) (hf y hy).2)
  have hsubset : r1.map f ⊆ r2 := by
    intro y hy
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hy
    exact (hf x hx).1
  have hl:=(List.subperm_of_subset hn hsubset).length_le
  simp only[List.length_map] at hl
  simp only[Zlength,Int.ofNat_eq_coe]
  omega

theorem road_fields (n k : Int) (roads : List Road) (hp : Pre n k roads) (i : Int)
    (hi : 0 ≤ i ∧ i < Zlength roads) :
    (1 ≤ RoadU (Znth i roads ((0,0),0)) ∧ RoadU (Znth i roads ((0,0),0)) ≤ n) ∧
    (1 ≤ RoadV (Znth i roads ((0,0),0)) ∧ RoadV (Znth i roads ((0,0),0)) ≤ n) ∧
    RoadU (Znth i roads ((0,0),0)) ≠ RoadV (Znth i roads ((0,0),0)) ∧
    (1 ≤ RoadW (Znth i roads ((0,0),0)) ∧ RoadW (Znth i roads ((0,0),0)) ≤ 1000000000) :=
  List.forall_iff_forall_mem.mp hp.2.2.2.1 _ (Znth_In_Zlength roads ((0,0),0) i hi)

theorem components_extend (n k : Int) (roads : List Road) (more selected reps : List Int)
    (hp : Pre n k roads) (hb : ∀ q,q ∈ more → 0 ≤ q ∧ q < Zlength roads)
    (hc : Components n roads selected reps) :
    ∃ reps',Components n roads (more++selected) reps' ∧
      (Zlength reps-Zlength more ≤ Zlength reps' ∧ Zlength reps' ≤ Zlength reps) := by
  induction more with
  | nil => exact ⟨reps,hc,by rw[Zlength_nil,Int.sub_zero];exact ⟨le_refl _,le_refl _⟩⟩
  | cons q more ih =>
    obtain ⟨rs,hs,hl⟩:=ih (fun j hj=>hb j (List.mem_cons.mpr (Or.inr hj)))
    have hq:=hb q (List.mem_cons.mpr (Or.inl rfl))
    have hfields:=road_fields n k roads hp q hq
    obtain ⟨rt,ht,hlt,_⟩:=components_merge n roads (more++selected) rs q hq hfields.1 hfields.2.1 hs
    exact ⟨rt,ht,by rw[Zlength_cons];omega⟩

theorem empty_connected (roads : List Road) (x y : Int) (h : RoadConnected roads [] x y) : x=y := by
  rcases clos_refl_trans_cases Int _ h with he|⟨z,⟨q,hq,_⟩,ht⟩
  · exact he
  · cases hq

theorem range_length (lo hi : Int) (h : lo ≤ hi) : Zlength (Zrange lo hi)=hi-lo := by
  have hh : ∀ n start,(Zrange_aux start n).length=n := by
    intro n
    induction n with
    | zero => intro start;rfl
    | succ n ih => intro start;simp only[Zrange_aux,List.length_cons,ih]
  simp only[Zlength,Zrange,hh,Int.ofNat_eq_coe,Int.toNat_of_nonneg (by omega : 0 ≤ hi-lo)]

theorem components_exist (n k : Int) (roads : List Road) (selected : List Int)
    (hp : Pre n k roads) (hb : ∀ q,q ∈ selected → 0 ≤ q ∧ q < Zlength roads) :
    ∃ reps,Components n roads selected reps ∧ n-Zlength selected ≤ Zlength reps ∧ Zlength reps ≤ n := by
  have hc : Components n roads [] (Zrange 1 (n+1)) := by
    refine ⟨NoDup_Zrange 1 (n+1),?_,?_,?_⟩
    · intro r hr;have h:=(In_Zrange 1 (n+1) r).mpr hr;omega
    · intro x hx;exact ⟨x,(In_Zrange 1 (n+1) x).mp ⟨hx.1,by omega⟩,connected_refl roads [] x⟩
    · intro r s hr hs hconn;exact empty_connected roads r s hconn
  obtain ⟨reps,hr,hl⟩:=components_extend n k roads selected [] (Zrange 1 (n+1)) hp hb hc
  rw[List.append_nil] at hr
  rw[range_length 1 (n+1) (by have :=hp.1.1;omega)] at hl
  exact ⟨reps,hr,by omega,by omega⟩

theorem fold_map_sum {α : Type} (L : List α) (f : α → Int) :
    L.foldr (fun x acc=>f x+acc) 0=(L.map f).sum := by
  induction L with
  | nil => rfl
  | cons x L ih => simp only[List.foldr_cons,List.map_cons,List.sum_cons,ih]

theorem selected_sum (roads : List Road) (selected : List Int) (f : Int → Int)
    (hn : selected.Nodup) (hb : ∀ q,q ∈ selected → 0 ≤ q ∧ q < Zlength roads) :
    SumLib.sum (fun q : Int=>(0 ≤ q ∧ q < Zlength roads) ∧ q ∈ selected) f=(selected.map f).sum := by
  unfold SumLib.sum
  rw[fold_map_sum]
  apply List.Perm.sum_eq
  apply List.Perm.map
  apply (List.perm_ext_iff_of_nodup enum_nodup hn).mpr
  intro q
  rw[←enum_ok q]
  exact ⟨And.right,fun h=>⟨hb q h,h⟩⟩

theorem selected_excess_cons (k : Int) (roads : List Road) (selected : List Int) (q excess : Int)
    (hn : selected.Nodup) (hb : ∀ j,j ∈ selected → 0 ≤ j ∧ j < Zlength roads)
    (hq : 0 ≤ q ∧ q < Zlength roads) (hfresh : q ∉ selected)
    (he : SelectedExcess k roads selected excess) :
    SelectedExcess k roads (q::selected) (excess+max 0 (RoadW (Znth q roads ((0,0),0))-k)) := by
  unfold SelectedExcess at he ⊢
  rw[selected_sum roads selected _ hn hb] at he
  rw[selected_sum roads (q::selected) _ (List.nodup_cons.mpr ⟨hfresh,hn⟩) (by
    intro j hj;rcases List.mem_cons.mp hj with h|h
    · subst j;exact hq
    · exact hb j h),List.map_cons,List.sum_cons,he,Int.add_comm]

theorem list_sum_bounds {α : Type} (L : List α) (f : α → Int) (b : Int)
    (h : ∀ x,x ∈ L → 0 ≤ f x ∧ f x ≤ b) : 0 ≤ (L.map f).sum ∧ (L.map f).sum ≤ Zlength L*b := by
  induction L with
  | nil => simp only[List.map_nil,List.sum_nil,Zlength_nil,Int.zero_mul];omega
  | cons x L ih =>
    have hx:=h x (List.mem_cons.mpr (Or.inl rfl))
    have ht:=ih (fun y hy=>h y (List.mem_cons.mpr (Or.inr hy)))
    rw[List.map_cons,List.sum_cons,Zlength_cons]
    constructor <;> nlinarith only[hx.1,hx.2,ht.1,ht.2]

theorem excess_bounds (n k : Int) (roads : List Road) (selected : List Int) (excess : Int)
    (hp : Pre n k roads) (hn : selected.Nodup) (hb : ∀ q,q ∈ selected → 0 ≤ q ∧ q < Zlength roads)
    (he : SelectedExcess k roads selected excess) : 0 ≤ excess ∧ excess ≤ Zlength selected*1000000000 := by
  unfold SelectedExcess at he
  rw[selected_sum roads selected _ hn hb] at he
  rw[he]
  apply list_sum_bounds
  intro q hq
  have hfields:=road_fields n k roads hp q (hb q hq)
  refine ⟨le_max_left _ _,max_le (by omega) ?_⟩
  have hk:=hp.2.1.1
  omega

theorem tree_enumeration (n : Int) (roads : List Road) (tree : Int → Prop) (ht : RoadTree n roads tree) :
    ∃ edges,edges.Nodup ∧ (∀ q,q ∈ edges ↔ tree q) ∧ Zlength edges=n-1 ∧
      (∀ v,1 ≤ v ∧ v ≤ n → RoadConnected roads edges 1 v) := by
  let E:=SumLib.enum (P:=fun q : Int=>(0 ≤ q ∧ q < Zlength roads) ∧ tree q)
  have hE : ∀ q,q ∈ E ↔ tree q := by
    intro q
    rw[←enum_ok q]
    exact ⟨And.right,fun h=>⟨ht.1 q h,h⟩⟩
  refine ⟨E,enum_nodup,hE,?_,?_⟩
  · have hc:=ht.2.1
    unfold SumLib.sum at hc
    rw[fold_map_sum,List.map_const',List.sum_replicate,nsmul_eq_mul,Int.mul_one] at hc
    exact hc
  · have hmap : ∀ x y,clos_refl_trans (SelectedRoadStep roads tree) x y → RoadConnected roads E x y := by
      intro x y h
      induction h using clos_refl_trans_induction_1n with
      | hrefl x => exact connected_refl roads E x
      | hstep x z y hs hh ih =>
        obtain ⟨q,hq,hb,he⟩:=hs
        exact clos_refl_trans_cons ⟨q,(hE q).mpr hq,hb,he⟩ ih
    intro v hv
    exact hmap 1 v (ht.2.2 v hv)

theorem connected_components_length (n : Int) (roads : List Road) (selected reps : List Int)
    (hn : 1 ≤ n) (hc : Components n roads selected reps)
    (hconn : ∀ x,1 ≤ x ∧ x ≤ n → RoadConnected roads selected 1 x) : Zlength reps=1 := by
  obtain ⟨r,hr,h1r⟩:=hc.2.2.1 1 ⟨by omega,hn⟩
  have hsub : reps ⊆ [r] := by
    intro s hs
    apply List.mem_singleton.mpr
    exact hc.2.2.2 s r hs hr (connected_trans roads selected s 1 r
      (connected_sym roads selected 1 s (hconn s (hc.2.1 s hs))) h1r)
  have hl:=(List.subperm_of_subset hc.1 hsub).length_le
  have hp:=List.length_pos_of_mem hr
  simp only[List.length_singleton] at hl
  simp only[Zlength,Int.ofNat_eq_coe]
  omega

theorem connected_edges_sim (roads : List Road) (source into : List Int)
    (hs : ∀ q,q ∈ source → EdgeEndpointsConnected roads into q) (x y : Int)
    (h : RoadConnected roads source x y) : RoadConnected roads into x y := by
  induction h using clos_refl_trans_induction_1n with
  | hrefl x => exact connected_refl roads into x
  | hstep x z y hstep htail ih =>
    obtain ⟨q,hq,hb,he⟩:=hstep
    have hc:=hs q hq
    apply connected_trans roads into x z y ?_ ih
    rcases he with ⟨hx,hz⟩|⟨hz,hx⟩
    · subst x;subst z;exact hc
    · subst x;subst z;exact connected_sym roads into _ _ hc

theorem subset_completion (selected tree : List Int) (hs : selected.Nodup) (ht : tree.Nodup)
    (hsub : selected ⊆ tree) : ∃ rest,tree.Perm (rest++selected) := by
  induction selected generalizing tree with
  | nil => exact ⟨tree,by rw[List.append_nil]⟩
  | cons q selected ih =>
    have hs':=List.nodup_cons.mp hs
    have hq:=hsub (List.mem_cons.mpr (Or.inl rfl))
    have hi : selected ⊆ tree.erase q := by
      intro x hx
      apply (erase_mem tree ht q x).mpr
      exact ⟨hsub (List.mem_cons.mpr (Or.inr hx)),fun he=>hs'.1 (he ▸ hx)⟩
    obtain ⟨rest,hperm⟩:=ih (tree.erase q) hs'.2 (ht.erase q) hi
    refine ⟨rest,(List.perm_cons_erase hq).trans ?_⟩
    exact (List.Perm.cons q hperm).trans (List.perm_middle.symm)

theorem forest_component_count (n k : Int) (roads : List Road) (selected reps : List Int)
    (hp : Pre n k roads) (hf : ExtendableRoadForest n roads selected) (hc : Components n roads selected reps) :
    Zlength reps=n-Zlength selected := by
  obtain ⟨r0,h0,hl0,_⟩:=components_exist n k roads selected hp hf.2.1
  have hl:=components_le n roads selected selected r0 reps h0 hc (fun _ _ h=>h)
  obtain ⟨tree,ht,hsub⟩:=hf.2.2
  obtain ⟨edges,hen,hem,hel,hec⟩:=tree_enumeration n roads tree ht
  obtain ⟨rest,hperm⟩:=subset_completion selected edges hf.1 hen (fun q hq=>(hem q).mpr (hsub q hq))
  have hrb : ∀ q,q ∈ rest → 0 ≤ q ∧ q < Zlength roads := by
    intro q hq
    apply ht.1 q
    apply (hem q).mp
    exact hperm.mem_iff.mpr (List.mem_append.mpr (Or.inl hq))
  obtain ⟨rt,hct,hlt⟩:=components_extend n k roads rest selected reps hp hrb hc
  have hcn : ∀ v,1 ≤ v ∧ v ≤ n → RoadConnected roads (rest++selected) 1 v := by
    intro v hv
    exact connected_mono roads edges (rest++selected) 1 v (fun q hq=>hperm.mem_iff.mp hq) (hec v hv)
  have hone:=connected_components_length n roads (rest++selected) rt (by have :=hp.1.1;omega) hct hcn
  have hlen : Zlength edges=Zlength rest+Zlength selected := by
    have h:=congrArg Int.ofNat hperm.length_eq
    change Zlength edges=Zlength (rest++selected) at h
    rw[Zlength_app] at h
    exact h
  omega

theorem forest_rank (n k : Int) (roads : List Road) (selected other : List Int)
    (hp : Pre n k roads) (hs : ExtendableRoadForest n roads selected) (ho : ExtendableRoadForest n roads other)
    (hi : ∀ q,q ∈ other → EdgeEndpointsConnected roads selected q) : Zlength other ≤ Zlength selected := by
  obtain ⟨rs,hcs,_⟩:=components_exist n k roads selected hp hs.2.1
  obtain ⟨ro,hco,_⟩:=components_exist n k roads other hp ho.2.1
  have hsl:=forest_component_count n k roads selected rs hp hs hcs
  have hol:=forest_component_count n k roads other ro hp ho hco
  have hle:=components_le n roads selected other rs ro hcs hco (connected_edges_sim roads other selected hi)
  omega

theorem components_complete (n k : Int) (roads : List Road) (todo selected reps : List Int)
    (hp : Pre n k roads) (ht : ∀ q,q ∈ todo → 0 ≤ q ∧ q < Zlength roads)
    (hsn : selected.Nodup) (hsb : ∀ q,q ∈ selected → 0 ≤ q ∧ q < Zlength roads)
    (hc : Components n roads selected reps) (hcount : Zlength selected+Zlength reps=n) :
    ∃ final final_reps,final.Nodup ∧ (∀ q,q ∈ final → 0 ≤ q ∧ q < Zlength roads) ∧
      (selected ⊆ final) ∧ Components n roads final final_reps ∧ Zlength final+Zlength final_reps=n ∧
      (∀ q,q ∈ todo → EdgeEndpointsConnected roads final q) ∧ final ⊆ todo++selected := by
  induction todo with
  | nil => exact ⟨selected,reps,hsn,hsb,fun _ h=>h,hc,hcount,(fun _ h=>False.elim (List.not_mem_nil h)),fun _ h=>h⟩
  | cons q todo ih =>
    obtain ⟨current,rc,hcn,hcv,hci,hrc,hcl,hcover,hsub⟩:=ih (fun j hj=>ht j (List.mem_cons.mpr (Or.inr hj)))
    by_cases hconn : EdgeEndpointsConnected roads current q
    · refine ⟨current,rc,hcn,hcv,hci,hrc,hcl,?_,fun j hj=>List.mem_cons.mpr (Or.inr (hsub hj))⟩
      intro j hj
      rcases List.mem_cons.mp hj with he|he
      · subst j;exact hconn
      · exact hcover j he
    · have hq:=ht q (List.mem_cons.mpr (Or.inl rfl))
      have hfresh:=disconnected_fresh roads current q hq hconn
      have hfields:=road_fields n k roads hp q hq
      obtain ⟨rn,hrn,_,hdrop⟩:=components_merge n roads current rc q hq hfields.1 hfields.2.1 hrc
      have hd:=hdrop hconn
      refine ⟨q::current,rn,List.nodup_cons.mpr ⟨hfresh,hcn⟩,?_,?_,hrn,?_,?_,?_⟩
      · intro j hj
        rcases List.mem_cons.mp hj with he|he
        · subst j;exact hq
        · exact hcv j he
      · intro j hj;exact List.mem_cons.mpr (Or.inr (hci hj))
      · rw[Zlength_cons];omega
      · intro j hj
        rcases List.mem_cons.mp hj with he|he
        · subst j;exact selected_connected roads (q::current) q (List.mem_cons.mpr (Or.inl rfl)) hq
        · exact connected_mono roads current (q::current) _ _
            (fun j hj=>List.mem_cons.mpr (Or.inr hj)) (hcover j he)
      · intro j hj
        rcases List.mem_cons.mp hj with he|he
        · exact List.mem_cons.mpr (Or.inl he)
        · exact List.mem_cons.mpr (Or.inr (hsub he))

theorem counted_forest (n k : Int) (roads : List Road) (selected reps : List Int)
    (hp : Pre n k roads) (hsn : selected.Nodup) (hsb : ∀ q,q ∈ selected → 0 ≤ q ∧ q < Zlength roads)
    (hc : Components n roads selected reps) (hcount : Zlength selected+Zlength reps=n) :
    ExtendableRoadForest n roads selected := by
  obtain ⟨tree,ht⟩:=hp.2.2.2.2
  obtain ⟨edges,hen,hem,hel,hec⟩:=tree_enumeration n roads tree ht
  have heb : ∀ q,q ∈ edges → 0 ≤ q ∧ q < Zlength roads := fun q hq=>ht.1 q ((hem q).mp hq)
  obtain ⟨final,rf,hfn,hfv,hfi,hrf,hfl,hcover,_⟩:=components_complete n k roads edges selected reps hp heb hsn hsb hc hcount
  have hconn : ∀ v,1 ≤ v ∧ v ≤ n → RoadConnected roads final 1 v :=
    fun v hv=>connected_edges_sim roads edges final hcover 1 v (hec v hv)
  have hrlen:=connected_components_length n roads final rf (by have :=hp.1.1;omega) hrf hconn
  refine ⟨hsn,hsb,ChosenRoad final,⟨hfv,?_,hconn⟩,fun i hi=>hfi hi⟩
  unfold ChosenRoad
  rw[selected_sum roads final _ hfn hfv,List.map_const',List.sum_replicate,nsmul_eq_mul,Int.mul_one]
  change (final.length:Int)=n-1
  simp only[Zlength,Int.ofNat_eq_coe] at hfl hrlen
  omega

theorem forest_add (n k : Int) (roads : List Road) (selected : List Int) (q : Int)
    (hp : Pre n k roads) (hf : ExtendableRoadForest n roads selected)
    (hq : 0 ≤ q ∧ q < Zlength roads) (hdis : ¬EdgeEndpointsConnected roads selected q) :
    ExtendableRoadForest n roads (q::selected) := by
  obtain ⟨reps,hc,_⟩:=components_exist n k roads selected hp hf.2.1
  have hcount:=forest_component_count n k roads selected reps hp hf hc
  have hfields:=road_fields n k roads hp q hq
  obtain ⟨rn,hrn,_,hdrop⟩:=components_merge n roads selected reps q hq hfields.1 hfields.2.1 hc
  have hd:=hdrop hdis
  refine counted_forest n k roads (q::selected) rn hp
    (List.nodup_cons.mpr ⟨disconnected_fresh roads selected q hq hdis,hf.1⟩) ?_ hrn ?_
  · intro j hj
    rcases List.mem_cons.mp hj with he|he
    · subst j;exact hq
    · exact hf.2.1 j he
  · rw[Zlength_cons];omega

theorem member_index (xs : List Int) (x : Int) (hx : x ∈ xs) :
    ∃ i,(0 ≤ i ∧ i < Zlength xs) ∧ Znth i xs 0=x := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with he|hy
    · subst x;exact ⟨0,⟨by omega,by rw[Zlength_cons];have :=Zlength_nonneg ys;omega⟩,Znth0_cons 0 y ys⟩
    · obtain ⟨i,hi,hv⟩:=ih hy
      refine ⟨i+1,⟨by omega,by rw[Zlength_cons];omega⟩,?_⟩
      rw[Znth_cons 0 (i+1) y ys (by omega),Int.add_sub_cancel];exact hv

theorem order_index (roads sorted : List Road) (raw order : List Int) (q : Int)
    (hs : RoadSortResult roads sorted raw order) (hq : 0 ≤ q ∧ q < Zlength roads) :
    ∃ j,(0 ≤ j ∧ j < Zlength sorted) ∧ Znth j order 0=q := by
  have hm : q ∈ order := by
    apply hs.2.2.1.mem_iff.mpr
    apply List.mem_map.mpr
    refine ⟨q.toNat,List.mem_range.mpr (by omega),?_⟩
    simp only[Int.ofNat_eq_coe,Int.toNat_of_nonneg hq.1]
  obtain ⟨j,hj,he⟩:=member_index order q hm
  exact ⟨j,⟨hj.1,by rw[hs.1];rw[hs.2.1] at hj;exact hj.2⟩,he⟩

theorem sorted_index_valid (roads sorted : List Road) (raw order : List Int) (i : Int)
    (hs : RoadSortResult roads sorted raw order) (hi : 0 ≤ i ∧ i < Zlength sorted) :
    0 ≤ Znth i order 0 ∧ Znth i order 0 < Zlength roads := by
  have hm:=Znth_In_Zlength order 0 i ⟨hi.1,by rw[hs.2.1];rw[hs.1] at hi;exact hi.2⟩
  obtain ⟨j,hj,he⟩:=List.mem_map.mp (hs.2.2.1.mem_iff.mp hm)
  have hj':=List.mem_range.mp hj
  have hl:=Zlength_nonneg roads
  simp only[Int.ofNat_eq_coe] at he
  omega

theorem next_cheapest (n k : Int) (roads sorted : List Road) (order : List Int) (i : Int)
    (selected : List Int) (used excess t : Int)
    (hs : KruskalPrefixState n k roads sorted order i selected used excess)
    (hi : 0 ≤ i ∧ i < Zlength sorted) (ht : 0 ≤ t ∧ t < Zlength roads)
    (hd : ¬EdgeEndpointsConnected roads selected t) :
    RoadW (Znth i sorted ((0,0),0)) ≤ RoadW (Znth t roads ((0,0),0)) := by
  obtain ⟨raw,hsort⟩:=hs.1
  obtain ⟨j,hj,hidx⟩:=order_index roads sorted raw order t hsort ht
  have hij : i ≤ j := by
    by_contra hn
    rcases hs.2.2.1 j ⟨hj.1,by omega⟩ with hm|hc
    · rw[hidx] at hm;exact hd (selected_connected roads selected t hm ht)
    · rw[hidx] at hc;exact hd hc
  have hmono : mono_nondec (sorted.map RoadW) := (mono_nondec_iff_increasing _).mpr hsort.2.2.2.2.1
  have hw:=hmono i j hi.1 hij (by simpa only[Zlength,List.length_map] using hj.2)
  change ListLib.Znth i (sorted.map RoadW) 0 ≤ ListLib.Znth j (sorted.map RoadW) 0 at hw
  rw[ListLib.Znth_map RoadW sorted i ((0,0),0) 0 hi,ListLib.Znth_map RoadW sorted j ((0,0),0) 0 hj] at hw
  change RoadW (Znth i sorted ((0,0),0)) ≤ RoadW (Znth j sorted ((0,0),0)) at hw
  rw[hsort.2.2.2.1 j hj,hidx] at hw
  exact hw

theorem forest_remove (n : Int) (roads : List Road) (xs : List Int) (q : Int)
    (hf : ExtendableRoadForest n roads xs) : ExtendableRoadForest n roads (xs.erase q) := by
  obtain ⟨hn,hb,tree,ht,hsub⟩:=hf
  exact ⟨hn.erase q,fun j hj=>hb j (List.mem_of_mem_erase hj),tree,ht,fun j hj=>hsub j (List.mem_of_mem_erase hj)⟩

theorem kruskal_add (n k : Int) (roads sorted : List Road) (order : List Int) (i : Int)
    (selected : List Int) (used excess : Int) (hp : Pre n k roads)
    (hs : KruskalPrefixState n k roads sorted order i selected used excess)
    (hi : 0 ≤ i ∧ i < Zlength sorted) (hd : ¬EdgeEndpointsConnected roads selected (Znth i order 0)) :
    KruskalPrefixState n k roads sorted order (i+1) (Znth i order 0::selected) (used+1)
      (excess+max 0 (RoadW (Znth i sorted ((0,0),0))-k)) := by
  obtain ⟨raw,hsort⟩:=hs.1
  have hf:=hs.2.2.2.1
  have hq:=sorted_index_valid roads sorted raw order i hsort hi
  have hfresh:=disconnected_fresh roads selected (Znth i order 0) hq hd
  have hnew:=forest_add n k roads selected (Znth i order 0) hp hf hq hd
  have hweight : RoadW (Znth (Znth i order 0) roads ((0,0),0))=RoadW (Znth i sorted ((0,0),0)) :=
    congrArg RoadW (hsort.2.2.2.1 i hi).symm
  have hsum:=selected_excess_cons k roads selected (Znth i order 0) excess hf.1 hf.2.1 hq hfresh hs.2.2.2.2.2.1
  rw[hweight] at hsum
  refine ⟨hs.1,?_,?_,hnew,?_,hsum,?_⟩
  · intro q hmem
    rcases List.mem_cons.mp hmem with he|he
    · subst q;exact ⟨i,⟨hi.1,by omega⟩,rfl⟩
    · obtain ⟨j,hj,heq⟩:=hs.2.1 q he;exact ⟨j,⟨hj.1,by omega⟩,heq⟩
  · intro j hj
    by_cases he : j=i
    · subst j;exact Or.inl (List.mem_cons.mpr (Or.inl rfl))
    · rcases hs.2.2.1 j ⟨hj.1,by omega⟩ with hm|hc
      · exact Or.inl (List.mem_cons.mpr (Or.inr hm))
      · exact Or.inr (connected_mono roads selected (Znth i order 0::selected) _ _
          (fun q hq=>List.mem_cons.mpr (Or.inr hq)) hc)
  · rw[Zlength_cons,hs.2.2.2.2.1]
  · intro other other_excess hof hol hos
    have hex : ∃ t,t ∈ other ∧ ¬EdgeEndpointsConnected roads selected t := by
      by_contra hnot
      have hall : ∀ t,t ∈ other → EdgeEndpointsConnected roads selected t := by
        intro t ht;by_contra hd;exact hnot ⟨t,ht,hd⟩
      have hr:=forest_rank n k roads selected other hp hf hof hall
      have hslen:=hs.2.2.2.2.1
      omega
    obtain ⟨t,ht,htbad⟩:=hex
    let cost:=max 0 (RoadW (Znth t roads ((0,0),0))-k)
    have hrest:=forest_remove n roads other t hof
    have hlen:=erase_length other t ht
    have hrestsum : SelectedExcess k roads (other.erase t) (other_excess-cost) := by
      unfold SelectedExcess at hos ⊢
      rw[selected_sum roads other _ hof.1 hof.2.1] at hos
      rw[selected_sum roads (other.erase t) _ hrest.1 hrest.2.1]
      have he:=List.Perm.sum_eq ((List.perm_cons_erase ht).map (fun q=>max 0 (RoadW (Znth q roads ((0,0),0))-k)))
      simp only[List.map_cons,List.sum_cons] at he
      dsimp[cost]
      omega
    have hbound:=hs.2.2.2.2.2.2 (other.erase t) (other_excess-cost) hrest (by omega) hrestsum
    have hcheap:=next_cheapest n k roads sorted order i selected used excess t hs hi (hof.2.1 t ht) htbad
    have hcost : max 0 (RoadW (Znth i sorted ((0,0),0))-k) ≤ cost := max_le_max (le_refl 0) (by omega)
    omega

theorem selected_card (roads : List Road) (xs : List Int) (hn : xs.Nodup)
    (hb : ∀ q,q ∈ xs → 0 ≤ q ∧ q < Zlength roads) :
    SumLib.sum (fun i : Int=>(0 ≤ i ∧ i < Zlength roads) ∧ ChosenRoad xs i) (fun _=>1)=Zlength xs := by
  change SumLib.sum (fun i : Int=>(0 ≤ i ∧ i < Zlength roads) ∧ i ∈ xs) (fun _=>1)=Zlength xs
  rw[selected_sum roads xs _ hn hb,List.map_const',List.sum_replicate,nsmul_eq_mul,Int.mul_one]
  rfl

theorem selected_full_tree (n k : Int) (roads : List Road) (selected : List Int)
    (hf : ExtendableRoadForest n roads selected) (hl : Zlength selected=n-1) :
    RoadTree n roads (ChosenRoad selected) := by
  obtain ⟨tree,ht,hsub⟩:=hf.2.2
  obtain ⟨edges,hen,hem,hel,hec⟩:=tree_enumeration n roads tree ht
  have hsubset : selected ⊆ edges := fun q hq=>(hem q).mpr (hsub q hq)
  have hperm : selected.Perm edges := by
    apply (List.subperm_of_subset hf.1 hsubset).perm_of_length_le
    simp only[Zlength,Int.ofNat_eq_coe] at hl hel
    omega
  exact ⟨hf.2.1,by rw[selected_card roads selected hf.1 hf.2.1,hl],
    fun v hv=>connected_mono roads edges selected 1 v (fun q hq=>hperm.mem_iff.mpr hq) (hec v hv)⟩

theorem sum_same {P Q : Int → Prop} [Finite P] [Finite Q] (f : Int → Int)
    (he : ∀ i,P i ↔ Q i) : SumLib.sum P f=SumLib.sum Q f := by
  unfold SumLib.sum
  rw[fold_map_sum,fold_map_sum]
  apply List.Perm.sum_eq
  apply List.Perm.map
  exact List.perm_ext_iff_of_nodup enum_nodup enum_nodup |>.mpr (fun i=>by rw[← enum_ok,← enum_ok];exact he i)

theorem minimum_tree_excess (n k : Int) (roads : List Road) (selected : List Int) (excess : Int) (chosen : Int → Prop)
    (hm : MinimumExcessForest n k roads selected (n-1) excess) (ht : RoadTree n roads chosen) :
    excess ≤ SumLib.sum (fun i : Int=>(0 ≤ i ∧ i < Zlength roads) ∧ chosen i)
      (fun i=>max 0 (RoadW (Znth i roads ((0,0),0))-k)) := by
  obtain ⟨edges,hen,hem,hel,hec⟩:=tree_enumeration n roads chosen ht
  apply hm.2.2.2 edges _ ⟨hen,fun q hq=>ht.1 q ((hem q).mp hq),chosen,ht,fun q hq=>(hem q).mp hq⟩ hel
  unfold SelectedExcess
  apply sum_same
  intro i
  exact and_congr_right (fun _=>(hem i).symm)

theorem prefix_complete (n k : Int) (roads sorted : List Road) (order selected : List Int) (used excess : Int)
    (hp : Pre n k roads) (hs : KruskalPrefixState n k roads sorted order (Zlength roads) selected used excess) :
    used=n-1 := by
  obtain ⟨tree,ht⟩:=hp.2.2.2.2
  obtain ⟨edges,hen,hem,hel,hec⟩:=tree_enumeration n roads tree ht
  obtain ⟨raw,hsort⟩:=hs.1
  have hall : ∀ q,q ∈ edges → EdgeEndpointsConnected roads selected q := by
    intro q hq
    have hb:=ht.1 q ((hem q).mp hq)
    obtain ⟨j,hj,he⟩:=order_index roads sorted raw order q hsort hb
    rw[hsort.1] at hj
    rcases hs.2.2.1 j hj with hm|hc
    · rw[he] at hm;exact selected_connected roads selected q hm hb
    · rwa[he] at hc
  obtain ⟨reps,hc,_⟩:=components_exist n k roads selected hp hs.2.2.2.1.2.1
  have hr:=forest_component_count n k roads selected reps hp hs.2.2.2.1 hc
  have hconn : ∀ v,1 ≤ v ∧ v ≤ n → RoadConnected roads selected 1 v :=
    fun v hv=>connected_edges_sim roads edges selected hall 1 v (hec v hv)
  have hone:=connected_components_length n roads selected reps (by have :=hp.1.1;omega) hc hconn
  have hlen:=hs.2.2.2.2.1
  omega

theorem excess_cost_pointwise (w k new : Int) (h : new ≤ k) : max 0 (w-k) ≤ abs (new-w) := by
  apply max_le (abs_nonneg _)
  have :=neg_le_abs (new-w)
  omega

theorem reform_cost_lower_excess (k : Int) (roads : List Road) (chosen : Int → Prop) (weights : Int → Int) (cost : Int)
    (h : ReformCost k roads chosen weights cost) :
    SumLib.sum (fun i : Int=>(0 ≤ i ∧ i < Zlength roads) ∧ chosen i)
      (fun i=>max 0 (RoadW (Znth i roads ((0,0),0))-k)) ≤ cost := by
  rw[h.2.2]
  exact SumLib.sum_le _ _ _ (fun i hi=>excess_cost_pointwise _ _ _ (h.2.1 i hi.2))

theorem cap_cost (w k : Int) : abs (min w k-w)=max 0 (w-k) := by
  by_cases h : w ≤ k
  · rw[min_eq_left h,max_eq_left (by omega),sub_self,abs_zero]
  · rw[min_eq_right (by omega),max_eq_right (by omega),abs_of_nonpos (by omega)];omega

theorem optimum_positive (n k : Int) (roads : List Road) (selected : List Int) (excess : Int)
    (hm : MinimumExcessForest n k roads selected (n-1) excess) (hpos : 0 < excess) : Spec n k roads excess := by
  have ht:=selected_full_tree n k roads selected hm.1 hm.2.1
  have hlarge : ∃ i,i ∈ selected ∧ k < RoadW (Znth i roads ((0,0),0)) := by
    by_contra hn
    have hz : excess=0 := by
      rw[hm.2.2.1]
      calc
        _=SumLib.sum (fun i : Int=>(0 ≤ i ∧ i < Zlength roads) ∧ i ∈ selected) (fun _=>0) := by
          apply SumLib.sum_ext
          intro i hi
          apply max_eq_left
          by_contra hnot
          exact hn ⟨i,hi.2,by omega⟩
        _=0 := SumLib.sum_zero _
    omega
  refine ⟨((ChosenRoad selected,fun i=>min (RoadW (Znth i roads ((0,0),0))) k),excess),⟨⟨ht,?_,?_,?_⟩,?_⟩,rfl⟩
  · obtain ⟨i,hi,hw⟩:=hlarge
    exact ⟨i,hi,min_eq_right (by omega)⟩
  · exact fun _ _=>min_le_right _ _
  · rw[hm.2.2.1]
    exact SumLib.sum_ext _ _ _ (fun i _=>(cap_cost _ _).symm)
  · intro candidate hc
    exact le_trans (minimum_tree_excess n k roads selected excess candidate.1.1 hm hc.1)
      (reform_cost_lower_excess k roads candidate.1.1 candidate.1.2 candidate.2 hc.2)

theorem sum_member_bound {P : Int → Prop} [Finite P] (f : Int → Int) (x : Int)
    (hn : ∀ i,P i → 0 ≤ f i) (hx : P x) : f x ≤ SumLib.sum P f := by
  have hm : x ∈ enum (P:=P) := (enum_ok x).mp hx
  have hnn : ∀ i,i ∈ enum (P:=P) → 0 ≤ f i := fun i hi=>hn i ((enum_ok i).mpr hi)
  unfold SumLib.sum
  rw[fold_map_sum]
  have hnonneg : ∀ xs : List Int,(∀ i,i ∈ xs → 0 ≤ f i) → 0 ≤ (xs.map f).sum := by
    intro xs hs
    induction xs with
    | nil => exact le_refl 0
    | cons i xs ih =>
      have hi:=hs i (List.mem_cons.mpr (Or.inl rfl))
      have ht:=ih (fun j hj=>hs j (List.mem_cons.mpr (Or.inr hj)))
      simp only[List.map_cons,List.sum_cons];omega
  generalize enum (P:=P)=xs at *
  induction xs with
  | nil => cases hm
  | cons i xs ih =>
    have hi:=hnn i (List.mem_cons.mpr (Or.inl rfl))
    have ht : ∀ j,j ∈ xs → 0 ≤ f j := fun j hj=>hnn j (List.mem_cons.mpr (Or.inr hj))
    have hs:=hnonneg xs ht
    simp only[List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp hm with he|he
    · subst i;omega
    · have :=ih he ht;omega

theorem closest_lower_cost (n k : Int) (roads : List Road) (closest : Int) (chosen : Int → Prop) (weights : Int → Int) (cost : Int)
    (hp : Pre n k roads) (hc : ClosestRoadPrefix k roads (Zlength roads) closest)
    (ht : RoadTree n roads chosen) (hr : ReformCost k roads chosen weights cost) : closest ≤ cost := by
  rcases hc with hc|hc
  · have :=hp.1.1;have :=hp.2.2.1;omega
  · obtain ⟨i,⟨hi,hmin⟩,hv⟩:=hc.2
    obtain ⟨edge,he,hweight⟩:=hr.1
    have hbest:=hmin edge (ht.1 edge he)
    rw[hv] at hbest
    have hb:=sum_member_bound (P:=fun i : Int=>(0 ≤ i ∧ i < Zlength roads) ∧ chosen i)
      (fun i=>abs (weights i-RoadW (Znth i roads ((0,0),0)))) edge (fun _ _=>abs_nonneg _) ⟨ht.1 edge he,he⟩
    rw[← hr.2.2] at hb
    dsimp only at hb
    rw[hweight,abs_sub_comm] at hb
    exact le_trans hbest hb


theorem spanning_with_edge (n k : Int) (roads : List Road) (allowed : List Int) (edge : Int)
    (hp : Pre n k roads) (ha : ∀ q,q ∈ allowed → 0 ≤ q ∧ q < Zlength roads)
    (hconn : ∀ v,1 ≤ v ∧ v ≤ n → RoadConnected roads allowed 1 v) (he : edge ∈ allowed) :
    ∃ result,result.Nodup ∧ edge ∈ result ∧ result ⊆ allowed ∧ Zlength result=n-1 ∧ RoadTree n roads (ChosenRoad result) := by
  have hq:=ha edge he
  have hfields:=road_fields n k roads hp edge hq
  have hc : Components n roads [] (Zrange 1 (n+1)) := by
    refine ⟨NoDup_Zrange 1 (n+1),?_,?_,?_⟩
    · intro r hr;have h:=(In_Zrange 1 (n+1) r).mpr hr;omega
    · intro x hx;exact ⟨x,(In_Zrange 1 (n+1) x).mp ⟨hx.1,by omega⟩,connected_refl roads [] x⟩
    · intro r s hr hs h;exact empty_connected roads r s h
  obtain ⟨rs,hrs,_,hdrop⟩:=components_merge n roads [] (Zrange 1 (n+1)) edge hq hfields.1 hfields.2.1 hc
  have hdis : ¬EdgeEndpointsConnected roads [] edge := fun h=>hfields.2.2.1 (empty_connected roads _ _ h)
  have hrl:=hdrop hdis
  rw[range_length 1 (n+1) (by have :=hp.1.1;omega)] at hrl
  have hsb : ∀ q,q ∈ [edge] → 0 ≤ q ∧ q < Zlength roads := by
    intro q h;have heq:=List.mem_singleton.mp h;subst q;exact hq
  obtain ⟨result,rf,hrn,hrb,hri,hrc,hrl,hcover,hsub⟩:=components_complete n k roads allowed [edge] rs hp ha
    (by simp only[List.nodup_singleton]) hsb hrs (by rw[Zlength_cons,Zlength_nil];omega)
  have hconnected : ∀ v,1 ≤ v ∧ v ≤ n → RoadConnected roads result 1 v :=
    fun v hv=>connected_edges_sim roads allowed result hcover 1 v (hconn v hv)
  have hone:=connected_components_length n roads result rf (by have :=hp.1.1;omega) hrc hconnected
  refine ⟨result,hrn,hri (List.mem_singleton.mpr rfl),?_,by omega,hrb,?_,hconnected⟩
  · intro q hq
    rcases List.mem_append.mp (hsub hq) with h|h
    · exact h
    · have hq:=List.mem_singleton.mp h;subst q;exact he
  · rw[selected_card roads result hrn hrb];omega

theorem sum_single {P : Int → Prop} [Finite P] (edge value : Int) (he : P edge) :
    SumLib.sum P (fun i=>if i=edge then value else 0)=value := by
  have hm : edge ∈ enum (P:=P) := (enum_ok edge).mp he
  have hn : (enum (P:=P)).Nodup := enum_nodup
  unfold SumLib.sum
  rw[fold_map_sum]
  have hp:=(List.perm_cons_erase hm).map (fun i=>if i=edge then value else 0)
  rw[List.Perm.sum_eq hp]
  simp only[List.map_cons,List.sum_cons,ite_true]
  have hz : ((enum (P:=P)).erase edge |>.map (fun i=>if i=edge then value else 0)).sum=0 := by
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hx
    rw[if_neg]
    exact (erase_mem _ hn edge i).mp hi |>.2
  rw[hz,Int.add_zero]

theorem optimum_zero (n k : Int) (roads : List Road) (selected : List Int) (closest : Int)
    (hp : Pre n k roads) (hc : ClosestRoadPrefix k roads (Zlength roads) closest)
    (hm : MinimumExcessForest n k roads selected (n-1) 0) : Spec n k roads closest := by
  have ht:=selected_full_tree n k roads selected hm.1 hm.2.1
  have hcheap : ∀ i,i ∈ selected → RoadW (Znth i roads ((0,0),0)) ≤ k := by
    intro i hi
    have hz:=SumLib.sum_nonneg_eq_zero_elim
      (fun j : Int=>(0 ≤ j ∧ j < Zlength roads) ∧ j ∈ selected)
      (fun j=>max 0 (RoadW (Znth j roads ((0,0),0))-k)) (fun _ _=>le_max_left _ _) hm.2.2.1.symm i ⟨hm.1.2.1 i hi,hi⟩
    dsimp only at hz
    have :=le_max_right 0 (RoadW (Znth i roads ((0,0),0))-k)
    omega
  have hpositive : 0 < Zlength roads := by have :=hp.1.1;have :=hp.2.2.1;omega
  have hclose:=hc
  rcases hc with hc|hc
  · omega
  · obtain ⟨edge,⟨heb,hbest⟩,hvalue⟩:=hc.2
    have hab : ∀ q,q ∈ edge::selected → 0 ≤ q ∧ q < Zlength roads := by
      intro q hq;rcases List.mem_cons.mp hq with he|he
      · subst q;exact heb
      · exact hm.1.2.1 q he
    have hconn : ∀ v,1 ≤ v ∧ v ≤ n → RoadConnected roads (edge::selected) 1 v :=
      fun v hv=>connected_mono roads selected (edge::selected) 1 v (fun q hq=>List.mem_cons.mpr (Or.inr hq)) (ht.2.2 v hv)
    obtain ⟨result,hrn,her,hsub,hrl,hrt⟩:=spanning_with_edge n k roads (edge::selected) edge hp hab hconn (List.mem_cons.mpr (Or.inl rfl))
    let weights : Int → Int := fun i=>if i=edge then k else RoadW (Znth i roads ((0,0),0))
    have hrc : ReformCost k roads (ChosenRoad result) weights closest := by
      refine ⟨⟨edge,her,by simp only[weights,ite_true]⟩,?_,?_⟩
      · intro i hi
        dsimp[weights]
        split_ifs with he
        · exact le_refl k
        · rcases List.mem_cons.mp (hsub hi) with hi|hi
          · exact False.elim (he hi)
          · exact hcheap i hi
      · calc
          closest=SumLib.sum (fun i : Int=>(0 ≤ i ∧ i < Zlength roads) ∧ ChosenRoad result i)
            (fun i=>if i=edge then closest else 0) := (sum_single edge closest ⟨hrt.1 edge her,her⟩).symm
          _=_ := by
            apply SumLib.sum_ext
            intro i hi
            dsimp[weights]
            split_ifs with he
            · subst i;exact hvalue.symm.trans (abs_sub_comm _ _)
            · simp only[sub_self,abs_zero]
    refine ⟨((ChosenRoad result,weights),closest),⟨⟨hrt,hrc⟩,?_⟩,rfl⟩
    intro candidate hcandidate
    exact closest_lower_cost n k roads closest candidate.1.1 candidate.1.2 candidate.2 hp hclose hcandidate.1 hcandidate.2

theorem reform_optimum (n k : Int) (roads : List Road) (selected : List Int) (excess closest : Int)
    (hp : Pre n k roads) (hc : ClosestRoadPrefix k roads (Zlength roads) closest)
    (hm : MinimumExcessForest n k roads selected (n-1) excess) (he : 0 ≤ excess) :
    (excess ≠ 0 → Spec n k roads excess) ∧ (excess=0 → Spec n k roads closest) := by
  constructor
  · intro hn;exact optimum_positive n k roads selected excess hm (by omega)
  · intro hz;subst excess;exact optimum_zero n k roads selected closest hp hc hm


theorem parent_next (p : List Int) (x r : Int) (hr : ParentRoot p x r) (hne : x ≠ r) :
    ParentRoot p (Znth x p 0) r := by
  rcases clos_refl_trans_cases Int (ParentStep p) hr.2.2.1 with he|⟨y,hs,ht⟩
  · exact False.elim (hne he)
  · rw[hs.2.2] at ht
    have hb : 0 ≤ Znth x p 0 ∧ Znth x p 0 < Zlength p := by
      rcases clos_refl_trans_cases Int (ParentStep p) ht with he|⟨z,hz,_⟩
      · rw[he];exact hr.2.1
      · exact hz.1
    exact ⟨hb,hr.2.1,ht,hr.2.2.2⟩

theorem parent_edge_root (p : List Int) (x r : Int) (hr : ParentRoot p x r) : ParentRoot p (Znth x p 0) r := by
  by_cases h : x=r
  · subst x;rw[hr.2.2.2];exact hr
  · exact parent_next p x r hr h

theorem halving_forward (p : List Int) (x a r : Int) (hx : 0 ≤ x ∧ x < Zlength p)
    (hn : Znth x p 0 ≠ x) (hr : ParentRoot p a r) :
    ParentRoot (replace_Znth x (Znth (Znth x p 0) p 0) p) a r := by
  let q:=replace_Znth x (Znth (Znth x p 0) p 0) p
  have hl : Zlength q=Zlength p := Zlength_replace_Znth _ _ _
  have hxr : x ≠ r := by intro he;subst x;exact hn hr.2.2.2
  have hfix : Znth r q 0=r := by
    dsimp[q]
    rw[Znth_replace_Znth_Diff 0 p x r _ hx hr.2.1 hxr]
    exact hr.2.2.2
  refine ⟨by rw[hl];exact hr.1,by rw[hl];exact hr.2.1,?_,hfix⟩
  obtain ⟨steps,hsteps⟩:=hr.2.2.1
  have hpath : ∀ steps a,nsteps (ParentStep p) steps a r → clos_refl_trans (ParentStep q) a r := by
    intro steps
    induction steps using Nat.strong_induction_on with
    | h steps ih =>
      intro a hsteps
      cases steps with
      | zero => exact ⟨0,hsteps⟩
      | succ m =>
        obtain ⟨b,hs,hrest⟩:=hsteps
        by_cases he : a=x
        · subst a
          rw[hs.2.2] at hrest
          cases m with
          | zero =>
            have hbr : Znth x p 0=r := hrest
            refine ⟨1,r,⟨by rw[hl];exact hx,hxr,?_⟩,rfl⟩
            dsimp[q]
            rw[Znth_replace_Znth_Same 0 p x _ hx,hbr,hr.2.2.2]
          | succ m =>
            obtain ⟨c,hc,hrest⟩:=hrest
            have hcpath:=ih m (by omega) c hrest
            by_cases hxc : x=c
            · exact hxc ▸ hcpath
            · apply clos_refl_trans_cons (y:=c) ?_ hcpath
              refine ⟨by rw[hl];exact hx,hxc,?_⟩
              dsimp[q]
              rw[Znth_replace_Znth_Same 0 p x _ hx]
              exact hc.2.2
        · apply clos_refl_trans_cons (y:=b) ?_ (ih m (by omega) b hrest)
          refine ⟨by rw[hl];exact hs.1,hs.2.1,?_⟩
          dsimp[q]
          rw[Znth_replace_Znth_Diff 0 p x a _ hx hs.1 (Ne.symm he)]
          exact hs.2.2
  exact hpath steps a hsteps

theorem halving_dsu (n : Int) (roads : List Road) (chosen p : List Int) (x : Int)
    (hs : DSUState n roads chosen p) (hx : 0 ≤ x ∧ x < n) (hne : Znth x p 0 ≠ x) :
    DSUState n roads chosen (replace_Znth x (Znth (Znth x p 0) p 0) p) := by
  let q:=replace_Znth x (Znth (Znth x p 0) p 0) p
  have hforward : ∀ a r,ParentRoot p a r → ParentRoot q a r :=
    fun a r hr=>halving_forward p x a r (by rw[hs.1];exact hx) hne hr
  have hback : ∀ a r,(0 ≤ a ∧ a < n) → ParentRoot q a r → ParentRoot p a r := by
    intro a r ha hr
    obtain ⟨s,hs'⟩:=hs.2.2.2.1 a ha
    have he:=root_unique q a s r (hforward a s hs') hr
    exact he ▸ hs'
  refine ⟨by rw[Zlength_replace_Znth];exact hs.1,hs.2.1,hs.2.2.1,?_,?_⟩
  · intro a ha;obtain ⟨r,hr⟩:=hs.2.2.2.1 a ha;exact ⟨r,hforward a r hr⟩
  · intro a b ha hb
    rw[hs.2.2.2.2 a b ha hb]
    constructor
    · rintro ⟨r,har,hbr⟩;exact ⟨r,hforward a r har,hforward b r hbr⟩
    · rintro ⟨r,har,hbr⟩;exact ⟨r,hback a r ha har,hback b r hb hbr⟩

theorem progress_halve (n : Int) (roads : List Road) (chosen p : List Int) (query x : Int)
    (hp : FindProgress n roads chosen query x p) (hx : 0 ≤ x ∧ x < n) (hn : Znth x p 0 ≠ x) :
    FindProgress n roads chosen query
      (Znth x (replace_Znth x (Znth (Znth x p 0) p 0) p) 0)
      (replace_Znth x (Znth (Znth x p 0) p 0) p) := by
  have hs:=hp.1
  obtain ⟨r,hr⟩:=hs.2.2.2.1 x hx
  have hgr:=parent_edge_root p _ r (parent_edge_root p x r hr)
  have hg : 0 ≤ Znth (Znth x p 0) p 0 ∧ Znth (Znth x p 0) p 0 < n := by
    have h:=hgr.1;rw[hs.1] at h;exact h
  rw[Znth_replace_Znth_Same 0 p x _ (by rw[hs.1];exact hx)]
  refine ⟨halving_dsu n roads chosen p x hs hx hn,?_⟩
  exact connected_trans roads chosen (query+1) (x+1) _ hp.2 ((hs.2.2.2.2 x _ hx hg).mpr ⟨r,hr,hgr⟩)

theorem preserved_halve (before p : List Int) (x : Int) (hl : Zlength before=Zlength p)
    (hp : DSURootsPreserved before p) (hx : 0 ≤ x ∧ x < Zlength p) (hn : Znth x p 0 ≠ x) :
    DSURootsPreserved before (replace_Znth x (Znth (Znth x p 0) p 0) p) := by
  intro r hr he
  have hf:=hp r hr he
  rw[Znth_replace_Znth_Diff 0 p x r _ hx (by rw[← hl];exact hr) (by intro h;subst x;exact hn hf)]
  exact hf

theorem identity_dsu (n : Int) (roads : List Road) (parents : List Int) (hl : Zlength parents=n)
    (hi : ∀ x,0 ≤ x ∧ x < n → Znth x parents 0=x) : DSUState n roads [] parents := by
  have hroot : ∀ x,0 ≤ x ∧ x < n → ParentRoot parents x x :=
    fun x hx=>⟨by rw[hl];exact hx,by rw[hl];exact hx,⟨0,rfl⟩,hi x hx⟩
  refine ⟨hl,List.nodup_nil,fun _ h=>False.elim (List.not_mem_nil h),fun x hx=>⟨x,hroot x hx⟩,?_⟩
  intro x y hx hy
  constructor
  · intro hc
    have he : x=y := by have :=empty_connected roads (x+1) (y+1) hc;omega
    subst y;exact ⟨x,hroot x hx,hroot x hx⟩
  · rintro ⟨r,hxr,hyr⟩
    have h1:=root_unique parents x x r (hroot x hx) hxr
    have h2:=root_unique parents y y r (hroot y hy) hyr
    have he:=h1.trans h2.symm
    rw[he];exact connected_refl roads [] (y+1)

theorem empty_kruskal (n k : Int) (roads sorted : List Road) (raw order : List Int)
    (hp : Pre n k roads) (hs : RoadSortResult roads sorted raw order) :
    KruskalPrefixState n k roads sorted order 0 [] 0 0 := by
  have hf : ExtendableRoadForest n roads [] := by
    obtain ⟨tree,ht⟩:=hp.2.2.2.2
    exact ⟨List.nodup_nil,fun _ h=>False.elim (List.not_mem_nil h),tree,ht,fun _ h=>False.elim (List.not_mem_nil h)⟩
  have he : SelectedExcess k roads [] 0 := by
    unfold SelectedExcess
    rw[selected_sum roads [] _ List.nodup_nil (fun _ h=>False.elim (List.not_mem_nil h))];rfl
  refine ⟨⟨raw,hs⟩,fun _ h=>False.elim (List.not_mem_nil h),fun _ h=>by omega,hf,rfl,he,?_⟩
  intro other cost ho hl he
  exact (excess_bounds n k roads other cost hp ho.1 ho.2.1 he).1

theorem closest_nonnegative (k : Int) (roads : List Road) (i c : Int) (hc : ClosestRoadPrefix k roads i c) : 0 ≤ c := by
  rcases hc with ⟨_,rfl⟩|⟨_,a,⟨_,_⟩,hv⟩
  · omega
  · rw[← hv];exact abs_nonneg _

theorem closest_step (k : Int) (roads : List Road) (i c d : Int) (hi : 0 ≤ i)
    (hc : ClosestRoadPrefix k roads i c) (hd : d=abs (RoadW (Znth i roads ((0,0),0))-k)) (hb : d < 4611686018427387904) :
    ClosestRoadPrefix k roads (i+1) (min c d) := by
  rcases hc with ⟨rfl,rfl⟩|⟨hip,a,⟨ha,hmin⟩,hv⟩
  · refine Or.inr ⟨by omega,0,⟨⟨by omega,by omega⟩,?_⟩,?_⟩
    · intro b hb
      have h : b=0 := by omega
      rw[h]
    · rw[min_eq_right (by omega)];exact hd.symm
  · apply Or.inr
    refine ⟨by omega,?_⟩
    by_cases hcd : c ≤ d
    · rw[min_eq_left hcd]
      refine ⟨a,⟨⟨ha.1,by omega⟩,?_⟩,hv⟩
      intro b hb
      by_cases hbi : b < i
      · exact hmin b ⟨hb.1,hbi⟩
      · have he : b=i := by omega
        rw[he,hv]
        dsimp only
        rw[← hd];exact hcd
    · rw[min_eq_right (by omega)]
      refine ⟨i,⟨⟨hi,by omega⟩,?_⟩,hd.symm⟩
      intro b hb
      by_cases hbi : b < i
      · have h:=hmin b ⟨hb.1,hbi⟩
        rw[hv] at h
        dsimp only at h ⊢
        rw[← hd];omega
      · have he : b=i := by omega
        rw[he]


open SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩

noncomputable def store_road_edge (base i : Int) (road : Road) : Assertion :=
  let p:=base+i*sizeof(struct "anonymous struct 1")
  ((&((p # "anonymous struct 1") ->ₛ "u")) # Int |-> (RoadU road-1)) **
  ((&((p # "anonymous struct 1") ->ₛ "v")) # Int |-> (RoadV road-1)) **
  ((&((p # "anonymous struct 1") ->ₛ "w")) # Int64 |-> RoadW road)
noncomputable def undef_road_edge (base i : Int) : Assertion :=
  let p:=base+i*sizeof(struct "anonymous struct 1")
  ((&((p # "anonymous struct 1") ->ₛ "u")) # Int |->_) **
  ((&((p # "anonymous struct 1") ->ₛ "v")) # Int |->_) **
  ((&((p # "anonymous struct 1") ->ₛ "w")) # Int64 |->_)
namespace EdgeArray
noncomputable def full (base n : Int) (roads : List Road) : Assertion := naive_C_Rules.store_array store_road_edge base n roads
noncomputable def missing_i (base i lo hi : Int) (roads : List Road) : Assertion :=
  naive_C_Rules.store_array_missing_i_rec store_road_edge base i lo hi roads
noncomputable def undef_full (base n : Int) : Assertion := naive_C_Rules.store_undef_array undef_road_edge base n
noncomputable def undef_missing_i (base i lo hi : Int) : Assertion :=
  naive_C_Rules.store_undef_array_missing_i_rec undef_road_edge base i lo hi (hi-lo).toNat
end EdgeArray
noncomputable def EdgeAllocationSize (size cap : Int) : Prop := size=cap*sizeof(struct "anonymous struct 1")
noncomputable def EdgeAllocationFits (cap : Int) : Prop := 0 ≤ cap*sizeof(struct "anonymous struct 1") ∧ cap*sizeof(struct "anonymous struct 1") < 2^32

theorem edge_allocation_fits_size (cap : Int) (hc : 0 ≤ cap ∧ cap < 2^32) (hf : EdgeAllocationFits cap) :
    EdgeAllocationSize (unsigned_last_nbits (unsigned_last_nbits cap 32*sizeof(struct "anonymous struct 1")) 32) cap := by
  unfold EdgeAllocationSize
  rw[unsigned_last_nbits_eq cap 32 hc,unsigned_last_nbits_eq _ 32 hf]

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_lib
