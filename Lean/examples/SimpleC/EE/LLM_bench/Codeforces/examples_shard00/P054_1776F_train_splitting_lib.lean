import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Codeforces.GraphInstances
import SumLib.ZRange
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Perm.Subperm
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_lib
open AUXLib GraphLib GraphInstances
set_option maxHeartbeats 600000
abbrev Edge:=Int×Int
def CanonicalEdge (p:Edge):Edge:=if p.1≤p.2 then p else (p.2,p.1)
def Incident (x:Int) (p:Edge):Prop:=p.1=x ∨ p.2=x
def incidentB (x:Int) (p:Edge):Bool:=(p.1==x)||(p.2==x)
def EdgeDegree (x:Int) (e:List Edge):Int:=(e.filter (incidentB x)).length
def InputGraph (n:Int) (e:List Edge):ZGraph:=
  ⟨fun v=>0≤v ∧ v<n,fun u v=>∃j,0≤j ∧ j<Zlength e ∧ (Znth j e (0,0)=(u,v) ∨ Znth j e (0,0)=(v,u))⟩
def InputConnected (n:Int) (e:List Edge):Prop:=∀u v,0≤u ∧ u<n→0≤v ∧ v<n→ reachable (InputGraph n e) u v
def CompanyGraph (n:Int) (c:List Int) (e:List Edge) (labels:List Int):ZGraph:=
  ⟨fun v=>0≤v ∧ v<n,fun u v=>∃j,0≤j ∧ j<Zlength e ∧ (Znth j e (0,0)=(u,v) ∨ Znth j e (0,0)=(v,u)) ∧ Znth j labels 0∈c⟩
def CompanyConnected (n:Int) (c:List Int) (e:List Edge) (labels:List Int):Prop:=∀u v,0≤u ∧ u<n→0≤v ∧ v<n→ reachable (CompanyGraph n c e labels) u v
def ValidTrainPlan (n:Int) (e:List Edge) (k:Int) (labels:List Int):Prop:=
  (2≤k ∧ k≤3) ∧ Zlength labels=Zlength e ∧
  (∀x∈labels,1≤x ∧ x≤k) ∧
  (∀c,1≤c ∧ c≤k→¬CompanyConnected n [c] e labels) ∧
  ∀c d,1≤c ∧ c≤k→1≤d ∧ d≤k→c≠d→CompanyConnected n [c,d] e labels
def Pre (n:Int) (e:List Edge):Prop:=
  (3≤n ∧ n≤50) ∧ n-1≤Zlength e ∧ Zlength e≤1225 ∧
  (∀p∈e,(0≤p.1 ∧ p.1<n) ∧ (0≤p.2 ∧ p.2<n) ∧ p.1≠p.2) ∧
  (e.map CanonicalEdge).Nodup ∧ InputConnected n e
def Spec (n:Int) (e:List Edge) (out:Int×List Int):Prop:=ValidTrainPlan n e out.1 out.2
def DegreePrefix (n:Int) (e:List Edge) (i:Int) (degrees:List Int):Prop:=
  Zlength degrees=n ∧ ∀x,0≤x ∧ x<n→Znth x degrees 0=EdgeDegree x (sublist 0 i e)
def PivotPrefix (n:Int) (degrees:List Int) (i:Int):Prop:=∀x,0≤x ∧ x<i→n-1≤Znth x degrees 0
def PivotChoice (n:Int) (degrees:List Int) (pivot:Int):Prop:=
  ((0≤pivot ∧ pivot<n) ∧ Znth pivot degrees 0<n-1 ∧ PivotPrefix n degrees pivot) ∨ (pivot=-1 ∧ PivotPrefix n degrees n)
def PivotColorPrefix (e:List Edge) (pivot i:Int) (labels:List Int):Prop:=
  Zlength labels=i ∧ ∀j,0≤j ∧ j<i→Znth j labels 0=if incidentB pivot (Znth j e (0,0)) then 1 else 2
def IsFirstIncident (e:List Edge) (h:Int):Prop:=
  (0≤h ∧ h<Zlength e) ∧ Incident 0 (Znth h e (0,0)) ∧ ∀j,0≤j ∧ j<h→¬Incident 0 (Znth j e (0,0))
def CompleteColorPrefix (e:List Edge) (i first:Int) (labels:List Int):Prop:=
  Zlength labels=i ∧
  ((first=1 ∧ ∀j,0≤j ∧ j<i→¬Incident 0 (Znth j e (0,0)) ∧ Znth j labels 0=3) ∨
  (first=0 ∧ ∃h,IsFirstIncident (sublist 0 i e) h ∧ ∀j,0≤j ∧ j<i→Znth j labels 0=if j=h then 1 else if incidentB 0 (Znth j e (0,0)) then 2 else 3))

theorem incidentB_iff (x:Int) (p:Edge):incidentB x p=true↔Incident x p:=by
  simp only[incidentB,Bool.or_eq_true,beq_iff_eq,Incident]

theorem canonical_swap (x y:Int):CanonicalEdge (x,y)=CanonicalEdge (y,x):=by
  unfold CanonicalEdge
  dsimp only
  split_ifs <;> simp only[Prod.mk.injEq] <;> omega

def other (x:Int) (p:Edge):Int:=if p.1=x then p.2 else p.1
def neighbors (x:Int) (e:List Edge):List Int:=(e.filter (incidentB x)).map (other x)

theorem canonical_incident (x:Int) (p:Edge) (hi:Incident x p):CanonicalEdge p=CanonicalEdge (x,other x p):=by
  rcases p with ⟨u,v⟩
  rcases hi with hu|hv
  · change u=x at hu
    subst u
    simp only[other,if_pos rfl,if_true]
  · change v=x at hv
    subst v
    by_cases hu:u=x
    · subst u;simp only[other,if_pos rfl,if_true]
    · simp only[other,if_neg hu]
      exact canonical_swap u x

theorem neighbors_nodup (n x:Int) (e:List Edge) (hp:Pre n e):(neighbors x e).Nodup:=by
  have he:(e.map CanonicalEdge).Nodup:=hp.2.2.2.2.1
  have hn:e.Nodup:=List.Nodup.of_map _ he
  apply List.Nodup.map_on _ (hn.filter (incidentB x))
  intro p hp q hq heq
  obtain ⟨hp,hpi⟩:=List.mem_filter.mp hp
  obtain ⟨hq,hqi⟩:=List.mem_filter.mp hq
  apply List.inj_on_of_nodup_map he hp hq
  rw[canonical_incident x p ((incidentB_iff x p).mp hpi),canonical_incident x q ((incidentB_iff x q).mp hqi),heq]

theorem neighbors_mem (x y:Int) (e:List Edge):y∈neighbors x e↔(x,y)∈e ∨ (y,x)∈e:=by
  constructor
  · intro hy
    obtain ⟨⟨u,v⟩,hp,he⟩:=List.mem_map.mp hy
    obtain ⟨hm,hi⟩:=List.mem_filter.mp hp
    have hi':=(incidentB_iff x (u,v)).mp hi
    rcases hi' with hu|hv
    · change u=x at hu
      subst u
      have hy:v=y:=by simpa only[other,if_pos rfl,if_true] using he
      subst v
      exact Or.inl hm
    · change v=x at hv
      subst v
      by_cases hu:u=x
      · subst u
        have hy:x=y:=by simpa only[other,if_pos rfl,if_true] using he
        exact Or.inl (by rw[←hy];exact hm)
      · have hy:u=y:=by simpa only[other,if_neg hu] using he
        subst u
        exact Or.inr hm
  · intro hxy
    rcases hxy with hxy|hyx
    · apply List.mem_map.mpr
      refine ⟨(x,y),List.mem_filter.mpr ⟨hxy,(incidentB_iff x _).mpr (Or.inl rfl)⟩,?_⟩
      simp only[other,if_pos rfl,if_true]
    · apply List.mem_map.mpr
      refine ⟨(y,x),List.mem_filter.mpr ⟨hyx,(incidentB_iff x _).mpr (Or.inr rfl)⟩,?_⟩
      unfold other
      dsimp only
      split_ifs <;> omega

theorem neighbors_bounds (n x y:Int) (e:List Edge) (hp:Pre n e) (hy:y∈neighbors x e):0≤y ∧ y<n ∧ y≠x:=by
  rcases (neighbors_mem x y e).mp hy with hxy|hyx
  · have h:=hp.2.2.2.1 _ hxy;dsimp only at h;omega
  · have h:=hp.2.2.2.1 _ hyx;dsimp only at h;omega

theorem degree_length (x:Int) (e:List Edge):EdgeDegree x e=Zlength (neighbors x e):=by
  unfold EdgeDegree AUXLib.Zlength neighbors
  rw[List.length_map]
  rfl

def others (n x:Int):List Int:=(SumLib.Zrange 0 n).erase x

theorem range_length (lo:Int) (k:Nat):(SumLib.Zrange_aux lo k).length=k:=by
  induction k generalizing lo with
  | zero=>rfl
  | succ k ih=>simp only[SumLib.Zrange_aux,List.length_cons,ih]

theorem others_mem (n x y:Int):y∈others n x↔0≤y ∧ y<n ∧ y≠x:=by
  rw[others,(SumLib.NoDup_Zrange 0 n).mem_erase_iff,←SumLib.In_Zrange]
  tauto

theorem others_length (n x:Int) (hx:0≤x ∧ x<n):Zlength (others n x)=n-1:=by
  have hm:x∈SumLib.Zrange 0 n:=(SumLib.In_Zrange _ _ _).mp hx
  unfold others AUXLib.Zlength
  rw[List.length_erase_of_mem hm]
  change (((SumLib.Zrange_aux 0 (n-0).toNat).length-1:Nat):Int)=n-1
  rw[range_length]
  omega

theorem others_nodup (n x:Int):(others n x).Nodup:=(SumLib.NoDup_Zrange 0 n).erase x

theorem neighbors_subset (n x:Int) (e:List Edge) (hp:Pre n e):neighbors x e⊆others n x:=by
  intro y hy
  exact (others_mem n x y).mpr (neighbors_bounds n x y e hp hy)

theorem missing_neighbor (n x:Int) (e:List Edge) (hp:Pre n e) (hx:0≤x ∧ x<n) (hd:EdgeDegree x e<n-1):
    ∃y,0≤y ∧ y<n ∧ y≠x ∧ (x,y)∉e ∧ (y,x)∉e:=by
  have hex:∃y,y∈others n x ∧ y∉neighbors x e:=by
    by_contra hn
    push_neg at hn
    have hsub:others n x⊆neighbors x e:=hn
    have hl:=(List.subperm_of_subset (others_nodup n x) hsub).length_le
    have ho:=others_length n x hx
    rw[degree_length] at hd
    change ((others n x).length:Int)=n-1 at ho
    change ((neighbors x e).length:Int)<n-1 at hd
    omega
  obtain ⟨y,hy,hnot⟩:=hex
  have hb:=(others_mem n x y).mp hy
  have he:¬((x,y)∈e ∨ (y,x)∈e):=fun hh=>hnot ((neighbors_mem x y e).mpr hh)
  exact ⟨y,hb.1,hb.2.1,hb.2.2,fun hh=>he (Or.inl hh),fun hh=>he (Or.inr hh)⟩

theorem full_neighbors (n x:Int) (e:List Edge) (hp:Pre n e) (hx:0≤x ∧ x<n) (hd:n-1≤EdgeDegree x e):
    ∀y,0≤y ∧ y<n→x≠y→(x,y)∈e ∨ (y,x)∈e:=by
  have hs:=List.subperm_of_subset (neighbors_nodup n x e hp) (neighbors_subset n x e hp)
  have ho:=others_length n x hx
  rw[degree_length] at hd
  have hlen:(others n x).length≤(neighbors x e).length:=by
    change ((others n x).length:Int)=n-1 at ho
    change n-1≤((neighbors x e).length:Int) at hd
    omega
  have hperm:=hs.perm_of_length_le hlen
  intro y hy hxy
  apply (neighbors_mem x y e).mp
  apply hperm.mem_iff.mpr
  exact (others_mem n x y).mpr (by omega)

theorem nth_mem {A:Type} (xs:List A) (d:A) (i:Int) (hi:0≤i ∧ i<Zlength xs):Znth i xs d∈xs:=by
  have hn:i.toNat<xs.length:=by change 0≤i ∧ i<(xs.length:Int) at hi;omega
  change xs.getD i.toNat d∈xs
  rw[List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hn]
  exact List.getElem_mem hn

theorem mem_nth {A:Type} (xs:List A) (d x:A) (hx:x∈xs):∃i:Int,0≤i ∧ i<Zlength xs ∧ Znth i xs d=x:=by
  obtain ⟨i,hi,he⟩:=List.mem_iff_getElem.mp hx
  refine ⟨i,by omega,?_,?_⟩
  · change (i:Int)<(xs.length:Int);omega
  · change xs.getD i d=x
    rw[List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
    exact he

theorem input_edge_member (n x y:Int) (e:List Edge):
    (InputGraph n e).ze x y↔(x,y)∈e ∨ (y,x)∈e:=by
  constructor
  · rintro ⟨j,hj0,hj1,he|he⟩
    · exact Or.inl (he ▸ nth_mem e (0,0) j ⟨hj0,hj1⟩)
    · exact Or.inr (he ▸ nth_mem e (0,0) j ⟨hj0,hj1⟩)
  · intro he
    rcases he with hxy|hyx
    · obtain ⟨j,hj0,hj1,he⟩:=mem_nth e (0,0) (x,y) hxy
      exact ⟨j,hj0,hj1,Or.inl he⟩
    · obtain ⟨j,hj0,hj1,he⟩:=mem_nth e (0,0) (y,x) hyx
      exact ⟨j,hj0,hj1,Or.inr he⟩

theorem reachable_mono (g g':ZGraph) (hs:∀x y,step g x y→step g' x y) (x y:Int)
    (hr:reachable g x y):reachable g' x y:=by
  induction hr using clos_refl_trans_induction_1n with
  | hrefl x=>exact ⟨0,rfl⟩
  | hstep x y z hxy _ ih=>exact step_reachable_reachable x y z (hs x y hxy) ih

theorem company_symm (n:Int) (cs:List Int) (e:List Edge) (labels:List Int) (x y:Int)
    (hs:step (CompanyGraph n cs e labels) x y):step (CompanyGraph n cs e labels) y x:=by
  have hh:=(step_iff _ _ _).mp hs
  obtain ⟨j,hj0,hj1,he,hl⟩:=hh.1
  exact (step_iff _ _ _).mpr ⟨⟨j,hj0,hj1,he.symm,hl⟩,hh.2.2,hh.2.1⟩

theorem company_hub (n hub:Int) (cs:List Int) (e:List Edge) (labels:List Int)
    (hh:∀x,0≤x ∧ x<n→x≠hub→step (CompanyGraph n cs e labels) x hub):CompanyConnected n cs e labels:=by
  intro u v hu hv
  have hu':reachable (CompanyGraph n cs e labels) u hub:=by
    by_cases he:u=hub
    · subst u;exact ⟨0,rfl⟩
    · exact step_rt _ _ _ (hh u hu he)
  have hv':reachable (CompanyGraph n cs e labels) hub v:=by
    by_cases he:v=hub
    · subst v;exact ⟨0,rfl⟩
    · exact step_rt _ _ _ (company_symm n cs e labels v hub (hh v hv he))
  exact reachable_trans u hub v hu' hv'

theorem company_isolated (n x:Int) (cs:List Int) (e:List Edge) (labels:List Int)
    (hn:2≤n) (hx:0≤x ∧ x<n) (hi:∀y,¬step (CompanyGraph n cs e labels) x y):¬CompanyConnected n cs e labels:=by
  intro hc
  have hy:∃y:Int,(0≤y ∧ y<n) ∧ x≠y:=by
    by_cases h:x=0
    · exact ⟨1,by omega,by omega⟩
    · exact ⟨0,by omega,h⟩
  obtain ⟨y,hy,hxy⟩:=hy
  rcases reachable_1n x y (hc x y hx hy) with ⟨z,hs,_⟩|he
  · exact hi z hs
  · exact hxy he

theorem company_step_index (n x y j:Int) (cs:List Int) (e:List Edge) (labels:List Int)
    (hx:0≤x ∧ x<n) (hy:0≤y ∧ y<n) (hj:0≤j ∧ j<Zlength e)
    (he:Znth j e (0,0)=(x,y) ∨ Znth j e (0,0)=(y,x)) (hl:Znth j labels 0∈cs):
    step (CompanyGraph n cs e labels) x y:=(step_iff _ _ _).mpr ⟨⟨j,hj.1,hj.2,he,hl⟩,hx,hy⟩

theorem pivot_plan (n pivot:Int) (e:List Edge) (labels:List Int) (hp:Pre n e)
    (hx:0≤pivot ∧ pivot<n) (hd:EdgeDegree pivot e<n-1)
    (hl:PivotColorPrefix e pivot (Zlength e) labels):ValidTrainPlan n e 2 labels:=by
  have hlabel:∀j,0≤j ∧ j<Zlength e→Znth j labels 0=1 ∨ Znth j labels 0=2:=by
    intro j hj
    rw[hl.2 j hj]
    split_ifs <;> tauto
  refine ⟨by omega,hl.1,?_,?_,?_⟩
  · intro a ha
    obtain ⟨j,hj0,hj1,he⟩:=mem_nth labels 0 a ha
    have hh:=hlabel j (by rw[←hl.1];exact ⟨hj0,hj1⟩)
    rw[he] at hh
    omega
  · intro c hc
    have he:c=1 ∨ c=2:=by omega
    rcases he with rfl|rfl
    · obtain ⟨y,hy0,hy1,hyne,hxy,hyx⟩:=missing_neighbor n pivot e hp hx hd
      apply company_isolated n y [1] e labels (by have hn:=hp.1;omega) ⟨hy0,hy1⟩
      intro z hz
      obtain ⟨⟨j,hj0,hj1,he,hlj⟩,_,_⟩:=(step_iff _ _ _).mp hz
      have hv:Znth j labels 0=1:=List.mem_singleton.mp hlj
      rw[hl.2 j ⟨hj0,hj1⟩] at hv
      have hb:incidentB pivot (Znth j e (0,0))=true:=by split at hv <;> omega
      have hi:=(incidentB_iff pivot _).mp hb
      have hm:=nth_mem e (0,0) j ⟨hj0,hj1⟩
      rcases he with he|he <;> rw[he] at hi hm <;> dsimp only[Incident] at hi
      · have hzp:z=pivot:=by omega
        subst z
        exact hyx hm
      · have hzp:z=pivot:=by omega
        subst z
        exact hxy hm
    · apply company_isolated n pivot [2] e labels (by have hn:=hp.1;omega) hx
      intro z hz
      obtain ⟨⟨j,hj0,hj1,he,hlj⟩,_,_⟩:=(step_iff _ _ _).mp hz
      have hv:Znth j labels 0=2:=List.mem_singleton.mp hlj
      have hb:incidentB pivot (Znth j e (0,0))=true:=by
        apply (incidentB_iff pivot _).mpr
        rcases he with he|he <;> rw[he]
        · exact Or.inl rfl
        · exact Or.inr rfl
      rw[hl.2 j ⟨hj0,hj1⟩,hb] at hv
      norm_num at hv
  · intro c d hc hd hcd u v hu hv
    apply reachable_mono (InputGraph n e) (CompanyGraph n [c,d] e labels) _ u v (hp.2.2.2.2.2 u v hu hv)
    intro x y hs
    obtain ⟨⟨j,hj0,hj1,he⟩,hx,hy⟩:=(step_iff _ _ _).mp hs
    apply company_step_index n x y j [c,d] e labels hx hy ⟨hj0,hj1⟩ he
    have hh:=hlabel j ⟨hj0,hj1⟩
    simp only[List.mem_cons,List.mem_singleton]
    omega

theorem nth_map {A B:Type} (f:A→B) (xs:List A) (i:Int) (d:A) (e:B) (hi:0≤i ∧ i<Zlength xs):
    Znth i (xs.map f) e=f (Znth i xs d):=ListLib.Znth_map f xs i d e hi

theorem length_map {A B:Type} (f:A→B) (xs:List A):Zlength (xs.map f)=Zlength xs:=by
  unfold AUXLib.Zlength
  rw[List.length_map]

theorem nodup_nth_injective {A:Type} (xs:List A) (d:A) (hn:xs.Nodup) (i j:Int)
    (hi:0≤i ∧ i<Zlength xs) (hj:0≤j ∧ j<Zlength xs) (he:Znth i xs d=Znth j xs d):i=j:=by
  have hi':i.toNat<xs.length:=by change 0≤i ∧ i<(xs.length:Int) at hi;omega
  have hj':j.toNat<xs.length:=by change 0≤j ∧ j<(xs.length:Int) at hj;omega
  change xs.getD i.toNat d=xs.getD j.toNat d at he
  rw[List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi',List.getElem?_eq_getElem hj'] at he
  have hh:i.toNat=j.toNat:=hn.getElem_inj_iff.mp he
  omega

theorem canonical_index_unique (n:Int) (e:List Edge) (hp:Pre n e) (i j:Int)
    (hi:0≤i ∧ i<Zlength e) (hj:0≤j ∧ j<Zlength e)
    (he:CanonicalEdge (Znth i e (0,0))=CanonicalEdge (Znth j e (0,0))):i=j:=by
  apply nodup_nth_injective (e.map CanonicalEdge) (0,0) hp.2.2.2.2.1 i j
    (by rw[length_map];exact hi) (by rw[length_map];exact hj)
  rw[nth_map CanonicalEdge e i (0,0) (0,0) hi,nth_map CanonicalEdge e j (0,0) (0,0) hj]
  exact he

theorem full_prefix (e:List Edge):sublist 0 (Zlength e) e=e:=by
  change (e.take e.length).drop 0=e
  rw[List.drop_zero,List.take_length]

theorem no_pivot_complete (n:Int) (e:List Edge) (degrees:List Int) (hp:Pre n e)
    (hd:DegreePrefix n e (Zlength e) degrees) (hchoice:PivotChoice n degrees (-1)):
    ∀x y,0≤x ∧ x<n→0≤y ∧ y<n→x≠y→(InputGraph n e).ze x y:=by
  have hall:PivotPrefix n degrees n:=by
    rcases hchoice with ⟨hx,_,_⟩|⟨_,hh⟩
    · omega
    · exact hh
  intro x y hx hy hxy
  apply (input_edge_member n x y e).mpr
  apply full_neighbors n x e hp hx _ y hy hxy
  have hh:=hall x hx
  rw[hd.2 x hx,full_prefix] at hh
  exact hh

def CompleteColors (e:List Edge) (labels:List Int) (h:Int):Prop:=
  ∀j,0≤j ∧ j<Zlength e→Znth j labels 0=if j=h then 1 else if incidentB 0 (Znth j e (0,0)) then 2 else 3

theorem complete_colors_cases (e:List Edge) (labels:List Int) (h:Int) (hf:CompleteColors e labels h)
    (hhi:Incident 0 (Znth h e (0,0))) (j:Int) (hj:0≤j ∧ j<Zlength e):
    (Znth j labels 0=1 ∧ j=h) ∨
    (Znth j labels 0=2 ∧ Incident 0 (Znth j e (0,0)) ∧ j≠h) ∨
    (Znth j labels 0=3 ∧ ¬Incident 0 (Znth j e (0,0))):=by
  have hh:=hf j hj
  by_cases he:j=h
  · rw[if_pos he] at hh
    exact Or.inl ⟨hh,he⟩
  · rw[if_neg he] at hh
    by_cases hi:incidentB 0 (Znth j e (0,0))=true
    · rw[if_pos hi] at hh
      exact Or.inr (Or.inl ⟨hh,(incidentB_iff _ _).mp hi,he⟩)
    · rw[if_neg hi] at hh
      exact Or.inr (Or.inr ⟨hh,fun hp=>hi ((incidentB_iff _ _).mpr hp)⟩)

theorem edge_incident_shape (x:Int) (p:Edge) (hi:Incident x p):p=(x,other x p) ∨ p=(other x p,x):=by
  rcases p with ⟨u,v⟩
  rcases hi with hu|hv
  · change u=x at hu;subst u
    left
    simp only[other,if_true]
  · change v=x at hv;subst v
    by_cases hu:u=x
    · subst u;left;simp only[other,if_true]
    · right;simp only[other,if_neg hu]

theorem complete_plan (n h:Int) (e:List Edge) (labels:List Int) (hp:Pre n e)
    (hcomplete:∀x y,0≤x ∧ x<n→0≤y ∧ y<n→x≠y→(InputGraph n e).ze x y)
    (hlen:Zlength labels=Zlength e) (hh:0≤h ∧ h<Zlength e)
    (hhi:Incident 0 (Znth h e (0,0))) (hf:CompleteColors e labels h):ValidTrainPlan n e 3 labels:=by
  let w:=other 0 (Znth h e (0,0))
  have hshape:Znth h e (0,0)=(0,w) ∨ Znth h e (0,0)=(w,0):=edge_incident_shape 0 _ hhi
  have hw:0≤w ∧ w<n ∧ w≠0:=by
    have hv:=hp.2.2.2.1 _ (nth_mem e (0,0) h hh)
    rcases hshape with he|he <;> rw[he] at hv <;> dsimp only at hv <;> omega
  obtain ⟨t,ht,ht0,htw⟩:∃t:Int,(0≤t ∧ t<n) ∧ t≠0 ∧ t≠w:=by
    have hn:=hp.1
    by_cases he:w=1
    · exact ⟨2,by omega,by omega,by omega⟩
    · exact ⟨1,by omega,by omega,by omega⟩
  have hc:=complete_colors_cases e labels h hf hhi
  have hsingle:Znth h labels 0=1:=by rw[hf h hh,if_pos rfl]
  have h13:∀cs:List Int,1∈cs→3∈cs→CompanyConnected n cs e labels:=by
    intro cs hc1 hc3
    apply company_hub n w cs e labels
    intro x hx hxw
    by_cases hx0:x=0
    · subst x
      exact company_step_index n 0 w h cs e labels (by have hn:=hp.1;omega) (by omega) hh hshape (by rw[hsingle];exact hc1)
    · obtain ⟨j,hj0,hj1,he⟩:=hcomplete x w hx (by omega) hxw
      apply company_step_index n x w j cs e labels hx (by omega) ⟨hj0,hj1⟩ he
      have hni:¬Incident 0 (Znth j e (0,0)):=by
        rcases he with he|he <;> rw[he] <;> dsimp only[Incident] <;> omega
      rcases hc j ⟨hj0,hj1⟩ with ⟨hv,hjh⟩|⟨hv,hi,_⟩|⟨hv,_⟩
      · subst j;exact (hni hhi).elim
      · exact (hni hi).elim
      · rw[hv];exact hc3
  have h12:∀cs:List Int,1∈cs→2∈cs→CompanyConnected n cs e labels:=by
    intro cs hc1 hc2
    apply company_hub n 0 cs e labels
    intro x hx hx0
    obtain ⟨j,hj0,hj1,he⟩:=hcomplete x 0 hx (by have hn:=hp.1;omega) hx0
    apply company_step_index n x 0 j cs e labels hx (by have hn:=hp.1;omega) ⟨hj0,hj1⟩ he
    have hi:Incident 0 (Znth j e (0,0)):=by
      rcases he with he|he <;> rw[he]
      · exact Or.inr rfl
      · exact Or.inl rfl
    rcases hc j ⟨hj0,hj1⟩ with ⟨hv,_⟩|⟨hv,_,_⟩|⟨_,hni⟩
    · rw[hv];exact hc1
    · rw[hv];exact hc2
    · exact (hni hi).elim
  have h23:∀cs:List Int,2∈cs→3∈cs→CompanyConnected n cs e labels:=by
    intro cs hc2 hc3
    apply company_hub n t cs e labels
    intro x hx hxt
    obtain ⟨j,hj0,hj1,he⟩:=hcomplete x t hx ht hxt
    apply company_step_index n x t j cs e labels hx ht ⟨hj0,hj1⟩ he
    have hjh:j≠h:=by
      intro hh';subst j
      rcases he with he|he <;> rcases hshape with hs|hs <;> rw[he] at hs <;> simp only[Prod.mk.injEq] at hs <;> omega
    rcases hc j ⟨hj0,hj1⟩ with ⟨_,he⟩|⟨hv,_,_⟩|⟨hv,_⟩
    · contradiction
    · rw[hv];exact hc2
    · rw[hv];exact hc3
  refine ⟨by omega,hlen,?_,?_,?_⟩
  · intro a ha
    obtain ⟨j,hj0,hj1,he⟩:=mem_nth labels 0 a ha
    have hc':=hc j (by rw[←hlen];exact ⟨hj0,hj1⟩)
    rw[he] at hc'
    rcases hc' with ⟨ha,_⟩|⟨ha,_,_⟩|⟨ha,_⟩ <;> omega
  · intro c hcb
    have he:c=1 ∨ c=2 ∨ c=3:=by omega
    rcases he with rfl|rfl|rfl
    · apply company_isolated n t [1] e labels (by have hn:=hp.1;omega) ht
      intro y hy
      obtain ⟨⟨j,hj0,hj1,he,hl⟩,_,_⟩:=(step_iff _ _ _).mp hy
      have hv:Znth j labels 0=1:=List.mem_singleton.mp hl
      have hjh:j=h:=by
        rcases hc j ⟨hj0,hj1⟩ with ⟨_,he⟩|⟨he,_,_⟩|⟨he,_⟩ <;> omega
      subst j
      rcases he with he|he <;> rcases hshape with hs|hs <;> rw[he] at hs <;> simp only[Prod.mk.injEq] at hs <;> omega
    · apply company_isolated n w [2] e labels (by have hn:=hp.1;omega) (by omega)
      intro y hy
      obtain ⟨⟨j,hj0,hj1,he,hl⟩,_,_⟩:=(step_iff _ _ _).mp hy
      have hv:Znth j labels 0=2:=List.mem_singleton.mp hl
      have hji:Incident 0 (Znth j e (0,0)) ∧ j≠h:=by
        rcases hc j ⟨hj0,hj1⟩ with ⟨he,_⟩|⟨_,hi,hne⟩|⟨he,_⟩
        · omega
        · exact ⟨hi,hne⟩
        · omega
      have hjh:j=h:=by
        apply canonical_index_unique n e hp j h ⟨hj0,hj1⟩ hh
        rcases he with he|he <;> rw[he] at hji ⊢ <;> dsimp only[Incident] at hji
        all_goals have hy0:y=0:=by omega
        all_goals subst y
        all_goals rcases hshape with hs|hs <;> rw[hs] <;> first | rfl | exact canonical_swap _ _
      exact hji.2 hjh
    · apply company_isolated n 0 [3] e labels (by have hn:=hp.1;omega) (by have hn:=hp.1;omega)
      intro y hy
      obtain ⟨⟨j,hj0,hj1,he,hl⟩,_,_⟩:=(step_iff _ _ _).mp hy
      have hv:Znth j labels 0=3:=List.mem_singleton.mp hl
      have hni:¬Incident 0 (Znth j e (0,0)):=by
        rcases hc j ⟨hj0,hj1⟩ with ⟨he,_⟩|⟨he,_,_⟩|⟨_,hni⟩ <;> first | omega | exact hni
      apply hni
      rcases he with he|he <;> rw[he]
      · exact Or.inl rfl
      · exact Or.inr rfl
  · intro c d hcb hdb hcd
    have hcases:(1∈[c,d] ∧ 2∈[c,d]) ∨ (1∈[c,d] ∧ 3∈[c,d]) ∨ (2∈[c,d] ∧ 3∈[c,d]):=by
      simp only[List.mem_cons,List.mem_singleton]
      omega
    rcases hcases with ⟨hc,hd⟩|⟨hc,hd⟩|⟨hc,hd⟩
    · exact h12 _ hc hd
    · exact h13 _ hc hd
    · exact h23 _ hc hd

theorem complete_from_prefix (n first:Int) (e:List Edge) (degrees labels:List Int) (hp:Pre n e)
    (hd:DegreePrefix n e (Zlength e) degrees) (hchoice:PivotChoice n degrees (-1))
    (hf:CompleteColorPrefix e (Zlength e) first labels):ValidTrainPlan n e 3 labels:=by
  have hc:=no_pivot_complete n e degrees hp hd hchoice
  rcases hf.2 with ⟨_,hno⟩|⟨_,h,hfirst,hform⟩
  · have h01:=hc 0 1 (by have hn:=hp.1;omega) (by have hn:=hp.1;omega) (by omega)
    obtain ⟨j,hj0,hj1,he⟩:=h01
    have hni:=(hno j ⟨hj0,hj1⟩).1
    apply False.elim
    apply hni
    rcases he with he|he <;> rw[he]
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rw[full_prefix] at hfirst
    exact complete_plan n h e labels hp hc hf.1 hfirst.1 hfirst.2.1 hform

theorem pivot_from_prefix (n pivot:Int) (e:List Edge) (degrees labels:List Int) (hp:Pre n e)
    (hd:DegreePrefix n e (Zlength e) degrees) (hchoice:PivotChoice n degrees pivot)
    (hx:0≤pivot ∧ pivot<n) (hf:PivotColorPrefix e pivot (Zlength e) labels):ValidTrainPlan n e 2 labels:=by
  have hb:EdgeDegree pivot e<n-1:=by
    rcases hchoice with ⟨_,hdeg,_⟩|⟨he,_⟩
    · rw[hd.2 pivot hx,full_prefix] at hdeg
      exact hdeg
    · omega
  exact pivot_plan n pivot e labels hp hx hb hf

theorem degree_bound (n x:Int) (e:List Edge) (hp:Pre n e) (hx:0≤x ∧ x<n):0≤EdgeDegree x e ∧ EdgeDegree x e≤n-1:=by
  have hsub:=List.subperm_of_subset (neighbors_nodup n x e hp) (neighbors_subset n x e hp)
  have ho:=others_length n x hx
  have hl:=hsub.length_le
  rw[degree_length]
  change 0≤((neighbors x e).length:Int) ∧ ((neighbors x e).length:Int)≤n-1
  change ((others n x).length:Int)=n-1 at ho
  omega

theorem degree_prefix_bound (n:Int) (e:List Edge) (degrees:List Int) (hp:Pre n e)
    (hd:DegreePrefix n e (Zlength e) degrees):∀x,0≤x ∧ x<n→0≤Znth x degrees 0 ∧ Znth x degrees 0≤n-1:=by
  intro x hx
  rw[hd.2 x hx,full_prefix]
  exact degree_bound n x e hp hx

theorem nth_app_first {A:Type} (d:A) (xs ys:List A) (i:Int) (hi:0≤i ∧ i<Zlength xs):
    Znth i (xs++ys) d=Znth i xs d:=ListLib.app_Znth1 d xs ys i hi

theorem nth_snoc_last {A:Type} (d:A) (xs:List A) (x:A):Znth (Zlength xs) (xs++[x]) d=x:=by
  rw[app_Znth2 d xs [x] (Zlength xs) (by omega),Int.sub_self]
  rfl

theorem prefix_step {A:Type} (xs:List A) (d:A) (i:Int) (hi:0≤i ∧ i<Zlength xs):
    sublist 0 (i+1) xs=sublist 0 i xs++[Znth i xs d]:=by
  rw[sublist_split 0 (i+1) i xs (by omega) (by omega),sublist_single d i xs hi]

theorem prefix_nth {A:Type} (xs:List A) (d:A) (hi i:Int) (hh:0≤i ∧ i<hi ∧ hi≤Zlength xs):
    Znth i (sublist 0 hi xs) d=Znth i xs d:=ListLib.Znth_sublist0 d i hi xs ⟨hh.1,hh.2.1⟩

theorem prefix_length {A:Type} (xs:List A) (i:Int) (hi:0≤i ∧ i≤Zlength xs):Zlength (sublist 0 i xs)=i:=by
  exact ListLib.Zlength_sublist0 i xs hi

theorem pivot_color_step (e:List Edge) (pivot i value:Int) (labels:List Int)
    (hp:PivotColorPrefix e pivot i labels)
    (hv:value=if incidentB pivot (Znth i e (0,0)) then 1 else 2):PivotColorPrefix e pivot (i+1) (labels++[value]):=by
  refine ⟨?_,?_⟩
  · rw[Zlength_app];change Zlength labels+1=i+1;rw[hp.1]
  · intro j hj
    by_cases he:j=i
    · subst j
      have hlast:Znth i (labels++[value]) 0=value:=by rw[←hp.1];exact nth_snoc_last 0 labels value
      rw[hlast]
      exact hv
    · rw[nth_app_first 0 labels [value] j (by have hl:=hp.1;omega)]
      exact hp.2 j (by omega)

theorem replace_length {A:Type} (xs:List A) (i:Int) (x:A):Zlength (replace_Znth i x xs)=Zlength xs:=Zlength_replace_Znth xs i x

theorem update_nth (xs:List Int) (i x value:Int) (hi:0≤i ∧ i<Zlength xs) (hx:0≤x ∧ x<Zlength xs):
    Znth x (replace_Znth i value xs) 0=if x=i then value else Znth x xs 0:=by
  by_cases he:x=i
  · subst x
    rw[if_pos rfl]
    exact Znth_replace_Znth_Same 0 xs i value hi
  · rw[if_neg he]
    exact Znth_replace_Znth_Diff 0 xs i x value hi hx (by omega)

def increment_two (degrees:List Int) (u v:Int):List Int:=
  replace_Znth v (Znth v (replace_Znth u (Znth u degrees 0+1) degrees) 0+1)
    (replace_Znth u (Znth u degrees 0+1) degrees)

theorem degree_snoc (x:Int) (e:List Edge) (p:Edge):
    EdgeDegree x (e++[p])=EdgeDegree x e+(if incidentB x p then 1 else 0):=by
  unfold EdgeDegree
  rw[List.filter_append,List.length_append,Nat.cast_add]
  cases hh:incidentB x p <;> simp only[List.filter_cons,List.filter_nil,hh,Bool.false_eq_true,if_false,if_true,List.length_nil,List.length_cons,Nat.cast_zero,Nat.cast_add,Nat.cast_one,Int.add_zero,Int.zero_add]

theorem degree_prefix_zero (n:Int) (e:List Edge) (hn:0≤n):DegreePrefix n e 0 (List.replicate n.toNat (0:Int)):=by
  constructor
  · change ((List.replicate n.toNat (0:Int)).length:Int)=n
    rw[List.length_replicate]
    omega
  · intro x hx
    have hh:Znth x (List.replicate n.toNat (0:Int)) 0=0:=Znth_repeat 0 n.toNat x
    rw[hh]
    rfl

theorem increment_bounds (xs:List Int) (u b:Int) (hu:0≤u ∧ u<Zlength xs)
    (hb:∀x,0≤x ∧ x<Zlength xs→0≤Znth x xs 0 ∧ Znth x xs 0≤b):
    ∀x,0≤x ∧ x<Zlength xs→0≤Znth x (replace_Znth u (Znth u xs 0+1) xs) 0 ∧ Znth x (replace_Znth u (Znth u xs 0+1) xs) 0≤b+1:=by
  intro x hx
  have h1:=hb x hx
  have h2:=hb u hu
  rw[update_nth xs u x _ hu hx]
  split_ifs <;> omega

theorem increment_two_bounds (n i u v:Int) (degrees:List Int) (hl:Zlength degrees=n)
    (hu:0≤u ∧ u<n) (hv:0≤v ∧ v<n)
    (hb:∀x,0≤x ∧ x<n→0≤Znth x degrees 0 ∧ Znth x degrees 0≤2*i):
    ∀x,0≤x ∧ x<n→0≤Znth x (increment_two degrees u v) 0 ∧ Znth x (increment_two degrees u v) 0≤2*(i+1):=by
  have h1:=increment_bounds degrees u (2*i) (by omega) (by intro x hx;exact hb x (by omega))
  have hlen:Zlength (replace_Znth u (Znth u degrees 0+1) degrees)=n:=by rw[replace_length,hl]
  have h2:=increment_bounds (replace_Znth u (Znth u degrees 0+1) degrees) v (2*i+1) (by omega)
    (by intro x hx;exact h1 x (by omega))
  intro x hx
  have hh:=h2 x (by omega)
  change 0≤Znth x (increment_two degrees u v) 0 ∧ Znth x (increment_two degrees u v) 0≤2*i+1+1 at hh
  omega

theorem degree_prefix_step (n i u v:Int) (e:List Edge) (degrees:List Int) (hp:Pre n e)
    (hi:0≤i ∧ i<Zlength e) (hd:DegreePrefix n e i degrees) (he:Znth i e (0,0)=(u,v)):
    DegreePrefix n e (i+1) (increment_two degrees u v):=by
  have hedge:=hp.2.2.2.1 _ (nth_mem e (0,0) i hi)
  rw[he] at hedge
  dsimp only at hedge
  have hu:0≤u ∧ u<Zlength degrees:=by have hl:=hd.1;omega
  have hv:0≤v ∧ v<Zlength degrees:=by have hl:=hd.1;omega
  have hlen:Zlength (replace_Znth u (Znth u degrees 0+1) degrees)=Zlength degrees:=replace_length _ _ _
  constructor
  · unfold increment_two
    rw[replace_length,replace_length]
    exact hd.1
  · intro x hx
    have hx':0≤x ∧ x<Zlength degrees:=by have hl:=hd.1;omega
    rw[prefix_step e (0,0) i hi,he,degree_snoc,←hd.2 x hx]
    unfold increment_two
    rw[update_nth _ v x _ (by omega) (by omega),update_nth degrees u v _ hu hv,update_nth degrees u x _ hu hx']
    have hneq:u≠v:=hedge.2.2
    have hvu:v≠u:=by omega
    rw[if_neg hvu]
    by_cases hxu:x=u
    · subst x
      rw[if_neg hneq,if_pos rfl]
      have hb:incidentB u (u,v)=true:=(incidentB_iff _ _).mpr (Or.inl rfl)
      rw[hb,if_pos rfl]
    · by_cases hxv:x=v
      · subst x
        rw[if_pos rfl]
        have hb:incidentB v (u,v)=true:=(incidentB_iff _ _).mpr (Or.inr rfl)
        rw[hb,if_pos rfl]
      · rw[if_neg hxv,if_neg hxu]
        have hb:incidentB x (u,v)≠true:=by intro hb;have hh:=(incidentB_iff _ _).mp hb;unfold Incident at hh;dsimp only at hh;omega
        rw[if_neg hb,Int.add_zero]

theorem first_prefix_iff (e:List Edge) (i h:Int) (hi:0≤i ∧ i≤Zlength e):
    IsFirstIncident (sublist 0 i e) h↔(0≤h ∧ h<i) ∧ Incident 0 (Znth h e (0,0)) ∧ ∀j,0≤j ∧ j<h→¬Incident 0 (Znth j e (0,0)):=by
  unfold IsFirstIncident
  rw[prefix_length e i hi]
  constructor
  · rintro ⟨hh,hinc,hbefore⟩
    rw[prefix_nth e (0,0) i h (by omega)] at hinc
    refine ⟨hh,hinc,?_⟩
    intro j hj
    have hb:=hbefore j hj
    rw[prefix_nth e (0,0) i j (by omega)] at hb
    exact hb
  · rintro ⟨hh,hinc,hbefore⟩
    refine ⟨hh,?_,?_⟩
    · rw[prefix_nth e (0,0) i h (by omega)]
      exact hinc
    · intro j hj
      rw[prefix_nth e (0,0) i j (by omega)]
      exact hbefore j hj

theorem complete_first_step (e:List Edge) (i:Int) (labels:List Int) (hi:0≤i ∧ i<Zlength e)
    (hp:CompleteColorPrefix e i 1 labels) (hinc:Incident 0 (Znth i e (0,0))):
    CompleteColorPrefix e (i+1) 0 (labels++[1]):=by
  have hnone:∀j,0≤j ∧ j<i→¬Incident 0 (Znth j e (0,0)) ∧ Znth j labels 0=3:=by
    rcases hp.2 with ⟨_,hn⟩|⟨he,_⟩
    · exact hn
    · omega
  refine ⟨?_,Or.inr ⟨rfl,i,?_,?_⟩⟩
  · rw[Zlength_app];change Zlength labels+1=i+1;rw[hp.1]
  · apply (first_prefix_iff e (i+1) i (by omega)).mpr
    exact ⟨by omega,hinc,fun j hj=>(hnone j hj).1⟩
  · intro j hj
    by_cases he:j=i
    · subst j
      have hlast:Znth i (labels++[1]) 0=1:=by rw[←hp.1];exact nth_snoc_last 0 labels 1
      rw[hlast,if_pos rfl]
    · rw[nth_app_first 0 labels [1] j (by have hl:=hp.1;omega),if_neg he]
      have hh:=hnone j (by omega)
      have hb:incidentB 0 (Znth j e (0,0))≠true:=by intro hb;exact hh.1 ((incidentB_iff _ _).mp hb)
      rw[if_neg hb]
      exact hh.2

theorem complete_later_step (e:List Edge) (i:Int) (labels:List Int) (hi:0≤i ∧ i<Zlength e)
    (hp:CompleteColorPrefix e i 0 labels) (hinc:Incident 0 (Znth i e (0,0))):
    CompleteColorPrefix e (i+1) 0 (labels++[2]):=by
  obtain ⟨h,hfirst,hform⟩:(∃h,IsFirstIncident (sublist 0 i e) h ∧ ∀j,0≤j ∧ j<i→Znth j labels 0=if j=h then 1 else if incidentB 0 (Znth j e (0,0)) then 2 else 3):=by
    rcases hp.2 with ⟨he,_⟩|⟨_,h,hfirst,hform⟩
    · omega
    · exact ⟨h,hfirst,hform⟩
  have hfirst':=(first_prefix_iff e i h (by omega)).mp hfirst
  refine ⟨?_,Or.inr ⟨rfl,h,?_,?_⟩⟩
  · rw[Zlength_app];change Zlength labels+1=i+1;rw[hp.1]
  · apply (first_prefix_iff e (i+1) h (by omega)).mpr
    exact ⟨by have hh:=hfirst'.1;omega,hfirst'.2⟩
  · intro j hj
    by_cases he:j=i
    · subst j
      have hlast:Znth i (labels++[2]) 0=2:=by rw[←hp.1];exact nth_snoc_last 0 labels 2
      have hih:i≠h:=by have hh:=hfirst'.1;omega
      rw[hlast,if_neg hih,if_pos ((incidentB_iff _ _).mpr hinc)]
    · rw[nth_app_first 0 labels [2] j (by have hl:=hp.1;omega)]
      exact hform j (by omega)

theorem complete_nonincident_step (e:List Edge) (i first:Int) (labels:List Int) (hi:0≤i ∧ i<Zlength e)
    (hp:CompleteColorPrefix e i first labels) (hinc:¬Incident 0 (Znth i e (0,0))):
    CompleteColorPrefix e (i+1) first (labels++[3]):=by
  have hlast:Znth i (labels++[3]) 0=3:=by rw[←hp.1];exact nth_snoc_last 0 labels 3
  refine ⟨?_,?_⟩
  · rw[Zlength_app];change Zlength labels+1=i+1;rw[hp.1]
  · rcases hp.2 with ⟨hfirst,hnone⟩|⟨hfirst,h,hfirstincident,hform⟩
    · apply Or.inl
      refine ⟨hfirst,?_⟩
      intro j hj
      by_cases he:j=i
      · subst j;exact ⟨hinc,hlast⟩
      · rw[nth_app_first 0 labels [3] j (by have hl:=hp.1;omega)]
        exact hnone j (by omega)
    · have hfirst':=(first_prefix_iff e i h (by omega)).mp hfirstincident
      apply Or.inr
      refine ⟨hfirst,h,?_,?_⟩
      · apply (first_prefix_iff e (i+1) h (by omega)).mpr
        exact ⟨by have hh:=hfirst'.1;omega,hfirst'.2⟩
      · intro j hj
        by_cases he:j=i
        · subst j
          have hih:i≠h:=by have hh:=hfirst'.1;omega
          have hb:incidentB 0 (Znth i e (0,0))≠true:=by intro hb;exact hinc ((incidentB_iff _ _).mp hb)
          rw[hlast,if_neg hih,if_neg hb]
        · rw[nth_app_first 0 labels [3] j (by have hl:=hp.1;omega)]
          exact hform j (by omega)

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_lib
