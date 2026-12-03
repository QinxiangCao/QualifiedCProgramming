import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Codeforces.GraphInstances
import GraphLib.reachable.bfs_dist
import MaxMinLib.MaxMin
import AUXLib.MonotonicList
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Nodup
import ListLib.General.Length
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_lib
open AUXLib GraphLib MaxMinLib SimpleC.EE.LLM_bench.Codeforces.GraphInstances
set_option maxHeartbeats 400000
noncomputable local instance (P:Prop):Decidable P:=Classical.propDecidable P

def TownGraph (n:Int) (e:List (Int×Int)):ZGraph:=⟨fun x=>1≤x ∧ x≤n,fun x y=>(x,y)∈e ∨ (y,x)∈e⟩
inductive Walk (g:ZGraph):Int→Int→Int→Prop
| zero (u:Int):Walk g u u 0
| snoc (u w v d:Int):Walk g u w d→step g w v→Walk g u v (d+1)
def MinValue (P:Int→Prop) (d:Int):Prop:=min_value_of_subset (·≤·) P id d
def Distance (n:Int) (e:List (Int×Int)) (u v d:Int):Prop:=
  (1≤u ∧ u≤n) ∧ (1≤v ∧ v≤n) ∧ MinValue (Walk (TownGraph n e) u v) d
def TypeDistance (n:Int) (e:List (Int×Int)) (goods:List Int) (town typ d:Int):Prop:=
  MinValue (fun q=>∃src,(1≤src ∧ src≤n) ∧ Znth (src-1) goods 0=typ ∧ Distance n e town src q) d
def TypeChoice (s:Int) (types:List Int):Prop:=Zlength types=s ∧ types.Nodup ∧ Forall (fun x=>1≤x) types
def FairCost (n s:Int) (e:List (Int×Int)) (goods:List Int) (town cost:Int):Prop:=
  ∃types ds:List Int,TypeChoice s types ∧ Zlength ds=s ∧
    (∀i,0≤i ∧ i<s→TypeDistance n e goods town (Znth i types 0) (Znth i ds 0)) ∧ cost=ds.sum
def Pre (k s:Int) (e:List (Int×Int)) (goods:List Int):Prop:=
  (∀typ,1≤typ ∧ typ≤k→typ∈goods) ∧ connected (TownGraph (Zlength goods) e) ∧
  ∀p q,p∈e→q∈e→(p=q ∨ p=(q.2,q.1))→p=q
def Spec (k s:Int) (e:List (Int×Int)) (goods out:List Int):Prop:=
  Zlength out=Zlength goods ∧ ∀i,0≤i ∧ i<Zlength goods→MinValue (FairCost (Zlength goods) s e goods (i+1)) (Znth i out 0)
def SrcSet (n:Int) (goods:List Int) (c u:Int):Prop:=(1≤u ∧ u≤n) ∧ Znth (u-1) goods 0=c
def MReach (n:Int) (e:List (Int×Int)) (goods:List Int) (c v d:Int):Prop:=
  ∃u,SrcSet n goods c u ∧ Walk (TownGraph n e) u v d
def BfsDist (n:Int) (e:List (Int×Int)) (goods:List Int) (c v d:Int):Prop:=
  MReach n e goods c v d ∧ ∀q,MReach n e goods c v q→d≤q
def ArcFrom (edges:List (Int×Int)) (j:Int):Int:=if j%2=0 then (Znth (j/2) edges (0,0)).1 else (Znth (j/2) edges (0,0)).2
def ArcTo (edges:List (Int×Int)) (j:Int):Int:=if j%2=0 then (Znth (j/2) edges (0,0)).2 else (Znth (j/2) edges (0,0)).1
inductive AdjChain (nx:List Int):Int→List Int→Prop
| nil:AdjChain nx (-1) []
| cons (j:Int) (l:List Int):(0≤j ∧ j<Zlength nx)→AdjChain nx (Znth j nx 0) l→AdjChain nx j (j::l)
def AdjListAt (done:Int) (edges:List (Int×Int)) (hd nx:List Int) (u:Int) (l:List Int):Prop:=
  AdjChain nx (Znth (u-1) hd 0) l ∧ l.Nodup ∧
  (∀j,j∈l→(0≤j ∧ j<2*done) ∧ ArcFrom edges j=u) ∧
  (∀j,0≤j ∧ j<2*done→ArcFrom edges j=u→j∈l)
def AdjBuild (n done:Int) (edges:List (Int×Int)) (hd nx tlst:List Int):Prop:=
  Zlength hd=n ∧ Zlength nx=2*done ∧ Zlength tlst=2*done ∧
  (∀j,0≤j ∧ j<2*done→Znth j tlst 0=ArcTo edges j) ∧
  (∀j,0≤j ∧ j<2*done→Znth j nx 0=(-1) ∨ (0≤Znth j nx 0 ∧ Znth j nx 0<2*done)) ∧
  (∀u,1≤u ∧ u≤n→Znth (u-1) hd 0=(-1) ∨ (0≤Znth (u-1) hd 0 ∧ Znth (u-1) hd 0<2*done)) ∧
  (∀u,1≤u ∧ u≤n→∃l,AdjListAt done edges hd nx u l)
def BfsCore (n:Int) (e:List (Int×Int)) (goods:List Int) (c:Int) (Q dl:List Int):Prop:=
  (∀i,0≤i ∧ i<Zlength Q→1≤Znth i Q 0 ∧ Znth i Q 0≤n) ∧ Q.Nodup ∧
  (∀v,1≤v ∧ v≤n→(v∈Q↔0≤Znth v dl 0)) ∧
  (∀v,1≤v ∧ v≤n→v∉Q→Znth v dl 0=(-1)) ∧
  (∀i,0≤i ∧ i<Zlength Q→MReach n e goods c (Znth i Q 0) (Znth (Znth i Q 0) dl 0)) ∧
  (∀i j,0≤i→i≤j→j<Zlength Q→Znth (Znth i Q 0) dl 0≤Znth (Znth j Q 0) dl 0) ∧
  (∀i,0≤i ∧ i<Zlength Q→0≤Znth (Znth i Q 0) dl 0 ∧ Znth (Znth i Q 0) dl 0≤i) ∧
  (∀v,1≤v ∧ v≤n→Znth (v-1) goods 0=c→v∈Q ∧ Znth v dl 0=0)
def BfsExpanded (n:Int) (e:List (Int×Int)) (Q dl:List Int) (qh:Int):Prop:=
  ∀i w,0≤i ∧ i<qh→1≤w ∧ w≤n→((Znth i Q 0,w)∈e ∨ (w,Znth i Q 0)∈e)→
    w∈Q ∧ Znth w dl 0≤Znth (Znth i Q 0) dl 0+1
def BfsBounded (Q dl:List Int) (b:Int):Prop:=∀j,0≤j ∧ j<Zlength Q→Znth (Znth j Q 0) dl 0≤b
def BfsScan (done:Int) (edges:List (Int×Int)) (nx tlst Q dl:List Int) (u cur:Int):Prop:=
  ∃lrem,AdjChain nx cur lrem ∧
    (∀j,j∈lrem→(0≤j ∧ j<2*done) ∧ ArcFrom edges j=u) ∧
    (∀j,0≤j ∧ j<2*done→ArcFrom edges j=u→j∉lrem→
      Znth j tlst 0∈Q ∧ Znth (Znth j tlst 0) dl 0≤Znth u dl 0+1)
def BfsRows (n:Int) (e:List (Int×Int)) (goods:List Int) (rows:List (List Int)) (done:Int):Prop:=
  ∀c v,1≤c ∧ c<done→1≤v ∧ v≤n→
    (0≤Znth v (Znth c rows []) 0 ∧ Znth v (Znth c rows []) 0≤n-1) ∧
    BfsDist n e goods c v (Znth v (Znth c rows []) 0)
def TmpPrefix (n:Int) (e:List (Int×Int)) (goods:List Int) (v:Int) (tmpl:List Int) (done:Int):Prop:=
  ∀j,0≤j ∧ j<done→(0≤Znth j tmpl 0 ∧ Znth j tmpl 0≤n-1) ∧ BfsDist n e goods (j+1) v (Znth j tmpl 0)
def OutPrefix (n s:Int) (e:List (Int×Int)) (goods out:List Int) (done:Int):Prop:=
  ∀i,0≤i ∧ i<done→MinValue (FairCost n s e goods (i+1)) (Znth i out 0)
def NxtRange (done:Int) (nx:List Int):Prop:=∀j,0≤j ∧ j<2*done→-1≤Znth j nx 0 ∧ Znth j nx 0<2*done
def ArcToRange (n done:Int) (tlst:List Int):Prop:=∀j,0≤j ∧ j<2*done→1≤Znth j tlst 0 ∧ Znth j tlst 0≤n
def BfsRowResult (n:Int) (e:List (Int×Int)) (goods:List Int) (c:Int) (dl:List Int):Prop:=
  ∀v,1≤v ∧ v≤n→(Znth v dl 0=(-1) ∧ ¬∃q,MReach n e goods c v q) ∨
    ((0≤Znth v dl 0 ∧ Znth v dl 0≤n-1) ∧ BfsDist n e goods c v (Znth v dl 0))
def BfsInit (n:Int) (goods:List Int) (c:Int) (Q dl:List Int) (done:Int):Prop:=
  Q.Nodup ∧
  (∀w,1≤w ∧ w<done→Znth (w-1) goods 0=c→w∈Q ∧ Znth w dl 0=0) ∧
  (∀w,1≤w ∧ w<done→Znth (w-1) goods 0≠c→Znth w dl 0=(-1)) ∧
  (∀w,done≤w ∧ w≤n→Znth w dl 0=(-1)) ∧
  (∀i,0≤i ∧ i<Zlength Q→(1≤Znth i Q 0 ∧ Znth i Q 0<done) ∧
    Znth (Znth i Q 0-1) goods 0=c ∧ Znth (Znth i Q 0) dl 0=0)
def ZSum (l:List Int):Int:=l.sum

theorem min_iff (P:Int→Prop) (d:Int):MinValue P d↔P d ∧ ∀q,P q→d≤q:=by
  constructor
  · rintro ⟨a,⟨ha,hm⟩,he⟩;change a=d at he;subst a;exact ⟨ha,hm⟩
  · rintro ⟨ha,hm⟩;exact ⟨d,⟨ha,hm⟩,rfl⟩
theorem step_iff (n:Int) (e:List (Int×Int)) (u v:Int):
    step (TownGraph n e) u v↔((u,v)∈e ∨ (v,u)∈e) ∧ (1≤u ∧ u≤n) ∧ (1≤v ∧ v≤n):=by
  constructor
  · rintro ⟨p,h⟩;exact h.2.2
  · intro h;exact ⟨(u,v),rfl,rfl,h⟩
theorem step_sym (n:Int) (e:List (Int×Int)) (u v:Int) (h:step (TownGraph n e) u v):step (TownGraph n e) v u:=by
  obtain ⟨he,hu,hv⟩:=(step_iff n e u v).mp h
  exact (step_iff n e v u).mpr ⟨he.symm,hv,hu⟩
theorem walk_nonneg {g:ZGraph} {u v d:Int} (h:Walk g u v d):0≤d:=by
  induction h with
  | zero=>omega
  | snoc w v d hp hs ih=>omega
theorem walk_front {g:ZGraph} {u v w d:Int} (hs:step g u v) (hp:Walk g v w d):Walk g u w (d+1):=by
  induction hp with
  | zero=>exact Walk.snoc _ _ _ _ (Walk.zero _) hs
  | snoc w z d hp he ih=>exact Walk.snoc _ _ _ _ ih he
theorem walk_sym {n:Int} {e:List (Int×Int)} {u v d:Int} (h:Walk (TownGraph n e) u v d):Walk (TownGraph n e) v u d:=by
  induction h with
  | zero=>exact Walk.zero _
  | snoc w v d hp hs ih=>exact walk_front (step_sym n e w v hs) ih
theorem walk_of_nat {g:ZGraph} {u v:Int} {d:Nat} (h:path_of_len g u v d):Walk g u v d:=by
  induction h with
  | pol_0=>exact Walk.zero _
  | pol_S w v d hp hs ih=>simpa only[Nat.cast_add,Nat.cast_one] using Walk.snoc u w v d ih hs
theorem walk_to_nat {g:ZGraph} {u v d:Int} (h:Walk g u v d):path_of_len g u v d.toNat:=by
  induction h with
  | zero=>exact path_of_len.pol_0 _
  | snoc w v d hp hs ih=>
    have hn:=walk_nonneg hp
    rw[Int.toNat_add hn (by omega)]
    exact path_of_len.pol_S u w v d.toNat ih hs
theorem walk_min {g:ZGraph} {u v d:Int} (h:Walk g u v d):∃q,MinValue (Walk g u v) q ∧ q≤d:=by
  obtain ⟨q,hq,hqd⟩:=path_of_len_min g u v d.toNat (walk_to_nat h)
  refine ⟨q,(min_iff _ _).mpr ⟨walk_of_nat hq.1,?_⟩,?_⟩
  · intro r hr;have hb:=hq.2 r.toNat (walk_to_nat hr);have hn:=walk_nonneg hr;omega
  · have hn:=walk_nonneg h;omega
theorem BfsDist_unique (n:Int) (e:List (Int×Int)) (goods:List Int) (c v d1 d2:Int)
    (h1:BfsDist n e goods c v d1) (h2:BfsDist n e goods c v d2):d1=d2:=by
  exact le_antisymm (h1.2 d2 h2.1) (h2.2 d1 h1.1)
theorem type_distance_iff (n:Int) (e:List (Int×Int)) (goods:List Int) (v c d:Int) (hv:1≤v ∧ v≤n):
    TypeDistance n e goods v c d↔BfsDist n e goods c v d:=by
  unfold TypeDistance
  rw[min_iff]
  constructor
  · rintro ⟨⟨src,hs,hg,_,_,hd⟩,hm⟩
    obtain ⟨hp,hmin⟩:=(min_iff _ _).mp hd
    refine ⟨⟨src,⟨hs,hg⟩,walk_sym hp⟩,?_⟩
    rintro q ⟨u,hu,hpath⟩
    obtain ⟨r,hr,hrq⟩:=walk_min (walk_sym hpath)
    exact le_trans (hm r ⟨u,hu.1,hu.2,hv,hu.1,hr⟩) hrq
  · rintro ⟨⟨src,hs,hp⟩,hm⟩
    refine ⟨⟨src,hs.1,hs.2,hv,hs.1,(min_iff _ _).mpr ⟨walk_sym hp,?_⟩⟩,?_⟩
    · intro q hq;exact hm q ⟨src,hs,walk_sym hq⟩
    · rintro q ⟨u,hu,hg,_,_,hq⟩
      exact hm q ⟨u,⟨hu,hg⟩,walk_sym ((min_iff _ _).mp hq).1⟩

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
theorem push_length {A:Type} (xs:List A) (x:A):Zlength (xs++[x])=Zlength xs+1:=by
  change ((xs++[x]).length:Int)=(xs.length:Int)+1
  simp only[List.length_append,List.length_singleton,Nat.cast_add,Nat.cast_one]
theorem push_old {A:Type} (xs:List A) (x d:A) (i:Int) (hi:0≤i ∧ i<Zlength xs):Znth i (xs++[x]) d=Znth i xs d:=ListLib.app_Znth1 d xs [x] i hi
theorem push_last {A:Type} (xs:List A) (x d:A):Znth (Zlength xs) (xs++[x]) d=x:=by
  rw[app_Znth2 d xs [x] (Zlength xs) (by omega),sub_self]
  rfl
theorem core_member (n:Int) (e:List (Int×Int)) (goods:List Int) (c:Int) (Q dl:List Int)
    (hc:BfsCore n e goods c Q dl) (v:Int) (hv:v∈Q):1≤v ∧ v≤n:=by
  obtain ⟨i,hi,hil,he⟩:=mem_nth Q 0 v hv
  simpa only[he] using hc.1 i ⟨hi,hil⟩
theorem queue_room (n:Int) (Q:List Int) (w:Int) (hnd:Q.Nodup)
    (hr:∀v,v∈Q→1≤v ∧ v≤n) (hw:1≤w ∧ w≤n) (hnot:w∉Q):Zlength Q<n:=by
  have hsub:Q++[w]⊆(List.range n.toNat).map (fun i:Nat=>(i:Int)+1):=by
    intro x hx
    have hb:1≤x ∧ x≤n:=by
      rcases List.mem_append.mp hx with hx|hx
      · exact hr x hx
      · have he:x=w:=by simpa only[List.mem_singleton] using hx
        simpa only[he] using hw
    apply List.mem_map.mpr
    refine ⟨(x-1).toNat,List.mem_range.mpr (by omega),?_⟩
    omega
  have hnod:(Q++[w]).Nodup:=List.nodup_append.mpr ⟨hnd,by simp only[List.nodup_cons,List.not_mem_nil,List.nodup_nil,not_false_eq_true,and_self],by
    intro a ha b hb he
    have hb':b=w:=by simpa only[List.mem_singleton] using hb
    exact hnot (hb' ▸ he ▸ ha)⟩
  have hlen:=(hnod.subperm hsub).length_le
  simp only[List.length_append,List.length_singleton,List.length_map,List.length_range] at hlen
  change (Q.length:Int)<n
  omega
theorem reach_queue (n:Int) (e:List (Int×Int)) (goods:List Int) (c:Int) (Q dl:List Int)
    (hc:BfsCore n e goods c Q dl) (he:BfsExpanded n e Q dl (Zlength Q))
    (x y q:Int) (hp:Walk (TownGraph n e) x y q) (hs:SrcSet n goods c x) (hy:1≤y ∧ y≤n):
    y∈Q ∧ Znth y dl 0≤q:=by
  induction hp with
  | zero=>
    have h:=hc.2.2.2.2.2.2.2 _ hs.1 hs.2
    exact ⟨h.1,by omega⟩
  | snoc w y d hp hstep ih=>
    obtain ⟨hed,hw,hy'⟩:=(step_iff n e w y).mp hstep
    obtain ⟨hin,hb⟩:=ih hw
    obtain ⟨i,hi,hil,hir⟩:=mem_nth Q 0 w hin
    have hh:=he i y ⟨hi,hil⟩ hy
    rw[hir] at hh
    have hf:=hh hed
    exact ⟨hf.1,by omega⟩
theorem bfs_result (n:Int) (e:List (Int×Int)) (goods:List Int) (c:Int) (Q dl:List Int)
    (hlen:Zlength Q≤n) (hc:BfsCore n e goods c Q dl) (he:BfsExpanded n e Q dl (Zlength Q)):
    BfsRowResult n e goods c dl:=by
  intro v hv
  by_cases hin:v∈Q
  · obtain ⟨i,hi,hil,hir⟩:=mem_nth Q 0 v hin
    have hb:=hc.2.2.2.2.2.2.1 i ⟨hi,hil⟩
    have hp:=hc.2.2.2.2.1 i ⟨hi,hil⟩
    rw[hir] at hb hp
    refine Or.inr ⟨⟨hb.1,by omega⟩,hp,?_⟩
    rintro q ⟨u,hu,hq⟩
    exact (reach_queue n e goods c Q dl hc he u v q hq hu hv).2
  · refine Or.inl ⟨hc.2.2.2.1 v hv hin,?_⟩
    rintro ⟨q,u,hu,hq⟩
    exact hin (reach_queue n e goods c Q dl hc he u v q hq hu hv).1
theorem source_reachable (k s n:Int) (e:List (Int×Int)) (goods:List Int) (c v:Int)
    (hp:Pre k s e goods) (hn:n=Zlength goods) (hc:1≤c ∧ c≤k) (hv:1≤v ∧ v≤n):
    ∃q,MReach n e goods c v q:=by
  obtain ⟨i,hi,hil,hir⟩:=mem_nth goods 0 c (hp.1 c hc)
  have hr:reachable (TownGraph n e) (i+1) v:=by
    rw[hn]
    apply hp.2.1 <;> change 1≤_ ∧ _≤Zlength goods <;> omega
  obtain ⟨d,hd⟩:=reachable_path_of_len (TownGraph n e) (i+1) v hr
  refine ⟨d,i+1,⟨⟨by omega,by omega⟩,?_⟩,walk_of_nat hd⟩
  simpa only[add_sub_cancel_right] using hir
theorem bfs_total (k s n:Int) (e:List (Int×Int)) (goods:List Int) (c v:Int) (dl:List Int)
    (hp:Pre k s e goods) (hn:n=Zlength goods) (hc:1≤c ∧ c≤k) (hv:1≤v ∧ v≤n)
    (hr:BfsRowResult n e goods c dl):
    (0≤Znth v dl 0 ∧ Znth v dl 0≤n-1) ∧ BfsDist n e goods c v (Znth v dl 0):=by
  rcases hr v hv with h|h
  · exact (h.2 (source_reachable k s n e goods c v hp hn hc hv)).elim
  · exact h
theorem init_core (n:Int) (e:List (Int×Int)) (goods:List Int) (c:Int) (Q dl:List Int)
    (hi:BfsInit n goods c Q dl (n+1)):
    BfsCore n e goods c Q dl ∧ BfsExpanded n e Q dl 0:=by
  obtain ⟨hnd,hsrc,hother,hrest,hmem⟩:=hi
  have hb:∀i,0≤i ∧ i<Zlength Q→1≤Znth i Q 0 ∧ Znth i Q 0≤n:=by
    intro i hi;have hh:=(hmem i hi).1;omega
  have hz:∀i,0≤i ∧ i<Zlength Q→Znth (Znth i Q 0) dl 0=0:=fun i hi=>(hmem i hi).2.2
  have hq:∀v,v∈Q→Znth v dl 0=0:=by
    intro v hv;obtain ⟨i,hi,hil,he⟩:=mem_nth Q 0 v hv
    simpa only[he] using hz i ⟨hi,hil⟩
  have hminus:∀v,1≤v ∧ v≤n→v∉Q→Znth v dl 0=(-1):=by
    intro v hv hn
    apply hother v (by omega)
    intro hg;exact hn (hsrc v (by omega) hg).1
  refine ⟨⟨hb,hnd,?_,hminus,?_,?_,?_,?_⟩,?_⟩
  · intro v hv;constructor
    · intro hin;rw[hq v hin]
    · intro h;by_contra hn;have hm:=hminus v hv hn;omega
  · intro i hi
    rw[hz i hi]
    exact ⟨Znth i Q 0,⟨hb i hi,(hmem i hi).2.1⟩,Walk.zero _⟩
  · intro i j hi hij hj;rw[hz i (by omega),hz j (by omega)]
  · intro i hi;rw[hz i hi];exact ⟨le_refl _,hi.1⟩
  · intro v hv hg;exact hsrc v (by omega) hg
  · intro i w hi;omega
theorem init_nil (n:Int) (goods:List Int) (c:Int) (dl:List Int)
    (hz:∀w,1≤w ∧ w≤n→Znth w dl 0=(-1)):BfsInit n goods c [] dl 1:=by
  refine ⟨List.nodup_nil,?_,?_,hz,?_⟩
  · intro w hw;omega
  · intro w hw;omega
  · intro i hi;change 0≤i ∧ i<0 at hi;omega
theorem init_skip (n:Int) (goods:List Int) (c:Int) (Q dl:List Int) (v:Int)
    (hi:BfsInit n goods c Q dl v) (hg:Znth (v-1) goods 0≠c) (hv:1≤v ∧ v≤n):
    BfsInit n goods c Q dl (v+1):=by
  obtain ⟨hnd,hs,ho,hr,hm⟩:=hi
  refine ⟨hnd,?_,?_,?_,?_⟩
  · intro w hw hwg
    by_cases he:w=v
    · exact (hg (he ▸ hwg)).elim
    · exact hs w (by omega) hwg
  · intro w hw hwg
    by_cases he:w=v
    · subst w;exact hr v ⟨le_refl _,hv.2⟩
    · exact ho w (by omega) hwg
  · intro w hw;exact hr w (by omega)
  · intro i hi;have hh:=hm i hi;exact ⟨⟨hh.1.1,by omega⟩,hh.2⟩
theorem init_push (n:Int) (goods:List Int) (c:Int) (Q dl:List Int) (v:Int)
    (hi:BfsInit n goods c Q dl v) (hg:Znth (v-1) goods 0=c) (hv:1≤v ∧ v≤n)
    (hdl:n<Zlength dl):BfsInit n goods c (Q++[v]) (replace_Znth v 0 dl) (v+1):=by
  obtain ⟨hnd,hs,ho,hr,hm⟩:=hi
  have hn:v∉Q:=by
    intro hin;obtain ⟨i,hi,hil,he⟩:=mem_nth Q 0 v hin
    have hh:=(hm i ⟨hi,hil⟩).1;rw[he] at hh;omega
  have hsame:Znth v (replace_Znth v 0 dl) 0=0:=Znth_replace_Znth_Same 0 dl v 0 (by omega)
  have hdiff:∀w,1≤w ∧ w≤n→w≠v→Znth w (replace_Znth v 0 dl) 0=Znth w dl 0:=by
    intro w hb hw;exact Znth_replace_Znth_Diff 0 dl v w 0 (by omega) (by omega) (Ne.symm hw)
  refine ⟨List.nodup_append.mpr ⟨hnd,by simp only[List.nodup_cons,List.not_mem_nil,List.nodup_nil,not_false_eq_true,and_self],?_⟩,?_,?_,?_,?_⟩
  · intro a ha b hb he
    have hb':b=v:=by simpa only[List.mem_singleton] using hb
    exact hn (hb' ▸ he ▸ ha)
  · intro w hw hwg
    by_cases he:w=v
    · subst w;exact ⟨List.mem_append_right _ (List.mem_singleton_self _),hsame⟩
    · have hh:=hs w (by omega) hwg
      exact ⟨List.mem_append_left _ hh.1,(hdiff w (by omega) he).trans hh.2⟩
  · intro w hw hwg
    have he:w≠v:=by intro he;exact hwg (he ▸ hg)
    exact (hdiff w (by omega) he).trans (ho w (by omega) hwg)
  · intro w hw;rw[hdiff w (by omega) (by omega)];exact hr w (by omega)
  · intro i hi
    rw[push_length] at hi
    by_cases hil:i<Zlength Q
    · rw[push_old Q v 0 i ⟨hi.1,hil⟩]
      have hh:=hm i ⟨hi.1,hil⟩
      refine ⟨⟨hh.1.1,by omega⟩,hh.2.1,?_⟩
      rw[hdiff _ (by omega) (by omega)]
      exact hh.2.2
    · have he:i=Zlength Q:=by omega
      rw[he,push_last]
      exact ⟨⟨hv.1,by omega⟩,hg,hsame⟩

theorem core_notin (n:Int) (e:List (Int×Int)) (goods:List Int) (c:Int) (Q dl:List Int)
    (hc:BfsCore n e goods c Q dl) (w:Int) (hw:1≤w ∧ w≤n) (hneg:Znth w dl 0<0):w∉Q:=by
  intro hin;have h:=(hc.2.2.1 w hw).mp hin;omega
theorem write_frame (n:Int) (e:List (Int×Int)) (goods:List Int) (c:Int) (Q dl:List Int)
    (hc:BfsCore n e goods c Q dl) (w val:Int) (hw:1≤w ∧ w≤n) (hneg:Znth w dl 0<0)
    (hlen:n<Zlength dl) (v:Int) (hv:v∈Q):Znth v (replace_Znth w val dl) 0=Znth v dl 0:=by
  have hb:=core_member n e goods c Q dl hc v hv
  have hn:=core_notin n e goods c Q dl hc w hw hneg
  exact Znth_replace_Znth_Diff 0 dl w v val (by omega) (by omega) (by intro he;exact hn (he ▸ hv))
theorem core_push (n:Int) (e:List (Int×Int)) (goods:List Int) (c:Int) (Q dl:List Int) (u w:Int)
    (hlen:n<Zlength dl) (hc:BfsCore n e goods c Q dl) (hb:BfsBounded Q dl (Znth u dl 0+1))
    (hu:u∈Q) (hw:1≤w ∧ w≤n) (hneg:Znth w dl 0<0) (hroom:Znth u dl 0+1≤Zlength Q)
    (hmr:MReach n e goods c w (Znth u dl 0+1)):
    BfsCore n e goods c (Q++[w]) (replace_Znth w (Znth u dl 0+1) dl):=by
  have hun:=core_member n e goods c Q dl hc u hu
  have hnot:=core_notin n e goods c Q dl hc w hw hneg
  have hdu:0≤Znth u dl 0:=(hc.2.2.1 u hun).mp hu
  have hsame:=Znth_replace_Znth_Same 0 dl w (Znth u dl 0+1) (by omega)
  have hframe:=write_frame n e goods c Q dl hc w (Znth u dl 0+1) hw hneg hlen
  have hdiff:∀v,1≤v ∧ v≤n→v≠w→Znth v (replace_Znth w (Znth u dl 0+1) dl) 0=Znth v dl 0:=by
    intro v hv hn;exact Znth_replace_Znth_Diff 0 dl w v _ (by omega) (by omega) (Ne.symm hn)
  obtain ⟨hr,hnd,hmem,hminus,hreal,hmono,hidx,hsrc⟩:=hc
  have hread:∀i,0≤i ∧ i<Zlength Q→
      Znth (Znth i (Q++[w]) 0) (replace_Znth w (Znth u dl 0+1) dl) 0=Znth (Znth i Q 0) dl 0:=by
    intro i hi;rw[push_old Q w 0 i hi,hframe _ (nth_mem Q 0 i hi)]
  have hlast:Znth (Znth (Zlength Q) (Q++[w]) 0) (replace_Znth w (Znth u dl 0+1) dl) 0=Znth u dl 0+1:=by
    rw[push_last,hsame]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i hi;rw[push_length] at hi
    by_cases hil:i<Zlength Q
    · rw[push_old Q w 0 i ⟨hi.1,hil⟩];exact hr i ⟨hi.1,hil⟩
    · rw[show i=Zlength Q by omega,push_last];exact hw
  · apply List.nodup_append.mpr
    refine ⟨hnd,by simp only[List.nodup_cons,List.not_mem_nil,List.nodup_nil,not_false_eq_true,and_self],?_⟩
    intro a ha b hb he
    have hbw:b=w:=by simpa only[List.mem_singleton] using hb
    exact hnot (hbw ▸ he ▸ ha)
  · intro v hv
    by_cases he:v=w
    · subst v;rw[hsame];constructor
      · intro _;omega
      · intro _;exact List.mem_append_right _ (List.mem_singleton_self _)
    · rw[hdiff v hv he,←hmem v hv,List.mem_append,List.mem_singleton]
      exact ⟨fun h=>h.resolve_right he,Or.inl⟩
  · intro v hv hn
    have he:v≠w:=by
      intro he
      subst v
      exact hn (List.mem_append_right Q (List.mem_singleton_self w))
    rw[hdiff v hv he]
    exact hminus v hv (fun hh=>hn (List.mem_append_left _ hh))
  · intro i hi;rw[push_length] at hi
    by_cases hil:i<Zlength Q
    · rw[hread i ⟨hi.1,hil⟩,push_old Q w 0 i ⟨hi.1,hil⟩];exact hreal i ⟨hi.1,hil⟩
    · rw[show i=Zlength Q by omega,hlast,push_last];exact hmr
  · intro i j hi hij hj;rw[push_length] at hj
    by_cases hjl:j<Zlength Q
    · rw[hread i (by omega),hread j (by omega)];exact hmono i j hi hij hjl
    · have he:j=Zlength Q:=by omega
      rw[he,hlast]
      by_cases hil:i<Zlength Q
      · rw[hread i ⟨hi,hil⟩];exact hb i ⟨hi,hil⟩
      · rw[show i=Zlength Q by omega,hlast]
  · intro i hi;rw[push_length] at hi
    by_cases hil:i<Zlength Q
    · rw[hread i ⟨hi.1,hil⟩];exact hidx i ⟨hi.1,hil⟩
    · rw[show i=Zlength Q by omega,hlast];exact ⟨by omega,hroom⟩
  · intro v hv hg
    have hh:=hsrc v hv hg
    exact ⟨List.mem_append_left _ hh.1,(hframe v hh.1).trans hh.2⟩
theorem bounded_push (n:Int) (e:List (Int×Int)) (goods:List Int) (c:Int) (Q dl:List Int) (u w:Int)
    (hlen:n<Zlength dl) (hc:BfsCore n e goods c Q dl) (hb:BfsBounded Q dl (Znth u dl 0+1))
    (hw:1≤w ∧ w≤n) (hneg:Znth w dl 0<0):
    BfsBounded (Q++[w]) (replace_Znth w (Znth u dl 0+1) dl) (Znth u dl 0+1):=by
  intro i hi;rw[push_length] at hi
  by_cases hil:i<Zlength Q
  · rw[push_old Q w 0 i ⟨hi.1,hil⟩,write_frame n e goods c Q dl hc w _ hw hneg hlen _ (nth_mem Q 0 i ⟨hi.1,hil⟩)]
    exact hb i ⟨hi.1,hil⟩
  · rw[show i=Zlength Q by omega,push_last,Znth_replace_Znth_Same 0 dl w _ (by omega)]
theorem expanded_push (n:Int) (e:List (Int×Int)) (goods:List Int) (c:Int) (Q dl:List Int) (u w qh:Int)
    (hlen:n<Zlength dl) (hc:BfsCore n e goods c Q dl) (hw:1≤w ∧ w≤n) (hneg:Znth w dl 0<0)
    (hq:qh≤Zlength Q) (he:BfsExpanded n e Q dl qh):
    BfsExpanded n e (Q++[w]) (replace_Znth w (Znth u dl 0+1) dl) qh:=by
  intro i v hi hv hed
  rw[push_old Q w 0 i (by omega)] at hed ⊢
  obtain ⟨hin,hb⟩:=he i v hi hv hed
  have hf:=write_frame n e goods c Q dl hc w (Znth u dl 0+1) hw hneg hlen
  exact ⟨List.mem_append_left _ hin,by rw[hf v hin,hf _ (nth_mem Q 0 i (by omega))];exact hb⟩
theorem reach_step (n:Int) (e:List (Int×Int)) (goods:List Int) (c u v d:Int)
    (hu:1≤u ∧ u≤n) (hv:1≤v ∧ v≤n) (hed:(u,v)∈e ∨ (v,u)∈e) (hp:MReach n e goods c u d):
    MReach n e goods c v (d+1):=by
  obtain ⟨src,hs,hpath⟩:=hp
  exact ⟨src,hs,Walk.snoc _ _ _ _ hpath ((step_iff n e u v).mpr ⟨hed,hu,hv⟩)⟩
theorem scan_entry (n done:Int) (edges:List (Int×Int)) (hd nx tlst Q dl:List Int) (u:Int)
    (hb:AdjBuild n done edges hd nx tlst) (hu:1≤u ∧ u≤n):
    BfsScan done edges nx tlst Q dl u (Znth (u-1) hd 0):=by
  obtain ⟨l,hc,hnd,hs,hcomplete⟩:=hb.2.2.2.2.2.2 u hu
  exact ⟨l,hc,hs,fun j hj hf hn=>(hn (hcomplete j hj hf)).elim⟩
theorem scan_step (done:Int) (edges:List (Int×Int)) (nx tlst Q dl Q' dl':List Int) (u cur:Int)
    (hcur:cur≠-1) (hs:BfsScan done edges nx tlst Q dl u cur)
    (hq:∀v,v∈Q→v∈Q') (hf:∀v,v∈Q→Znth v dl' 0=Znth v dl 0)
    (hu:Znth u dl' 0=Znth u dl 0) (hin:Znth cur tlst 0∈Q')
    (hle:Znth (Znth cur tlst 0) dl' 0≤Znth u dl' 0+1):
    BfsScan done edges nx tlst Q' dl' u (Znth cur nx 0):=by
  obtain ⟨lr,hchain,hmem,hrelax⟩:=hs
  cases hchain with
  | nil=>contradiction
  | cons cur lr hcr hrest=>
    refine ⟨lr,hrest,fun j hj=>hmem j (List.mem_cons_of_mem _ hj),?_⟩
    intro j hj hjf hjn
    by_cases he:j=cur
    · subst j;exact ⟨hin,hle⟩
    · obtain ⟨hjq,hjle⟩:=hrelax j hj hjf (by simpa only[List.mem_cons,not_or] using And.intro he hjn)
      exact ⟨hq _ hjq,by rw[hf _ hjq,hu];exact hjle⟩

theorem sorted_prefix_min (l A B:List Int) (p:Nat) (hs:mono_nondec l)
    (hp:l.Perm (A++B)) (hl:A.length=p):(l.take p).sum≤A.sum:=by
  induction l generalizing A B p with
  | nil=>
    have he:A++B=[]:=List.perm_nil.mp hp.symm
    have ha:= (List.append_eq_nil_iff.mp he).1
    subst A;simp only[List.sum_nil,List.take_nil,le_refl]
  | cons x l ih=>
    cases p with
    | zero=>have ha:A=[]:=List.length_eq_zero_iff.mp hl;subst A;simp only[List.take_zero,List.sum_nil,le_refl]
    | succ p=>
      obtain ⟨hhead,hs⟩:=(mono_nondec_cons x l).mp hs
      have hx:x∈A++B:=hp.mem_iff.mp (List.mem_cons_self)
      rcases List.mem_append.mp hx with hx|hx
      · obtain ⟨a,b,ha⟩:=List.mem_iff_append.mp hx
        subst A
        have hp':l.Perm ((a++b)++B):=by
          apply (List.perm_cons x).mp
          have hm:((a++x::b)++B).Perm (x::((a++b)++B)):=by
            simpa only[List.append_assoc,List.cons_append] using (List.perm_middle (a:=x) (l₁:=a) (l₂:=b++B))
          exact hp.trans hm
        have hl':(a++b).length=p:=by simp only[List.length_append,List.length_cons] at hl ⊢;omega
        have hh:=ih (a++b) B p hs hp' hl'
        simp only[List.take_succ_cons,List.sum_cons,List.sum_append] at hh ⊢
        omega
      · obtain ⟨b,d,hb⟩:=List.mem_iff_append.mp hx
        subst B
        cases A with
        | nil=>simp only[List.length_nil] at hl;omega
        | cons a A=>
          have hp':l.Perm ((a::A)++(b++d)):=by
            apply (List.perm_cons x).mp
            have hm:((a::A)++b++x::d).Perm (x::((a::A)++b++d)):=List.perm_middle
            simpa only[List.append_assoc] using hp.trans (by simpa only[List.append_assoc] using hm)
          have ha:a∈x::l:=hp.mem_iff.mpr (List.mem_append_left _ (List.mem_cons_self))
          have hxa:x≤a:=by
            rcases List.mem_cons.mp ha with he|ha
            · omega
            · exact hhead.mem ha
          have hm:l.Perm (A++a::(b++d)):=hp'.trans (by
            simpa only[List.cons_append] using (List.perm_middle (a:=a) (l₁:=A) (l₂:=b++d)).symm)
          have hl':A.length=p:=by simp only[List.length_cons] at hl;omega
          have hh:=ih A (a::(b++d)) p hs hm hl'
          simp only[List.take_succ_cons,List.sum_cons]
          omega

def Indices (xs:List Int):List Int:=(List.range xs.length).map Int.ofNat
theorem indices_mem (xs:List Int) (i:Int):i∈Indices xs↔0≤i ∧ i<Zlength xs:=by
  unfold Indices
  constructor
  · rintro h;obtain ⟨j,hj,rfl⟩:=List.mem_map.mp h
    have hh:=List.mem_range.mp hj
    change 0≤(j:Int) ∧ (j:Int)<(xs.length:Int);omega
  · intro h;change 0≤i ∧ i<(xs.length:Int) at h
    exact List.mem_map.mpr ⟨i.toNat,List.mem_range.mpr (by omega),by change (i.toNat:Int)=i;omega⟩
theorem indices_length (xs:List Int):Zlength (Indices xs)=Zlength xs:=by
  unfold Indices Zlength;simp only[List.length_map,List.length_range]
theorem indices_nodup (xs:List Int):(Indices xs).Nodup:=List.Nodup.map (by intro a b h;exact Int.ofNat_inj.mp h) List.nodup_range
theorem indices_map (xs:List Int):(Indices xs).map (fun i=>Znth i xs 0)=xs:=by
  apply List.ext_getElem
  · simp only[Indices,List.length_map,List.length_range]
  · intro i hi hj
    simp only[Indices,List.length_map,List.length_range] at hi
    simp only[Indices,List.getElem_map,List.getElem_range,Znth,Int.toNat_natCast]
    change xs.getD i 0=xs[i]
    rw[List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi];rfl
theorem perm_map_inverse {A B:Type} (f:A→B) (xs:List A) (ys:List B) (hp:ys.Perm (xs.map f)):
    ∃zs:List A,ys=zs.map f ∧ zs.Perm xs:=by
  change Relation.Comp (fun ys zs=>ys=zs.map f) List.Perm ys xs
  rw[List.eq_map_comp_perm]
  exact hp
theorem map_length {A B:Type} (f:A→B) (xs:List A):Zlength (xs.map f)=Zlength xs:=by
  unfold Zlength;rw[List.length_map]
theorem take_length {A:Type} (xs:List A) (s:Int) (hs:0≤s ∧ s≤Zlength xs):Zlength (xs.take s.toNat)=s:=by
  change ((xs.take s.toNat).length:Int)=s
  rw[List.length_take]
  change 0≤s ∧ s≤(xs.length:Int) at hs
  omega
theorem sublist_take (xs:List Int) (s:Int):sublist 0 s xs=xs.take s.toNat:=by
  rfl
theorem nth_map {A B:Type} (f:A→B) (xs:List A) (i:Int) (d:A) (d':B) (hi:0≤i ∧ i<Zlength xs):
    Znth i (xs.map f) d'=f (Znth i xs d):=ListLib.Znth_map f xs i d d' hi

theorem fair_achievable (n s k:Int) (e:List (Int×Int)) (goods:List Int) (v:Int) (dlst sorted:List Int)
    (hv:1≤v ∧ v≤n) (hs:1≤s ∧ s≤k) (hl:Zlength dlst=k)
    (hd:∀j,0≤j ∧ j<k→BfsDist n e goods (j+1) v (Znth j dlst 0)) (hp:dlst.Perm sorted):
    FairCost n s e goods v (ZSum (sublist 0 s sorted)):=by
  have hmap:sorted.Perm ((Indices dlst).map (fun j=>Znth j dlst 0)):=by rw[indices_map];exact hp.symm
  obtain ⟨idx,he,hperm⟩:=perm_map_inverse _ _ _ hmap
  have hnd:idx.Nodup:=hperm.symm.nodup_iff.mp (indices_nodup dlst)
  have hlen:Zlength idx=k:=by
    have hh:=hperm.length_eq
    change (idx.length:Int)=k
    have hh':=(indices_length dlst).trans hl
    change ((Indices dlst).length:Int)=k at hh'
    omega
  have hslen:Zlength sorted=k:=by
    change (sorted.length:Int)=k
    rw[←hp.length_eq];exact hl
  have htlen:=take_length idx s (by omega)
  have hdlen:=take_length sorted s (by omega)
  have hidx:∀j,j∈idx→0≤j ∧ j<k:=by
    intro j hj
    have hh:=(indices_mem dlst j).mp (hperm.mem_iff.mp hj)
    omega
  refine ⟨(idx.take s.toNat).map (·+1),sorted.take s.toNat,⟨?_,?_,?_⟩,hdlen,?_,rfl⟩
  · rw[map_length];exact htlen
  · exact List.Nodup.map (by intro a b h;change a+1=b+1 at h;omega) (hnd.sublist (List.take_sublist _ _))
  · apply Forall.iff_forall_mem.mpr
    intro x hx
    obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hx
    have hh:=hidx j ((List.take_sublist _ _).subset hj)
    omega
  · intro i hi
    have hib:0≤i ∧ i<Zlength (idx.take s.toNat):=by omega
    have hj:=hidx (Znth i (idx.take s.toNat) 0) ((List.take_sublist _ _).subset (nth_mem _ 0 i hib))
    rw[nth_map (·+1) (idx.take s.toNat) i 0 0 hib]
    rw[he,←List.map_take,nth_map (fun j=>Znth j dlst 0) (idx.take s.toNat) i 0 0 hib]
    exact (type_distance_iff n e goods v _ _ hv).mpr (hd _ hj)

theorem type_range (n k:Int) (e:List (Int×Int)) (goods:List Int) (v t d:Int)
    (hn:n=Zlength goods) (hg:∀i,0≤i ∧ i<n→1≤Znth i goods 0 ∧ Znth i goods 0≤k)
    (ht:TypeDistance n e goods v t d):1≤t ∧ t≤k:=by
  obtain ⟨⟨src,hs,he,_⟩,_⟩:=(min_iff _ _).mp ht
  have hh:=hg (src-1) (by omega)
  simpa only[he] using hh

theorem fair_optimal (n s k:Int) (e:List (Int×Int)) (goods:List Int) (v:Int) (dlst sorted:List Int) (cost:Int)
    (hv:1≤v ∧ v≤n) (hs:1≤s ∧ s≤k) (hn:n=Zlength goods)
    (hg:∀i,0≤i ∧ i<n→1≤Znth i goods 0 ∧ Znth i goods 0≤k) (hl:Zlength dlst=k)
    (hd:∀j,0≤j ∧ j<k→BfsDist n e goods (j+1) v (Znth j dlst 0))
    (hp:dlst.Perm sorted) (hmono:mono_nondec sorted) (hc:FairCost n s e goods v cost):
    ZSum (sublist 0 s sorted)≤cost:=by
  obtain ⟨types,ds,⟨htlen,htnd,htpos⟩,hdlen,hdist,rfl⟩:=hc
  have htype:∀i,0≤i ∧ i<s→1≤Znth i types 0 ∧ Znth i types 0≤k:=by
    intro i hi;exact type_range n k e goods v _ _ hn hg (hdist i hi)
  have heq:ds=types.map (fun t=>Znth (t-1) dlst 0):=by
    apply (ListLib.list_eq_ext _ _ 0).mpr
    change Zlength ds=Zlength (types.map (fun t=>Znth (t-1) dlst 0)) ∧ _
    refine ⟨by rw[map_length];omega,?_⟩
    intro i hi
    change 0≤i ∧ i<Zlength ds at hi
    change Znth i ds 0=Znth i (types.map (fun t=>Znth (t-1) dlst 0)) 0
    have hib:0≤i ∧ i<s:=by omega
    rw[nth_map _ types i 0 0 (by omega)]
    have hb:=htype i hib
    apply BfsDist_unique n e goods (Znth i types 0) v _ _ ((type_distance_iff n e goods v _ _ hv).mp (hdist i hib))
    simpa only[sub_add_cancel] using hd (Znth i types 0-1) (by omega)
  have hsub:types.map (·-1)⊆Indices dlst:=by
    intro j hj
    obtain ⟨t,ht,rfl⟩:=List.mem_map.mp hj
    obtain ⟨i,hi,hil,hir⟩:=mem_nth types 0 t ht
    have hh:=htype i (by omega)
    rw[hir] at hh
    apply (indices_mem dlst _).mpr
    omega
  have hnd:(types.map (·-1)).Nodup:=List.Nodup.map (by intro a b h;change a-1=b-1 at h;omega) htnd
  obtain ⟨part,hpart,hparts⟩:=hnd.subperm hsub
  obtain ⟨rest,hrest⟩:=hparts.exists_perm_append
  have hsplit:(Indices dlst).Perm (types.map (·-1)++rest):=hrest.trans (hpart.append_right rest)
  have hds:dlst.Perm (ds++rest.map (fun j=>Znth j dlst 0)):=by
    have hm:=hsplit.map (fun j=>Znth j dlst 0)
    rw[indices_map,List.map_append,List.map_map] at hm
    change dlst.Perm (types.map (fun t=>Znth (t-1) dlst 0)++rest.map (fun j=>Znth j dlst 0)) at hm
    rw[←heq] at hm
    exact hm
  exact sorted_prefix_min sorted ds _ s.toNat hmono (hp.symm.trans hds) (by change (ds.length:Int)=s at hdlen;omega)
theorem fair_min (n s k:Int) (e:List (Int×Int)) (goods:List Int) (v:Int) (dlst sorted:List Int)
    (hv:1≤v ∧ v≤n) (hs:1≤s ∧ s≤k) (hn:n=Zlength goods)
    (hg:∀i,0≤i ∧ i<n→1≤Znth i goods 0 ∧ Znth i goods 0≤k) (hl:Zlength dlst=k)
    (hd:∀j,0≤j ∧ j<k→BfsDist n e goods (j+1) v (Znth j dlst 0))
    (hp:dlst.Perm sorted) (hmono:mono_nondec sorted):
    MinValue (FairCost n s e goods v) (ZSum (sublist 0 s sorted)):=by
  apply (min_iff _ _).mpr
  exact ⟨fair_achievable n s k e goods v dlst sorted hv hs hl hd hp,
    fun cost hc=>fair_optimal n s k e goods v dlst sorted cost hv hs hn hg hl hd hp hmono hc⟩

theorem arc_even (edges:List (Int×Int)) (i:Int):
    ArcFrom edges (2*i)=(Znth i edges (0,0)).1 ∧ ArcTo edges (2*i)=(Znth i edges (0,0)).2:=by
  have hm:(2*i)%2=0:=by omega
  have hd:2*i/2=i:=by omega
  simp only[ArcFrom,ArcTo,hm,ite_true,hd,and_self]
theorem arc_odd (edges:List (Int×Int)) (i:Int):
    ArcFrom edges (2*i+1)=(Znth i edges (0,0)).2 ∧ ArcTo edges (2*i+1)=(Znth i edges (0,0)).1:=by
  have hm:(2*i+1)%2≠0:=by omega
  have hd:(2*i+1)/2=i:=by omega
  simp only[ArcFrom,ArcTo,if_neg hm,hd,and_self]
theorem arc_edge (edges:List (Int×Int)) (m u w:Int) (hm:Zlength edges=m):
    ((u,w)∈edges ∨ (w,u)∈edges)↔∃j,(0≤j ∧ j<2*m) ∧ ArcFrom edges j=u ∧ ArcTo edges j=w:=by
  constructor
  · intro h
    rcases h with h|h
    · obtain ⟨i,hi,hil,hir⟩:=mem_nth edges (0,0) (u,w) h
      obtain ⟨hf,ht⟩:=arc_even edges i
      rw[hir] at hf ht
      exact ⟨2*i,⟨by omega,by omega⟩,hf,ht⟩
    · obtain ⟨i,hi,hil,hir⟩:=mem_nth edges (0,0) (w,u) h
      obtain ⟨hf,ht⟩:=arc_odd edges i
      rw[hir] at hf ht
      exact ⟨2*i+1,⟨by omega,by omega⟩,hf,ht⟩
  · rintro ⟨j,hj,hf,ht⟩
    have hin:=nth_mem edges (0,0) (j/2) (by omega)
    unfold ArcFrom at hf
    unfold ArcTo at ht
    by_cases he:j%2=0
    · rw[if_pos he] at hf ht
      have hp:Znth (j/2) edges (0,0)=(u,w):=Prod.ext hf ht
      exact Or.inl (hp ▸ hin)
    · rw[if_neg he] at hf ht
      have hp:Znth (j/2) edges (0,0)=(w,u):=Prod.ext ht hf
      exact Or.inr (hp ▸ hin)
theorem chain_nil (nx l:List Int) (hc:AdjChain nx (-1) l):l=[]:=by
  cases hc with
  | nil=>rfl
  | cons j l hj hc=>omega
theorem scan_expand (n m:Int) (edges:List (Int×Int)) (hd nx tlst Q dl:List Int) (qh u:Int)
    (hlen:Zlength edges=m) (hb:AdjBuild n m edges hd nx tlst)
    (hq:1≤qh ∧ qh≤Zlength Q) (hu:u=Znth (qh-1) Q 0) (hur:1≤u ∧ u≤n)
    (he:BfsExpanded n edges Q dl (qh-1)) (hs:BfsScan m edges nx tlst Q dl u (-1)):
    BfsExpanded n edges Q dl qh:=by
  obtain ⟨lr,hchain,hmem,hrelax⟩:=hs
  have hnil:=chain_nil nx lr hchain
  subst lr
  intro i w hi hw hed
  by_cases hil:i<qh-1
  · exact he i w ⟨hi.1,hil⟩ hw hed
  · have hie:i=qh-1:=by omega
    rw[hie,←hu] at hed ⊢
    obtain ⟨j,hj,hfrom,hto⟩:=(arc_edge edges m u w hlen).mp hed
    have hh:=hrelax j hj hfrom (by simp only[List.not_mem_nil,not_false_eq_true])
    have ht:=hb.2.2.2.1 j hj
    rw[ht,hto] at hh
    exact hh
theorem chain_extend (nx ext:List Int) (j:Int) (l:List Int) (hc:AdjChain nx j l):AdjChain (nx++ext) j l:=by
  induction hc with
  | nil=>exact AdjChain.nil
  | cons j l hj hc ih=>
    refine AdjChain.cons j l ?_ ?_
    · rw[Zlength_app];have hn:=Zlength_nonneg ext;omega
    · have he:Znth j (nx++ext) 0=Znth j nx 0:=ListLib.app_Znth1 0 nx ext j hj
      rw[he];exact ih
theorem push2_old (xs:List Int) (a b j:Int) (hj:0≤j ∧ j<Zlength xs):
    Znth j ((xs++[a])++[b]) 0=Znth j xs 0:=by
  rw[push_old (xs++[a]) b 0 j (by rw[push_length];omega),push_old xs a 0 j hj]
theorem push2_first (xs:List Int) (a b:Int):Znth (Zlength xs) ((xs++[a])++[b]) 0=a:=by
  rw[push_old (xs++[a]) b 0 (Zlength xs) (by rw[push_length];have hn:=Zlength_nonneg xs;omega),push_last]
theorem push2_second (xs:List Int) (a b:Int):Znth (Zlength xs+1) ((xs++[a])++[b]) 0=b:=by
  rw[←push_length xs a,push_last]
theorem adjacency_init (n:Int) (edges:List (Int×Int)) (hd:List Int) (hlen:Zlength hd=n)
    (hh:∀u,1≤u ∧ u≤n→Znth (u-1) hd 0=(-1)):
    AdjBuild n 0 edges hd [] []:=by
  refine ⟨hlen,rfl,rfl,?_,?_,?_,?_⟩
  · intro j hj;omega
  · intro j hj;omega
  · intro u hu;exact Or.inl (hh u hu)
  · intro u hu
    refine ⟨[],?_,List.nodup_nil,?_,?_⟩
    · rw[hh u hu];exact AdjChain.nil
    · intro j hj;cases hj
    · intro j hj;omega

theorem adjacency_insert (n i:Int) (edges:List (Int×Int)) (hd nx tlst hd':List Int) (u w a b:Int)
    (hi:0≤i) (hb:AdjBuild n i edges hd nx tlst) (hu:1≤u ∧ u≤n) (hw:1≤w ∧ w≤n) (hne:u≠w)
    (hfst:(Znth i edges (0,0)).1=u) (hsnd:(Znth i edges (0,0)).2=w)
    (hlhd:Zlength hd'=n) (hhu:Znth (u-1) hd' 0=2*i) (hhw:Znth (w-1) hd' 0=2*i+1)
    (hother:∀x,1≤x ∧ x≤n→x≠u→x≠w→Znth (x-1) hd' 0=Znth (x-1) hd 0)
    (ha:Znth (u-1) hd 0=a) (hb':Znth (w-1) hd 0=b):
    AdjBuild n (i+1) edges hd' ((nx++[a])++[b]) ((tlst++[w])++[u]):=by
  obtain ⟨hlh,hln,hlt,ht,hn,hh,hlists⟩:=hb
  obtain ⟨hfe,hte⟩:=arc_even edges i
  obtain ⟨hfo,hto⟩:=arc_odd edges i
  rw[hfst] at hfe hto
  rw[hsnd] at hte hfo
  have hln':Zlength ((nx++[a])++[b])=2*i+2:=by rw[push_length,push_length,hln];omega
  have hlt':Zlength ((tlst++[w])++[u])=2*i+2:=by rw[push_length,push_length,hlt];omega
  have hnold:∀j,0≤j ∧ j<2*i→Znth j ((nx++[a])++[b]) 0=Znth j nx 0:=fun j hj=>push2_old nx a b j (by omega)
  have hnfirst:Znth (2*i) ((nx++[a])++[b]) 0=a:=by rw[←hln];exact push2_first nx a b
  have hnsecond:Znth (2*i+1) ((nx++[a])++[b]) 0=b:=by rw[←hln];exact push2_second nx a b
  have htfirst:Znth (2*i) ((tlst++[w])++[u]) 0=w:=by rw[←hlt];exact push2_first tlst w u
  have htsecond:Znth (2*i+1) ((tlst++[w])++[u]) 0=u:=by rw[←hlt];exact push2_second tlst w u
  have hlift:∀j l,AdjChain nx j l→AdjChain ((nx++[a])++[b]) j l:=by
    intro j l hc;exact chain_extend (nx++[a]) [b] j l (chain_extend nx [a] j l hc)
  refine ⟨hlhd,by omega,by omega,?_,?_,?_,?_⟩
  · intro j hj
    by_cases hjl:j<2*i
    · rw[push2_old tlst w u j (by omega)];exact ht j ⟨hj.1,hjl⟩
    · by_cases he:j=2*i
      · rw[he,htfirst];exact hte.symm
      · rw[show j=2*i+1 by omega,htsecond];exact hto.symm
  · intro j hj
    by_cases hjl:j<2*i
    · rw[hnold j ⟨hj.1,hjl⟩];rcases hn j ⟨hj.1,hjl⟩ with h|h
      · exact Or.inl h
      · exact Or.inr ⟨h.1,by omega⟩
    · by_cases he:j=2*i
      · rw[he,hnfirst,←ha];rcases hh u hu with h|h
        · exact Or.inl h
        · exact Or.inr ⟨h.1,by omega⟩
      · rw[show j=2*i+1 by omega,hnsecond,←hb'];rcases hh w hw with h|h
        · exact Or.inl h
        · exact Or.inr ⟨h.1,by omega⟩
  · intro x hx
    by_cases hxu:x=u
    · rw[hxu,hhu];exact Or.inr ⟨by omega,by omega⟩
    · by_cases hxw:x=w
      · rw[hxw,hhw];exact Or.inr ⟨by omega,by omega⟩
      · rw[hother x hx hxu hxw];rcases hh x hx with h|h
        · exact Or.inl h
        · exact Or.inr ⟨h.1,by omega⟩
  · intro x hx
    obtain ⟨l,hchain,hnd,hsound,hcomplete⟩:=hlists x hx
    by_cases hxu:x=u
    · subst x
      refine ⟨2*i::l,?_,?_,?_,?_⟩
      · rw[hhu];apply AdjChain.cons (2*i) l (by omega)
        rw[hnfirst]
        rw[ha] at hchain
        exact hlift _ l hchain
      · apply List.nodup_cons.mpr
        refine ⟨?_,hnd⟩
        intro hin;have hh:=hsound _ hin;omega
      · intro j hj;rcases List.mem_cons.mp hj with he|hj
        · subst j;exact ⟨⟨by omega,by omega⟩,hfe⟩
        · have hh:=hsound j hj;exact ⟨⟨hh.1.1,by omega⟩,hh.2⟩
      · intro j hj hf
        by_cases hjl:j<2*i
        · exact List.mem_cons_of_mem _ (hcomplete j ⟨hj.1,hjl⟩ hf)
        · by_cases he:j=2*i
          · subst j;exact List.mem_cons_self
          · have he:j=2*i+1:=by omega
            rw[he,hfo] at hf
            exact (hne hf.symm).elim
    · by_cases hxw:x=w
      · subst x
        refine ⟨(2*i+1)::l,?_,?_,?_,?_⟩
        · rw[hhw];apply AdjChain.cons (2*i+1) l (by omega)
          rw[hnsecond]
          rw[hb'] at hchain
          exact hlift _ l hchain
        · apply List.nodup_cons.mpr
          refine ⟨?_,hnd⟩
          intro hin;have hh:=hsound _ hin;omega
        · intro j hj;rcases List.mem_cons.mp hj with he|hj
          · subst j;exact ⟨⟨by omega,by omega⟩,hfo⟩
          · have hh:=hsound j hj;exact ⟨⟨hh.1.1,by omega⟩,hh.2⟩
        · intro j hj hf
          by_cases hjl:j<2*i
          · exact List.mem_cons_of_mem _ (hcomplete j ⟨hj.1,hjl⟩ hf)
          · by_cases he:j=2*i
            · rw[he,hfe] at hf;exact (hne hf).elim
            · have he:j=2*i+1:=by omega
              subst j;exact List.mem_cons_self
      · refine ⟨l,?_,hnd,?_,?_⟩
        · rw[hother x hx hxu hxw];exact hlift _ l hchain
        · intro j hj;have hh:=hsound j hj;exact ⟨⟨hh.1.1,by omega⟩,hh.2⟩
        · intro j hj hf
          by_cases hjl:j<2*i
          · exact hcomplete j ⟨hj.1,hjl⟩ hf
          · by_cases he:j=2*i
            · rw[he,hfe] at hf;exact (hxu hf.symm).elim
            · have he:j=2*i+1:=by omega
              rw[he,hfo] at hf;exact (hxw hf.symm).elim

theorem queue_room_core (n:Int) (e:List (Int×Int)) (goods:List Int) (c:Int) (Q dl:List Int)
    (hc:BfsCore n e goods c Q dl) (w:Int) (hw:1≤w ∧ w≤n) (hneg:Znth w dl 0<0):Zlength Q<n:=
  queue_room n Q w hc.2.1 (core_member n e goods c Q dl hc) hw (core_notin n e goods c Q dl hc w hw hneg)
theorem scan_current (n m:Int) (edges:List (Int×Int)) (hd nx tlst Q dl:List Int) (u cur:Int)
    (hb:AdjBuild n m edges hd nx tlst) (he:Zlength edges=m) (hc:cur≠-1)
    (hs:BfsScan m edges nx tlst Q dl u cur):
    (u,Znth cur tlst 0)∈edges ∨ (Znth cur tlst 0,u)∈edges:=by
  obtain ⟨l,hchain,hmem,hrelax⟩:=hs
  cases hchain with
  | nil=>contradiction
  | cons j l hj hrest=>
    obtain ⟨hr,hf⟩:=hmem cur List.mem_cons_self
    apply (arc_edge edges m u _ he).mpr
    exact ⟨cur,hr,hf,(hb.2.2.2.1 cur hr).symm⟩
theorem adj_nxt_range (n m:Int) (e:List (Int×Int)) (hd nx tlst:List Int) (hb:AdjBuild n m e hd nx tlst)
    (hm:0≤m):NxtRange m nx:=by
  intro j hj
  rcases hb.2.2.2.2.1 j hj with h|h <;> omega
theorem push2_bounds (xs:List Int) (a b lo hi:Int)
    (hx:∀j,0≤j ∧ j<Zlength xs→lo≤Znth j xs 0 ∧ Znth j xs 0≤hi)
    (ha:lo≤a ∧ a≤hi) (hb:lo≤b ∧ b≤hi):
    ∀j,0≤j ∧ j<Zlength ((xs++[a])++[b])→lo≤Znth j ((xs++[a])++[b]) 0 ∧ Znth j ((xs++[a])++[b]) 0≤hi:=by
  intro j hj
  rw[push_length,push_length] at hj
  by_cases h:j<Zlength xs
  · rw[push2_old xs a b j ⟨hj.1,h⟩];exact hx j ⟨hj.1,h⟩
  · by_cases he:j=Zlength xs
    · rw[he,push2_first];exact ha
    · rw[show j=Zlength xs+1 by omega,push2_second];exact hb
theorem rows_step (n k s c:Int) (e:List (Int×Int)) (goods:List Int) (rows:List (List Int)) (dl:List Int)
    (hc:1≤c ∧ c≤k) (hlen:c<Zlength rows) (hn:n=Zlength goods) (hp:Pre k s e goods)
    (hr:BfsRows n e goods rows c) (hd:BfsRowResult n e goods c dl):
    BfsRows n e goods (replace_Znth c dl rows) (c+1):=by
  intro j v hj hv
  by_cases he:j=c
  · subst j;rw[Znth_replace_Znth_Same [] rows c dl (by omega)]
    exact bfs_total k s n e goods c v dl hp hn hc hv hd
  · rw[Znth_replace_Znth_Diff [] rows c j dl (by omega) (by omega) (Ne.symm he)]
    exact hr j v (by omega) hv
theorem tmp_push (n k c v:Int) (e:List (Int×Int)) (goods tp:List Int) (rows:List (List Int))
    (hc:1≤c ∧ c≤k) (hv:1≤v ∧ v≤n) (ht:Zlength tp=c-1)
    (hp:TmpPrefix n e goods v tp (c-1)) (hr:BfsRows n e goods rows (k+1)):
    TmpPrefix n e goods v (tp++[Znth v (Znth c rows []) 0]) c:=by
  intro j hj
  by_cases h:j<c-1
  · rw[push_old tp _ 0 j (by omega)];exact hp j ⟨hj.1,h⟩
  · have he:j=Zlength tp:=by omega
    rw[he,push_last]
    have he':Zlength tp+1=c:=by omega
    rw[he'];exact hr c v (by omega) hv
theorem out_push (n s v:Int) (e:List (Int×Int)) (goods out:List Int) (cost:Int)
    (hl:Zlength out=v-1) (hp:OutPrefix n s e goods out (v-1)) (hc:MinValue (FairCost n s e goods v) cost):
    OutPrefix n s e goods (out++[cost]) v:=by
  intro i hi
  by_cases h:i<v-1
  · rw[push_old out cost 0 i (by omega)];exact hp i ⟨hi.1,h⟩
  · have he:i=Zlength out:=by omega
    rw[he,push_last,show Zlength out+1=v by omega]
    exact hc
theorem prefix_sum_step (xs:List Int) (i:Int) (hi:0≤i ∧ i<Zlength xs):
    ZSum (sublist 0 (i+1) xs)=ZSum (sublist 0 i xs)+Znth i xs 0:=by
  rw[sublist_split 0 (i+1) i xs (by omega) (by omega),sublist_single 0 i xs hi]
  unfold ZSum
  simp only[List.sum_append,List.sum_cons,List.sum_nil,add_zero]
theorem list_sum_bounds (xs:List Int) (cap:Int) (hb:∀x,x∈xs→0≤x ∧ x≤cap):
    0≤xs.sum ∧ xs.sum≤Zlength xs*cap:=by
  induction xs with
  | nil=>change 0≤0 ∧ 0≤0*cap;omega
  | cons x xs ih=>
    have hx:=hb x List.mem_cons_self
    have hh:=ih (fun y hy=>hb y (List.mem_cons_of_mem _ hy))
    have hl:Zlength (x::xs)=Zlength xs+1:=by change ((x::xs).length:Int)=(xs.length:Int)+1;rw[List.length_cons];omega
    rw[List.sum_cons,hl]
    constructor <;> nlinarith only[hx.1,hx.2,hh.1,hh.2]
theorem prefix_sum_bounds (xs:List Int) (i cap:Int) (hi:0≤i ∧ i≤Zlength xs)
    (hb:∀j,0≤j ∧ j<Zlength xs→0≤Znth j xs 0 ∧ Znth j xs 0≤cap):
    0≤ZSum (sublist 0 i xs) ∧ ZSum (sublist 0 i xs)≤i*cap:=by
  have h:=list_sum_bounds (xs.take i.toNat) cap (by
    intro x hx
    have hm: x∈xs:=(List.take_sublist _ _).subset hx
    obtain ⟨j,hj,hjl,he⟩:=mem_nth xs 0 x hm
    simpa only[he] using hb j ⟨hj,hjl⟩)
  rw[take_length xs i hi] at h
  exact h
theorem perm_bounds (xs ys:List Int) (lo hi:Int) (hp:xs.Perm ys)
    (hb:∀j,0≤j ∧ j<Zlength xs→lo≤Znth j xs 0 ∧ Znth j xs 0≤hi):
    ∀j,0≤j ∧ j<Zlength ys→lo≤Znth j ys 0 ∧ Znth j ys 0≤hi:=by
  intro j hj
  have hm:=hp.mem_iff.mpr (nth_mem ys 0 j hj)
  obtain ⟨i,hi,hil,hir⟩:=mem_nth xs 0 _ hm
  simpa only[hir] using hb i ⟨hi,hil⟩

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_lib
