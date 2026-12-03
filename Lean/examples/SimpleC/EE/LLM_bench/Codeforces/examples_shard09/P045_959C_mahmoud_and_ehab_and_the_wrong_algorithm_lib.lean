import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Codeforces.GraphInstances
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P007_1313A_fast_food_restaurant_lib
import MaxMinLib.MaxMin
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Perm.Subperm
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P045_959C_mahmoud_and_ehab_and_the_wrong_algorithm_lib
open AUXLib GraphLib GraphInstances
set_option maxHeartbeats 2000000
abbrev Edge:=Int×Int
def graph (n:Int) (es:List Edge):ZGraph:=⟨fun x=>1≤x ∧ x≤n,fun x y=>(x,y)∈es ∨ (y,x)∈es⟩
noncomputable def count (n:Int) (p:Int→Prop):Int:=P007_1313A_fast_food_restaurant_lib.Card 1 (n+1) p
def VertexCover (n:Int) (es:List Edge) (sel:Int→Prop):Prop:=
  (∀x,sel x→1≤x ∧ x≤n) ∧ ∀q∈es,sel q.1 ∨ sel q.2
noncomputable def MinCoverSize (n:Int) (es:List Edge) (v:Int):Prop:=
  MaxMinLib.min_value_of_subset (·≤·) (fun z=>∃s,VertexCover n es s ∧ z=count n s) id v
def RootDistance (n:Int) (es:List Edge) (x value:Int):Prop:=
  MaxMinLib.min_value_of_subset (·≤·)
    (fun q=>∃p:List Int,(1≤1 ∧ 1≤n) ∧ (1≤x ∧ x≤n) ∧ valid_vpath (P:=ZPath) (graph n es) 1 p x ∧ p.Nodup ∧ q=Zlength p-1) id value
noncomputable def RootParityCount (n:Int) (es:List Edge) (v:Int):Prop:=
  ∃d:Int→Int,(∀x,1≤x ∧ x≤n→RootDistance n es x (d x)) ∧ v=min (count n (fun x=>d x%2=0)) (count n (fun x=>d x%2≠0))
def Tree (n:Int) (es:List Edge):Prop:=
  Zlength es=n-1 ∧
  ((∀p∈es,(1≤p.1 ∧ p.1≤n) ∧ (1≤p.2 ∧ p.2≤n) ∧ p.1≠p.2) ∧
   ∀p q,p∈es→q∈es→(p=q ∨ p=(q.2,q.1))→p=q) ∧ connected (graph n es)
noncomputable def WrongTree (n:Int) (es:List Edge):Prop:=Tree n es ∧ ∃a b,RootParityCount n es a ∧ MinCoverSize n es b ∧ a≠b
noncomputable def CorrectTree (n:Int) (es:List Edge):Prop:=Tree n es ∧ ∃a,RootParityCount n es a ∧ MinCoverSize n es a
def Pre (_n:Int):Prop:=True
noncomputable def Spec (n:Int) (out:Option (List Edge)×Option (List Edge)):Prop:=
  ((out.1=none ∧ ¬∃e,WrongTree n e) ∨ ∃e,out.1=some e ∧ WrongTree n e) ∧
  ((out.2=none ∧ ¬∃e,CorrectTree n e) ∨ ∃e,out.2=some e ∧ CorrectTree n e)

theorem min_three (n:Int) (hn:6≤n):min 3 (n-3)=3:=min_eq_left (by omega)
theorem wrong_of_counts (n:Int) (es:List Edge) (ht:Tree n es) (hp:RootParityCount n es 3) (hc:MinCoverSize n es 2):WrongTree n es:=⟨ht,3,2,hp,hc,by omega⟩

theorem simple_path_le (g:ZGraph) (u v:Int) (p:List Int) (hp:valid_vpath (P:=ZPath) g u p v):
    ∃q,valid_vpath (P:=ZPath) g u q v ∧ q.Nodup ∧ q.length≤p.length:=by
  classical
  induction hn:p.length using Nat.strong_induction_on generalizing p with
  | h k ih=>
    by_cases hnd:p.Nodup
    · exact ⟨p,hp,hnd,by omega⟩
    · obtain ⟨a,l1,l2,l3,he⟩:=ListLib.Nodup_exists_repetition p hnd
      subst p
      have hc:valid_vpath (P:=ZPath) g u (l1++a::l3) v:=valid_vpath_remove_cycle g u v l1 a l2 l3 (by simpa only[List.append_assoc,List.cons_append] using hp)
      have hlt:(l1++a::l3).length<k:=by simp only[List.length_append,List.length_cons] at hn ⊢;omega
      obtain ⟨q,hq,hndq,hlen⟩:=ih _ hlt _ hc rfl
      refine ⟨q,hq,hndq,?_⟩
      exact Nat.le_trans hlen (Nat.le_of_lt hlt)

theorem root_distance_data (n:Int) (es:List Edge) (x v:Int) (hd:RootDistance n es x v):
    (∃p,valid_vpath (P:=ZPath) (graph n es) 1 p x ∧ p.Nodup ∧ v=Zlength p-1) ∧
    (∀p,valid_vpath (P:=ZPath) (graph n es) 1 p x→p.Nodup→v≤Zlength p-1):=by
  rcases hd with ⟨q,⟨⟨p,hn,hx,hp,hnd,rfl⟩,hmin⟩,hq⟩
  change Zlength p-1=v at hq
  refine ⟨⟨p,hp,hnd,hq.symm⟩,?_⟩
  intro p' hp' hnd'
  rw[←hq]
  exact hmin _ ⟨p',hn,hx,hp',hnd',rfl⟩


theorem root_lipschitz (n:Int) (es:List Edge) (d:Int→Int) (x y:Int)
    (hx:1≤x ∧ x≤n) (hy:1≤y ∧ y≤n) (he:(x,y)∈es ∨ (y,x)∈es)
    (hd:∀z,1≤z ∧ z≤n→RootDistance n es z (d z)):d x≤d y+1 ∧ d y≤d x+1:=by
  have aux:∀a b, (1≤a ∧ a≤n)→(1≤b ∧ b≤n)→((a,b)∈es ∨ (b,a)∈es)→d a≤d b+1:=by
    intro a b ha hb hab
    obtain ⟨⟨p,hp,hnd,hval⟩,_⟩:=root_distance_data n es b (d b) (hd b hb)
    have hs:step (graph n es) b a:=(step_iff _ _ _).mpr ⟨hab.symm,hb,ha⟩
    have hp':=valid_vpath_snoc (P:=ZPath) (graph n es) 1 p b a hp hs
    obtain ⟨q,hq,hndq,hlen⟩:=simple_path_le (graph n es) 1 a (p++[a]) hp'
    have hl:=(root_distance_data n es a (d a) (hd a ha)).2 q hq hndq
    simp only[List.length_append,List.length_cons,List.length_nil] at hlen
    change d b=(p.length:Int)-1 at hval
    change d a≤(q.length:Int)-1 at hl
    omega
  exact ⟨aux x y hx hy he,aux y x hy hx he.symm⟩

theorem root_predecessor (n:Int) (es:List Edge) (d:Int→Int) (x:Int)
    (hn:2≤n) (hx:1≤x ∧ x≤n) (hne:x≠1)
    (hd:∀z,1≤z ∧ z≤n→RootDistance n es z (d z)):
    ∃y e,(1≤y ∧ y≤n) ∧ e∈es ∧ (e=(y,x) ∨ e=(x,y)) ∧ d x=d y+1:=by
  obtain ⟨⟨p,hp,hnd,hval⟩,hmin⟩:=root_distance_data n es x (d x) (hd x hx)
  rcases valid_vpath_inv_n1 (P:=ZPath) (graph n es) 1 p x hp with ⟨he,_⟩|⟨p',y,rfl,hp',hs⟩
  · omega
  · have hstep:=(step_iff _ _ _).mp hs
    have hy:1≤y ∧ y≤n:=hstep.2.1
    have hnd':p'.Nodup:=List.Nodup.of_append_left hnd
    have hdy:=(root_distance_data n es y (d y) (hd y hy)).2 p' hp' hnd'
    have hxy:=root_lipschitz n es d x y hx hy hstep.1.symm hd
    rw[Zlength_app,Zlength_cons,Zlength_nil] at hval
    have hdist:d x=d y+1:=by omega
    rcases hstep.1 with he|he
    · exact ⟨y,(y,x),hy,he,Or.inl rfl,hdist⟩
    · exact ⟨y,(x,y),hy,he,Or.inr rfl,hdist⟩

theorem predecessor_child_unique (d:Int→Int) (x y z w:Int) (e:Edge)
    (hx:e=(y,x) ∨ e=(x,y)) (hdx:d x=d y+1)
    (hz:e=(w,z) ∨ e=(z,w)) (hdz:d z=d w+1):x=z:=by
  rcases hx with rfl|rfl <;> rcases hz with he|he
  all_goals have h:=Prod.mk.inj he
  all_goals rcases h with ⟨h1,h2⟩
  all_goals first | omega | (subst_vars;omega)

theorem count_list (n:Int) (p:Int→Prop):∃xs:List Int,
    (∀x,x∈xs↔1≤x ∧ x≤n ∧ p x) ∧ xs.Nodup ∧ count n p=Zlength xs:=by
  classical
  let pred:=fun x:Int=>(1≤x ∧ x<n+1) ∧ p x
  let xs:=SumLib.enum (P:=pred)
  refine ⟨xs,?_,SumLib.enum_nodup,?_⟩
  · intro x
    change x∈SumLib.enum (P:=pred)↔_
    rw[←SumLib.enum_ok x]
    dsimp only[pred]
    constructor
    · rintro ⟨⟨h1,h2⟩,h3⟩;exact ⟨h1,by omega,h3⟩
    · rintro ⟨h1,h2,h3⟩;exact ⟨⟨h1,by omega⟩,h3⟩
  · change xs.foldr (fun _ acc=>1+acc) (0:Int)=Zlength xs
    induction xs with
    | nil=>rfl
    | cons x xs ih=>rw[List.foldr_cons,Zlength_cons,ih];omega

theorem count_bounds (n:Int) (p:Int→Prop) (hn:0≤n):0≤count n p ∧ count n p≤n:=by
  have h:=P007_1313A_fast_food_restaurant_lib.card_bounds 1 (n+1) p (by omega)
  change 0≤count n p ∧ count n p≤n+1-1 at h
  omega

theorem count_member (n:Int) (p:Int→Prop) (x:Int) (hx:1≤x ∧ x≤n) (hp:p x):1≤count n p:=by
  obtain ⟨xs,hmem,hnd,hcard⟩:=count_list n p
  have hm:= (hmem x).mpr ⟨hx.1,hx.2,hp⟩
  have hn:xs≠[]:=List.ne_nil_of_mem hm
  have hl:=List.length_pos_iff.mpr hn
  change count n p=(xs.length:Int) at hcard
  omega

theorem count_two (n:Int) (p:Int→Prop) (x y:Int) (hx:1≤x ∧ x≤n) (hy:1≤y ∧ y≤n)
    (hpx:p x) (hpy:p y) (hne:x≠y):2≤count n p:=by
  obtain ⟨xs,hmem,hnd,hcard⟩:=count_list n p
  have hn:([x,y]:List Int).Nodup:=List.nodup_cons.mpr ⟨by simpa only[List.mem_singleton] using hne,List.nodup_singleton _⟩
  have hsub:([x,y]:List Int)⊆xs:=by
    intro z hz
    rcases List.mem_cons.mp hz with rfl|hz
    · exact (hmem _).mpr ⟨hx.1,hx.2,hpx⟩
    · have he: z=y:=List.mem_singleton.mp hz
      subst z;exact (hmem y).mpr ⟨hy.1,hy.2,hpy⟩
  have hl:=(List.subperm_of_subset hn hsub).length_le
  change 2≤xs.length at hl
  change count n p=(xs.length:Int) at hcard
  omega

theorem count_one_unique (n:Int) (p:Int→Prop) (x y:Int) (hc:count n p=1)
    (hx:1≤x ∧ x≤n) (hy:1≤y ∧ y≤n) (hpx:p x) (hpy:p y):x=y:=by
  by_contra he
  have h:=count_two n p x y hx hy hpx hpy he
  omega

theorem count_exact_list (n:Int) (p:Int→Prop) (xs:List Int)
    (hnd:xs.Nodup) (hm:∀x,x∈xs↔1≤x ∧ x≤n ∧ p x):count n p=Zlength xs:=by
  obtain ⟨ys,hmem,hnd',hcard⟩:=count_list n p
  have hle:=(List.subperm_of_subset hnd' (fun x hx=>(hm x).mpr ((hmem x).mp hx))).length_le
  have hge:=(List.subperm_of_subset hnd (fun x hx=>(hmem x).mpr ((hm x).mp hx))).length_le
  rw[hcard]
  change (ys.length:Int)=(xs.length:Int)
  omega

theorem count_singleton (n:Int) (p:Int→Prop) (x:Int) (hx:1≤x ∧ x≤n) (hp:p x)
    (hu:∀y,1≤y ∧ y≤n→p y→y=x):count n p=1:=by
  have h:=count_exact_list n p [x] (List.nodup_singleton _) (by
    intro y
    constructor
    · intro hy;have he:=List.mem_singleton.mp hy;subst y;exact ⟨hx.1,hx.2,hp⟩
    · rintro ⟨h1,h2,hp'⟩;exact List.mem_singleton.mpr (hu y ⟨h1,h2⟩ hp'))
  exact h

theorem range_length (lo:Int) (k:Nat): (SumLib.Zrange_aux lo k).length=k:=by
  induction k generalizing lo with
  | zero=>rfl
  | succ k ih=>simp only[SumLib.Zrange_aux,List.length_cons,ih]

theorem every_edge_layered (n:Int) (es:List Edge) (d:Int→Int) (hn:2≤n)
    (hlen:Zlength es=n-1) (hd:∀z,1≤z ∧ z≤n→RootDistance n es z (d z)):
    ∀e∈es,∃y x,(e=(y,x) ∨ e=(x,y)) ∧ d x=d y+1:=by
  classical
  have hex:∀x:Int,∃e:Edge,(2≤x ∧ x≤n)→e∈es ∧ ∃y,(e=(y,x) ∨ e=(x,y)) ∧ d x=d y+1:=by
    intro x
    by_cases hx:2≤x ∧ x≤n
    · obtain ⟨y,e,hy,he,hor,hval⟩:=root_predecessor n es d x hn (by omega) (by omega) hd
      exact ⟨e,fun _=>⟨he,y,hor,hval⟩⟩
    · exact ⟨(0,0),fun hh=>(hx hh).elim⟩
  choose f hf using hex
  let vs:=SumLib.Zrange 2 (n+1)
  let chosen:=vs.map f
  have hvs:∀x,x∈vs↔2≤x ∧ x≤n:=by
    intro x
    rw[←SumLib.In_Zrange]
    omega
  have hnd:chosen.Nodup:=List.Nodup.map_on (by
    intro x hx z hz he
    obtain ⟨_,y,horx,hdx⟩:=hf x ((hvs x).mp hx)
    obtain ⟨_,w,horz,hdz⟩:=hf z ((hvs z).mp hz)
    rw[←he] at horz
    exact predecessor_child_unique d x y z w (f x) horx hdx horz hdz) (SumLib.NoDup_Zrange _ _)
  have hsubset:chosen⊆es:=by
    intro e he
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp he
    exact (hf x ((hvs x).mp hx)).1
  have hlength:chosen.length=es.length:=by
    change (vs.map f).length=es.length
    rw[List.length_map]
    change (SumLib.Zrange_aux 2 (n+1-2).toNat).length=es.length
    rw[range_length]
    change (es.length:Int)=n-1 at hlen
    omega
  have hperm:chosen.Perm es:=(List.subperm_of_subset hnd hsubset).perm_of_length_le (by omega)
  intro e he
  have hc:=hperm.mem_iff.mpr he
  obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hc
  obtain ⟨_,y,hor,hval⟩:=hf x ((hvs x).mp hx)
  exact ⟨y,x,hor,hval⟩

theorem parity_count_sum (n:Int) (d:Int→Int) (hn:0≤n):
    count n (fun x=>d x%2=0)+count n (fun x=>d x%2≠0)=n:=by
  classical
  unfold count
  rw[P007_1313A_fast_food_restaurant_lib.card_sum,P007_1313A_fast_food_restaurant_lib.card_sum,←SumLib.sum_add]
  calc
    _=SumLib.sum (fun x:Int=>1≤x ∧ x<n+1) (fun _=>1):=by
      apply SumLib.sum_ext
      intro x hx
      by_cases hp:d x%2=0
      · rw[if_pos hp,if_neg (not_not.mpr hp)];rfl
      · rw[if_neg hp,if_pos hp];rfl
    _=n:=by
      have hb:=SumLib.sum_Z_range_bounds 1 (n+1) (fun _=>1) 1 1 (by omega) (by intro x hx;exact ⟨le_refl _,le_refl _⟩)
      omega

theorem root_zero (n:Int) (es:List Edge) (d:Int→Int) (hn:2≤n)
    (hd:∀z,1≤z ∧ z≤n→RootDistance n es z (d z)):d 1=0:=by
  obtain ⟨⟨p,hp,hnd,hval⟩,hmin⟩:=root_distance_data n es 1 (d 1) (hd 1 (by omega))
  have hn':p≠[]:=valid_vpath_not_nil _ _ _ _ hp
  have hl:=List.length_pos_iff.mpr hn'
  have h:=hmin [1] (valid_vpath_empty (P:=ZPath) _ _) (List.nodup_singleton _)
  change d 1≤1-1 at h
  change d 1=(p.length:Int)-1 at hval
  omega

theorem incident_center_distances (n:Int) (es:List Edge) (d:Int→Int) (c:Int)
    (hn:2≤n) (hc:1≤c ∧ c≤n)
    (hd:∀z,1≤z ∧ z≤n→RootDistance n es z (d z))
    (hinc:∀u v,(u,v)∈es→u=c ∨ v=c):
    (c≠1→d c=1) ∧ ∀x,1≤x ∧ x≤n→x≠1→x≠c→d x=d c+1:=by
  have hzero:=root_zero n es d hn hd
  have parent_center:∀x y e,(e=(y,x) ∨ e=(x,y))→e∈es→x≠c→y=c:=by
    intro x y e hor he hne
    rcases hor with rfl|rfl
    · exact (hinc y x he).resolve_right hne
    · exact (hinc x y he).resolve_left hne
  constructor
  · intro hc1
    obtain ⟨y,e,hy,he,hor,hval⟩:=root_predecessor n es d c hn hc hc1 hd
    have hyc:y≠c:=by intro heq;subst y;omega
    have hy1:y=1:=by
      by_contra he1
      obtain ⟨w,e',hw,he',hor',hval'⟩:=root_predecessor n es d y hn hy he1 hd
      have hwc:=parent_center y w e' hor' he' hyc
      rw[hwc] at hval'
      omega
    rw[hy1,hzero] at hval
    omega
  · intro x hx hx1 hxc
    obtain ⟨y,e,hy,he,hor,hval⟩:=root_predecessor n es d x hn hx hx1 hd
    rw[parent_center x y e hor he hxc] at hval
    exact hval

theorem parity_of_single_center (n:Int) (es:List Edge) (d:Int→Int) (c:Int)
    (hn:2≤n) (hc:1≤c ∧ c≤n)
    (hd:∀z,1≤z ∧ z≤n→RootDistance n es z (d z))
    (hinc:∀u v,(u,v)∈es→u=c ∨ v=c):
    min (count n (fun x=>d x%2=0)) (count n (fun x=>d x%2≠0))=1:=by
  have hzero:=root_zero n es d hn hd
  have hdist:=incident_center_distances n es d c hn hc hd hinc
  have hsum:=parity_count_sum n d (by omega)
  by_cases hc1:c=1
  · have he:count n (fun x=>d x%2=0)=1:=count_singleton n _ 1 (by omega) (by rw[hzero];rfl) (by
      intro x hx hp
      by_contra hx1
      have hxc:x≠c:=by rw[hc1];exact hx1
      have hv:=hdist.2 x hx hx1 hxc
      rw[hc1,hzero] at hv
      omega)
    rw[he];apply min_eq_left;omega
  · have hdc:=hdist.1 hc1
    have he:count n (fun x=>d x%2≠0)=1:=count_singleton n _ c hc (by rw[hdc];decide) (by
      intro x hx hp
      by_contra hxc
      have hx1:x≠1:=by intro he;subst x;rw[hzero] at hp;contradiction
      have hv:=hdist.2 x hx hx1 hxc
      rw[hdc] at hv
      omega)
    rw[he];apply min_eq_right;omega

theorem count_restrict (n:Int) (p:Int→Prop):count n (fun x=>(1≤x ∧ x≤n) ∧ p x)=count n p:=by
  apply P007_1313A_fast_food_restaurant_lib.card_ext
  intro x hx
  exact and_iff_right (by omega)

theorem no_wrong_small (n:Int) (hn:2≤n ∧ n<6):¬∃es,WrongTree n es:=by
  rintro ⟨es,ht,a,b,⟨d,hd,ha⟩,hmin,hne⟩
  obtain ⟨z,⟨⟨sel,hcov,hz⟩,hleast⟩,hzb⟩:=hmin
  change z=b at hzb
  have hcb:count n sel=b:=by omega
  have hneList:es≠[]:=by intro he;rw[he] at ht;have hl:=ht.1;change (0:Int)=n-1 at hl;omega
  obtain ⟨e,he⟩:=List.exists_mem_of_ne_nil es hneList
  have heb:=ht.2.1.1 e he
  have hhit:=hcov.2 e he
  obtain ⟨c,hc,hsel⟩:∃c,(1≤c ∧ c≤n) ∧ sel c:=by
    rcases hhit with hl|hr
    · exact ⟨e.1,heb.1,hl⟩
    · exact ⟨e.2,heb.2.1,hr⟩
  have hbpos:=count_member n sel c hc hsel
  have hlayer:=every_edge_layered n es d hn.1 ht.1 hd
  have hev:VertexCover n es (fun x=>(1≤x ∧ x≤n) ∧ d x%2=0):=by
    refine ⟨fun x hx=>hx.1,?_⟩
    intro e' he'
    have hb:=ht.2.1.1 e' he'
    obtain ⟨y,x,hor,hval⟩:=hlayer e' he'
    rcases hor with rfl|rfl
    all_goals change ((1≤_ ∧ _≤n) ∧ _%2=0) ∨ ((1≤_ ∧ _≤n) ∧ _%2=0)
    all_goals dsimp only at hb hval ⊢
    all_goals omega
  have hod:VertexCover n es (fun x=>(1≤x ∧ x≤n) ∧ d x%2≠0):=by
    refine ⟨fun x hx=>hx.1,?_⟩
    intro e' he'
    have hb:=ht.2.1.1 e' he'
    obtain ⟨y,x,hor,hval⟩:=hlayer e' he'
    rcases hor with rfl|rfl
    all_goals change ((1≤_ ∧ _≤n) ∧ _%2≠0) ∨ ((1≤_ ∧ _≤n) ∧ _%2≠0)
    all_goals dsimp only at hb hval ⊢
    all_goals omega
  have hbe:b≤count n (fun x=>d x%2=0):=by
    rw[←hzb]
    apply hleast
    exact ⟨_,hev,(count_restrict n _).symm⟩
  have hbo:b≤count n (fun x=>d x%2≠0):=by
    rw[←hzb]
    apply hleast
    exact ⟨_,hod,(count_restrict n _).symm⟩
  have hsum:=parity_count_sum n d (by omega)
  have hab:a=2 ∧ b=1:=by omega
  have hinc:∀u v,(u,v)∈es→u=c ∨ v=c:=by
    intro u v huv
    rcases hcov.2 (u,v) huv with hu|hv
    · exact Or.inl (count_one_unique n sel u c (by omega) (hcov.1 u hu) hc hu hsel)
    · exact Or.inr (count_one_unique n sel v c (by omega) (hcov.1 v hv) hc hv hsel)
  have hone:=parity_of_single_center n es d c hn.1 hc hd hinc
  omega

theorem graph_step_symm (n:Int) (es:List Edge) (x y:Int) (h:step (graph n es) x y):step (graph n es) y x:=by
  have hh:=(step_iff _ _ _).mp h
  exact (step_iff _ _ _).mpr ⟨hh.1.symm,hh.2.2,hh.2.1⟩

theorem graph_reachable_symm (n:Int) (es:List Edge) (x y:Int) (h:reachable (graph n es) x y):reachable (graph n es) y x:=by
  change clos_refl_trans (step (graph n es)) x y at h
  induction h using clos_refl_trans_induction_1n with
  | hrefl x=>exact ⟨0,rfl⟩
  | hstep x y z hs hr ih=>exact reachable_step_reachable z y x ih (graph_step_symm n es x y hs)

theorem connected_of_distances (n:Int) (es:List Edge) (d:Int→Int)
    (hd:∀x,1≤x ∧ x≤n→RootDistance n es x (d x)):connected (graph n es):=by
  intro x y hx hy
  obtain ⟨⟨px,hpx,_,_⟩,_⟩:=root_distance_data n es x (d x) (hd x hx)
  obtain ⟨⟨py,hpy,_,_⟩,_⟩:=root_distance_data n es y (d y) (hd y hy)
  exact reachable_trans x 1 y (graph_reachable_symm n es 1 x (valid_vpath_reachable _ _ _ _ hpx)) (valid_vpath_reachable _ _ _ _ hpy)

theorem short_path_lower (n:Int) (es:List Edge) (x value:Int) (p:List Int)
    (hv:0≤value ∧ value≤2) (hne:1≤value→x≠1) (hno:value=2→¬step (graph n es) 1 x)
    (hp:valid_vpath (P:=ZPath) (graph n es) 1 p x):value≤Zlength p-1:=by
  cases p with
  | nil=>exact (valid_vpath_not_nil _ _ _ _ hp rfl).elim
  | cons a ps=>
    cases ps with
    | nil=>
      have hh:=valid_vpath_empty_inv _ _ _ _ hp
      change value≤1-1
      by_contra hg
      have hx:x=1:=by omega
      exact hne (by omega) hx
    | cons b ps=>
      cases ps with
      | nil=>
        have hh:=valid_vpath_single_inv _ _ _ _ _ hp
        have hs:step (graph n es) 1 x:=by rw[hh.1,hh.2.1];exact hh.2.2
        change value≤2-1
        by_contra hg
        exact hno (by omega) hs
      | cons c ps=>
        simp only[Zlength_cons]
        have hlen:=Zlength_nonneg ps
        omega

theorem root_distance_witness (n:Int) (es:List Edge) (x value:Int) (p:List Int)
    (hn:1≤n) (hx:1≤x ∧ x≤n) (hp:valid_vpath (P:=ZPath) (graph n es) 1 p x)
    (hnd:p.Nodup) (hlen:Zlength p-1=value) (hv:0≤value ∧ value≤2)
    (hne:1≤value→x≠1) (hno:value=2→¬step (graph n es) 1 x):RootDistance n es x value:=by
  refine ⟨value,⟨⟨p,⟨by omega,hn⟩,hx,hp,hnd,hlen.symm⟩,?_⟩,rfl⟩
  rintro q ⟨p',_,_,hp',_,rfl⟩
  exact short_path_lower n es x value p' hv hne hno hp'

def star_edges (n:Int):List Edge:=(SumLib.Zrange 2 (n+1)).map (fun x=>(1,x))
def star_depth (x:Int):Int:=if x=1 then 0 else 1
theorem star_mem (n u v:Int):(u,v)∈star_edges n↔u=1 ∧ 2≤v ∧ v≤n:=by
  unfold star_edges
  constructor
  · intro h
    obtain ⟨x,hx,he⟩:=List.mem_map.mp h
    have hb:=(SumLib.In_Zrange _ _ _).mpr hx
    have hpair:=Prod.mk.inj he
    exact ⟨hpair.1.symm,by omega,by omega⟩
  · rintro ⟨rfl,h1,h2⟩
    exact List.mem_map.mpr ⟨v,(SumLib.In_Zrange _ _ _).mp (by omega),rfl⟩
theorem star_distances (n:Int) (hn:2≤n):∀x,1≤x ∧ x≤n→RootDistance n (star_edges n) x (star_depth x):=by
  intro x hx
  by_cases he:x=1
  · subst x
    change RootDistance n (star_edges n) 1 0
    exact root_distance_witness n _ 1 0 [1] (by omega) hx (valid_vpath_empty _ _) (List.nodup_singleton _) rfl (by omega) (by intro h;omega) (by intro h;omega)
  · rw[star_depth,if_neg he]
    have hs:step (graph n (star_edges n)) 1 x:=(step_iff _ _ _).mpr ⟨Or.inl ((star_mem n 1 x).mpr ⟨rfl,by omega,hx.2⟩),show (1≤(1:Int) ∧ 1≤n) from by omega,hx⟩
    exact root_distance_witness n _ x 1 [1,x] (by omega) hx (single_vpath_valid _ _ _ hs)
      (List.nodup_cons.mpr ⟨by simpa only[List.mem_singleton] using Ne.symm he,List.nodup_singleton _⟩) rfl (by omega) (fun _=>he) (by intro h;omega)

theorem star_tree (n:Int) (hn:2≤n):Tree n (star_edges n):=by
  refine ⟨?_,⟨?_,?_⟩,connected_of_distances n _ star_depth (star_distances n hn)⟩
  · change (((SumLib.Zrange 2 (n+1)).map (fun x=>(1,x))).length:Int)=n-1
    rw[List.length_map]
    change ((SumLib.Zrange_aux 2 (n+1-2).toNat).length:Int)=n-1
    rw[range_length];omega
  · rintro ⟨u,v⟩ he
    have hb:=(star_mem n u v).mp he
    dsimp only
    omega
  · rintro ⟨u,v⟩ ⟨x,y⟩ he hf (h|h)
    · exact h
    · have hb:=(star_mem n u v).mp he
      have hc:=(star_mem n x y).mp hf
      have hh:=Prod.mk.inj h
      dsimp only at hh
      omega

theorem star_correct (n:Int) (hn:2≤n):CorrectTree n (star_edges n):=by
  have hc:count n (fun x=>x=1)=1:=count_singleton n _ 1 (by omega) rfl (by intro x hx hp;exact hp)
  have hd:=star_distances n hn
  have hp:RootParityCount n (star_edges n) 1:=by
    refine ⟨star_depth,hd,?_⟩
    symm
    exact parity_of_single_center n _ star_depth 1 hn (by omega) hd (by
      intro u v he;exact Or.inl ((star_mem n u v).mp he).1)
  refine ⟨star_tree n hn,1,hp,1,⟨?_,?_⟩,rfl⟩
  · refine ⟨fun x=>x=1,⟨?_,?_⟩,hc.symm⟩
    · intro x hx;omega
    · rintro ⟨u,v⟩ he;exact Or.inl ((star_mem n u v).mp he).1
  · rintro z ⟨sel,hcover,rfl⟩
    have he:(1,2)∈star_edges n:=(star_mem n 1 2).mpr ⟨rfl,by omega,hn⟩
    rcases hcover.2 (1,2) he with hs|hs
    · exact count_member n sel 1 (by omega) hs
    · exact count_member n sel 2 (by omega) hs

def double_parent (x:Int):Int:=if x=5 ∨ x=6 then 2 else 1
def double_edges (n:Int):List Edge:=(SumLib.Zrange 2 (n+1)).map (fun x=>(double_parent x,x))
def double_depth (x:Int):Int:=if x=1 then 0 else if x=5 ∨ x=6 then 2 else 1

theorem double_mem (n u v:Int):(u,v)∈double_edges n↔u=double_parent v ∧ 2≤v ∧ v≤n:=by
  unfold double_edges
  constructor
  · intro h
    obtain ⟨x,hx,he⟩:=List.mem_map.mp h
    have hb:=(SumLib.In_Zrange _ _ _).mpr hx
    have hpair:=Prod.mk.inj he
    rcases hpair with ⟨h1,rfl⟩
    exact ⟨h1.symm,by omega,by omega⟩
  · rintro ⟨rfl,h1,h2⟩
    exact List.mem_map.mpr ⟨v,(SumLib.In_Zrange _ _ _).mp (by omega),rfl⟩

theorem double_distances (n:Int) (hn:6≤n):∀x,1≤x ∧ x≤n→RootDistance n (double_edges n) x (double_depth x):=by
  intro x hx
  by_cases he:x=1
  · subst x
    change RootDistance n (double_edges n) 1 0
    exact root_distance_witness n _ 1 0 [1] (by omega) hx (valid_vpath_empty _ _) (List.nodup_singleton _) rfl (by omega) (by intro h;omega) (by intro h;omega)
  · rw[double_depth,if_neg he]
    by_cases hs:x=5 ∨ x=6
    · rw[if_pos hs]
      have h12:step (graph n (double_edges n)) 1 2:=(step_iff _ _ _).mpr ⟨Or.inl ((double_mem n 1 2).mpr ⟨rfl,by omega,by omega⟩),show (1≤(1:Int) ∧ 1≤n) from by omega,show (1≤(2:Int) ∧ 2≤n) from by omega⟩
      have h2x:step (graph n (double_edges n)) 2 x:=(step_iff _ _ _).mpr ⟨Or.inl ((double_mem n 2 x).mpr ⟨by rw[double_parent,if_pos hs],by omega,hx.2⟩),show (1≤(2:Int) ∧ 2≤n) from by omega,hx⟩
      have hp:valid_vpath (P:=ZPath) (graph n (double_edges n)) 1 [1,2,x] x:=valid_vpath_cons _ 1 2 [2,x] x h12 (single_vpath_valid _ 2 x h2x)
      have hnd:([1,2,x]:List Int).Nodup:=by rcases hs with rfl|rfl <;> decide
      have hno:¬step (graph n (double_edges n)) 1 x:=by
        intro hh
        rcases ((step_iff _ _ _).mp hh).1 with hb|hb
        · have h:=(double_mem n 1 x).mp hb
          rw[double_parent,if_pos hs] at h
          omega
        · have h:=(double_mem n x 1).mp hb
          omega
      exact root_distance_witness n _ x 2 [1,2,x] (by omega) hx hp hnd rfl (by omega) (fun _=>he) (fun _=>hno)
    · rw[if_neg hs]
      have h1x:step (graph n (double_edges n)) 1 x:=(step_iff _ _ _).mpr ⟨Or.inl ((double_mem n 1 x).mpr ⟨by rw[double_parent,if_neg hs],by omega,hx.2⟩),show (1≤(1:Int) ∧ 1≤n) from by omega,hx⟩
      exact root_distance_witness n _ x 1 [1,x] (by omega) hx (single_vpath_valid _ _ _ h1x)
        (List.nodup_cons.mpr ⟨by simpa only[List.mem_singleton] using Ne.symm he,List.nodup_singleton _⟩) rfl (by omega) (fun _=>he) (by intro h;omega)

theorem double_edge_bounds (n u v:Int) (hn:6≤n) (h:(u,v)∈double_edges n):1≤u ∧ u<v ∧ v≤n:=by
  have hb:=(double_mem n u v).mp h
  unfold double_parent at hb
  split_ifs at hb <;> omega

theorem double_tree (n:Int) (hn:6≤n):Tree n (double_edges n):=by
  refine ⟨?_,⟨?_,?_⟩,connected_of_distances n _ double_depth (double_distances n hn)⟩
  · change (((SumLib.Zrange 2 (n+1)).map (fun x=>(double_parent x,x))).length:Int)=n-1
    rw[List.length_map]
    change ((SumLib.Zrange_aux 2 (n+1-2).toNat).length:Int)=n-1
    rw[range_length];omega
  · rintro ⟨u,v⟩ he
    have hb:=double_edge_bounds n u v hn he
    dsimp only
    omega
  · rintro ⟨u,v⟩ ⟨x,y⟩ he hf (h|h)
    · exact h
    · have hb:=double_edge_bounds n u v hn he
      have hc:=double_edge_bounds n x y hn hf
      have hh:=Prod.mk.inj h
      dsimp only at hh
      omega

theorem double_parity (n:Int) (hn:6≤n):RootParityCount n (double_edges n) 3:=by
  have he:count n (fun x=>double_depth x%2=0)=3:=count_exact_list n _ [1,5,6] (by decide) (by
    intro x
    simp only[List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false]
    unfold double_depth
    split_ifs <;> omega)
  have hsum:=parity_count_sum n double_depth (by omega)
  refine ⟨double_depth,double_distances n hn,?_⟩
  rw[he]
  omega

theorem double_cover (n:Int) (hn:6≤n):MinCoverSize n (double_edges n) 2:=by
  have hc:count n (fun x=>x=1 ∨ x=2)=2:=count_exact_list n _ [1,2] (by decide) (by
    intro x
    simp only[List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false]
    omega)
  refine ⟨2,⟨⟨fun x=>x=1 ∨ x=2,⟨?_,?_⟩,hc.symm⟩,?_⟩,rfl⟩
  · intro x hx;omega
  · rintro ⟨u,v⟩ he
    have hb:=(double_mem n u v).mp he
    unfold double_parent at hb
    left
    split_ifs at hb <;> omega
  · rintro z ⟨sel,hcover,rfl⟩
    have h13:(1,3)∈double_edges n:=(double_mem n 1 3).mpr ⟨rfl,by omega,by omega⟩
    have h25:(2,5)∈double_edges n:=(double_mem n 2 5).mpr ⟨rfl,by omega,by omega⟩
    have ha:=hcover.2 (1,3) h13
    have hb:=hcover.2 (2,5) h25
    dsimp only at ha hb
    rcases ha with ha|ha <;> rcases hb with hb|hb
    · exact count_two n sel 1 2 (by omega) (by omega) ha hb (by omega)
    · exact count_two n sel 1 5 (by omega) (by omega) ha hb (by omega)
    · exact count_two n sel 3 2 (by omega) (by omega) ha hb (by omega)
    · exact count_two n sel 3 5 (by omega) (by omega) ha hb (by omega)

theorem double_wrong (n:Int) (hn:6≤n):WrongTree n (double_edges n):=wrong_of_counts n _ (double_tree n hn) (double_parity n hn) (double_cover n hn)

theorem nth_map {A B:Type} (f:A→B) (xs:List A) (i:Int) (d:A) (e:B) (hi:0≤i ∧ i<Zlength xs):Znth i (xs.map f) e=f (Znth i xs d):=ListLib.Znth_map f xs i d e hi
theorem nth_app_first {A:Type} (d:A) (xs ys:List A) (i:Int) (hi:0≤i ∧ i<Zlength xs):Znth i (xs++ys) d=Znth i xs d:=ListLib.app_Znth1 d xs ys i hi
theorem nth_snoc_last {A:Type} (d:A) (xs:List A) (x:A):Znth (Zlength xs) (xs++[x]) d=x:=by
  rw[app_Znth2 d xs [x] (Zlength xs) (by omega),Int.sub_self]
  rfl

theorem range_get (lo:Int) (k i:Nat) (hi:i<k):(SumLib.Zrange_aux lo k).getD i 0=lo+i:=by
  induction k generalizing lo i with
  | zero=>omega
  | succ k ih=>
    cases i with
    | zero=>simp only[SumLib.Zrange_aux,List.getD_cons_zero,Nat.cast_zero,Int.add_zero]
    | succ i=>
      rw[SumLib.Zrange_aux,List.getD_cons_succ,ih (lo+1) i (by omega)]
      simp only[Nat.cast_add,Nat.cast_one]
      omega

theorem double_length (n:Int) (hn:6≤n):Zlength (double_edges n)=n-1:=(double_tree n hn).1

theorem double_index (n i:Int) (d:Edge) (hn:6≤n) (hi:0≤i ∧ i<n-1):
    Znth i (double_edges n) d=(double_parent (i+2),i+2):=by
  have hl:Zlength (SumLib.Zrange 2 (n+1))=n-1:=by
    change ((SumLib.Zrange_aux 2 (n+1-2).toNat).length:Int)=n-1
    rw[range_length];omega
  have hr:Znth i (SumLib.Zrange 2 (n+1)) 0=i+2:=by
    change (SumLib.Zrange_aux 2 (n+1-2).toNat).getD i.toNat 0=i+2
    rw[range_get 2 _ _ (by omega)]
    omega
  unfold double_edges
  rw[nth_map (fun x=>(double_parent x,x)) (SumLib.Zrange 2 (n+1)) i 0 d (by rw[hl];exact hi),hr]

theorem double_arrays (n:Int) (us vs:List Int) (d:Edge) (hn:6≤n)
    (hu:Zlength us=n-1) (hv:Zlength vs=n-1)
    (hh:∀i,0≤i ∧ i<n-1→(((i=3 ∨ i=4)→Znth i us 0=2) ∧ ((i≠3 ∧ i≠4)→Znth i us 0=1)) ∧ Znth i vs 0=i+2):
    ∀i,0≤i ∧ i<n-1→Znth i us 0=(Znth i (double_edges n) d).1 ∧ Znth i vs 0=(Znth i (double_edges n) d).2:=by
  intro i hi
  have h:=hh i hi
  rw[double_index n i d hn hi]
  dsimp only
  refine ⟨?_,h.2⟩
  unfold double_parent
  split_ifs with hs
  · exact h.1.1 (by omega)
  · exact h.1.2 (by omega)

theorem seed_arrays:Zlength ([1,1,1,2,2]:List Int)=5 ∧ Zlength ([2,3,4,5,6]:List Int)=5 ∧
    ∀i:Int,0≤i ∧ i<5→(((i=3 ∨ i=4)→Znth i ([1,1,1,2,2]:List Int) 0=2) ∧ ((i≠3 ∧ i≠4)→Znth i ([1,1,1,2,2]:List Int) 0=1)) ∧ Znth i [2,3,4,5,6] 0=i+2:=by
  refine ⟨rfl,rfl,?_⟩
  intro i hi
  have he:i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4:=by omega
  rcases he with rfl|rfl|rfl|rfl|rfl
  all_goals norm_num [Znth] <;> decide

theorem arrays_extend (m v:Int) (us vs:List Int) (hm:5≤m) (hv:v=m+2)
    (hu:Zlength us=m) (hvs:Zlength vs=m)
    (hh:∀i,0≤i ∧ i<m→(((i=3 ∨ i=4)→Znth i us 0=2) ∧ ((i≠3 ∧ i≠4)→Znth i us 0=1)) ∧ Znth i vs 0=i+2):
    ∀i,0≤i ∧ i<m+1→(((i=3 ∨ i=4)→Znth i (us++[1]) 0=2) ∧ ((i≠3 ∧ i≠4)→Znth i (us++[1]) 0=1)) ∧ Znth i (vs++[v]) 0=i+2:=by
  intro i hi
  by_cases he:i=m
  · subst i
    have h1:Znth m (us++[1]) 0=1:=by rw[←hu];exact nth_snoc_last 0 us 1
    have h2:Znth m (vs++[v]) 0=v:=by rw[←hvs];exact nth_snoc_last 0 vs v
    rw[h1,h2]
    omega
  · rw[nth_app_first 0 us [1] i (by omega),nth_app_first 0 vs [v] i (by omega)]
    exact hh i (by omega)

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P045_959C_mahmoud_and_ehab_and_the_wrong_algorithm_lib
