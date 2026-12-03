import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Codeforces.GraphInstances
import MaxMinLib.MaxMin
import SumLib.ZRange
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Perm.Subperm
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P051_639B_bear_and_forgotten_tree_3_lib
open AUXLib GraphLib GraphInstances MaxMinLib
set_option maxHeartbeats 400000
def TreeVertex (n v:Int):Prop:=1≤v ∧ v≤n
def RememberedGraph (n:Int) (es:List (Int×Int)):ZGraph:=⟨TreeVertex n,fun x y=>(x,y)∈es ∨ (y,x)∈es⟩
def PathInEdges (n:Int) (es:List (Int×Int)) (p:List Int):Prop:=
  0<Zlength p ∧ p.Nodup ∧ valid_vpath (P:=ZPath) (RememberedGraph n es) (Znth 0 p 0) p (Znth (Zlength p-1) p 0)
def RootPathInEdges (n:Int) (es:List (Int×Int)) (p:List Int):Prop:=PathInEdges n es p ∧ Znth 0 p 0=1
def IncreasingParentTree (n:Int) (es:List (Int×Int)):Prop:=
  Zlength es=n-1 ∧ ∀k,0≤k ∧ k<n-1→∃parent,Znth k es (0,0)=(parent,k+2) ∧ 1≤parent ∧ parent<k+2
def PathsControlledByRootHeight (n:Int) (es:List (Int×Int)) (h:Int):Prop:=∀p,PathInEdges n es p→Zlength p-1≤2*h
def ValidRememberedTree (n d h:Int) (es:List (Int×Int)):Prop:=
  IncreasingParentTree n es ∧
  (∀v,1≤v ∧ v≤n→∃p,PathInEdges n es p ∧ Znth 0 p 0=1 ∧ Znth (Zlength p-1) p 0=v) ∧
  max_value_of_subset (·≤·) (RootPathInEdges n es) (fun p=>Zlength p-1) h ∧
  max_value_of_subset (·≤·) (PathInEdges n es) (fun p=>Zlength p-1) d ∧ PathsControlledByRootHeight n es h
def Pre (n d h:Int):Prop:=(2≤n ∧ n≤100000) ∧ (1≤h ∧ h≤d) ∧ d≤n-1
def Feasible (n d h:Int):Prop:=d≤2*h ∧ (d≠1 ∨ n≤2)
def CanonicalParent (d h k:Int):Int:=if k<h then k+1 else if d=h then 2 else if k=h then 1 else if k<d then k+1 else 1
def CanonicalEndpoints (d h k u v:Int):Prop:=u=CanonicalParent d h k ∧ v=k+2
def Spec (n d h:Int) (out:Option (List (Int×Int))):Prop:=
  (∃es,out=some es ∧ ValidRememberedTree n d h es) ∨ (out=none ∧ ∀es,¬ValidRememberedTree n d h es)

theorem diameter_le_twice_height (n d h:Int) (es:List (Int×Int)) (hh:ValidRememberedTree n d h es):d≤2*h:=by
  rcases hh.2.2.2.1 with ⟨p,⟨hp,_⟩,hlen⟩
  have hb:=hh.2.2.2.2 p hp
  dsimp only at hlen
  omega

def Walk {A:Type} (R:A→A→Prop):List A→Prop
  | []=>True
  | [_]=>True
  | x::y::tl=>R x y ∧ Walk R (y::tl)
def UnitStep (x y:Int):Prop:=y=x+1 ∨ y=x-1

theorem walk_tail {A:Type} (R:A→A→Prop) (x:A) (xs:List A) (h:Walk R (x::xs)):Walk R xs:=by
  cases xs with
  | nil=>trivial
  | cons y ys=>exact h.2

theorem unit_continue (dir:Int) (hd:dir=1 ∨ dir=-1) (x y:Int) (tl:List Int)
    (hy:y=x+dir) (hnd:(x::y::tl).Nodup) (hw:Walk UnitStep (x::y::tl)):
    Walk (fun a b=>b=a+dir) (x::y::tl):=by
  induction tl generalizing x y with
  | nil=>exact ⟨hy,trivial⟩
  | cons z tl ih=>
    have htail:=(List.nodup_cons.mp hnd).2
    have hne:z≠x:=by
      intro he;subst z
      exact (List.nodup_cons.mp hnd).1 (List.mem_cons_of_mem y (List.mem_cons_self))
    have hnext:z=y+dir:=by
      have hs:=hw.2.1
      change z=y+1 ∨ z=y-1 at hs
      omega
    exact ⟨hy,ih y z hnext htail hw.2⟩

theorem unit_monotone (p:List Int) (hnd:p.Nodup) (hw:Walk UnitStep p):
    ∃dir:Int,(dir=1 ∨ dir=-1) ∧ Walk (fun a b=>b=a+dir) p:=by
  cases p with
  | nil=>exact ⟨1,Or.inl rfl,trivial⟩
  | cons x xs=>
    cases xs with
    | nil=>exact ⟨1,Or.inl rfl,trivial⟩
    | cons y ys=>
      rcases hw.1 with he|he
      · exact ⟨1,Or.inl rfl,unit_continue 1 (Or.inl rfl) x y ys he hnd hw⟩
      · exact ⟨-1,Or.inr rfl,unit_continue (-1) (Or.inr rfl) x y ys (by omega) hnd hw⟩

theorem directional_last (dir x:Int) (xs:List Int) (hw:Walk (fun a b=>b=a+dir) (x::xs)):
    (x::xs).getLastD 0=x+(Zlength (x::xs)-1)*dir:=by
  induction xs generalizing x with
  | nil=>change x=x+(1-1)*dir;ring
  | cons y ys ih=>
    have hh:=ih y hw.2
    change (y::ys).getLastD 0=x+(Zlength (x::y::ys)-1)*dir
    rw[hh]
    simp only[Zlength_cons]
    rw[hw.1]
    ring

theorem unit_start_bound (L c:Int) (tl:List Int) (hc:1≤c ∧ c<L) (hnd:(c::tl).Nodup)
    (hw:Walk UnitStep (c::tl)) (hb:∀x∈c::tl,0≤x ∧ x≤L):Zlength (c::tl)≤L:=by
  obtain ⟨dir,hdir,hd⟩:=unit_monotone (c::tl) hnd hw
  have hlast:=directional_last dir c tl hd
  have hm:(c::tl).getLastD 0∈c::tl:=by
    rw[List.getLastD_cons]
    exact List.getLastD_mem_cons
  have hend:=hb _ hm
  rcases hdir with rfl|rfl <;> simp only[Int.mul_one,Int.mul_neg,Int.mul_one] at hlast <;> omega

abbrev SpineVertex:=Sum Int Int
def PendantStep (c:Int):SpineVertex→SpineVertex→Prop
  | .inl a,.inl b=>UnitStep a b
  | .inl a,.inr _=>a=c
  | .inr _,.inl b=>b=c
  | .inr _,.inr _=>False
def SpineValid (L:Int):SpineVertex→Prop
  | .inl a=>0≤a ∧ a≤L
  | .inr _=>True

theorem spine_form (c x:Int) (tl:List SpineVertex) (hnd:(Sum.inl x::tl).Nodup)
    (hw:Walk (PendantStep c) (Sum.inl x::tl)):
    (∃coords:List Int,tl=coords.map Sum.inl ∧ Walk UnitStep (x::coords)) ∨
    (∃(coords:List Int) (leaf:Int),tl=coords.map Sum.inl++[Sum.inr leaf] ∧ Walk UnitStep (x::coords) ∧ (x::coords).getLastD 0=c):=by
  induction tl generalizing x with
  | nil=>exact Or.inl ⟨[],rfl,trivial⟩
  | cons y tl ih=>
    cases y with
    | inl y=>
      have htail:=(List.nodup_cons.mp hnd).2
      rcases ih y htail hw.2 with ⟨coords,he,hcoords⟩|⟨coords,leaf,he,hcoords,hend⟩
      · exact Or.inl ⟨y::coords,by rw[he];rfl,hw.1,hcoords⟩
      · exact Or.inr ⟨y::coords,leaf,by rw[he];rfl,⟨hw.1,hcoords⟩,hend⟩
    | inr leaf=>
      have he:x=c:=hw.1
      cases tl with
      | nil=>exact Or.inr ⟨[],leaf,rfl,trivial,he⟩
      | cons z tl=>
        cases z with
        | inr leaf2=>exact hw.2.1.elim
        | inl z=>
          have hz:z=c:=hw.2.1
          have hne:Sum.inl x∉(Sum.inr leaf::Sum.inl z::tl):=(List.nodup_cons.mp hnd).1
          have hxz:x=z:=by omega
          apply False.elim
          apply hne
          exact List.mem_cons_of_mem _ (List.mem_cons.mpr (Or.inl (congrArg Sum.inl hxz)))

theorem unit_end_bound (L c x:Int) (tl:List Int) (hc:1≤c ∧ c<L) (hnd:(x::tl).Nodup)
    (hw:Walk UnitStep (x::tl)) (hb:∀z∈x::tl,0≤z ∧ z≤L) (hend:(x::tl).getLastD 0=c):Zlength (x::tl)≤L:=by
  obtain ⟨dir,hdir,hd⟩:=unit_monotone (x::tl) hnd hw
  have hlast:=directional_last dir x tl hd
  have hx:=hb x List.mem_cons_self
  rw[hend] at hlast
  rcases hdir with rfl|rfl <;> simp only[Int.mul_one,Int.mul_neg,Int.mul_one] at hlast <;> omega

theorem unit_length_bound (L x:Int) (tl:List Int) (hnd:(x::tl).Nodup)
    (hw:Walk UnitStep (x::tl)) (hb:∀z∈x::tl,0≤z ∧ z≤L):Zlength (x::tl)-1≤L:=by
  obtain ⟨dir,hdir,hd⟩:=unit_monotone (x::tl) hnd hw
  have hlast:=directional_last dir x tl hd
  have hx:=hb x List.mem_cons_self
  have hm:(x::tl).getLastD 0∈x::tl:=by
    rw[List.getLastD_cons]
    exact List.getLastD_mem_cons
  have hend:=hb _ hm
  rcases hdir with rfl|rfl <;> simp only[Int.mul_one,Int.mul_neg,Int.mul_one] at hlast <;> omega

theorem unit_closed_length (x:Int) (tl:List Int) (hnd:(x::tl).Nodup)
    (hw:Walk UnitStep (x::tl)) (hend:(x::tl).getLastD 0=x):Zlength (x::tl)=1:=by
  obtain ⟨dir,hdir,hd⟩:=unit_monotone (x::tl) hnd hw
  have hlast:=directional_last dir x tl hd
  rw[hend] at hlast
  rcases hdir with rfl|rfl <;> simp only[Int.mul_one,Int.mul_neg,Int.mul_one] at hlast <;> omega

theorem length_map {A B:Type} (f:A→B) (xs:List A):Zlength (xs.map f)=Zlength xs:=by
  unfold AUXLib.Zlength
  rw[List.length_map]

theorem spine_nodup (xs:List Int) (h:(xs.map (Sum.inl : Int→SpineVertex)).Nodup):xs.Nodup:=List.Nodup.of_map _ h

theorem spine_bounds (L:Int) (xs:List Int) (h:∀z∈xs.map (Sum.inl : Int→SpineVertex),SpineValid L z):∀z∈xs,0≤z ∧ z≤L:=by
  intro z hz
  exact h (Sum.inl z) (List.mem_map.mpr ⟨z,hz,rfl⟩)

theorem pendant_length_bound (L c:Int) (p:List SpineVertex) (hc:1≤c ∧ c<L)
    (hnd:p.Nodup) (hw:Walk (PendantStep c) p) (hb:∀z∈p,SpineValid L z):Zlength p-1≤L:=by
  cases p with
  | nil=>change -1≤L;omega
  | cons v tl=>
    cases v with
    | inl x=>
      rcases spine_form c x tl hnd hw with ⟨xs,rfl,hxs⟩|⟨xs,leaf,rfl,hxs,hend⟩
      · have hn:=spine_nodup (x::xs) hnd
        have hx:=spine_bounds L (x::xs) hb
        have hl:=unit_length_bound L x xs hn hxs hx
        simpa only[Zlength_cons,length_map] using hl
      · have hn:((x::xs).map (Sum.inl : Int→SpineVertex)).Nodup:=List.Nodup.of_append_left hnd
        have hx:∀z∈(x::xs).map (Sum.inl : Int→SpineVertex),SpineValid L z:=by
          intro z hz;exact hb z (List.mem_append_left _ hz)
        have hl:=unit_end_bound L c x xs hc (spine_nodup _ hn) hxs (spine_bounds L _ hx) hend
        simp only[Zlength_cons,Zlength_app,length_map,Zlength_nil] at hl ⊢
        omega
    | inr leaf=>
      cases tl with
      | nil=>change 0≤L;omega
      | cons v tl=>
        cases v with
        | inr leaf2=>exact hw.1.elim
        | inl x=>
          have he:x=c:=hw.1
          subst x
          have htail:=(List.nodup_cons.mp hnd).2
          have hbt:∀z∈Sum.inl c::tl,SpineValid L z:=by intro z hz;exact hb z (List.mem_cons_of_mem _ hz)
          rcases spine_form c c tl htail hw.2 with ⟨xs,rfl,hxs⟩|⟨xs,leaf2,rfl,hxs,hend⟩
          · have hl:=unit_start_bound L c xs hc (spine_nodup _ htail) hxs (spine_bounds L _ hbt)
            simp only[Zlength_cons,length_map] at hl ⊢
            omega
          · have hn:((c::xs).map (Sum.inl : Int→SpineVertex)).Nodup:=List.Nodup.of_append_left htail
            have hl:=unit_closed_length c xs (spine_nodup _ hn) hxs hend
            simp only[Zlength_cons,Zlength_app,length_map,Zlength_nil] at hl ⊢
            omega

theorem unit_center_bound (L c:Int) (tl:List Int) (hc:0≤c ∧ c≤L ∧ L≤2*c)
    (hnd:(c::tl).Nodup) (hw:Walk UnitStep (c::tl)) (hb:∀z∈c::tl,0≤z ∧ z≤L):Zlength (c::tl)-1≤c:=by
  obtain ⟨dir,hdir,hd⟩:=unit_monotone (c::tl) hnd hw
  have hlast:=directional_last dir c tl hd
  have hm:(c::tl).getLastD 0∈c::tl:=by rw[List.getLastD_cons];exact List.getLastD_mem_cons
  have hend:=hb _ hm
  rcases hdir with rfl|rfl <;> simp only[Int.mul_one,Int.mul_neg,Int.mul_one] at hlast <;> omega

theorem pendant_root_bound (L c:Int) (tl:List SpineVertex) (hc:1≤c ∧ c≤L ∧ L≤2*c)
    (hnd:(Sum.inl c::tl).Nodup) (hw:Walk (PendantStep c) (Sum.inl c::tl))
    (hb:∀z∈Sum.inl c::tl,SpineValid L z):Zlength (Sum.inl c::tl)-1≤c:=by
  rcases spine_form c c tl hnd hw with ⟨xs,rfl,hxs⟩|⟨xs,leaf,rfl,hxs,hend⟩
  · have hl:=unit_center_bound L c xs (by omega) (spine_nodup _ hnd) hxs (spine_bounds L _ hb)
    simpa only[Zlength_cons,length_map] using hl
  · have hn:((c::xs).map (Sum.inl : Int→SpineVertex)).Nodup:=List.Nodup.of_append_left hnd
    have hl:=unit_closed_length c xs (spine_nodup _ hn) hxs hend
    simp only[Zlength_cons,Zlength_app,length_map,Zlength_nil] at hl ⊢
    omega

theorem pendant_symm (c:Int) (x y:SpineVertex) (hh:PendantStep c x y):PendantStep c y x:=by
  cases x <;> cases y <;> dsimp only[PendantStep,UnitStep] at hh ⊢ <;> omega

def encode_ne (d h x:Int):SpineVertex:=
  if 1≤x ∧ x≤d+1 then Sum.inl (if x≤h+1 then h+1-x else x-1) else Sum.inr x
def encode_eq (h x:Int):SpineVertex:=
  if 1≤x ∧ x≤h+1 then Sum.inl (x-1) else Sum.inr x

theorem encode_ne_injective (d h:Int) (hh:1≤h ∧ h<d):Function.Injective (encode_ne d h):=by
  intro x y he
  unfold encode_ne at he
  split_ifs at he <;> simp only[Sum.inl.injEq,Sum.inr.injEq,Sum.inl_ne_inr,Sum.inr_ne_inl] at he <;> omega

theorem encode_eq_injective (h:Int):Function.Injective (encode_eq h):=by
  intro x y he
  unfold encode_eq at he
  split_ifs at he <;> simp only[Sum.inl.injEq,Sum.inr.injEq,Sum.inl_ne_inr,Sum.inr_ne_inl] at he <;> omega

theorem encode_ne_valid (d h x:Int) (hh:1≤h ∧ h≤d):SpineValid d (encode_ne d h x):=by
  unfold encode_ne
  split_ifs <;> dsimp only[SpineValid] <;> omega

theorem encode_eq_valid (h x:Int):SpineValid h (encode_eq h x):=by
  unfold encode_eq
  split_ifs <;> dsimp only[SpineValid] <;> omega

theorem encode_ne_edge (d h k:Int) (hh:1≤h ∧ h<d) (hk:0≤k):
    PendantStep h (encode_ne d h (CanonicalParent d h k)) (encode_ne d h (k+2)):=by
  unfold CanonicalParent encode_ne
  split_ifs <;> dsimp only[PendantStep,UnitStep] <;> omega

theorem encode_eq_edge (h k:Int) (hh:1≤h) (hk:0≤k):
    PendantStep 1 (encode_eq h (CanonicalParent h h k)) (encode_eq h (k+2)):=by
  unfold CanonicalParent encode_eq
  split_ifs <;> dsimp only[PendantStep,UnitStep] <;> omega

theorem encode_ne_root (d h:Int) (hh:1≤h ∧ h≤d):encode_ne d h 1=Sum.inl h:=by
  unfold encode_ne
  rw[if_pos (by omega),if_pos (by omega)]
  congr 1
  omega

theorem encode_eq_root (h:Int) (hh:1≤h):encode_eq h 1=Sum.inl 0:=by
  unfold encode_eq
  rw[if_pos (by omega)]
  rfl

theorem valid_walk (g:ZGraph) (u v:Int) (p:List Int) (hp:valid_vpath (P:=ZPath) g u p v):Walk (step g) p:=by
  induction p generalizing u v with
  | nil=>trivial
  | cons x xs ih=>
    cases xs with
    | nil=>trivial
    | cons y ys=>
      obtain ⟨rest,he⟩:=valid_vpath_start _ _ _ _ hp
      have hu: x=u:=(List.cons.inj he).1
      subst u
      rcases valid_vpath_cons_inv _ _ _ _ hp with ⟨he,_⟩|⟨z,hs,hp'⟩
      · cases he
      · obtain ⟨rest',he'⟩:=valid_vpath_start _ _ _ _ hp'
        have hz:y=z:=(List.cons.inj he').1
        subst z
        exact ⟨hs,ih _ _ hp'⟩

theorem walk_map {A B:Type} (R:A→A→Prop) (S:B→B→Prop) (f:A→B) (p:List A)
    (hh:∀x y,R x y→S (f x) (f y)) (hw:Walk R p):Walk S (p.map f):=by
  induction p with
  | nil=>trivial
  | cons x xs ih=>
    cases xs with
    | nil=>trivial
    | cons y ys=>exact ⟨hh x y hw.1,ih hw.2⟩

def CanonicalEdges (n d h:Int) (es:List (Int×Int)):Prop:=
  ∀x y,(x,y)∈es↔∃k,0≤k ∧ k<n-1 ∧ x=CanonicalParent d h k ∧ y=k+2

theorem canonical_step_ne (n d h:Int) (es:List (Int×Int)) (hh:1≤h ∧ h<d)
    (he:CanonicalEdges n d h es) (x y:Int) (hs:step (RememberedGraph n es) x y):
    PendantStep h (encode_ne d h x) (encode_ne d h y):=by
  have hx:=(step_iff _ _ _).mp hs
  rcases hx.1 with hxy|hyx
  · obtain ⟨k,hk,_,rfl,rfl⟩:=(he x y).mp hxy
    exact encode_ne_edge d h k hh hk
  · obtain ⟨k,hk,_,rfl,rfl⟩:=(he y x).mp hyx
    exact pendant_symm _ _ _ (encode_ne_edge d h k hh hk)

theorem canonical_step_eq (n h:Int) (es:List (Int×Int)) (hh:1≤h)
    (he:CanonicalEdges n h h es) (x y:Int) (hs:step (RememberedGraph n es) x y):
    PendantStep 1 (encode_eq h x) (encode_eq h y):=by
  have hx:=(step_iff _ _ _).mp hs
  rcases hx.1 with hxy|hyx
  · obtain ⟨k,hk,_,rfl,rfl⟩:=(he x y).mp hxy
    exact encode_eq_edge h k hh hk
  · obtain ⟨k,hk,_,rfl,rfl⟩:=(he y x).mp hyx
    exact pendant_symm _ _ _ (encode_eq_edge h k hh hk)

theorem range_length (lo:Int) (k:Nat):(SumLib.Zrange_aux lo k).length=k:=by
  induction k generalizing lo with
  | zero=>rfl
  | succ k ih=>simp only[SumLib.Zrange_aux,List.length_cons,ih]

theorem range_zlength (lo hi:Int) (hh:lo≤hi):Zlength (SumLib.Zrange lo hi)=hi-lo:=by
  change ((SumLib.Zrange_aux lo (hi-lo).toNat).length:Int)=hi-lo
  rw[range_length]
  omega

theorem walk_vertices (g:ZGraph) (x y:Int) (tl:List Int) (hw:Walk (step g) (x::y::tl)):
    ∀v∈x::y::tl,g.zv v:=by
  induction tl generalizing x y with
  | nil=>
    have hs:=(step_iff _ _ _).mp hw.1
    intro v hv
    rcases List.mem_cons.mp hv with rfl|hv
    · exact hs.2.1
    · have he:=List.mem_singleton.mp hv;subst v;exact hs.2.2
  | cons z tl ih=>
    intro v hv
    rcases List.mem_cons.mp hv with rfl|hv
    · exact ((step_iff _ _ _).mp hw.1).2.1
    · exact ih _ _ hw.2 _ hv

theorem path_size_bound (n:Int) (es:List (Int×Int)) (p:List Int) (hn:2≤n) (hp:PathInEdges n es p):Zlength p≤n:=by
  cases p with
  | nil=>change 0≤n;omega
  | cons x xs=>
    cases xs with
    | nil=>change 1≤n;omega
    | cons y tl=>
      have hv:=walk_vertices _ x y tl (valid_walk _ _ _ _ hp.2.2)
      have hsub:(x::y::tl)⊆SumLib.Zrange 1 (n+1):=by
        intro v hv'
        have hb:=hv v hv'
        change 1≤v ∧ v≤n at hb
        exact (SumLib.In_Zrange _ _ _).mp (by omega)
      have hl:=(List.subperm_of_subset hp.2.1 hsub).length_le
      have hr:=range_zlength 1 (n+1) (by omega)
      change ((x::y::tl).length:Int)≤n
      change ((SumLib.Zrange 1 (n+1)).length:Int)=n+1-1 at hr
      omega

theorem canonical_diameter_bound (n d h:Int) (es:List (Int×Int)) (p:List Int)
    (hpre:Pre n d h) (hf:Feasible n d h) (he:CanonicalEdges n d h es)
    (hp:PathInEdges n es p):Zlength p-1≤d:=by
  have hw:=valid_walk _ _ _ _ hp.2.2
  by_cases hdh:d=h
  · subst d
    by_cases hh:h=1
    · have hn:n≤2:=by rcases hf.2 with hn|hn <;> omega
      have hl:=path_size_bound n es p hpre.1.1 hp
      omega
    · have hwalk:=walk_map (step (RememberedGraph n es)) (PendantStep 1) (encode_eq h) p (canonical_step_eq n h es hpre.2.1.1 he) hw
      have hb:∀z∈p.map (encode_eq h),SpineValid h z:=by
        intro z hz;obtain ⟨x,_,rfl⟩:=List.mem_map.mp hz;exact encode_eq_valid h x
      have hl:=pendant_length_bound h 1 _ (by have hx:=hpre.2.1.1;omega) (hp.2.1.map (encode_eq_injective h)) hwalk hb
      simpa only[length_map] using hl
  · have hh:1≤h ∧ h<d:=by have hx:=hpre.2.1;omega
    have hwalk:=walk_map (step (RememberedGraph n es)) (PendantStep h) (encode_ne d h) p (canonical_step_ne n d h es hh he) hw
    have hb:∀z∈p.map (encode_ne d h),SpineValid d z:=by
      intro z hz;obtain ⟨x,_,rfl⟩:=List.mem_map.mp hz;exact encode_ne_valid d h x (by omega)
    have hl:=pendant_length_bound d h _ hh (hp.2.1.map (encode_ne_injective d h hh)) hwalk hb
    simpa only[length_map] using hl

theorem canonical_height_bound (n d h:Int) (es:List (Int×Int)) (p:List Int)
    (hpre:Pre n d h) (hf:Feasible n d h) (he:CanonicalEdges n d h es)
    (hp:RootPathInEdges n es p):Zlength p-1≤h:=by
  by_cases hdh:d=h
  · rw[←hdh];exact canonical_diameter_bound n d h es p hpre hf he hp.1
  · cases p with
    | nil=>have hn:=hp.1.1;change 0<0 at hn;omega
    | cons x xs=>
      have hx:x=1:=hp.2
      subst x
      have hh:1≤h ∧ h<d:=by have hx:=hpre.2.1;omega
      have hw:=valid_walk _ _ _ _ hp.1.2.2
      have hwalk:=walk_map (step (RememberedGraph n es)) (PendantStep h) (encode_ne d h) (1::xs) (canonical_step_ne n d h es hh he) hw
      have hb:∀z∈(1::xs).map (encode_ne d h),SpineValid d z:=by
        intro z hz;obtain ⟨x,_,rfl⟩:=List.mem_map.mp hz;exact encode_ne_valid d h x (by omega)
      have hn:((1::xs).map (encode_ne d h)).Nodup:=hp.1.2.1.map (encode_ne_injective d h hh)
      rw[List.map_cons,encode_ne_root d h (by omega)] at hwalk hb hn
      have hl:=pendant_root_bound d h _ (by have hx:=hf.1;omega) hn hwalk hb
      simpa only[Zlength_cons,length_map] using hl

theorem last_nth (p:List Int):Znth (Zlength p-1) p 0=p.getLastD 0:=by
  change p.getD (((p.length:Int)-1).toNat) 0=p.getLastD 0
  rw[show (((p.length:Int)-1).toNat)=p.length-1 by omega,List.getD_eq_getElem?_getD,List.getLastD_eq_getLast?,List.getLast?_eq_getElem?]

theorem walk_valid (g:ZGraph) (x:Int) (xs:List Int) (hw:Walk (step g) (x::xs)):
    valid_vpath (P:=ZPath) g x (x::xs) ((x::xs).getLastD 0):=by
  induction xs generalizing x with
  | nil=>exact valid_vpath_empty g x
  | cons y ys ih=>exact valid_vpath_cons g x y (y::ys) _ hw.1 (ih y hw.2)

theorem walk_path (n:Int) (es:List (Int×Int)) (p:List Int) (hne:p≠[]) (hnd:p.Nodup)
    (hw:Walk (step (RememberedGraph n es)) p):PathInEdges n es p:=by
  cases p with
  | nil=>contradiction
  | cons x xs=>
    refine ⟨?_,hnd,?_⟩
    · change (0:Int)<(xs.length:Int)+1;omega
    · rw[last_nth]
      exact walk_valid _ x xs hw

theorem walk_snoc {A:Type} (R:A→A→Prop) (p:List A) (x d:A) (hp:p≠[])
    (hw:Walk R p) (hx:R (p.getLastD d) x):Walk R (p++[x]):=by
  induction p with
  | nil=>contradiction
  | cons y ys ih=>
    cases ys with
    | nil=>exact ⟨hx,trivial⟩
    | cons z zs=>exact ⟨hw.1,ih (List.cons_ne_nil _ _) hw.2 hx⟩

theorem walk_reverse (R:Int→Int→Prop) (hs:∀x y,R x y→R y x) (p:List Int) (hw:Walk R p):Walk R p.reverse:=by
  induction p with
  | nil=>trivial
  | cons x xs ih=>
    cases xs with
    | nil=>trivial
    | cons y ys=>
      rw[List.reverse_cons]
      apply walk_snoc R _ x 0 (List.reverse_ne_nil_iff.mpr (List.cons_ne_nil _ _)) (ih hw.2)
      simpa only[List.getLastD_eq_getLast?,List.getLast?_reverse,List.head?_cons,Option.getD_some] using hs x y hw.1

theorem walk_append (R:Int→Int→Prop) (p:List Int) (y:Int) (ys:List Int)
    (hp:p≠[]) (ha:Walk R p) (hb:Walk R (y::ys)) (hc:R (p.getLastD 0) y):Walk R (p++y::ys):=by
  induction p with
  | nil=>contradiction
  | cons x xs ih=>
    cases xs with
    | nil=>exact ⟨hc,hb⟩
    | cons z zs=>exact ⟨ha.1,ih (List.cons_ne_nil _ _) ha.2 hc⟩

theorem remembered_symm (n:Int) (es:List (Int×Int)) (x y:Int) (hh:step (RememberedGraph n es) x y):step (RememberedGraph n es) y x:=by
  have hs:=(step_iff _ _ _).mp hh
  exact (step_iff _ _ _).mpr ⟨hs.1.symm,hs.2.2,hs.2.1⟩

theorem canonical_step (n d h k:Int) (es:List (Int×Int)) (hpre:Pre n d h)
    (he:CanonicalEdges n d h es) (hk:0≤k ∧ k<n-1):step (RememberedGraph n es) (CanonicalParent d h k) (k+2):=by
  have hparent:1≤CanonicalParent d h k ∧ CanonicalParent d h k<k+2:=by
    have hh:=hpre.2.1
    unfold CanonicalParent
    split_ifs <;> omega
  refine (step_iff _ _ _).mpr ⟨Or.inl ((he _ _).mpr ⟨k,hk.1,hk.2,rfl,rfl⟩),?_,?_⟩
  · change 1≤CanonicalParent d h k ∧ CanonicalParent d h k≤n
    omega
  · change 1≤k+2 ∧ k+2≤n
    omega

theorem range_walk_aux (R:Int→Int→Prop) (lo:Int) (m:Nat)
    (hh:∀k,lo≤k ∧ k<lo+m-1→R k (k+1)):Walk R (SumLib.Zrange_aux lo m):=by
  induction m generalizing lo with
  | zero=>trivial
  | succ m ih=>
    cases m with
    | zero=>trivial
    | succ m=>
      change R lo (lo+1) ∧ Walk R (SumLib.Zrange_aux (lo+1) (m+1))
      refine ⟨hh lo (by omega),ih (lo+1) ?_⟩
      intro k hk
      exact hh k (by omega)

theorem range_walk (R:Int→Int→Prop) (lo hi:Int) (hh:∀k,lo≤k ∧ k<hi-1→R k (k+1)):
    Walk R (SumLib.Zrange lo hi):=by
  by_cases h:lo≤hi
  · apply range_walk_aux
    intro k hk
    exact hh k (by omega)
  · have he:(hi-lo).toNat=0:=by omega
    rw[SumLib.Zrange,he]
    trivial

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

theorem range_nth (lo hi i:Int) (hh:0≤i ∧ i<hi-lo):Znth i (SumLib.Zrange lo hi) 0=lo+i:=by
  change (SumLib.Zrange_aux lo (hi-lo).toNat).getD i.toNat 0=lo+i
  rw[range_get _ _ _ (by omega)]
  omega

theorem range_cons (lo hi:Int) (hh:lo<hi):SumLib.Zrange lo hi=lo::SumLib.Zrange (lo+1) hi:=by
  unfold SumLib.Zrange
  rw[show (hi-lo).toNat=(hi-(lo+1)).toNat+1 by omega]
  rfl

theorem first_arm (n d h v:Int) (es:List (Int×Int)) (hpre:Pre n d h)
    (he:CanonicalEdges n d h es) (hv:1≤v ∧ v≤h+1):PathInEdges n es (SumLib.Zrange 1 (v+1)):=by
  have hn:SumLib.Zrange 1 (v+1)≠[]:=by rw[range_cons _ _ (by omega)];exact List.cons_ne_nil _ _
  apply walk_path n es _ hn (SumLib.NoDup_Zrange _ _)
  apply range_walk
  intro k hk
  have hhd:=hpre.2.1
  have hdn:=hpre.2.2
  have hs:=canonical_step n d h (k-1) es hpre he (by omega)
  have hp:CanonicalParent d h (k-1)=k:=by rw[CanonicalParent,if_pos (by omega)];omega
  simpa only[hp,show k-1+2=k+1 by omega] using hs

theorem range_last (lo hi:Int) (hh:lo<hi):(SumLib.Zrange lo hi).getLastD 0=hi-1:=by
  rw[←last_nth,range_zlength _ _ (by omega),range_nth _ _ _ (by omega)]
  omega

theorem second_arm (n d h v:Int) (es:List (Int×Int)) (hpre:Pre n d h)
    (he:CanonicalEdges n d h es) (hdh:h<d) (hv:h+2≤v ∧ v≤d+1):PathInEdges n es (1::SumLib.Zrange (h+2) (v+1)):=by
  have hh:=hpre.2.1
  have hdn:=hpre.2.2
  have hn:(1::SumLib.Zrange (h+2) (v+1)).Nodup:=by
    apply List.nodup_cons.mpr
    refine ⟨?_,SumLib.NoDup_Zrange _ _⟩
    intro hm;have hx:=(SumLib.In_Zrange _ _ _).mpr hm;omega
  apply walk_path n es _ (List.cons_ne_nil _ _) hn
  have hw:Walk (step (RememberedGraph n es)) (SumLib.Zrange (h+2) (v+1)):=by
    apply range_walk
    intro k hk
    have hs:=canonical_step n d h (k-1) es hpre he (by omega)
    have hp:CanonicalParent d h (k-1)=k:=by
      rw[CanonicalParent,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos (by omega)]
      omega
    simpa only[hp,show k-1+2=k+1 by omega] using hs
  rw[range_cons (h+2) (v+1) (by omega)] at hw ⊢
  refine ⟨?_,hw⟩
  have hs:=canonical_step n d h h es hpre he (by omega)
  simpa only[CanonicalParent,lt_self_iff_false,if_false,if_neg (by omega : d≠h),if_pos rfl] using hs

theorem leaf_ne (n d h v:Int) (es:List (Int×Int)) (hpre:Pre n d h)
    (he:CanonicalEdges n d h es) (hdh:h<d) (hv:d+1<v ∧ v≤n):PathInEdges n es [1,v]:=by
  have hh:=hpre.2.1
  have hs:=canonical_step n d h (v-2) es hpre he (by omega)
  have hp:CanonicalParent d h (v-2)=1:=by
    rw[CanonicalParent,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  have hs':step (RememberedGraph n es) 1 v:=by simpa only[hp,show v-2+2=v by omega] using hs
  apply walk_path n es [1,v] (List.cons_ne_nil _ _)
  · simp only[List.nodup_cons,List.nodup_nil,List.mem_singleton,List.not_mem_nil,not_false_eq_true,and_true]
    omega
  · exact ⟨hs',trivial⟩

theorem leaf_eq (n h v:Int) (es:List (Int×Int)) (hpre:Pre n h h)
    (he:CanonicalEdges n h h es) (hv:h+1<v ∧ v≤n):PathInEdges n es [1,2,v]:=by
  have hh:=hpre.2.1
  have h12:=canonical_step n h h 0 es hpre he (by have hn:=hpre.1.1;omega)
  have h2v:=canonical_step n h h (v-2) es hpre he (by omega)
  have hp0:CanonicalParent h h 0=1:=by rw[CanonicalParent,if_pos (by omega)];rfl
  have hp:CanonicalParent h h (v-2)=2:=by rw[CanonicalParent,if_neg (by omega),if_pos rfl]
  have hs12:step (RememberedGraph n es) 1 2:=by simpa only[hp0] using h12
  have hs2v:step (RememberedGraph n es) 2 v:=by simpa only[hp,show v-2+2=v by omega] using h2v
  apply walk_path n es [1,2,v] (List.cons_ne_nil _ _)
  · refine List.nodup_cons.mpr ⟨?_,List.nodup_cons.mpr ⟨?_,List.nodup_singleton v⟩⟩
    · intro hm
      rcases List.mem_cons.mp hm with he|he
      · norm_num at he
      · have hv1:=List.mem_singleton.mp he
        omega
    · intro hm
      have hv2:=List.mem_singleton.mp hm
      omega
  · exact ⟨hs12,hs2v,trivial⟩

theorem canonical_connected (n d h:Int) (es:List (Int×Int)) (hpre:Pre n d h)
    (he:CanonicalEdges n d h es):∀v,1≤v ∧ v≤n→∃p,PathInEdges n es p ∧ Znth 0 p 0=1 ∧ Znth (Zlength p-1) p 0=v:=by
  intro v hv
  have hh:=hpre.2.1
  by_cases hvh:v≤h+1
  · refine ⟨SumLib.Zrange 1 (v+1),first_arm n d h v es hpre he (by omega),?_,?_⟩
    · rw[range_nth _ _ _ (by omega),Int.add_zero]
    · rw[last_nth,range_last _ _ (by omega)];omega
  · by_cases hdh:d=h
    · subst d
      refine ⟨[1,2,v],leaf_eq n h v es hpre he (by omega),rfl,?_⟩
      rw[last_nth];rfl
    · have hdh':h<d:=by omega
      by_cases hvd:v≤d+1
      · refine ⟨1::SumLib.Zrange (h+2) (v+1),second_arm n d h v es hpre he hdh' (by omega),rfl,?_⟩
        rw[last_nth]
        have heLast:(1::SumLib.Zrange (h+2) (v+1)).getLastD 0=(SumLib.Zrange (h+2) (v+1)).getLastD 0:=by
          rw[range_cons (h+2) (v+1) (by omega)]
          rfl
        rw[heLast,range_last _ _ (by omega)];omega
      · refine ⟨[1,v],leaf_ne n d h v es hpre he hdh' (by omega),rfl,?_⟩
        rw[last_nth];rfl

#check canonical_connected

theorem canonical_diameter_witness (n d h:Int) (es:List (Int×Int)) (hpre:Pre n d h)
    (he:CanonicalEdges n d h es) (hdh:h<d):∃p,PathInEdges n es p ∧ Zlength p-1=d:=by
  have hh:=hpre.2.1
  let a:=SumLib.Zrange 1 (h+2)
  let b:=SumLib.Zrange (h+2) (d+2)
  have ha:PathInEdges n es a:=by
    simpa only[show h+1+1=h+2 by omega] using first_arm n d h (h+1) es hpre he (by omega)
  have hb:PathInEdges n es (1::b):=by
    simpa only[show d+1+1=d+2 by omega] using second_arm n d h (d+1) es hpre he hdh (by omega)
  have haw:=walk_reverse _ (remembered_symm n es) a (valid_walk _ _ _ _ ha.2.2)
  have hbw:=valid_walk _ _ _ _ hb.2.2
  have hlast:a.reverse.getLastD 0=1:=by
    rw[List.getLastD_eq_getLast?,List.getLast?_reverse]
    dsimp only[a]
    rw[range_cons _ _ (by omega)]
    rfl
  have han:a≠[]:=by dsimp only[a];rw[range_cons _ _ (by omega)];exact List.cons_ne_nil _ _
  have hwalk:Walk (step (RememberedGraph n es)) (a.reverse++b):=by
    dsimp only[b] at hbw ⊢
    rw[range_cons (h+2) (d+2) (by omega)] at hbw ⊢
    exact walk_append _ _ _ _ (List.reverse_ne_nil_iff.mpr han) haw hbw.2 (by rw[hlast];exact hbw.1)
  have hnd:(a.reverse++b).Nodup:=by
    have hrev:a.reverse.Nodup:=List.nodup_reverse.mpr ha.2.1
    apply hrev.append (SumLib.NoDup_Zrange _ _)
    intro x hx hy
    have hx':=(SumLib.In_Zrange 1 (h+2) x).mpr (List.mem_reverse.mp hx)
    have hy':=(SumLib.In_Zrange (h+2) (d+2) x).mpr hy
    omega
  refine ⟨a.reverse++b,walk_path n es _ (List.append_ne_nil_of_left_ne_nil (List.reverse_ne_nil_iff.mpr han) _) hnd hwalk,?_⟩
  have haLen:=range_zlength 1 (h+2) (by omega)
  have hbLen:=range_zlength (h+2) (d+2) (by omega)
  change Zlength (a.reverse++b)-1=d
  rw[Zlength_app]
  have har:Zlength a.reverse=Zlength a:=by unfold AUXLib.Zlength;rw[List.length_reverse]
  rw[har]
  dsimp only[a,b]
  omega

#check canonical_diameter_witness

theorem canonical_valid (n d h:Int) (es:List (Int×Int)) (hpre:Pre n d h) (hf:Feasible n d h)
    (ht:IncreasingParentTree n es) (he:CanonicalEdges n d h es):ValidRememberedTree n d h es:=by
  have hh:=hpre.2.1
  have hr:PathInEdges n es (SumLib.Zrange 1 (h+2)):=by
    simpa only[show h+1+1=h+2 by omega] using first_arm n d h (h+1) es hpre he (by omega)
  have hrl:Zlength (SumLib.Zrange 1 (h+2))-1=h:=by rw[range_zlength _ _ (by omega)];omega
  have hroot:RootPathInEdges n es (SumLib.Zrange 1 (h+2)):=⟨hr,by rw[range_nth _ _ _ (by omega),Int.add_zero]⟩
  refine ⟨ht,canonical_connected n d h es hpre he,?_,?_,?_⟩
  · refine ⟨_,⟨hroot,?_⟩,hrl⟩
    intro p hp
    dsimp only
    rw[hrl]
    exact canonical_height_bound n d h es p hpre hf he hp
  · by_cases hd:d=h
    · refine ⟨_,⟨hr,?_⟩,hrl.trans hd.symm⟩
      intro p hp
      dsimp only
      rw[hrl,←hd]
      exact canonical_diameter_bound n d h es p hpre hf he hp
    · obtain ⟨p,hp,hl⟩:=canonical_diameter_witness n d h es hpre he (by omega)
      refine ⟨p,⟨hp,?_⟩,hl⟩
      intro q hq
      dsimp only
      rw[hl]
      exact canonical_diameter_bound n d h es q hpre hf he hq
  · intro p hp
    have hb:=canonical_diameter_bound n d h es p hpre hf he hp
    have hf':=hf.1
    omega

#check canonical_valid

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

theorem zip_length (us vs:List Int) (hu:Zlength us=Zlength vs):Zlength (us.zip vs)=Zlength us:=by
  have hl:us.length=vs.length:=by change (us.length:Int)=(vs.length:Int) at hu;omega
  unfold AUXLib.Zlength
  rw[List.length_zip,hl,Nat.min_self]

theorem zip_nth (us vs:List Int) (i:Int) (hu:Zlength us=Zlength vs) (hi:0≤i ∧ i<Zlength us):
    Znth i (us.zip vs) (0,0)=(Znth i us 0,Znth i vs 0):=ListLib.Znth_combine i us vs 0 0 hi (by change 0≤i ∧ i<Zlength vs;omega)

theorem arrays_tree (n d h:Int) (us vs:List Int) (hpre:Pre n d h)
    (hu:Zlength us=n-1) (hv:Zlength vs=n-1)
    (hc:∀k,0≤k ∧ k<n-1→CanonicalEndpoints d h k (Znth k us 0) (Znth k vs 0)):
    IncreasingParentTree n (us.zip vs) ∧ CanonicalEdges n d h (us.zip vs):=by
  have hlen:Zlength (us.zip vs)=n-1:=(zip_length us vs (by omega)).trans hu
  have hind:∀k,0≤k ∧ k<n-1→Znth k (us.zip vs) (0,0)=(CanonicalParent d h k,k+2):=by
    intro k hk
    rw[zip_nth us vs k (by omega) (by omega)]
    exact Prod.ext (hc k hk).1 (hc k hk).2
  constructor
  · refine ⟨hlen,?_⟩
    intro k hk
    refine ⟨CanonicalParent d h k,hind k hk,?_⟩
    have hh:=hpre.2.1
    unfold CanonicalParent
    split_ifs <;> omega
  · intro x y
    constructor
    · intro hxy
      obtain ⟨k,hk0,hk1,hk⟩:=mem_nth (us.zip vs) (0,0) (x,y) hxy
      have hh:=hind k (by omega)
      rw[hk] at hh
      exact ⟨k,hk0,by omega,(Prod.mk.inj hh).1,(Prod.mk.inj hh).2⟩
    · rintro ⟨k,hk0,hk1,rfl,rfl⟩
      rw[←hind k ⟨hk0,hk1⟩]
      exact nth_mem _ _ _ (by omega)

theorem arrays_spec (n d h:Int) (us vs:List Int) (hpre:Pre n d h) (hf:Feasible n d h)
    (hu:Zlength us=n-1) (hv:Zlength vs=n-1)
    (hc:∀k,0≤k ∧ k<n-1→CanonicalEndpoints d h k (Znth k us 0) (Znth k vs 0)):
    Spec n d h (some (us.zip vs)):=by
  have ht:=arrays_tree n d h us vs hpre hu hv hc
  exact Or.inl ⟨_,rfl,canonical_valid n d h _ hpre hf ht.1 ht.2⟩

theorem diameter_one_size (n h:Int) (es:List (Int×Int)) (hh:ValidRememberedTree n 1 h es):n≤2:=by
  by_contra hn
  obtain ⟨u,hu,hul,huh⟩:=hh.1.2 0 (by omega)
  obtain ⟨v,hv,hvl,hvh⟩:=hh.1.2 1 (by omega)
  have hu1:u=1:=by omega
  subst u
  norm_num only at hu hv
  have h12:(1,2)∈es:=by rw[←hu];exact nth_mem es (0,0) 0 (by have hl:=hh.1.1;omega)
  have hv3:(v,3)∈es:=by rw[←hv];exact nth_mem es (0,0) 1 (by have hl:=hh.1.1;omega)
  have s12:step (RememberedGraph n es) 1 2:=(step_iff _ _ _).mpr ⟨Or.inl h12,by change 1≤(1:Int) ∧ 1≤n;omega,by change 1≤(2:Int) ∧ 2≤n;omega⟩
  have sv3:step (RememberedGraph n es) v 3:=(step_iff _ _ _).mpr ⟨Or.inl hv3,by change 1≤v ∧ v≤n;omega,by change 1≤(3:Int) ∧ 3≤n;omega⟩
  have hp:∃p,PathInEdges n es p ∧ Zlength p=3:=by
    have he:v=1 ∨ v=2:=by omega
    rcases he with rfl|rfl
    · refine ⟨[2,1,3],walk_path n es _ (by decide) (by decide) ⟨remembered_symm n es 1 2 s12,sv3,trivial⟩,rfl⟩
    · refine ⟨[1,2,3],walk_path n es _ (by decide) (by decide) ⟨s12,sv3,trivial⟩,rfl⟩
  obtain ⟨p,hp,hl⟩:=hp
  obtain ⟨q,⟨_,hmax⟩,hq⟩:=hh.2.2.2.1
  have hb:=hmax p hp
  dsimp only at hq hb
  omega

theorem none_twice (n d h:Int) (hd:2*h<d):Spec n d h none:=by
  refine Or.inr ⟨rfl,?_⟩
  intro es hh
  have hb:=diameter_le_twice_height n d h es hh
  omega

theorem none_one (n d h:Int) (hd:d=1) (hn:2<n):Spec n d h none:=by
  subst d
  refine Or.inr ⟨rfl,?_⟩
  intro es hh
  have hb:=diameter_one_size n h es hh
  omega

theorem nth_app_first {A:Type} (d:A) (xs ys:List A) (i:Int) (hi:0≤i ∧ i<Zlength xs):
    Znth i (xs++ys) d=Znth i xs d:=ListLib.app_Znth1 d xs ys i hi

theorem nth_snoc_last {A:Type} (d:A) (xs:List A) (x:A):Znth (Zlength xs) (xs++[x]) d=x:=by
  rw[app_Znth2 d xs [x] (Zlength xs) (by omega),Int.sub_self]
  rfl

theorem endpoints_extend (d h count u v:Int) (us vs:List Int)
    (hu:Zlength us=count) (hv:Zlength vs=count)
    (hc:∀k,0≤k ∧ k<count→CanonicalEndpoints d h k (Znth k us 0) (Znth k vs 0))
    (hnew:CanonicalEndpoints d h count u v):
    ∀k,0≤k ∧ k<count+1→CanonicalEndpoints d h k (Znth k (us++[u]) 0) (Znth k (vs++[v]) 0):=by
  intro k hk
  by_cases he:k=count
  · subst k
    have h1:Znth count (us++[u]) 0=u:=by rw[←hu];exact nth_snoc_last 0 us u
    have h2:Znth count (vs++[v]) 0=v:=by rw[←hv];exact nth_snoc_last 0 vs v
    rw[h1,h2]
    exact hnew
  · rw[nth_app_first 0 us [u] k (by omega),nth_app_first 0 vs [v] k (by omega)]
    exact hc k (by omega)

theorem zip_arrays (us vs:List Int) (d:Int×Int) (hh:Zlength us=Zlength vs):
    ∀i,0≤i ∧ i<Zlength (us.zip vs)→Znth i us 0=(Znth i (us.zip vs) d).1 ∧ Znth i vs 0=(Znth i (us.zip vs) d).2:=by
  intro i hi
  have hdefault:Znth i (us.zip vs) d=Znth i (us.zip vs) (0,0):=ListLib.Znth_indep (us.zip vs) i d (0,0) hi
  rw[hdefault,zip_nth us vs i hh (by rw[zip_length us vs hh] at hi;exact hi)]
  exact ⟨rfl,rfl⟩

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P051_639B_bear_and_forgotten_tree_3_lib
