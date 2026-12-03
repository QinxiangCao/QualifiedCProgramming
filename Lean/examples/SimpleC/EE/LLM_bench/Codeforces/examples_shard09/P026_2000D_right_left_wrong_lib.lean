import SimpleC.SL.LeanPrinterPrelude
import SumLib.ZRange
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_lib
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P026_2000D_right_left_wrong_lib
open AUXLib
noncomputable local instance (P:Prop):Decidable P:=Classical.propDecidable P
noncomputable def RangeSum (lo hi:Int) (f:Int  →  Int):Int:=SumLib.sum (fun i=> lo ≤ i ∧ i < hi) f

def Erased (st st':List Int) (l r:Int):Prop:=Zlength st'=Zlength st ∧
  ∀i,0 ≤ i ∧ i < Zlength st  →  (l ≤ i ∧ i ≤ r ∧ Znth i st' 0=46) ∨ (¬(l ≤ i ∧ i ≤ r) ∧ Znth i st' 0=Znth i st 0)
noncomputable def OpStep (a:List Int) (st st':List Int×Int):Prop:=∃l r,
  0 ≤ l ∧ l < r ∧ r < Zlength st.1 ∧ Znth l st.1 0=76 ∧ Znth r st.1 0=82 ∧ Erased st.1 st'.1 l r ∧
  st'.2=st.2+RangeSum l (r+1) (fun i=> Znth i a 0)
noncomputable def Spec (a s:List Int) (out:Int):Prop:=
  (∃st,Relation.ReflTransGen (OpStep a) (s,0) st ∧ out=st.2) ∧
  ∀st,Relation.ReflTransGen (OpStep a) (s,0) st  →  st.2 ≤ out

def Pre (_a _s:List Int):Prop:=True
noncomputable def PrefixSumsPrefix (a pref:List Int):Prop:=
  (1 ≤ Zlength pref ∧ Zlength pref ≤ Zlength a+1) ∧ ∀i,0 ≤ i ∧ i < Zlength pref  →  Znth i pref 0=RangeSum 0 i (fun k=> Znth k a 0)
noncomputable def PrefixSums (a pref:List Int):Prop:=
  Zlength pref=Zlength a+1 ∧ ∀i,0 ≤ i ∧ i ≤ Zlength a  →  Znth i pref 0=RangeSum 0 i (fun k=> Znth k a 0)
noncomputable def PairScore (a:List Int) (pairs:List (Int×Int)):Int:=
  pairs.foldr (fun p acc=> RangeSum p.1 (p.2+1) (fun i=> Znth i a 0)+acc) 0

def PairValid (s:List Int) (p:Int×Int):Prop:=0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 < Zlength s ∧ Znth p.1 s 0=76 ∧ Znth p.2 s 0=82

def OrderedGreedyPairs (s:List Int) (l r:Int) (pairs:List (Int×Int)):Prop:=
  Forall (fun p=> PairValid s p ∧ p.1 < l ∧ r < p.2) pairs ∧
  (∀i j,0 ≤ i ∧ i < j ∧ j < Zlength pairs  →  (Znth i pairs (0,0)).1 < (Znth j pairs (0,0)).1 ∧ (Znth j pairs (0,0)).2 < (Znth i pairs (0,0)).2) ∧
  (∀i,0 ≤ i ∧ i < l  →  (Znth i s 0=76 ↔ i∈pairs.map Prod.fst)) ∧
  (∀i,r < i ∧ i < Zlength s  →  (Znth i s 0=82 ↔ i∈pairs.map Prod.snd))
noncomputable def GreedyProgress (a s:List Int) (l r score:Int):Prop:=∃pairs,OrderedGreedyPairs s l r pairs ∧ score=PairScore a pairs

theorem nth_mem {A:Type} (xs:List A) (d:A) (i:Int) (hi:0 ≤ i ∧ i < Zlength xs):Znth i xs d∈xs :=
  (Forall_Znth (fun x=> x∈xs) d xs).mp (Forall.iff_forall_mem.mpr (fun _ h=> h)) i hi

theorem mem_index {A:Type} (xs:List A) (d x:A) (hx:x∈xs):∃i,(0 ≤ i ∧ i < Zlength xs) ∧ Znth i xs d=x := by
  induction xs with
  | nil =>  cases hx
  | cons y ys ih => 
    rcases List.mem_cons.mp hx with he|hy
    · subst x
      exact ⟨0,⟨by omega,by rw[Zlength_cons];have :=Zlength_nonneg ys;omega⟩,Znth0_cons d y ys⟩
    · obtain ⟨i,hi,hv⟩:=ih hy
      refine ⟨i+1,⟨by omega,by rw[Zlength_cons];omega⟩,?_⟩
      rw[Znth_cons d (i+1) y ys (by omega),Int.add_sub_cancel]
      exact hv

theorem range_zero (f:Int  →  Int):RangeSum 0 0 f=0 := SumLib.sum_Z_range_empty 0 0 f (le_refl _)
theorem range_step (f:Int  →  Int) (i:Int) (hi:0 ≤ i):RangeSum 0 (i+1) f=RangeSum 0 i f+f i :=
  SumLib.sum_Z_range_extend_right 0 i f hi

theorem range_split (lo mid hi:Int) (f:Int  →  Int) (h:lo ≤ mid ∧ mid ≤ hi):RangeSum lo hi f=RangeSum lo mid f+RangeSum mid hi f :=
  SumLib.sum_Z_range_split lo mid hi f h

theorem prefix_initial (a:List Int):PrefixSumsPrefix a [0] := by
  refine ⟨⟨by rfl,?_⟩,?_⟩
  · change 1 ≤ Zlength a+1
    have hh:=Zlength_nonneg a
    omega
  · intro i hi
    change 0 ≤ i ∧ i < 1 at hi
    have he:i=0:=by omega
    subst i
    exact (range_zero _).symm

theorem prefix_append (a pref:List Int) (i:Int) (hi:0 ≤ i ∧ i < Zlength a) (hl:Zlength pref=i+1)
    (hp:PrefixSumsPrefix a pref):PrefixSumsPrefix a (pref++[Znth i pref 0+Znth i a 0]) := by
  refine ⟨?_,?_⟩
  · rw[Zlength_app,Zlength_cons,Zlength_nil,hl]
    omega
  · intro j hj
    rw[Zlength_app,Zlength_cons,Zlength_nil,hl] at hj
    by_cases h:j < i+1
    · have he:Znth j (pref++[Znth i pref 0+Znth i a 0]) 0=Znth j pref 0:=ListLib.app_Znth1 0 pref _ j (by change 0 ≤ j ∧ j < Zlength pref;omega)
      rw[he]
      exact hp.2 j (by omega)
    · have he:j=i+1:=by omega
      subst j
      rw[app_Znth2 0 pref _ (i+1) (by omega),hl,Int.sub_self]
      change Znth i pref 0+Znth i a 0=RangeSum 0 (i+1) _
      rw[range_step _ i hi.1,hp.2 i (by omega)]

theorem prefix_complete (a pref:List Int) (hl:Zlength pref=Zlength a+1) (hp:PrefixSumsPrefix a pref):PrefixSums a pref :=
  ⟨hl,fun i hi=> hp.2 i (by omega)⟩

theorem prefix_value_bounds (a pref:List Int) (i:Int) (hi:0 ≤ i ∧ i < Zlength pref)
    (hp:PrefixSumsPrefix a pref) (hb:∀j,0 ≤ j ∧ j < Zlength a  →  1 ≤ Znth j a 0 ∧ Znth j a 0 ≤ 100000):
    0 ≤ Znth i pref 0 ∧ Znth i pref 0 ≤ i*100000 := by
  have hlen:=hp.1
  rw[hp.2 i hi]
  have hh:=SumLib.sum_Z_range_bounds 0 i (fun j=> Znth j a 0) 0 100000 hi.1 (fun j hj=> by have hv:=hb j (by omega);change 0 ≤ Znth j a 0 ∧ Znth j a 0 ≤ 100000;omega)
  change (i-0)*0 ≤ RangeSum 0 i (fun j=> Znth j a 0) ∧ RangeSum 0 i (fun j=> Znth j a 0) ≤ (i-0)*100000 at hh
  simpa only[Int.sub_zero,Int.mul_zero] using hh

theorem prefix_difference (a pref:List Int) (l r:Int) (hlr:0 ≤ l ∧ l ≤ r ∧ r < Zlength a)
    (hp:PrefixSums a pref):Znth (r+1) pref 0-Znth l pref 0=RangeSum l (r+1) (fun j=> Znth j a 0) := by
  rw[hp.2 (r+1) (by omega),hp.2 l (by omega),range_split 0 l (r+1) _ (by omega)]
  omega

theorem interval_bounds (a:List Int) (l r:Int) (hlr:0 ≤ l ∧ l ≤ r ∧ r < Zlength a)
    (hb:∀j,0 ≤ j ∧ j < Zlength a  →  1 ≤ Znth j a 0 ∧ Znth j a 0 ≤ 100000):
    0 ≤ RangeSum l (r+1) (fun j=> Znth j a 0) ∧ RangeSum l (r+1) (fun j=> Znth j a 0) ≤ Zlength a*100000 := by
  have hh:=SumLib.sum_Z_range_bounds l (r+1) (fun j=> Znth j a 0) 0 100000 (by omega) (fun j hj=> by have hv:=hb j (by omega);change 0 ≤ Znth j a 0 ∧ Znth j a 0 ≤ 100000;omega)
  change (r+1-l)*0 ≤ RangeSum l (r+1) (fun j=> Znth j a 0) ∧ RangeSum l (r+1) (fun j=> Znth j a 0) ≤ (r+1-l)*100000 at hh
  omega

theorem score_append (a:List Int) (xs ys:List (Int×Int)):PairScore a (xs++ys)=PairScore a xs+PairScore a ys := by
  induction xs with
  | nil => change PairScore a ys=0+PairScore a ys;rw[Int.zero_add]
  | cons p xs ih => 
    change RangeSum p.1 (p.2+1) _+PairScore a (xs++ys)=(RangeSum p.1 (p.2+1) _+PairScore a xs)+PairScore a ys
    rw[ih,Int.add_assoc]

theorem greedy_initial (a s:List Int):GreedyProgress a s 0 (Zlength s-1) 0 := by
  refine ⟨[],⟨Forall.nil,?_,?_,?_⟩,rfl⟩
  · intro i j h
    change 0 ≤ i ∧ i < j ∧ j < 0 at h
    omega
  · intro i hi;omega
  · intro i hi;omega

theorem greedy_skip_left (a s:List Int) (l r score:Int) (hl:0 ≤ l) (hc:Znth l s 0≠76)
    (hs:GreedyProgress a s l r score):GreedyProgress a s (l+1) r score := by
  obtain ⟨pairs,⟨hvalid,horder,hleft,hright⟩,hscore⟩:=hs
  refine ⟨pairs,⟨?_,horder,?_,hright⟩,hscore⟩
  · exact Forall.iff_forall_mem.mpr (fun p hp=> by have h:=hvalid.mem hp;exact ⟨h.1,by omega,h.2.2⟩)
  · intro i hi
    by_cases h:i < l
    · exact hleft i ⟨hi.1,h⟩
    · have he:i=l:=by omega
      subst i
      constructor
      · exact fun h=> False.elim (hc h)
      · intro hm
        obtain ⟨p,hp,he⟩:=List.mem_map.mp hm
        have hh:=hvalid.mem hp
        omega

theorem greedy_skip_right (a s:List Int) (l r score:Int) (hc:Znth r s 0≠82)
    (hs:GreedyProgress a s l r score):GreedyProgress a s l (r-1) score := by
  obtain ⟨pairs,⟨hvalid,horder,hleft,hright⟩,hscore⟩:=hs
  refine ⟨pairs,⟨?_,horder,hleft,?_⟩,hscore⟩
  · exact Forall.iff_forall_mem.mpr (fun p hp=> by have h:=hvalid.mem hp;exact ⟨h.1,h.2.1,by omega⟩)
  · intro i hi
    by_cases h:r < i
    · exact hright i ⟨h,hi.2⟩
    · have he:i=r:=by omega
      subst i
      constructor
      · exact fun h=> False.elim (hc h)
      · intro hm
        obtain ⟨p,hp,he⟩:=List.mem_map.mp hm
        have hh:=hvalid.mem hp
        omega

def Nested (pairs:List (Int×Int)):Prop:=pairs.Pairwise (fun p q=> p.1 < q.1 ∧ q.2 < p.2)

theorem ordered_nested (pairs:List (Int×Int))
    (ho:∀i j,0 ≤ i ∧ i < j ∧ j < Zlength pairs  →  (Znth i pairs (0,0)).1 < (Znth j pairs (0,0)).1 ∧ (Znth j pairs (0,0)).2 < (Znth i pairs (0,0)).2):Nested pairs := by
  induction pairs with
  | nil =>  exact List.Pairwise.nil
  | cons p ps ih => 
    apply List.pairwise_cons.mpr
    constructor
    · intro q hq
      obtain ⟨i,hi,he⟩:=mem_index ps (0,0) q hq
      have hh:=ho 0 (i+1) (by rw[Zlength_cons];omega)
      rw[Znth0_cons,Znth_cons (0,0) (i+1) p ps (by omega),Int.add_sub_cancel,he] at hh
      exact hh
    · apply ih
      intro i j hij
      have hh:=ho (i+1) (j+1) (by rw[Zlength_cons];omega)
      rw[Znth_cons (0,0) (i+1) p ps (by omega),Znth_cons (0,0) (j+1) p ps (by omega),Int.add_sub_cancel,Int.add_sub_cancel] at hh
      exact hh

theorem nested_nodup (pairs:List (Int×Int)) (hn:Nested pairs):
    (pairs.map Prod.fst).Nodup ∧ (pairs.map Prod.snd).Nodup := by
  induction pairs with
  | nil =>  exact ⟨List.nodup_nil,List.nodup_nil⟩
  | cons p ps ih => 
    obtain ⟨hh,ht⟩:=List.pairwise_cons.mp hn
    obtain ⟨hl,hr⟩:=ih ht
    constructor
    · apply List.nodup_cons.mpr
      refine ⟨?_,hl⟩
      intro hm
      obtain ⟨q,hq,he⟩:=List.mem_map.mp hm
      have hc:=hh q hq
      omega
    · apply List.nodup_cons.mpr
      refine ⟨?_,hr⟩
      intro hm
      obtain ⟨q,hq,he⟩:=List.mem_map.mp hm
      have hc:=hh q hq
      omega

theorem greedy_take (a s:List Int) (l r score:Int) (hvalid:PairValid s (l,r))
    (hs:GreedyProgress a s l r score):GreedyProgress a s (l+1) (r-1) (score+RangeSum l (r+1) (fun i=> Znth i a 0)) := by
  obtain ⟨pairs,⟨hp,ho,hl,hr⟩,hv⟩:=hs
  have hread:∀i,0 ≤ i ∧ i < Zlength pairs  →  Znth i (pairs++[(l,r)]) (0,0)=Znth i pairs (0,0) := by
    intro i hi
    exact ListLib.app_Znth1 (0,0) pairs _ i hi
  have hlast:Znth (Zlength pairs) (pairs++[(l,r)]) (0,0)=(l,r) := by
    rw[app_Znth2 (0,0) pairs _ (Zlength pairs) (le_refl _),Int.sub_self]
    rfl
  refine ⟨pairs++[(l,r)],⟨?_,?_,?_,?_⟩,?_⟩
  · apply Forall.iff_forall_mem.mpr
    intro p hin
    rcases List.mem_append.mp hin with hin|hin
    · have h:=hp.mem hin
      exact ⟨h.1,by omega,by omega⟩
    · have he:p=(l,r):=List.mem_singleton.mp hin
      subst p
      exact ⟨hvalid,by omega,by omega⟩
  · intro i j hij
    rw[Zlength_app,Zlength_cons,Zlength_nil] at hij
    rw[hread i (by omega)]
    by_cases hj:j < Zlength pairs
    · rw[hread j (by omega)]
      exact ho i j ⟨hij.1,hij.2.1,hj⟩
    · have he:j=Zlength pairs:=by omega
      rw[he,hlast]
      have hh:=hp.mem (nth_mem pairs (0,0) i (by omega))
      exact hh.2
  · intro i hi
    rw[List.map_append,List.map_cons,List.map_nil]
    by_cases h:i < l
    · constructor
      · intro hc
        exact List.mem_append.mpr (Or.inl ((hl i ⟨hi.1,h⟩).mp hc))
      · intro hm
        rcases List.mem_append.mp hm with hm|hm
        · exact (hl i ⟨hi.1,h⟩).mpr hm
        · have he:i=l:=List.mem_singleton.mp hm
          omega
    · have he:i=l:=by omega
      subst i
      exact ⟨fun _=> List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl)),fun _=> hvalid.2.2.2.1⟩
  · intro i hi
    rw[List.map_append,List.map_cons,List.map_nil]
    by_cases h:r < i
    · constructor
      · intro hc
        exact List.mem_append.mpr (Or.inl ((hr i ⟨h,hi.2⟩).mp hc))
      · intro hm
        rcases List.mem_append.mp hm with hm|hm
        · exact (hr i ⟨h,hi.2⟩).mpr hm
        · have he:i=r:=List.mem_singleton.mp hm
          omega
    · have he:i=r:=by omega
      subst i
      exact ⟨fun _=> List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl)),fun _=> hvalid.2.2.2.2⟩
  · rw[score_append,hv]
    change PairScore a pairs+RangeSum l (r+1) _=PairScore a pairs+(RangeSum l (r+1) _+0)
    rw[Int.add_zero]

noncomputable def Erase (s:List Int) (l r:Int):List Int:=List.ofFn (fun i:Fin s.length=> if l ≤ (i.val:Int) ∧ (i.val:Int) ≤ r then 46 else Znth (i.val:Int) s 0)

theorem erase_length (s:List Int) (l r:Int):Zlength (Erase s l r)=Zlength s := by
  change ((List.ofFn _).length:Int)=(s.length:Int)
  rw[List.length_ofFn]

theorem erase_read (s:List Int) (l r i:Int) (hi:0 ≤ i ∧ i < Zlength s):
    Znth i (Erase s l r) 0=if l ≤ i ∧ i ≤ r then 46 else Znth i s 0 := by
  have hn:i.toNat < s.length:=by change 0 ≤ i ∧ i < (s.length:Int) at hi;omega
  unfold Erase Znth
  rw[List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by rw[List.length_ofFn];exact hn),List.getElem_ofFn,Option.getD_some]
  rw[Int.toNat_of_nonneg hi.1]

theorem erased_exists (s:List Int) (l r:Int):Erased s (Erase s l r) l r := by
  refine ⟨erase_length s l r,?_⟩
  intro i hi
  rw[erase_read s l r i hi]
  by_cases h:l ≤ i ∧ i ≤ r
  · rw[if_pos h];exact Or.inl ⟨h.1,h.2,rfl⟩
  · rw[if_neg h];exact Or.inr ⟨h,rfl⟩

theorem nested_reachable (a s:List Int) (pairs:List (Int×Int)) (lo hi:Int)
    (hv:Forall (PairValid s) pairs) (hn:Nested pairs) (hb:Forall (fun p=> lo < p.1 ∧ p.2 < hi) pairs):
    ∃t,Relation.ReflTransGen (OpStep a) (s,0) (t,PairScore a pairs) ∧ Zlength t=Zlength s ∧
      ∀i,0 ≤ i ∧ i < Zlength s  →  (i ≤ lo ∨ hi ≤ i)  →  Znth i t 0=Znth i s 0 := by
  induction pairs generalizing lo hi with
  | nil =>  exact ⟨s,Relation.ReflTransGen.refl,rfl,fun _ _ _=> rfl⟩
  | cons p ps ih => 
    have hvh:=hv.mem (List.mem_cons_self)
    have hvt:Forall (PairValid s) ps:=Forall.iff_forall_mem.mpr (fun q hq=> hv.mem (List.mem_cons_of_mem p hq))
    obtain ⟨hnh,hnt⟩:=List.pairwise_cons.mp hn
    have hbh:=hb.mem (List.mem_cons_self)
    obtain ⟨t,ht,hlen,hout⟩:=ih p.1 p.2 hvt hnt (Forall.iff_forall_mem.mpr hnh)
    have her:=erased_exists t p.1 p.2
    refine ⟨Erase t p.1 p.2,?_,her.1.trans hlen,?_⟩
    · apply Relation.ReflTransGen.tail ht
      refine ⟨p.1,p.2,hvh.1,hvh.2.1,by rw[hlen];exact hvh.2.2.1,?_,?_,her,?_⟩
      · rw[hout p.1 (by have hh:=hvh;unfold PairValid at hh;omega) (Or.inl (le_refl _))]
        exact hvh.2.2.2.1
      · rw[hout p.2 (by have hh:=hvh;unfold PairValid at hh;omega) (Or.inr (le_refl _))]
        exact hvh.2.2.2.2
      · change RangeSum p.1 (p.2+1) _+PairScore a ps=PairScore a ps+RangeSum p.1 (p.2+1) _
        omega
    · intro i hi' hfar
      have hr:=her.2 i (by omega)
      rcases hr with ⟨hin0,hin1,he⟩|⟨_,he⟩
      · omega
      · rw[he]
        exact hout i hi' (by rcases hfar with h|h;exact Or.inl (by omega);exact Or.inr (by omega))

theorem nodup_bounded (xs:List Int) (n:Int) (hn:0 ≤ n) (hd:xs.Nodup) (hb:∀x,x∈xs  →  0 ≤ x ∧ x < n):Zlength xs ≤ n := by
  have hsub:xs.toFinset ⊆ Finset.Ico 0 n := by
    intro x hx
    exact Finset.mem_Ico.mpr (hb x (List.mem_toFinset.mp hx))
  have hh:=Finset.card_le_card hsub
  rw[List.toFinset_card_of_nodup hd,Int.card_Ico] at hh
  change (xs.length:Int) ≤ n
  omega

theorem pair_count_bound (s:List Int) (pairs:List (Int×Int)) (hv:Forall (PairValid s) pairs)
    (hn:Nested pairs):2*Zlength pairs ≤ Zlength s := by
  obtain ⟨hl,hr⟩:=nested_nodup pairs hn
  have hd:List.Disjoint (pairs.map Prod.fst) (pairs.map Prod.snd) := by
    intro x hx hy
    obtain ⟨p,hp,he⟩:=List.mem_map.mp hx
    obtain ⟨q,hq,hf⟩:=List.mem_map.mp hy
    have hpv:=(hv.mem hp).2.2.2.1
    have hqv:=(hv.mem hq).2.2.2.2
    rw[he] at hpv
    rw[hf] at hqv
    omega
  have hlen:=nodup_bounded ((pairs.map Prod.fst)++(pairs.map Prod.snd)) (Zlength s) (Zlength_nonneg s) (hl.append hr hd) (by
    intro x hx
    rcases List.mem_append.mp hx with hx|hx
    · obtain ⟨p,hp,he⟩:=List.mem_map.mp hx
      have hvp:=hv.mem hp
      unfold PairValid at hvp
      omega
    · obtain ⟨p,hp,he⟩:=List.mem_map.mp hx
      have hvp:=hv.mem hp
      unfold PairValid at hvp
      omega)
  have hlm:Zlength (pairs.map Prod.fst)=Zlength pairs:=by unfold Zlength;rw[List.length_map]
  have hrm:Zlength (pairs.map Prod.snd)=Zlength pairs:=by unfold Zlength;rw[List.length_map]
  rw[Zlength_app,hlm,hrm] at hlen
  omega

theorem score_bounds (a s:List Int) (pairs:List (Int×Int)) (hlen:Zlength s=Zlength a)
    (hv:Forall (PairValid s) pairs) (hb:∀j,0 ≤ j ∧ j < Zlength a  →  1 ≤ Znth j a 0 ∧ Znth j a 0 ≤ 100000):
    0 ≤ PairScore a pairs ∧ PairScore a pairs ≤ Zlength pairs*(Zlength a*100000) := by
  induction pairs with
  | nil =>  change 0 ≤ (0:Int) ∧ 0 ≤ 0*(Zlength a*100000);omega
  | cons p ps ih => 
    have hvp:=hv.mem (List.mem_cons_self)
    have hvt:Forall (PairValid s) ps:=Forall.iff_forall_mem.mpr (fun q hq=> hv.mem (List.mem_cons_of_mem p hq))
    have ht:=ih hvt
    have hp:=interval_bounds a p.1 p.2 (by unfold PairValid at hvp;omega) hb
    rw[Zlength_cons]
    change 0 ≤ RangeSum p.1 (p.2+1) _+PairScore a ps ∧ RangeSum p.1 (p.2+1) _+PairScore a ps ≤ (Zlength ps+1)*(Zlength a*100000)
    constructor  <;>  nlinarith

theorem greedy_score_bound (a s:List Int) (l r score:Int) (hlen:Zlength s=Zlength a) (hn:Zlength a ≤ 200000)
    (hs:GreedyProgress a s l r score) (hb:∀j,0 ≤ j ∧ j < Zlength a  →  1 ≤ Znth j a 0 ∧ Znth j a 0 ≤ 100000):
    0 ≤ score ∧ score ≤ 2000000000000000 := by
  obtain ⟨pairs,hp,hscore⟩:=hs
  have hv:Forall (PairValid s) pairs:=Forall.iff_forall_mem.mpr (fun p h=> (hp.1.mem h).1)
  have hcount:=pair_count_bound s pairs hv (ordered_nested pairs hp.2.1)
  have hbound:=score_bounds a s pairs hlen hv hb
  have hn0:=Zlength_nonneg a
  have hc0:=Zlength_nonneg pairs
  have hc:Zlength pairs ≤ 100000:=by omega
  have hprod:Zlength pairs*(Zlength a*100000) ≤ 100000*(200000*100000):=
    mul_le_mul hc (by omega) (by omega) (by omega)
  omega

theorem run_summary (a s:List Int) (st:List Int×Int) (h:Relation.ReflTransGen (OpStep a) (s,0) st):
    ∃ops,st.2=PairScore a ops ∧ Forall (PairValid s) ops ∧ (ops.map Prod.fst).Nodup ∧ (ops.map Prod.snd).Nodup ∧
      Zlength st.1=Zlength s ∧
      (∀i,0 ≤ i ∧ i < Zlength s  →  Znth i st.1 0=46 ∨ Znth i st.1 0=Znth i s 0) ∧
      (∀p,p∈ops  →  Znth p.1 st.1 0=46 ∧ Znth p.2 st.1 0=46) := by
  induction h with
  | refl => 
    refine ⟨[],rfl,Forall.nil,List.nodup_nil,List.nodup_nil,rfl,fun _ _=> Or.inr rfl,?_⟩
    intro p hp;cases hp
  | @tail st st' h hstep ih => 
    obtain ⟨ops,hscore,hvalid,hleft,hright,hlen,hchars,hused⟩:=ih
    obtain ⟨l,r,hl,hlr,hr,hL,hR,her,hadd⟩:=hstep
    have hlin:0 ≤ l ∧ l < Zlength s:=by omega
    have hrin:0 ≤ r ∧ r < Zlength s:=by omega
    have hsL:Znth l s 0=76 := by
      rcases hchars l hlin with he|he  <;>  omega
    have hsR:Znth r s 0=82 := by
      rcases hchars r hrin with he|he  <;>  omega
    have hln:l∉ops.map Prod.fst := by
      intro hm
      obtain ⟨p,hp,he⟩:=List.mem_map.mp hm
      have hu:=(hused p hp).1
      rw[he] at hu
      omega
    have hrn:r∉ops.map Prod.snd := by
      intro hm
      obtain ⟨p,hp,he⟩:=List.mem_map.mp hm
      have hu:=(hused p hp).2
      rw[he] at hu
      omega
    have hlength:Zlength st'.1=Zlength s:=her.1.trans hlen
    refine ⟨ops++[(l,r)],?_,?_,?_,?_,hlength,?_,?_⟩
    · rw[score_append,←hscore]
      change st'.2=st.2+(RangeSum l (r+1) _+0)
      rw[Int.add_zero]
      exact hadd
    · exact Forall.iff_forall_mem.mpr (by
        intro p hp
        rcases List.mem_append.mp hp with hp|hp
        · exact hvalid.mem hp
        · have he:p=(l,r):=List.mem_singleton.mp hp
          subst p
          exact ⟨hl,hlr,by omega,hsL,hsR⟩)
    · rw[List.map_append,List.map_cons,List.map_nil]
      apply hleft.append (List.nodup_singleton l)
      intro x hx hy
      have he:x=l:=List.mem_singleton.mp hy
      subst x
      exact hln hx
    · rw[List.map_append,List.map_cons,List.map_nil]
      apply hright.append (List.nodup_singleton r)
      intro x hx hy
      have he:x=r:=List.mem_singleton.mp hy
      subst x
      exact hrn hx
    · intro i hi
      rcases her.2 i (by omega) with ⟨_,_,he⟩|⟨_,he⟩
      · exact Or.inl he
      · rw[he]
        exact hchars i hi
    · intro p hp
      rcases List.mem_append.mp hp with hp|hp
      · have hv:=hvalid.mem hp
        have hu:=hused p hp
        constructor
        · rcases her.2 p.1 (by unfold PairValid at hv;omega) with ⟨_,_,he⟩|⟨_,he⟩
          · exact he
          · exact he.trans hu.1
        · rcases her.2 p.2 (by unfold PairValid at hv;omega) with ⟨_,_,he⟩|⟨_,he⟩
          · exact he
          · exact he.trans hu.2
      · have he:p=(l,r):=List.mem_singleton.mp hp
        subst p
        constructor
        · rcases her.2 l (by omega) with ⟨_,_,he⟩|⟨hn,_⟩
          · exact he
          · exact False.elim (hn ⟨le_refl _,by omega⟩)
        · rcases her.2 r (by omega) with ⟨_,_,he⟩|⟨hn,_⟩
          · exact he
          · exact False.elim (hn ⟨by omega,le_refl _⟩)

noncomputable def Covering (pairs:List (Int×Int)) (k:Int):List (Int×Int):=pairs.filter (fun p=> decide (p.1 ≤ k ∧ k ≤ p.2))

theorem mem_cover (pairs:List (Int×Int)) (k:Int) (p:Int×Int):p∈Covering pairs k ↔ p∈pairs ∧ p.1 ≤ k ∧ k ≤ p.2 := by
  unfold Covering
  simp only[List.mem_filter,decide_eq_true_eq]

theorem nodup_subset_length (xs ys:List Int) (hn:xs.Nodup) (hs:xs⊆ys):xs.length ≤ ys.length := by
  have hh:=Finset.card_le_card (show xs.toFinset⊆ys.toFinset from fun x hx=> List.mem_toFinset.mpr (hs (List.mem_toFinset.mp hx)))
  rw[List.toFinset_card_of_nodup hn] at hh
  exact le_trans hh (List.toFinset_card_le ys)

theorem covered_left (s:List Int) (greedy ops:List (Int×Int)) (l r k:Int)
    (hg:Forall (fun p=> PairValid s p ∧ p.1 < l ∧ r < p.2) greedy)
    (hl:∀i,0 ≤ i ∧ i < l  →  (Znth i s 0=76 ↔ i∈greedy.map Prod.fst))
    (ho:Forall (PairValid s) ops) (hn:(ops.map Prod.fst).Nodup)
    (hk:k ≤ r) (hstrict:∀p,p∈Covering ops k  →  p.1 < l):
    (Covering ops k).length ≤ (Covering greedy k).length := by
  have hnd:((Covering ops k).map Prod.fst).Nodup:=hn.sublist ((List.filter_sublist).map Prod.fst)
  have hsub:((Covering ops k).map Prod.fst)⊆((Covering greedy k).map Prod.fst) := by
    intro x hx
    obtain ⟨p,hp,he⟩:=List.mem_map.mp hx
    have hc:=(mem_cover ops k p).mp hp
    have hv:=ho.mem hc.1
    have hm: p.1∈greedy.map Prod.fst := (hl p.1 ⟨hv.1,hstrict p hp⟩).mp hv.2.2.2.1
    obtain ⟨q,hq,hqe⟩:=List.mem_map.mp hm
    have hqv:=hg.mem hq
    apply List.mem_map.mpr
    refine ⟨q,(mem_cover greedy k q).mpr ⟨hq,by omega,by omega⟩,?_⟩
    exact hqe.trans he
  have hh:=nodup_subset_length _ _ hnd hsub
  simpa only[List.length_map] using hh

theorem covered_right (s:List Int) (greedy ops:List (Int×Int)) (l r k:Int)
    (hg:Forall (fun p=> PairValid s p ∧ p.1 < l ∧ r < p.2) greedy)
    (hr:∀i,r < i ∧ i < Zlength s  →  (Znth i s 0=82 ↔ i∈greedy.map Prod.snd))
    (ho:Forall (PairValid s) ops) (hn:(ops.map Prod.snd).Nodup)
    (hk:l ≤ k) (hstrict:∀p,p∈Covering ops k  →  r < p.2):
    (Covering ops k).length ≤ (Covering greedy k).length := by
  have hnd:((Covering ops k).map Prod.snd).Nodup:=hn.sublist ((List.filter_sublist).map Prod.snd)
  have hsub:((Covering ops k).map Prod.snd)⊆((Covering greedy k).map Prod.snd) := by
    intro x hx
    obtain ⟨p,hp,he⟩:=List.mem_map.mp hx
    have hc:=(mem_cover ops k p).mp hp
    have hv:=ho.mem hc.1
    have hm: p.2∈greedy.map Prod.snd := (hr p.2 ⟨hstrict p hp,hv.2.2.1⟩).mp hv.2.2.2.2
    obtain ⟨q,hq,hqe⟩:=List.mem_map.mp hm
    have hqv:=hg.mem hq
    apply List.mem_map.mpr
    refine ⟨q,(mem_cover greedy k q).mpr ⟨hq,by omega,by omega⟩,?_⟩
    exact hqe.trans he
  have hh:=nodup_subset_length _ _ hnd hsub
  simpa only[List.length_map] using hh

theorem cover_count_bound (s:List Int) (greedy ops:List (Int×Int)) (l r k:Int)
    (hterm:r ≤ l ∧ l ≤ r+1) (hg:OrderedGreedyPairs s l r greedy) (hk:0 ≤ k ∧ k < Zlength s)
    (hc:∀i,0 ≤ i ∧ i < Zlength s  →  Znth i s 0=76 ∨ Znth i s 0=82)
    (ho:Forall (PairValid s) ops) (hn:(ops.map Prod.fst).Nodup ∧ (ops.map Prod.snd).Nodup):
    (Covering ops k).length ≤ (Covering greedy k).length := by
  by_cases h:k < l
  · apply covered_left s greedy ops l r k hg.1 hg.2.2.1 ho hn.1 (by omega)
    intro p hp
    have hh:=(mem_cover ops k p).mp hp
    omega
  · by_cases h':r < k
    · apply covered_right s greedy ops l r k hg.1 hg.2.2.2 ho hn.2 (by omega)
      intro p hp
      have hh:=(mem_cover ops k p).mp hp
      omega
    · have he:k=l:=by omega
      have he':k=r:=by omega
      rcases hc k hk with hcL|hcR
      · apply covered_right s greedy ops l r k hg.1 hg.2.2.2 ho hn.2 (by omega)
        intro p hp
        have hh:=(mem_cover ops k p).mp hp
        have hv:=(ho.mem hh.1).2.2.2.2
        have hneq:p.2≠k:=by intro heq;rw[heq] at hv;omega
        omega
      · apply covered_left s greedy ops l r k hg.1 hg.2.2.1 ho hn.1 (by omega)
        intro p hp
        have hh:=(mem_cover ops k p).mp hp
        have hv:=(ho.mem hh.1).2.2.2.1
        have hneq:p.1≠k:=by intro heq;rw[heq] at hv;omega
        omega

theorem range_add (lo hi:Int) (f g:Int → Int):RangeSum lo hi (fun x=>f x+g x)=RangeSum lo hi f+RangeSum lo hi g :=
  SumLib.sum_Z_range_add lo hi f g

theorem range_indicator (n l r:Int) (f:Int  →  Int) (h:0 ≤ l ∧ l ≤ r ∧ r < n):
    RangeSum 0 n (fun k=> if l ≤ k ∧ k ≤ r then f k else 0)=RangeSum l (r+1) f := by
  rw[range_split 0 l n _ (by omega),range_split l (r+1) n _ (by omega)]
  have hleft:RangeSum 0 l (fun k=> if l ≤ k ∧ k ≤ r then f k else 0)=0 := by
    calc
      _=RangeSum 0 l (fun _=> 0) := SumLib.sum_Z_range_ext _ _ _ _ (by intro k hk;rw[if_neg (by omega)])
      _=0 := SumLib.sum_Z_range_zero 0 l
  have hright:RangeSum (r+1) n (fun k=> if l ≤ k ∧ k ≤ r then f k else 0)=0 := by
    calc
      _=RangeSum (r+1) n (fun _=> 0) := SumLib.sum_Z_range_ext _ _ _ _ (by intro k hk;rw[if_neg (by omega)])
      _=0 := SumLib.sum_Z_range_zero (r+1) n
  have hmiddle:RangeSum l (r+1) (fun k=> if l ≤ k ∧ k ≤ r then f k else 0)=RangeSum l (r+1) f :=
    SumLib.sum_Z_range_ext _ _ _ _ (by intro k hk;rw[if_pos (by omega)])
  rw[hleft,hright,hmiddle,Int.add_zero,Int.zero_add]

theorem covering_cons (p:Int×Int) (ps:List (Int×Int)) (k:Int):
    ((Covering (p::ps) k).length:Int)=(if p.1 ≤ k ∧ k ≤ p.2 then 1 else 0)+((Covering ps k).length:Int) := by
  unfold Covering
  rw[List.filter_cons]
  by_cases h:p.1 ≤ k ∧ k ≤ p.2
  · rw[if_pos (by simpa only[decide_eq_true_eq] using h),if_pos h,List.length_cons,Int.natCast_add,Int.natCast_one]
    omega
  · rw[if_neg (by simpa only[decide_eq_true_eq] using h),if_neg h,Int.zero_add]

theorem score_cover_sum (a s:List Int) (pairs:List (Int×Int)) (hlen:Zlength s=Zlength a)
    (hv:Forall (PairValid s) pairs):
    PairScore a pairs=RangeSum 0 (Zlength a) (fun k=> Znth k a 0*((Covering pairs k).length:Int)) := by
  induction pairs with
  | nil => 
    change 0=RangeSum 0 (Zlength a) (fun k=> Znth k a 0*0)
    simp only[Int.mul_zero]
    exact (SumLib.sum_Z_range_zero _ _).symm
  | cons p ps ih => 
    have hvp:=hv.mem (List.mem_cons_self)
    have hvt:Forall (PairValid s) ps:=Forall.iff_forall_mem.mpr (fun q hq=> hv.mem (List.mem_cons_of_mem p hq))
    have he:RangeSum 0 (Zlength a) (fun k=> Znth k a 0*((Covering (p::ps) k).length:Int))=
        RangeSum 0 (Zlength a) (fun k=> (if p.1 ≤ k ∧ k ≤ p.2 then Znth k a 0 else 0)+Znth k a 0*((Covering ps k).length:Int)) := by
      apply SumLib.sum_Z_range_ext
      intro k hk
      rw[covering_cons,Int.mul_add]
      by_cases h:p.1 ≤ k ∧ k ≤ p.2
      · rw[if_pos h,if_pos h,Int.mul_one]
      · rw[if_neg h,if_neg h,Int.mul_zero]
    rw[he,range_add,range_indicator (Zlength a) p.1 p.2 _ (by unfold PairValid at hvp;omega),←ih hvt]
    rfl

theorem greedy_final (a s:List Int) (l r score:Int) (hlen:Zlength s=Zlength a) (hterm:r ≤ l ∧ l ≤ r+1)
    (hs:GreedyProgress a s l r score) (ha:∀i,0 ≤ i ∧ i < Zlength a  →  0 ≤ Znth i a 0)
    (hc:∀i,0 ≤ i ∧ i < Zlength s  →  Znth i s 0=76 ∨ Znth i s 0=82):Spec a s score := by
  obtain ⟨greedy,hg,hscore⟩:=hs
  have hv:Forall (PairValid s) greedy:=Forall.iff_forall_mem.mpr (fun p hp=> (hg.1.mem hp).1)
  obtain ⟨t,ht,_,_⟩:=nested_reachable a s greedy (-1) (Zlength s) hv (ordered_nested greedy hg.2.1)
    (Forall.iff_forall_mem.mpr (by intro p hp;have hh:=hv.mem hp;unfold PairValid at hh;omega))
  refine ⟨⟨(t,PairScore a greedy),ht,hscore⟩,?_⟩
  intro st hst
  obtain ⟨ops,hval,hops,hl,hr,_,_,_⟩:=run_summary a s st hst
  rw[hval,hscore,score_cover_sum a s ops hlen hops,score_cover_sum a s greedy hlen hv]
  apply SumLib.sum_Z_range_le
  intro k hk
  have hcount:=cover_count_bound s greedy ops l r k hterm hg (by omega) hc hops ⟨hl,hr⟩
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hcount) (ha k hk)

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P026_2000D_right_left_wrong_lib
