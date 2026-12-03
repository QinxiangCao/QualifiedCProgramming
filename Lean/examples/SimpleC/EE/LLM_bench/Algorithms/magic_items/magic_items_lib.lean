import SimpleC.SL.LeanPrinterPrelude
import SumLib.ZRange
import SetsClass.RelsDomain
import MaxMinLib.MaxMin

namespace SimpleC.EE.LLM_bench.Algorithms.magic_items.magic_items_lib
open AUXLib MaxMinLib
set_option maxHeartbeats 600000
noncomputable local instance (P:Prop):Decidable P:=Classical.propDecidable P
abbrev State:=Int×(Int×List Int)
def MagicTrade (c:Int) (a b:List Int) (before after:State):Prop:=
  let (cash,(scrolls,items)):=before
  (c≤cash ∧ after=(cash-c,(scrolls+1,items))) ∨
  (∃i, (0≤i ∧ i<Zlength a) ∧ Znth i items 0=0 ∧ Znth i a 0<Znth i b 0 ∧
    1≤scrolls ∧ after=(cash,(scrolls-1,replace_Znth i 1 items))) ∨
  (∃i, (0≤i ∧ i<Zlength a) ∧
    ((Znth i items 0=0 ∧ after=(cash+Znth i a 0,(scrolls,replace_Znth i 2 items))) ∨
     (Znth i items 0=1 ∧ after=(cash+Znth i b 0,(scrolls,replace_Znth i 2 items)))))
def MaximumMagicRevenue (c:Int) (a b:List Int) (answer:Int):Prop:=
  max_value_of_subset (·≤·) (fun cash:Int=>∃scrolls items,
    clos_refl_trans (MagicTrade c a b) (0,(0,a.map (fun _=>0))) (cash,(scrolls,items)) ∧
    Forall (Eq 2) items) (fun cash=>cash) answer
def UnconstrainedRevenue (c:Int) (a b:List Int):Int:=
  AUXLib.sum ((a.zip b).map (fun p=>max p.1 (p.2-c)))
def FreeCash (c:Int) (a b:List Int):Int:=
  AUXLib.sum ((a.zip b).map (fun p=>if p.2-p.1-c≤0 then p.1 else 0))
noncomputable def selectedSum (upto:Int) (selected:Int→Prop) (f:Int→Int):Int:=
  SumLib.sum (fun i:Int=> (0≤i ∧ i<upto) ∧ selected i) f
noncomputable def candidates (c:Int) (a b:List Int) (upto capital value:Int):Prop:=
  value=10000001 ∨ ∃selected:Int→Prop,
    (∀i,0≤i ∧ i<upto→selected i→0<Znth i b 0-Znth i a 0-c) ∧
    capital≤selectedSum upto selected (fun i:Int=>Znth i a 0) ∧
    value=selectedSum upto selected (fun i:Int=>Znth i b 0-Znth i a 0-c)
noncomputable def MinimumSacrifice (c:Int) (a b:List Int) (upto capital loss:Int):Prop:=
  min_value_of_subset (·≤·) (candidates c a b upto capital) (fun v=>v) loss

theorem trace_invariant {A:Type} (R:A→A→Prop) (P:A→Prop)
    (step:∀x y,P x→R x y→P y) (x y:A) (h:clos_refl_trans R x y):P x→P y:=by
  induction h using clos_refl_trans_induction_1n with
  | hrefl x=>exact id
  | hstep x z y hx hz ih=>intro hp;exact ih (step x z hp hx)

theorem trace_map {A B:Type} (R:A→A→Prop) (S:B→B→Prop) (f:A→B)
    (step:∀x y,R x y→S (f x) (f y)) (x y:A) (h:clos_refl_trans R x y):
    clos_refl_trans S (f x) (f y):=by
  induction h using clos_refl_trans_induction_1n with
  | hrefl x=>exact ⟨0,rfl⟩
  | hstep x z y hx hz ih=>exact clos_refl_trans_cons (step x z hx) ih

theorem range_sum_change (n i:Int) (f g:Int→Int) (hi:0≤i ∧ i<n)
    (he:∀j,0≤j ∧ j<n→i≠j→f j=g j):
    SumLib.sum (fun j:Int=>0≤j ∧ j<n) f=SumLib.sum (fun j:Int=>0≤j ∧ j<n) g+f i-g i:=by
  rw[SumLib.sum_Z_range_split 0 i n f (by omega),SumLib.sum_Z_range_split 0 i n g (by omega)]
  rw[SumLib.sum_Z_range_split i (i+1) n f (by omega),SumLib.sum_Z_range_split i (i+1) n g (by omega)]
  rw[SumLib.sum_Z_range_single,SumLib.sum_Z_range_single]
  have hl:=SumLib.sum_Z_range_ext 0 i f g (by intro j hj;exact he j (by omega) (by omega))
  have hr:=SumLib.sum_Z_range_ext (i+1) n f g (by intro j hj;exact he j (by omega) (by omega))
  omega

theorem range_sum_replace (f:Int→Int→Int) (items:List Int) (i value:Int) (hi:0≤i ∧ i<Zlength items):
    SumLib.sum (fun j:Int=>0≤j ∧ j<Zlength items) (fun j:Int=>f j (Znth j (replace_Znth i value items) 0))=
    SumLib.sum (fun j:Int=>0≤j ∧ j<Zlength items) (fun j:Int=>f j (Znth j items 0))+f i value-f i (Znth i items 0):=by
  rw[range_sum_change (Zlength items) i _ _ hi (by intro j hj hij;rw[Znth_replace_Znth_Diff 0 items i j value hi hj hij])]
  rw[Znth_replace_Znth_Same 0 items i value hi]

theorem map_const_nth (a:List Int) (value i:Int) (hi:0≤i ∧ i<Zlength a):
    Znth i (a.map (fun _=>value)) 0=value:=by
  have hm:a.map (fun _=>value)=List.replicate a.length value:=List.map_const
  rw[hm]
  exact Znth_repeat_lt 0 a.length i value (by change 0≤i ∧ i<(a.length:Int);exact hi)

theorem nth_forall (a:List Int) (P:Int→Prop) (ha:Forall P a) (i:Int) (hi:0≤i ∧ i<Zlength a):P (Znth i a 0):=by
  exact SumLib.Forall_Znth_Zlength P a 0 i ha hi

theorem replace_length {A:Type} (a:List A) (i:Int) (value:A):Zlength (replace_Znth i value a)=Zlength a:=Zlength_replace_Znth a i value

theorem minimum_iff (c:Int) (a b:List Int) (upto q loss:Int):
    MinimumSacrifice c a b upto q loss↔candidates c a b upto q loss ∧ ∀v,candidates c a b upto q v→loss≤v:=by
  constructor
  · rintro ⟨v,⟨hv,hmin⟩,he⟩
    subst loss
    exact ⟨hv,hmin⟩
  · rintro ⟨hv,hmin⟩
    exact ⟨loss,⟨hv,hmin⟩,rfl⟩

def embed (h delta:Int) (s:State):State:=(s.1+delta,(s.2.1,h::s.2.2))

theorem trade_lift (c av bv h delta:Int) (a b:List Int) (x y:State) (hd:0≤delta)
    (ht:MagicTrade c a b x y):MagicTrade c (av::a) (bv::b) (embed h delta x) (embed h delta y):=by
  rcases x with ⟨cash,sc,items⟩
  rcases y with ⟨cash',sc',items'⟩
  rcases ht with ⟨hc,he⟩|⟨i,hi,hz,hab,hsc,he⟩|⟨i,hi,hsale⟩
  · cases he
    apply Or.inl
    refine ⟨by dsimp only[embed];omega,?_⟩
    dsimp only[embed]
    apply Prod.ext
    · omega
    · rfl
  · cases he
    apply Or.inr;apply Or.inl
    have hr (v:Int) (xs:List Int):Znth (i+1) (v::xs) 0=Znth i xs 0:=by
      rw[Znth_cons 0 (i+1) v xs (by omega)]
      congr 1 <;> omega
    have hw:replace_Znth (i+1) 1 (h::items)=h::replace_Znth i 1 items:=by
      rw[replace_Znth_cons (i+1) 1 h items (by omega)]
      congr 2 <;> omega
    refine ⟨i+1,by rw[Zlength_cons];omega,?_,?_,hsc,?_⟩
    · exact (hr h items).trans hz
    · rw[hr av a,hr bv b];exact hab
    · dsimp only[embed]
      rw[hw]
  · apply Or.inr;apply Or.inr
    have hr (v:Int) (xs:List Int):Znth (i+1) (v::xs) 0=Znth i xs 0:=by
      rw[Znth_cons 0 (i+1) v xs (by omega)]
      congr 1 <;> omega
    have hw:replace_Znth (i+1) 2 (h::items)=h::replace_Znth i 2 items:=by
      rw[replace_Znth_cons (i+1) 2 h items (by omega)]
      congr 2 <;> omega
    refine ⟨i+1,by rw[Zlength_cons];omega,?_⟩
    rcases hsale with ⟨hz,he⟩|⟨hz,he⟩ <;> cases he
    · apply Or.inl
      refine ⟨(hr h items).trans hz,?_⟩
      dsimp only[embed]
      rw[hr av a,hw]
      apply Prod.ext
      · omega
      · rfl
    · apply Or.inr
      refine ⟨(hr h items).trans hz,?_⟩
      dsimp only[embed]
      rw[hr bv b,hw]
      apply Prod.ext
      · omega
      · rfl

theorem all_raw (c:Int) (a b:List Int) (ha:Forall (fun x=>0≤x) a) (hl:a.length=b.length):
    clos_refl_trans (MagicTrade c a b) (0,(0,a.map (fun _=>0)))
      (AUXLib.sum a,(0,a.map (fun _=>2))):=by
  induction a generalizing b with
  | nil=>
    cases b with
    | nil=>exact ⟨0,rfl⟩
    | cons x xs=>simp only[List.length_nil,List.length_cons] at hl;omega
  | cons av a ih=>
    cases b with
    | nil=>simp only[List.length_nil,List.length_cons] at hl;omega
    | cons bv b=>
      have hav:0≤av:=by cases ha with | cons h _=>exact h
      have hat:Forall (fun x=>0≤x) a:=by cases ha with | cons _ h=>exact h
      have ht:=ih b hat (by simpa only[List.length_cons,Nat.add_right_cancel_iff] using hl)
      have hLift:=trace_map (MagicTrade c a b) (MagicTrade c (av::a) (bv::b)) (embed 2 av)
        (fun x y hxy=>trade_lift c av bv 2 av a b x y hav hxy) _ _ ht
      have hfirst:MagicTrade c (av::a) (bv::b) (0,(0,(av::a).map (fun _=>0)))
        (embed 2 av (0,(0,a.map (fun _=>0)))):=by
        apply Or.inr;apply Or.inr
        refine ⟨0,by rw[Zlength_cons];have hh:=Zlength_nonneg a;omega,Or.inl ⟨rfl,?_⟩⟩
        rfl
      have hout:embed 2 av (AUXLib.sum a,(0,a.map (fun _=>2)))=
        (AUXLib.sum (av::a),(0,(av::a).map (fun _=>2))):=by
        dsimp only[embed,AUXLib.sum,List.foldr_cons,List.map_cons]
        apply Prod.ext
        · omega
        · rfl
      rw[hout] at hLift
      exact clos_refl_trans_cons hfirst hLift


theorem no_capital_bound (c:Int) (a b:List Int) (cash sc:Int) (items:List Int)
    (ha:Forall (fun x=>0≤x) a) (hc:AUXLib.sum a<c)
    (ht:clos_refl_trans (MagicTrade c a b) (0,(0,a.map (fun _=>0))) (cash,(sc,items))):
    cash≤AUXLib.sum a:=by
  let f:Int→Int→Int:=fun i st=>if st=0 then Znth i a 0 else 0
  let rem:List Int→Int:=fun it=>SumLib.sum (fun i:Int=>0≤i ∧ i<Zlength a) (fun i=>f i (Znth i it 0))
  have hnonneg (it:List Int):0≤rem it:=by
    apply SumLib.sum_nonneg
    intro j hj
    dsimp only[f]
    split_ifs
    · exact nth_forall a _ ha j hj
    · omega
  let P:State→Prop:=fun x=>Zlength x.2.2=Zlength a ∧ x.2.1=0 ∧
    (∀i,0≤i ∧ i<Zlength a→Znth i x.2.2 0=0 ∨ Znth i x.2.2 0=2) ∧
    x.1+rem x.2.2≤AUXLib.sum a
  have hinit:P (0,(0,a.map (fun _=>0))):=by
    refine ⟨?_,rfl,?_,?_⟩
    · change ((a.map (fun _=>(0:Int))).length:Int)=(a.length:Int)
      rw[List.length_map]
    · intro i hi
      exact Or.inl (map_const_nth a 0 i hi)
    · have he:rem (a.map (fun _=>0))=AUXLib.sum a:=by
        rw[SumLib.list_sum_as_Z_range_sum]
        apply SumLib.sum_Z_range_ext
        intro i hi
        dsimp only[f]
        rw[map_const_nth a 0 i hi,if_pos rfl]
      dsimp only
      rw[he]
      omega
  have hstep:∀x y,P x→MagicTrade c a b x y→P y:=by
    rintro ⟨xv,xs,xi⟩ y ⟨hl,hs,hst,hv⟩ htrade
    dsimp only at hl hs hst hv
    rcases htrade with ⟨hbuy,he⟩|⟨i,hi,hz,hab,hscroll,he⟩|⟨i,hi,hsale⟩
    · have hh:=hnonneg xi
      omega
    · omega
    · rcases hsale with ⟨hz,he⟩|⟨hz,he⟩
      · subst y
        refine ⟨?_,hs,?_,?_⟩
        · rw[replace_length];exact hl
        · intro j hj
          by_cases hij:i=j
          · subst j
            apply Or.inr
            exact Znth_replace_Znth_Same 0 xi i 2 (by omega)
          · rw[Znth_replace_Znth_Diff 0 xi i j 2 (by omega) (by omega) hij]
            exact hst j hj
        · have hr:rem (replace_Znth i 2 xi)=rem xi-Znth i a 0:=by
            dsimp only[rem]
            rw[←hl,range_sum_replace f xi i 2 (by omega),hl,hz]
            simp only[f,if_true,if_pos rfl,show ¬(2:Int)=0 by omega,if_false,Int.add_zero]
          dsimp only at hv ⊢
          rw[hr]
          omega
      · have hh:=hst i hi
        omega
  have hp:=trace_invariant (MagicTrade c a b) P hstep _ _ ht hinit
  have hh:=hnonneg items
  have hb:=hp.2.2.2
  dsimp only at hb
  omega

theorem no_capital_optimum (c:Int) (a b:List Int) (ha:Forall (fun x=>0≤x) a)
    (hl:a.length=b.length) (hc:AUXLib.sum a<c):MaximumMagicRevenue c a b (AUXLib.sum a):=by
  refine ⟨AUXLib.sum a,⟨?_,?_⟩,rfl⟩
  · refine ⟨0,a.map (fun _=>2),all_raw c a b ha hl,?_⟩
    apply Forall.iff_forall_mem.mpr
    intro x hx
    obtain ⟨v,_,rfl⟩:=List.mem_map.mp hx
    rfl
  · rintro cash ⟨sc,items,ht,_⟩
    exact no_capital_bound c a b cash sc items ha hc ht

theorem unconstrained_bound (c:Int) (a b:List Int) (cash sc:Int) (items:List Int) (hc:0≤c)
    (hab:Zlength a=Zlength b)
    (ht:clos_refl_trans (MagicTrade c a b) (0,(0,a.map (fun _=>0))) (cash,(sc,items)))
    (hall:Forall (Eq 2) items):cash≤UnconstrainedRevenue c a b:=by
  let f:Int→Int→Int:=fun i st=>if st=0 then max (Znth i a 0) (Znth i b 0-c) else if st=1 then Znth i b 0 else 0
  let rem:List Int→Int:=fun it=>SumLib.sum (fun i:Int=>0≤i ∧ i<Zlength a) (fun i=>f i (Znth i it 0))
  let P:State→Prop:=fun x=>Zlength x.2.2=Zlength a ∧ 0≤x.2.1 ∧
    x.1+c*x.2.1+rem x.2.2≤UnconstrainedRevenue c a b
  have hinit:P (0,(0,a.map (fun _=>0))):=by
    refine ⟨?_,Int.le_refl 0,?_⟩
    · change ((a.map (fun _=>(0:Int))).length:Int)=(a.length:Int)
      rw[List.length_map]
    · have he:rem (a.map (fun _=>0))=UnconstrainedRevenue c a b:=by
        unfold UnconstrainedRevenue
        rw[SumLib.list_sum_map_combine_as_Z_range_sum 0 0 (fun av bv=>max av (bv-c)),←hab,min_self]
        apply SumLib.sum_Z_range_ext
        intro i hi
        dsimp only[f]
        rw[map_const_nth a 0 i hi,if_pos rfl]
      dsimp only
      rw[he]
      omega
  have hstep:∀x y,P x→MagicTrade c a b x y→P y:=by
    rintro ⟨xv,xs,xi⟩ y ⟨hl,hs,hv⟩ htrade
    dsimp only at hl hs hv
    have hupd (i value:Int) (hi:0≤i ∧ i<Zlength a):
        rem (replace_Znth i value xi)=rem xi+f i value-f i (Znth i xi 0):=by
      dsimp only[rem]
      rw[←hl]
      exact range_sum_replace f xi i value (by omega)
    rcases htrade with ⟨hbuy,he⟩|⟨i,hi,hz,hab',hscroll,he⟩|⟨i,hi,hsale⟩
    · subst y
      refine ⟨hl,by dsimp only;omega,?_⟩
      dsimp only at hv ⊢
      nlinarith
    · subst y
      refine ⟨?_,by dsimp only;omega,?_⟩
      · rw[replace_length];exact hl
      · dsimp only at hv ⊢
        rw[hupd i 1 hi,hz]
        simp only[f,if_true,if_pos rfl,show ¬(1:Int)=0 by omega,if_false]
        have hh:=le_max_right (Znth i a 0) (Znth i b 0-c)
        nlinarith
    · rcases hsale with ⟨hz,he⟩|⟨hz,he⟩ <;> subst y
      · refine ⟨?_,hs,?_⟩
        · rw[replace_length];exact hl
        · dsimp only at hv ⊢
          rw[hupd i 2 hi,hz]
          simp only[f,if_true,if_pos rfl,show ¬(2:Int)=0 by omega,show ¬(2:Int)=1 by omega,if_false]
          have hh:=le_max_left (Znth i a 0) (Znth i b 0-c)
          nlinarith
      · refine ⟨?_,hs,?_⟩
        · rw[replace_length];exact hl
        · dsimp only at hv ⊢
          rw[hupd i 2 hi,hz]
          simp only[f,if_true,if_pos rfl,show ¬(2:Int)=0 by omega,show ¬(2:Int)=1 by omega,show ¬(1:Int)=0 by omega,if_false]
          omega
  have hp:=trace_invariant (MagicTrade c a b) P hstep _ _ ht hinit
  have hr:rem items=0:=by
    apply SumLib.sum_Z_range_eq_zero
    intro i hi
    have hz:=nth_forall items (Eq 2) hall i (by have hl:Zlength items=Zlength a:=hp.1;omega)
    dsimp only[f]
    rw[←hz]
    rfl
  have hb:=hp.2.2
  have hs:=hp.2.1
  dsimp only at hs hb
  rw[hr] at hb
  nlinarith


theorem selected_indicator (upto:Int) (S:Int→Prop) (f:Int→Int):
    selectedSum upto S f=SumLib.sum (fun i:Int=>0≤i ∧ i<upto) (fun i=>if S i then f i else 0):=by
  classical
  simp only[selectedSum,SumLib.sum,SumLib.enum,SumLib.finite_Z_range',SumLib.finite_Z_range]
  generalize SumLib.Zrange 0 upto=xs
  induction xs with
  | nil=>rfl
  | cons x xs ih=>
    by_cases h:S x <;> simp only[List.filter_cons,h,decide_true,decide_false,Bool.false_eq_true,↓reduceIte,List.foldr_cons,ih,Int.zero_add]

theorem selected_snoc (upto:Int) (S:Int→Prop) (f:Int→Int) (hi:0≤upto):
    selectedSum (upto+1) S f=selectedSum upto S f+(if S upto then f upto else 0):=by
  rw[selected_indicator,selected_indicator,SumLib.sum_Z_range_extend_right 0 upto _ hi]

theorem selected_ext (upto:Int) (S T:Int→Prop) (f:Int→Int)
    (he:∀j,0≤j ∧ j<upto→(S j↔T j)):selectedSum upto S f=selectedSum upto T f:=by
  rw[selected_indicator,selected_indicator]
  apply SumLib.sum_Z_range_ext
  intro j hj
  rw[he j hj]

theorem candidate_skip (c i q v:Int) (a b:List Int) (hi:0≤i) (hc:candidates c a b i q v):
    candidates c a b (i+1) q v:=by
  rcases hc with hv|⟨S,hp,hcap,hv⟩
  · exact Or.inl hv
  · have hsum (f:Int→Int):selectedSum (i+1) (fun j=>j<i ∧ S j) f=selectedSum i S f:=by
      rw[selected_snoc _ _ _ hi,if_neg (by omega),Int.add_zero]
      apply selected_ext
      intro j hj
      exact and_iff_right hj.2
    apply Or.inr
    refine ⟨fun j=>j<i ∧ S j,?_,?_,?_⟩
    · intro j hj hs
      exact hp j ⟨hj.1,hs.1⟩ hs.2
    · rw[hsum];exact hcap
    · rw[hsum];exact hv

theorem candidate_take (c i q r v:Int) (a b:List Int) (hi:0≤i)
    (hd:0<Znth i b 0-Znth i a 0-c) (hr:q-Znth i a 0≤r)
    (hc:candidates c a b i r v) (hv:v<10000001):
    candidates c a b (i+1) q (v+(Znth i b 0-Znth i a 0-c)):=by
  rcases hc with he|⟨S,hp,hcap,he⟩
  · omega
  · have hsum (f:Int→Int):selectedSum (i+1) (fun j=>j=i ∨ S j) f=selectedSum i S f+f i:=by
      rw[selected_snoc _ _ _ hi,if_pos (Or.inl rfl)]
      apply congrArg (fun x=>x+f i)
      apply selected_ext
      intro j hj
      exact or_iff_right (by omega)
    apply Or.inr
    refine ⟨fun j=>j=i ∨ S j,?_,?_,?_⟩
    · intro j hj hs
      by_cases hji:j=i
      · subst j;exact hd
      · exact hp j (by omega) (hs.resolve_left hji)
    · rw[hsum];omega
    · rw[hsum];omega

theorem minimum_step (c i q x y:Int) (a b:List Int) (hi:0≤i) (hq:0≤q)
    (ha:∀j,0≤j ∧ j<i→0≤Znth j a 0) (hd:0<Znth i b 0-Znth i a 0-c)
    (hx:MinimumSacrifice c a b i q x) (hy:MinimumSacrifice c a b i (max 0 (q-Znth i a 0)) y):
    MinimumSacrifice c a b (i+1) q (min x (y+(Znth i b 0-Znth i a 0-c))):=by
  obtain ⟨hxc,hxmin⟩:=(minimum_iff _ _ _ _ _ _).mp hx
  obtain ⟨hyc,hymin⟩:=(minimum_iff _ _ _ _ _ _).mp hy
  have hxcap:x≤10000001:=hxmin _ (Or.inl rfl)
  apply (minimum_iff _ _ _ _ _ _).mpr
  constructor
  · by_cases he:x≤y+(Znth i b 0-Znth i a 0-c)
    · rw[min_eq_left he]
      exact candidate_skip c i q x a b hi hxc
    · rw[min_eq_right (by omega)]
      exact candidate_take c i q (max 0 (q-Znth i a 0)) y a b hi hd (le_max_right _ _) hyc (by omega)
  · intro v hv
    rcases hv with hv|⟨S,hp,hcap,hv⟩
    · have hh:=min_le_left x (y+(Znth i b 0-Znth i a 0-c));omega
    · rw[selected_snoc _ _ _ hi] at hcap hv
      by_cases hs:S i
      · rw[if_pos hs] at hcap hv
        have hyold:candidates c a b i (max 0 (q-Znth i a 0))
          (selectedSum i S (fun j=>Znth j b 0-Znth j a 0-c)):=by
          apply Or.inr
          refine ⟨S,fun j hj hsj=>hp j (by omega) hsj,?_,rfl⟩
          apply _root_.max_le
          · apply SumLib.sum_nonneg
            intro j hj
            exact ha j hj.1
          · omega
        have hh:=hymin _ hyold
        have hmin:=min_le_right x (y+(Znth i b 0-Znth i a 0-c))
        omega
      · rw[if_neg hs] at hcap hv
        have hxold:candidates c a b i q (selectedSum i S (fun j=>Znth j b 0-Znth j a 0-c)):=by
          apply Or.inr
          exact ⟨S,fun j hj hsj=>hp j (by omega) hsj,by omega,rfl⟩
        have hh:=hxmin _ hxold
        have hmin:=min_le_left x (y+(Znth i b 0-Znth i a 0-c))
        omega

theorem minimum_nonprofit (c i q loss:Int) (a b:List Int) (hi:0≤i)
    (hd:Znth i b 0-Znth i a 0-c≤0) (hm:MinimumSacrifice c a b i q loss):
    MinimumSacrifice c a b (i+1) q loss:=by
  obtain ⟨hc,hmin⟩:=(minimum_iff _ _ _ _ _ _).mp hm
  apply (minimum_iff _ _ _ _ _ _).mpr
  refine ⟨candidate_skip c i q loss a b hi hc,?_⟩
  intro v hv
  apply hmin
  rcases hv with hv|⟨S,hp,hcap,hv⟩
  · exact Or.inl hv
  · have hs:¬S i:=by intro h;have hh:=hp i (by omega) h;omega
    rw[selected_snoc _ _ _ hi,if_neg hs,Int.add_zero] at hcap hv
    exact Or.inr ⟨S,fun j hj hsj=>hp j (by omega) hsj,hcap,hv⟩


theorem trace_trans {A:Type} {R:A→A→Prop} {x y z:A} (hxy:clos_refl_trans R x y) (hyz:clos_refl_trans R y z):clos_refl_trans R x z:=by
  induction hxy using clos_refl_trans_induction_1n with
  | hrefl _=>exact hyz
  | hstep _ _ _ h _ ih=>exact clos_refl_trans_cons h (ih hyz)

theorem nth_map {A B:Type} (f:A→B) (xs:List A) (i:Int) (d:A) (d':B) (hi:0≤i ∧ i<Zlength xs):
    Znth i (xs.map f) d'=f (Znth i xs d):=ListLib.Znth_map f xs i d d' hi

theorem nth_zip (a b:List Int) (i:Int) (ha:0≤i ∧ i<Zlength a) (hb:0≤i ∧ i<Zlength b):
    Znth i (a.zip b) (0,0)=(Znth i a 0,Znth i b 0):=ListLib.Znth_combine i a b 0 0 ha hb

def rawCash (a:List Int) (pick:List Bool):Int:=AUXLib.sum ((a.zip pick).map (fun p=>if p.2 then p.1 else 0))
def soldStates (pick:List Bool):List Int:=pick.map (fun p=>if p then 2 else 0)
def finishGain (c:Int) (b items:List Int):Int:=AUXLib.sum ((b.zip items).map (fun p=>if p.2=0 then p.1-c else 0))

theorem raw_subset (c:Int) (a b:List Int) (pick:List Bool) (ha:Forall (fun x=>0≤x) a)
    (hl:a.length=b.length) (hp:a.length=pick.length):
    clos_refl_trans (MagicTrade c a b) (0,(0,a.map (fun _=>0))) (rawCash a pick,(0,soldStates pick)):=by
  induction a generalizing b pick with
  | nil=>
    cases b <;> cases pick <;> simp only[List.length_nil,List.length_cons] at hl hp
    · exact ⟨0,rfl⟩
    all_goals omega
  | cons av a ih=>
    cases b with
    | nil=>simp only[List.length_cons,List.length_nil] at hl;omega
    | cons bv b=>
      cases pick with
      | nil=>simp only[List.length_cons,List.length_nil] at hp;omega
      | cons p pick=>
        cases ha with
        | cons hav hat=>
          simp only[List.length_cons,Nat.add_right_cancel_iff] at hl hp
          have ht:=ih b pick hat hl hp
          cases p
          · have hrun:=trace_map (MagicTrade c a b) (MagicTrade c (av::a) (bv::b)) (embed 0 0)
              (fun x y hxy=>trade_lift c av bv 0 0 a b x y (by omega) hxy) _ _ ht
            simpa only[embed,Int.add_zero,rawCash,soldStates,List.zip_cons_cons,List.map_cons,AUXLib.sum,List.foldr_cons,Bool.false_eq_true,if_false,Int.zero_add] using hrun
          · have hrun:=trace_map (MagicTrade c a b) (MagicTrade c (av::a) (bv::b)) (embed 2 av)
              (fun x y hxy=>trade_lift c av bv 2 av a b x y hav hxy) _ _ ht
            have he:embed 2 av (rawCash a pick,(0,soldStates pick))=
              (rawCash (av::a) (true::pick),(0,soldStates (true::pick))):=by
              apply Prod.ext
              · dsimp only[embed,rawCash,List.zip_cons_cons,List.map_cons,AUXLib.sum,List.foldr_cons]
                simp only[if_true]
                omega
              · rfl
            rw[he] at hrun
            apply clos_refl_trans_cons (y:=embed 2 av (0,(0,a.map (fun _=>0)))) ?_ hrun
            apply Or.inr;apply Or.inr
            exact ⟨0,by rw[Zlength_cons];have hh:=Zlength_nonneg a;omega,Or.inl ⟨rfl,rfl⟩⟩

theorem identify_head (c av bv cash:Int) (a b items:List Int) (hc:c≤cash) (hab:av<bv):
    clos_refl_trans (MagicTrade c (av::a) (bv::b)) (cash,(0,0::items)) (cash+bv-c,(0,2::items)):=by
  apply clos_refl_trans_cons (y:=(cash-c,(1,0::items))) (Or.inl ⟨hc,rfl⟩)
  apply clos_refl_trans_cons (y:=(cash-c,(0,1::items)))
  · apply Or.inr;apply Or.inl
    exact ⟨0,by rw[Zlength_cons];have hh:=Zlength_nonneg a;omega,rfl,hab,by omega,rfl⟩
  · refine ⟨1,(cash+bv-c,(0,2::items)),?_,rfl⟩
    apply Or.inr;apply Or.inr
    refine ⟨0,by rw[Zlength_cons];have hh:=Zlength_nonneg a;omega,Or.inr ⟨rfl,?_⟩⟩
    apply Prod.ext
    · change cash+bv-c=cash-c+bv
      omega
    · rfl

theorem finish_profitable (c cash:Int) (a b items:List Int) (hl:a.length=b.length) (hc:c≤cash)
    (hs:Forall2 (fun p st=>st=2 ∨ (st=0 ∧ p.1<p.2 ∧ c≤p.2)) (a.zip b) items):
    clos_refl_trans (MagicTrade c a b) (cash,(0,items))
      (cash+finishGain c b items,(0,a.map (fun _=>2))):=by
  induction a generalizing b items cash with
  | nil=>
    cases b with
    | nil=>
      cases hs
      simpa only[finishGain,List.zip_nil_left,List.map_nil,AUXLib.sum,List.foldr_nil,Int.add_zero] using
        (show clos_refl_trans (MagicTrade c [] []) (cash,(0,[])) (cash,(0,[])) from ⟨0,rfl⟩)
    | cons bv b=>simp only[List.length_nil,List.length_cons] at hl;omega
  | cons av a ih=>
    cases b with
    | nil=>simp only[List.length_nil,List.length_cons] at hl;omega
    | cons bv b=>
      cases hs with
      | cons hst htail=>
        rename_i its
        simp only[List.length_cons,Nat.add_right_cancel_iff] at hl
        rcases hst with rfl|⟨rfl,hab,hbc⟩
        · have ht:=ih cash b _ hl hc htail
          have hrun:=trace_map (MagicTrade c a b) (MagicTrade c (av::a) (bv::b)) (embed 2 0)
            (fun x y hxy=>trade_lift c av bv 2 0 a b x y (by omega) hxy) _ _ ht
          simpa only[embed,Int.add_zero,finishGain,List.zip_cons_cons,List.map_cons,AUXLib.sum,List.foldr_cons,show ¬(2:Int)=0 by omega,if_false,Int.zero_add] using hrun
        · have ht:=ih (cash+bv-c) b _ hl (by dsimp only at hbc;omega) htail
          have hrun:=trace_map (MagicTrade c a b) (MagicTrade c (av::a) (bv::b)) (embed 2 0)
            (fun x y hxy=>trade_lift c av bv 2 0 a b x y (by omega) hxy) _ _ ht
          dsimp only[embed] at hrun
          simp only[Int.add_zero] at hrun
          have hhead:=identify_head c av bv cash a b its hc hab
          have hwhole:=trace_trans hhead hrun
          convert hwhole using 1
          apply Prod.ext
          · dsimp only[finishGain,List.zip_cons_cons,List.map_cons,AUXLib.sum,List.foldr_cons]
            simp only[if_true]
            omega
          · rfl


theorem ofFn_nth (n:Nat) (f:Int→Bool) (i:Int) (hi:0≤i ∧ i<(n:Int)):
    Znth i (List.ofFn (fun j:Fin n=>f j.val)) false=f i:=by
  unfold Znth
  rw[List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by rw[List.length_ofFn];omega)]
  simp only[Option.getD_some,List.getElem_ofFn]
  congr 1
  omega

theorem selected_schedule (c:Int) (a b:List Int) (S:Int→Prop) (hc:0≤c)
    (ha:Forall (fun x=>1≤x) a) (hab:Forall2 (·≤·) a b)
    (hs:∀i,0≤i ∧ i<Zlength a→S i→0<Znth i b 0-Znth i a 0-c)
    (hcash:c≤FreeCash c a b+selectedSum (Zlength a) S (fun i=>Znth i a 0)):
    ∃sc items,clos_refl_trans (MagicTrade c a b) (0,(0,a.map (fun _=>0)))
      (UnconstrainedRevenue c a b-selectedSum (Zlength a) S (fun i=>Znth i b 0-Znth i a 0-c),(sc,items)) ∧
      Forall (Eq 2) items:=by
  let choose:Int→Bool:=fun i=>if Znth i b 0-Znth i a 0-c≤0 then true else if S i then true else false
  let pick:=List.ofFn (fun j:Fin a.length=>choose j.val)
  have hplen:pick.length=a.length:=List.length_ofFn
  have hplenZ:Zlength pick=Zlength a:=congrArg Int.ofNat hplen
  have hblen:Zlength b=Zlength a:=congrArg Int.ofNat hab.length_eq.symm
  have hpick (i:Int) (hi:0≤i ∧ i<Zlength a):Znth i pick false=choose i:=ofFn_nth a.length choose i hi
  let states:=soldStates pick
  have hstlen:Zlength states=Zlength a:=by
    change ((pick.map (fun p=>if p then (2:Int) else 0)).length:Int)=(a.length:Int)
    rw[List.length_map,hplen]
  have hstnth (i:Int) (hi:0≤i ∧ i<Zlength a):Znth i states 0=if choose i then 2 else 0:=by
    change Znth i (pick.map (fun p=>if p then (2:Int) else 0)) 0=_
    rw[nth_map _ pick i false 0 (by change 0≤i ∧ i<Zlength pick;omega),hpick i hi]
  have hstates:Forall2 (fun p st=>st=2 ∨ (st=0 ∧ p.1<p.2 ∧ c≤p.2)) (a.zip b) states:=by
    apply (Forall2_nth_iff (Int×Int) Int _ _ _ (0,0) 0).mpr
    constructor
    · rw[List.length_zip,hab.length_eq,Nat.min_self]
      change b.length=(pick.map (fun p=>if p then (2:Int) else 0)).length
      rw[List.length_map,hplen,hab.length_eq]
    · intro j hj
      have hi:0≤(j:Int) ∧ (j:Int)<Zlength a:=by rw[List.length_zip] at hj;change 0≤(j:Int) ∧ (j:Int)<(a.length:Int);omega
      change (Znth (j:Int) states 0=2 ∨ (Znth (j:Int) states 0=0 ∧ (Znth (j:Int) (a.zip b) (0,0)).1<(Znth (j:Int) (a.zip b) (0,0)).2 ∧ c≤(Znth (j:Int) (a.zip b) (0,0)).2))
      rw[hstnth _ hi,nth_zip a b (j:Int) hi (by change 0≤(j:Int) ∧ (j:Int)<Zlength b;omega)]
      dsimp only[choose]
      by_cases hsmall:Znth (j:Int) b 0-Znth (j:Int) a 0-c≤0
      · simp only[hsmall,if_true,if_pos rfl]
        exact Or.inl True.intro
      · by_cases hsel:S (j:Int)
        · simp only[hsmall,hsel,if_false,if_true,if_pos rfl]
          exact Or.inl True.intro
        · simp only[hsmall,hsel,Bool.false_eq_true,if_false]
          have ha':=nth_forall a _ ha (j:Int) hi
          exact Or.inr ⟨True.intro,by omega,by omega⟩

  let raw:=rawCash a pick
  let gain:=finishGain c b states
  have hraw:raw=FreeCash c a b+selectedSum (Zlength a) S (fun i=>Znth i a 0):=by
    dsimp only[raw,rawCash,FreeCash]
    rw[selected_indicator,SumLib.list_sum_map_combine_as_Z_range_sum 0 false (fun av p=>if p then av else 0)]
    rw[SumLib.list_sum_map_combine_as_Z_range_sum 0 0 (fun av bv=>if bv-av-c≤0 then av else 0)]
    rw[hplenZ,hblen,min_self,←SumLib.sum_Z_range_add]
    apply SumLib.sum_Z_range_ext
    intro i hi
    rw[hpick i hi]
    dsimp only[choose]
    by_cases hb:Znth i b 0-Znth i a 0-c≤0
    · have hns:¬S i:=by intro h;have hh:=hs i hi h;omega
      simp only[hb,hns,if_true,if_false,Int.add_zero]
    · by_cases hsel:S i <;> simp only[hb,hsel,Bool.false_eq_true,if_true,if_false,Int.zero_add]
  have htotal:raw+gain=UnconstrainedRevenue c a b-selectedSum (Zlength a) S (fun i=>Znth i b 0-Znth i a 0-c):=by
    dsimp only[raw,gain,rawCash,finishGain,UnconstrainedRevenue]
    rw[selected_indicator,SumLib.list_sum_map_combine_as_Z_range_sum 0 false (fun av p=>if p then av else 0)]
    rw[SumLib.list_sum_map_combine_as_Z_range_sum 0 0 (fun bv st=>if st=0 then bv-c else 0)]
    rw[SumLib.list_sum_map_combine_as_Z_range_sum 0 0 (fun av bv=>max av (bv-c))]
    rw[hplenZ,hblen,hstlen,min_self,←SumLib.sum_Z_range_add,←SumLib.sum_Z_range_sub]
    apply SumLib.sum_Z_range_ext
    intro i hi
    rw[hpick i hi,hstnth i hi]
    dsimp only[choose]
    by_cases hb:Znth i b 0-Znth i a 0-c≤0
    · have hns:¬S i:=by intro h;have hh:=hs i hi h;omega
      simp only[hb,hns,if_true,if_false,show ¬(2:Int)=0 by omega]
      rw[max_eq_left (by omega)]
      omega
    · rw[max_eq_right (by omega)]
      by_cases hsel:S i <;> simp only[hb,hsel,Bool.false_eq_true,if_true,if_false,show ¬(2:Int)=0 by omega] <;> omega
  have ha0:Forall (fun x=>0≤x) a:=by
    apply Forall.iff_forall_mem.mpr
    intro x hx
    have hh:=ha.mem hx
    omega
  have hrun:=raw_subset c a b pick ha0 hab.length_eq hplen.symm
  have hfinish:=finish_profitable c raw a b states hab.length_eq (by omega) hstates
  change clos_refl_trans (MagicTrade c a b) (raw,(0,states)) (raw+gain,(0,a.map (fun _=>2))) at hfinish
  rw[htotal] at hfinish
  refine ⟨0,a.map (fun _=>2),trace_trans hrun hfinish,?_⟩
  apply Forall.iff_forall_mem.mpr
  intro x hx
  obtain ⟨v,_,rfl⟩:=List.mem_map.mp hx
  rfl

theorem free_optimum (c:Int) (a b:List Int) (hc:0≤c) (ha:Forall (fun x=>1≤x) a)
    (hab:Forall2 (·≤·) a b) (hfree:c≤FreeCash c a b):MaximumMagicRevenue c a b (UnconstrainedRevenue c a b):=by
  have hz (f:Int→Int):selectedSum (Zlength a) (fun _=>False) f=0:=by
    rw[selected_indicator]
    apply SumLib.sum_Z_range_eq_zero
    intro i hi
    exact if_neg id
  have hs:=selected_schedule c a b (fun _=>False) hc ha hab (by intro i hi hf;contradiction) (by rw[hz,Int.add_zero];exact hfree)
  rw[hz,Int.sub_zero] at hs
  refine ⟨UnconstrainedRevenue c a b,⟨hs,?_⟩,rfl⟩
  rintro cash ⟨sc,items,ht,hall⟩
  exact unconstrained_bound c a b cash sc items hc (congrArg Int.ofNat hab.length_eq) ht hall


def potentialCell (c:Int) (a b:List Int) (i st:Int):Int:=
  if st=0 then max (Znth i a 0) (Znth i b 0-c) else if st=1 then Znth i b 0 else 0
def remainingValue (c:Int) (a b items:List Int):Int:=
  SumLib.sum (fun i:Int=>0≤i ∧ i<Zlength a) (fun i=>potentialCell c a b i (Znth i items 0))
def rawValue (a items:List Int):Int:=
  SumLib.sum (fun i:Int=>0≤i ∧ i<Zlength a) (fun i=>if Znth i items 0=0 then Znth i a 0 else 0)

theorem raw_initial (a:List Int):rawValue a (a.map (fun _=>0))=AUXLib.sum a:=by
  rw[SumLib.list_sum_as_Z_range_sum]
  apply SumLib.sum_Z_range_ext
  intro i hi
  rw[map_const_nth a 0 i hi,if_pos rfl]

theorem raw_replace (a items:List Int) (i:Int) (hl:Zlength items=Zlength a)
    (hi:0≤i ∧ i<Zlength a) (hz:Znth i items 0=0):
    rawValue a (replace_Znth i 2 items)=rawValue a items-Znth i a 0:=by
  unfold rawValue
  rw[←hl,range_sum_replace (fun j st=>if st=0 then Znth j a 0 else 0) items i 2 (by omega),hl,hz]
  simp only[if_pos rfl,if_true,show ¬(2:Int)=0 by omega,if_false,Int.add_zero]

theorem raw_finished (a items:List Int) (hl:Zlength items=Zlength a) (hs:Forall (Eq 2) items):rawValue a items=0:=by
  apply SumLib.sum_Z_range_eq_zero
  intro i hi
  have hz:=nth_forall items (Eq 2) hs i (by omega)
  rw[←hz]
  rfl

theorem value_finished (c:Int) (a b items:List Int) (hl:Zlength items=Zlength a)
    (hs:Forall (Eq 2) items):remainingValue c a b items=0:=by
  apply SumLib.sum_Z_range_eq_zero
  intro i hi
  have hz:=nth_forall items (Eq 2) hs i (by omega)
  rw[←hz]
  rfl

theorem raw_status_replace (a items:List Int) (i:Int) (hl:Zlength items=Zlength a)
    (hi:0≤i ∧ i<Zlength a) (hs:∀j,0≤j ∧ j<Zlength a→Znth j items 0=0 ∨ Znth j items 0=2):
    ∀j,0≤j ∧ j<Zlength a→Znth j (replace_Znth i 2 items) 0=0 ∨ Znth j (replace_Znth i 2 items) 0=2:=by
  intro j hj
  by_cases hij:i=j
  · subst j
    exact Or.inr (Znth_replace_Znth_Same 0 items i 2 (by omega))
  · rw[Znth_replace_Znth_Diff 0 items i j 2 (by omega) (by omega) hij]
    exact hs j hj

theorem potential_step (c xv xs:Int) (a b xi:List Int) (y:State)
    (hl:Zlength xi=Zlength a) (hs:0≤xs) (ht:MagicTrade c a b (xv,(xs,xi)) y):
    Zlength y.2.2=Zlength a ∧ 0≤y.2.1 ∧
    y.1+c*y.2.1+remainingValue c a b y.2.2≤xv+c*xs+remainingValue c a b xi:=by
  have hupd (i value:Int) (hi:0≤i ∧ i<Zlength a):
      remainingValue c a b (replace_Znth i value xi)=remainingValue c a b xi+
        potentialCell c a b i value-potentialCell c a b i (Znth i xi 0):=by
    unfold remainingValue
    rw[←hl]
    exact range_sum_replace _ xi i value (by omega)
  rcases ht with ⟨hc,he⟩|⟨i,hi,hz,hab,hscroll,he⟩|⟨i,hi,hsale⟩
  · subst y
    refine ⟨hl,by dsimp only;omega,?_⟩
    dsimp only
    nlinarith
  · subst y
    refine ⟨?_,by dsimp only;omega,?_⟩
    · rw[replace_length];exact hl
    · dsimp only
      rw[hupd i 1 hi,hz]
      simp only[potentialCell,if_true,if_pos rfl,show ¬(1:Int)=0 by omega,if_false]
      have hh:=le_max_right (Znth i a 0) (Znth i b 0-c)
      nlinarith
  · rcases hsale with ⟨hz,he⟩|⟨hz,he⟩ <;> subst y
    · refine ⟨?_,hs,?_⟩
      · rw[replace_length];exact hl
      · dsimp only
        rw[hupd i 2 hi,hz]
        simp only[potentialCell,if_true,if_pos rfl,show ¬(2:Int)=0 by omega,show ¬(2:Int)=1 by omega,if_false]
        have hh:=le_max_left (Znth i a 0) (Znth i b 0-c)
        nlinarith
    · refine ⟨?_,hs,?_⟩
      · rw[replace_length];exact hl
      · dsimp only
        rw[hupd i 2 hi,hz]
        simp only[potentialCell,if_true,if_pos rfl,show ¬(2:Int)=0 by omega,show ¬(2:Int)=1 by omega,show ¬(1:Int)=0 by omega,if_false]
        omega

theorem first_purchase_bound (c bound:Int) (a b:List Int) (hc:0≤c) (hallraw:AUXLib.sum a≤bound)
    (hbudget:∀cash items,Zlength items=Zlength a→
      (∀i,0≤i ∧ i<Zlength a→Znth i items 0=0 ∨ Znth i items 0=2)→
      cash+rawValue a items=AUXLib.sum a→c≤cash→cash+remainingValue c a b items≤bound)
    (cash sc:Int) (items:List Int)
    (ht:clos_refl_trans (MagicTrade c a b) (0,(0,a.map (fun _=>0))) (cash,(sc,items)))
    (hall:Forall (Eq 2) items):cash≤bound:=by
  let P:State→Prop:=fun x=>Zlength x.2.2=Zlength a ∧ 0≤x.2.1 ∧
    ((x.2.1=0 ∧ (∀i,0≤i ∧ i<Zlength a→Znth i x.2.2 0=0 ∨ Znth i x.2.2 0=2) ∧
      x.1+rawValue a x.2.2=AUXLib.sum a) ∨
      x.1+c*x.2.1+remainingValue c a b x.2.2≤bound)
  have hinit:P (0,(0,a.map (fun _=>0))):=by
    refine ⟨?_,Int.le_refl 0,Or.inl ⟨rfl,?_,?_⟩⟩
    · change ((a.map (fun _=>(0:Int))).length:Int)=(a.length:Int)
      rw[List.length_map]
    · intro i hi;exact Or.inl (map_const_nth a 0 i hi)
    · dsimp only
      rw[raw_initial,Int.zero_add]
  have hstep:∀x y,P x→MagicTrade c a b x y→P y:=by
    rintro ⟨xv,xs,xi⟩ y ⟨hl,hsc,hp⟩ htrade
    dsimp only at hl hsc hp
    have hm:=potential_step c xv xs a b xi y hl hsc htrade
    refine ⟨hm.1,hm.2.1,?_⟩
    rcases hp with ⟨hs,hst,hraw⟩|hb
    · rcases htrade with ⟨hbuy,he⟩|⟨i,hi,hz,hab,hscroll,he⟩|⟨i,hi,hsale⟩
      · apply Or.inr
        have hb:=hbudget xv xi hl hst hraw hbuy
        have hmono:=hm.2.2
        rw[hs] at hmono
        nlinarith
      · omega
      · rcases hsale with ⟨hz,he⟩|⟨hz,he⟩
        · subst y
          apply Or.inl
          refine ⟨hs,raw_status_replace a xi i hl hi hst,?_⟩
          dsimp only
          rw[raw_replace a xi i hl hi hz]
          omega
        · have hh:=hst i hi
          omega
    · exact Or.inr (hm.2.2.trans hb)
  have hp:=trace_invariant (MagicTrade c a b) P hstep _ _ ht hinit
  have hl:Zlength items=Zlength a:=hp.1
  have hsc:0≤sc:=hp.2.1
  rcases hp.2.2 with ⟨_,_,hr⟩|hb
  · dsimp only at hr
    rw[raw_finished a items hl hall] at hr
    omega
  · dsimp only at hb
    rw[value_finished c a b items hl hall] at hb
    nlinarith


theorem profit_totals (c:Int) (a b:List Int) (hc:1≤c) (hn:1≤Zlength a ∧ Zlength a≤1000)
    (ha:Forall (fun x=>1≤x) a) (hab:Forall2 (·≤·) a b) (hb:Forall (fun x=>x≤10000) b):
    FreeCash c a b+selectedSum (Zlength a) (fun i=>0<Znth i b 0-Znth i a 0-c) (fun i=>Znth i a 0)=AUXLib.sum a ∧
    AUXLib.sum a+selectedSum (Zlength a) (fun i=>0<Znth i b 0-Znth i a 0-c) (fun i=>Znth i b 0-Znth i a 0-c)=UnconstrainedRevenue c a b ∧
    selectedSum (Zlength a) (fun i=>0<Znth i b 0-Znth i a 0-c) (fun i=>Znth i b 0-Znth i a 0-c)<10000001:=by
  have hl:Zlength b=Zlength a:=congrArg Int.ofNat hab.length_eq.symm
  constructor
  · unfold FreeCash
    rw[selected_indicator,SumLib.list_sum_map_combine_as_Z_range_sum 0 0 (fun av bv=>if bv-av-c≤0 then av else 0),hl,min_self]
    rw[SumLib.list_sum_as_Z_range_sum,←SumLib.sum_Z_range_add]
    apply SumLib.sum_Z_range_ext
    intro i hi
    split_ifs <;> omega
  · constructor
    · unfold UnconstrainedRevenue
      rw[selected_indicator,SumLib.list_sum_map_combine_as_Z_range_sum 0 0 (fun av bv=>max av (bv-c)),hl,min_self]
      rw[SumLib.list_sum_as_Z_range_sum,←SumLib.sum_Z_range_add]
      apply SumLib.sum_Z_range_ext
      intro i hi
      by_cases hp:0<Znth i b 0-Znth i a 0-c
      · rw[if_pos hp,max_eq_right (by omega)];omega
      · rw[if_neg hp,max_eq_left (by omega)];omega
    · have hbound:selectedSum (Zlength a) (fun i=>0<Znth i b 0-Znth i a 0-c) (fun i=>Znth i b 0-Znth i a 0-c)≤(Zlength a-0)*10000:=by
        rw[selected_indicator]
        apply SumLib.sum_Z_range_upper_bound
        · omega
        · intro i hi
          have ha':=nth_forall a _ ha i hi
          have hb':=nth_forall b _ hb i (by omega)
          split_ifs <;> omega
      omega

theorem raw_accounting (c cash:Int) (a b items:List Int) (ha:Forall (fun x=>0≤x) a)
    (hab:Zlength a=Zlength b) (hl:Zlength items=Zlength a)
    (hstates:∀i,0≤i ∧ i<Zlength a→Znth i items 0=0 ∨ Znth i items 0=2)
    (hcash:cash+rawValue a items=AUXLib.sum a):
    cash≤FreeCash c a b+selectedSum (Zlength a) (fun i=>Znth i items 0=2 ∧ 0<Znth i b 0-Znth i a 0-c) (fun i=>Znth i a 0) ∧
    cash+remainingValue c a b items=UnconstrainedRevenue c a b-
      selectedSum (Zlength a) (fun i=>Znth i items 0=2 ∧ 0<Znth i b 0-Znth i a 0-c) (fun i=>Znth i b 0-Znth i a 0-c):=by
  have hsumcash:cash=SumLib.sum (fun i:Int=>0≤i ∧ i<Zlength a)
      (fun i=>Znth i a 0-(if Znth i items 0=0 then Znth i a 0 else 0)):=by
    rw[SumLib.sum_Z_range_sub,←SumLib.list_sum_as_Z_range_sum]
    change cash=AUXLib.sum a-rawValue a items
    omega
  constructor
  · rw[hsumcash]
    unfold FreeCash
    rw[selected_indicator,SumLib.list_sum_map_combine_as_Z_range_sum 0 0 (fun av bv=>if bv-av-c≤0 then av else 0),←hab,min_self,←SumLib.sum_Z_range_add]
    apply SumLib.sum_Z_range_le
    intro i hi
    have ha':=nth_forall a _ ha i hi
    rcases hstates i hi with hz|hz <;> rw[hz]
    all_goals
      simp only[if_pos rfl,show ¬(2:Int)=0 by omega,show ¬(0:Int)=2 by omega,if_false,true_and,false_and]
      split_ifs <;> omega
  · rw[hsumcash]
    unfold UnconstrainedRevenue remainingValue
    rw[selected_indicator,SumLib.list_sum_map_combine_as_Z_range_sum 0 0 (fun av bv=>max av (bv-c)),←hab,min_self]
    rw[←SumLib.sum_Z_range_add,←SumLib.sum_Z_range_sub]
    apply SumLib.sum_Z_range_ext
    intro i hi
    unfold potentialCell
    rcases hstates i hi with hz|hz <;> rw[hz]
    all_goals
      simp only[if_pos rfl,if_true,show ¬(2:Int)=0 by omega,show ¬(2:Int)=1 by omega,show ¬(0:Int)=2 by omega,if_false,true_and,false_and]
      by_cases hp:0<Znth i b 0-Znth i a 0-c
      · try simp only[hp,if_true]
        rw[max_eq_right (by omega)]
        omega
      · try simp only[hp,if_false]
        rw[max_eq_left (by omega)]
        omega

theorem capital_optimum (c loss:Int) (a b:List Int) (hc:1≤c) (hn:1≤Zlength a ∧ Zlength a≤1000)
    (ha:Forall (fun x=>1≤x) a) (hab:Forall2 (·≤·) a b) (hb:Forall (fun x=>x≤10000) b)
    (hcapital:c≤AUXLib.sum a) (hm:MinimumSacrifice c a b (Zlength a) (c-FreeCash c a b) loss):
    MaximumMagicRevenue c a b (UnconstrainedRevenue c a b-loss):=by
  obtain ⟨hcapall,hlossall,hlossbound⟩:=profit_totals c a b hc hn ha hab hb
  obtain ⟨hcan,hmin⟩:=(minimum_iff _ _ _ _ _ _).mp hm
  have hminall:loss≤selectedSum (Zlength a) (fun i=>0<Znth i b 0-Znth i a 0-c) (fun i=>Znth i b 0-Znth i a 0-c):=by
    apply hmin
    exact Or.inr ⟨fun i=>0<Znth i b 0-Znth i a 0-c,fun i hi h=>h,by omega,rfl⟩
  have hatt:∃sc items,clos_refl_trans (MagicTrade c a b) (0,(0,a.map (fun _=>0)))
      (UnconstrainedRevenue c a b-loss,(sc,items)) ∧ Forall (Eq 2) items:=by
    rcases hcan with hinf|⟨S,hs,hcap,hloss⟩
    · omega
    · rw[hloss]
      exact selected_schedule c a b S (by omega) ha hab hs (by omega)
  have ha0:Forall (fun x=>0≤x) a:=by
    apply Forall.iff_forall_mem.mpr
    intro x hx;have h:=ha.mem hx;omega
  have hlen:Zlength a=Zlength b:=congrArg Int.ofNat hab.length_eq
  refine ⟨UnconstrainedRevenue c a b-loss,⟨hatt,?_⟩,rfl⟩
  rintro cash ⟨sc,items,ht,hall⟩
  apply first_purchase_bound c (UnconstrainedRevenue c a b-loss) a b (by omega) (by omega) ?_ cash sc items ht hall
  intro cash0 items0 hl hstates hraw hcash0
  obtain ⟨hfund,heq⟩:=raw_accounting c cash0 a b items0 ha0 hlen hl hstates hraw
  have hcandidate:loss≤selectedSum (Zlength a) (fun i=>Znth i items0 0=2 ∧ 0<Znth i b 0-Znth i a 0-c) (fun i=>Znth i b 0-Znth i a 0-c):=by
    apply hmin
    exact Or.inr ⟨fun i=>Znth i items0 0=2 ∧ 0<Znth i b 0-Znth i a 0-c,fun i hi hs=>hs.2,by omega,rfl⟩
  omega


theorem forall_read (P:Int→Prop) (xs:List Int) (d i:Int) (hx:Forall P xs) (hd:P d):P (Znth i xs d):=by
  unfold Znth
  generalize i.toNat=k
  induction hx generalizing k with
  | nil=>exact hd
  | @cons x xs hp ht ih=>cases k with | zero=>exact hp | succ k=>exact ih k

theorem forall_write (P:Int→Prop) (xs:List Int) (i value:Int) (hx:Forall P xs) (hv:P value):
    Forall P (replace_Znth i value xs):=by
  unfold replace_Znth
  generalize i.toNat=k
  induction hx generalizing k with
  | nil=>cases k <;> exact Forall.nil
  | @cons x xs hp ht ih=>cases k with | zero=>exact Forall.cons hv ht | succ k=>exact Forall.cons hp (ih k)

theorem default_bounds (a b:List Int) (i:Int) (ha:Forall (fun x=>1≤x) a)
    (hab:Forall2 (·≤·) a b) (hb:Forall (fun x=>x≤10000) b):
    0≤Znth i a 0 ∧ Znth i a 0≤Znth i b 0 ∧ Znth i b 0≤10000:=by
  unfold Znth
  generalize i.toNat=k
  induction hab generalizing k with
  | nil=>change 0≤(0:Int) ∧ 0≤(0:Int) ∧ (0:Int)≤10000;omega
  | @cons x y xs ys hxy ht ih=>
    cases ha with
    | cons hx hxs=>
      cases hb with
      | cons hy hys=>
        cases k with
        | zero=>change 0≤x ∧ x≤y ∧ y≤10000;omega
        | succ k=>exact ih hxs hys k

theorem sum_prefix_nat (k:Nat) (a:List Int):
    AUXLib.sum (a.take (k+1))=AUXLib.sum (a.take k)+a.getD k 0:=by
  induction k generalizing a with
  | zero=>cases a <;> simp only[List.take_nil,List.take_succ_cons,List.take_zero,AUXLib.sum,List.foldr_cons,List.foldr_nil,List.getD_cons_zero,List.getD_nil,Int.add_zero,Int.zero_add]
  | succ k ih=>
    cases a with
    | nil=>simp only[List.take_nil,AUXLib.sum,List.foldr_nil,List.getD_nil,Int.add_zero]
    | cons x xs=>
      change x+AUXLib.sum (xs.take (k+1))=(x+AUXLib.sum (xs.take k))+xs.getD k 0
      rw[ih]
      omega

theorem pair_prefix_nat (f:Int×Int→Int) (hf:f (0,0)=0) (k:Nat) (a b:List Int) (hl:a.length=b.length):
    AUXLib.sum (((a.take (k+1)).zip (b.take (k+1))).map f)=
      AUXLib.sum (((a.take k).zip (b.take k)).map f)+f (a.getD k 0,b.getD k 0):=by
  induction k generalizing a b with
  | zero=>
    cases a <;> cases b <;> simp only[List.length_nil,List.length_cons] at hl
    · change 0=0+f (0,0);rw[hf];rfl
    · omega
    · omega
    · change f (_,_)+0=0+f (_,_);simp only[List.getD_cons_zero,Int.add_zero,Int.zero_add]
  | succ k ih=>
    cases a with
    | nil=>
      cases b with
      | nil=>simp only[List.take_nil,List.zip_nil_left,List.map_nil,AUXLib.sum,List.foldr_nil,List.getD_nil,hf,Int.add_zero]
      | cons y ys=>simp only[List.length_nil,List.length_cons] at hl;omega
    | cons x xs=>
      cases b with
      | nil=>simp only[List.length_nil,List.length_cons] at hl;omega
      | cons y ys=>
        simp only[List.length_cons,Nat.add_right_cancel_iff] at hl
        change f (x,y)+AUXLib.sum (((xs.take (k+1)).zip (ys.take (k+1))).map f)=
          (f (x,y)+AUXLib.sum (((xs.take k).zip (ys.take k)).map f))+f (xs.getD k 0,ys.getD k 0)
        rw[ih xs ys hl]
        omega

theorem prefix_totals (c i:Int) (a b:List Int) (hc:0≤c) (hi:0≤i) (hab:Forall2 (·≤·) a b):
    AUXLib.sum (sublist 0 (i+1) a)=AUXLib.sum (sublist 0 i a)+Znth i a 0 ∧
    UnconstrainedRevenue c (sublist 0 (i+1) a) (sublist 0 (i+1) b)=
      UnconstrainedRevenue c (sublist 0 i a) (sublist 0 i b)+max (Znth i a 0) (Znth i b 0-c) ∧
    FreeCash c (sublist 0 (i+1) a) (sublist 0 (i+1) b)=
      FreeCash c (sublist 0 i a) (sublist 0 i b)+(if Znth i b 0-Znth i a 0-c≤0 then Znth i a 0 else 0):=by
  have hidx:(i+1).toNat=i.toNat+1:=by omega
  change AUXLib.sum (a.take (i+1).toNat)=AUXLib.sum (a.take i.toNat)+a.getD i.toNat 0 ∧
    UnconstrainedRevenue c (a.take (i+1).toNat) (b.take (i+1).toNat)=
      UnconstrainedRevenue c (a.take i.toNat) (b.take i.toNat)+max (a.getD i.toNat 0) (b.getD i.toNat 0-c) ∧
    FreeCash c (a.take (i+1).toNat) (b.take (i+1).toNat)=
      FreeCash c (a.take i.toNat) (b.take i.toNat)+(if b.getD i.toNat 0-a.getD i.toNat 0-c≤0 then a.getD i.toNat 0 else 0)
  rw[hidx]
  refine ⟨sum_prefix_nat i.toNat a,?_,?_⟩
  · exact pair_prefix_nat (fun p=>max p.1 (p.2-c)) (by dsimp only;omega) i.toNat a b hab.length_eq
  · exact pair_prefix_nat (fun p=>if p.2-p.1-c≤0 then p.1 else 0) (by dsimp only;split_ifs <;> rfl) i.toNat a b hab.length_eq

theorem selected_empty (S:Int→Prop) (f:Int→Int):selectedSum 0 S f=0:=by
  rw[selected_indicator]
  exact SumLib.sum_Z_range_empty 0 0 _ (by omega)

theorem selected_false (upto:Int) (f:Int→Int):selectedSum upto (fun _=>False) f=0:=by
  rw[selected_indicator]
  apply SumLib.sum_Z_range_eq_zero
  intro i hi
  exact if_neg id

theorem empty_minimum (c q:Int) (a b:List Int) (hq:0≤q):
    MinimumSacrifice c a b 0 q (if q=0 then 0 else 10000001):=by
  apply (minimum_iff _ _ _ _ _ _).mpr
  by_cases hq0:q=0
  · rw[if_pos hq0]
    constructor
    · apply Or.inr
      exact ⟨fun _=>False,by intro i hi;omega,by rw[selected_empty];omega,by rw[selected_empty]⟩
    · intro v hv
      rcases hv with hv|⟨S,hp,hcap,hv⟩
      · omega
      · rw[selected_empty] at hv;omega
  · rw[if_neg hq0]
    refine ⟨Or.inl rfl,?_⟩
    intro v hv
    rcases hv with hv|⟨S,hp,hcap,hv⟩
    · omega
    · rw[selected_empty] at hcap;omega

theorem zero_minimum (c upto loss:Int) (a b:List Int):MinimumSacrifice c a b upto 0 loss↔loss=0:=by
  have hcan:candidates c a b upto 0 0:=Or.inr ⟨fun _=>False,by intro i hi hf;contradiction,
    by rw[selected_false],by rw[selected_false]⟩
  have hnonneg (v:Int) (hv:candidates c a b upto 0 v):0≤v:=by
    rcases hv with hv|⟨S,hp,hcap,hv⟩
    · omega
    · rw[hv]
      apply SumLib.sum_nonneg
      intro i hi
      exact (hp i hi.1 hi.2).le
  constructor
  · intro hm
    obtain ⟨hc,hmin⟩:=(minimum_iff _ _ _ _ _ _).mp hm
    have hh:=hmin 0 hcan
    have hn:=hnonneg loss hc
    omega
  · rintro rfl
    exact (minimum_iff _ _ _ _ _ _).mpr ⟨hcan,hnonneg⟩


theorem init_tail (dl:List Int) (j:Int) (hl:Zlength dl=j) (hj:1≤j) (hz:Znth 0 dl 0=0)
    (ht:Forall (Eq 10000001) (sublist 1 j dl)):∃tail,dl=0::tail ∧ Forall (Eq 10000001) tail:=by
  cases dl with
  | nil=>change 0=j at hl;omega
  | cons x xs=>
    change x=0 at hz
    subst x
    refine ⟨xs,rfl,?_⟩
    have hs:sublist 1 j ((0:Int)::xs)=xs:=by
      rw[sublist_cons2 1 j 0 xs (by omega) (by omega)]
      change sublist 0 (j-1) xs=xs
      apply sublist_self
      rw[Zlength_cons] at hl
      omega
    rw[hs] at ht
    exact ht

theorem init_append (dl:List Int) (j:Int) (hl:Zlength dl=j) (hj:1≤j) (hz:Znth 0 dl 0=0)
    (ht:Forall (Eq 10000001) (sublist 1 j dl)):
    Znth 0 (dl++[10000001]) 0=0 ∧ Forall (Eq 10000001) (sublist 1 (j+1) (dl++[10000001])):=by
  obtain ⟨tail,rfl,htail⟩:=init_tail dl j hl hj hz ht
  refine ⟨rfl,?_⟩
  have hs:sublist 1 (j+1) (((0:Int)::tail)++[10000001])=tail++[10000001]:=by
    rw[List.cons_append,sublist_cons2 1 (j+1) 0 (tail++[10000001]) (by omega) (by rw[Zlength_cons,Zlength_app];change j+1≤Zlength tail+1+1;rw[Zlength_cons] at hl;omega)]
    change sublist 0 (j+1-1) (tail++[10000001])=tail++[10000001]
    apply sublist_self
    rw[Zlength_app]
    change j+1-1=Zlength tail+1
    rw[Zlength_cons] at hl
    omega
  rw[hs]
  apply Forall.iff_forall_mem.mpr
  intro x hx
  rcases List.mem_append.mp hx with hx|hx
  · exact htail.mem hx
  · exact (List.mem_singleton.mp hx).symm

theorem init_data (dl:List Int) (j:Int) (hl:Zlength dl=j) (hj:1≤j) (hz:Znth 0 dl 0=0)
    (ht:Forall (Eq 10000001) (sublist 1 j dl)):
    Forall (fun x=>0≤x) dl ∧ Forall (fun x=>x≤10000001) dl ∧
    ∀q,0≤q ∧ q<j→Znth q dl 0=if q=0 then 0 else 10000001:=by
  obtain ⟨tail,rfl,htail⟩:=init_tail dl j hl hj hz ht
  rw[Zlength_cons] at hl
  refine ⟨Forall.cons (by omega) ?_,Forall.cons (by omega) ?_,?_⟩
  · apply Forall.iff_forall_mem.mpr
    intro x hx;have hh:=htail.mem hx;omega
  · apply Forall.iff_forall_mem.mpr
    intro x hx;have hh:=htail.mem hx;omega
  · intro q hq
    by_cases he:q=0
    · subst q;rw[if_pos rfl];rfl
    · rw[if_neg he,Znth_cons 0 q 0 tail (by omega)]
      exact (nth_forall tail _ htail (q-1) (by omega)).symm

def dpValue (c i j:Int) (a b dl:List Int):Int:=
  min (Znth j dl 0) (Znth (max 0 (j-Znth i a 0)) dl 0+(Znth i b 0-Znth i a 0-c))

theorem dp_advance (c i j k:Int) (a b dl:List Int) (hi:0≤i) (hj:0<j ∧ j≤k)
    (hl:Zlength dl=k+1) (ha:∀x,0≤x ∧ x<i→0≤Znth x a 0) (hai:1≤Znth i a 0)
    (hd:0<Znth i b 0-Znth i a 0-c) (hlo:Forall (fun x=>0≤x) dl) (hhi:Forall (fun x=>x≤10000001) dl)
    (hold:∀q,0≤q ∧ q≤j→MinimumSacrifice c a b i q (Znth q dl 0))
    (hnew:∀q,j<q ∧ q≤k→MinimumSacrifice c a b (i+1) q (Znth q dl 0)):
    Forall (fun x=>0≤x) (replace_Znth j (dpValue c i j a b dl) dl) ∧
    Forall (fun x=>x≤10000001) (replace_Znth j (dpValue c i j a b dl) dl) ∧
    (∀q,0≤q ∧ q≤j-1→MinimumSacrifice c a b i q (Znth q (replace_Znth j (dpValue c i j a b dl) dl) 0)) ∧
    (∀q,j-1<q ∧ q≤k→MinimumSacrifice c a b (i+1) q (Znth q (replace_Znth j (dpValue c i j a b dl) dl) 0)):=by
  have hj0:=forall_read _ dl 0 j hlo (by omega)
  have hjcap:=forall_read _ dl 0 j hhi (by omega)
  have hr0:=forall_read _ dl 0 (max 0 (j-Znth i a 0)) hlo (by omega)
  have hval:0≤dpValue c i j a b dl ∧ dpValue c i j a b dl≤10000001:=by
    unfold dpValue
    constructor
    · exact le_min hj0 (by omega)
    · exact (min_le_left _ _).trans hjcap
  have hcur:MinimumSacrifice c a b (i+1) j (dpValue c i j a b dl):=by
    apply minimum_step c i j _ _ a b hi (by omega) ha hd
    · exact hold j (by omega)
    · exact hold (max 0 (j-Znth i a 0)) (by constructor;exact le_max_left _ _;exact _root_.max_le (by omega) (by omega))
  refine ⟨forall_write _ dl j _ hlo hval.1,forall_write _ dl j _ hhi hval.2,?_,?_⟩
  · intro q hq
    rw[Znth_replace_Znth_Diff 0 dl j q _ (by omega) (by omega) (by omega)]
    exact hold q (by omega)
  · intro q hq
    by_cases he:q=j
    · subst q
      rw[Znth_replace_Znth_Same 0 dl j _ (by omega)]
      exact hcur
    · rw[Znth_replace_Znth_Diff 0 dl j q _ (by omega) (by omega) (by omega)]
      exact hnew q (by omega)


end SimpleC.EE.LLM_bench.Algorithms.magic_items.magic_items_lib
