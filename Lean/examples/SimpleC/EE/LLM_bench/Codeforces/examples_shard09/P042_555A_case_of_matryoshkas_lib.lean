import SimpleC.SL.LeanPrinterPrelude
import MaxMinLib.MaxMin
import AUXLib.MonotonicList
import SumLib.ZRange
import Mathlib.Data.List.Perm.Subperm
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P042_555A_case_of_matryoshkas_lib
open AUXLib MaxMinLib SumLib
set_option maxHeartbeats 600000
noncomputable local instance (P:Prop):Decidable P:=Classical.propDecidable P

def ChainParent (n:Int) (chains:List (List Int)) (p:List Int):Prop:=
  Zlength p=n ∧
  (∀x,1≤x ∧ x≤n → Znth (x-1) p 0=0 ∨ 1≤Znth (x-1) p 0 ∧ Znth (x-1) p 0≤n) ∧
  ∀ch,ch∈chains → (∀i,0≤i ∧ i<Zlength ch-1 → Znth (Znth i ch 0-1) p 0=Znth (i+1) ch 0) ∧ Znth (Znth (Zlength ch-1) ch 0-1) p 0=0

def NestStep (n:Int) (p q:List Int):Prop:=∃a b, (1≤a ∧ a≤n) ∧ (1≤b ∧ b≤n) ∧ a≠b ∧
  ((Znth (a-1) p 0=0 ∧ Znth (b-1) p 0=0 ∧ (∀z,1≤z ∧ z≤n → Znth (z-1) p 0≠b) ∧ q=replace_Znth (a-1) b p) ∨
   (Znth (a-1) p 0=b ∧ Znth (b-1) p 0=0 ∧ q=replace_Znth (a-1) 0 p))

def TargetChain (n:Int) (p:List Int):Prop:=Zlength p=n ∧ (∀x,1≤x ∧ x<n → Znth (x-1) p 0=x+1) ∧ Znth (n-1) p 0=0

def ReachMatryoshka (n moves:Int) (chains:List (List Int)):Prop:=∃init st,ChainParent n chains init ∧ Zlength st=moves+1 ∧ Znth 0 st []=init ∧
  (∀i,0≤i ∧ i<moves → NestStep n (Znth i st []) (Znth (i+1) st [])) ∧ TargetChain n (Znth moves st [])

def Pre (n:Int) (chains:List (List Int)):Prop:=chains.flatten≠[] ∧ chains.flatten.Perm (Zrange 1 (n+1)) ∧ Forall (·≠[]) chains ∧ Forall mono_inc chains

def Spec (n:Int) (chains:List (List Int)) (out:Int):Prop:=min_value_of_subset (·≤·) (fun d=>0≤d ∧ ReachMatryoshka n d chains) (fun x=>x) out

def ChainLengths (chains:List (List Int)):List Int:=chains.map Zlength

def UsablePrefixCandidate (chains:List (List Int)) (q:Int):Prop:=q=1 ∨ ∃ch,ch∈chains ∧ (1≤q ∧ q≤Zlength ch) ∧ ∀i,0≤i ∧ i<q → Znth i ch 0=i+1

def IsUsablePrefix (chains:List (List Int)) (q:Int):Prop:=UsablePrefixCandidate chains q ∧ ∀r,UsablePrefixCandidate chains r → r≤q

noncomputable def usable_prefix (chains:List (List Int)):Int:=@Classical.epsilon Int ⟨1⟩ (IsUsablePrefix chains)

def PrefixExtractionCost (chains:List (List Int)) (upto:Int):Int:=AUXLib.sum ((sublist 0 upto (ChainLengths chains)).map (·-1))

def ParentEdgeCount : List Int → Int
  | []=>0
  | x::xs=>(if x=0 then 0 else 1)+ParentEdgeCount xs

def ConsecutivePrefix (keptPrefix:Int) (state:List Int):Prop:=∀x,1≤x ∧ x<keptPrefix → Znth (x-1) state 0=x+1

theorem edge_count_nonneg (state:List Int):0≤ParentEdgeCount state:=by
  induction state with
  | nil=>rfl
  | cons x xs ih=>simp only[ParentEdgeCount];split <;> omega

theorem edge_count_replace_nat (state:List Int) (index:Nat) (value:Int) (hi:index<state.length):
    ParentEdgeCount (replace_nth index state value)=ParentEdgeCount state-(if state.getD index 0=0 then 0 else 1)+(if value=0 then 0 else 1):=by
  induction state generalizing index with
  | nil=>simp only[List.length_nil] at hi;omega
  | cons x xs ih=>
    cases index with
    | zero=>simp only[replace_nth,ParentEdgeCount,List.getD_cons_zero];omega
    | succ j=>
      have hj:j<xs.length:=by simpa only[List.length_cons,Nat.succ_lt_succ_iff] using hi
      simp only[replace_nth,ParentEdgeCount,List.getD_cons_succ,ih j hj]
      omega

theorem edge_count_replace (state:List Int) (index value:Int) (hi:0≤index ∧ index<Zlength state):
    ParentEdgeCount (replace_Znth index value state)=ParentEdgeCount state-(if Znth index state 0=0 then 0 else 1)+(if value=0 then 0 else 1):=by
  exact edge_count_replace_nat state index.toNat value (by change 0≤index ∧ index<(state.length:Int) at hi;omega)

theorem replace_length {A:Type} (xs:List A) (i:Int) (v:A):Zlength (replace_Znth i v xs)=Zlength xs:=by
  change Int.ofNat (replace_nth i.toNat xs v).length=Int.ofNat xs.length
  congr 1
  generalize i.toNat=k
  induction xs generalizing k with
  | nil=>cases k <;> rfl
  | cons x xs ih=>cases k with
    | zero=>rfl
    | succ k=>simp only[replace_nth,List.length_cons,ih]

theorem step_length (n:Int) (p q:List Int) (hs:NestStep n p q):Zlength q=Zlength p:=by
  obtain ⟨a,b,ha,hb,hab,hs⟩:=hs
  rcases hs with ⟨h0,h1,h2,rfl⟩|⟨h0,h1,rfl⟩ <;> exact replace_length _ _ _

theorem step_count (n:Int) (p q:List Int) (hl:Zlength p=n) (hs:NestStep n p q):ParentEdgeCount q=ParentEdgeCount p+1 ∨ ParentEdgeCount q=ParentEdgeCount p-1:=by
  obtain ⟨a,b,ha,hb,hab,hs⟩:=hs
  rcases hs with ⟨h0,h1,h2,rfl⟩|⟨h0,h1,rfl⟩
  · left
    rw[edge_count_replace p (a-1) b (by omega),h0,if_pos rfl,if_neg (by omega)]
    omega
  · right
    rw[edge_count_replace p (a-1) 0 (by omega),h0,if_neg (by omega),if_pos rfl]
    omega

theorem step_prefix_back (n keptPrefix:Int) (p q:List Int) (hl:Zlength p=n) (hp:keptPrefix≤n)
    (hs:NestStep n p q) (hq:ConsecutivePrefix keptPrefix q):
    (ParentEdgeCount q=ParentEdgeCount p+1 ∧ ConsecutivePrefix (keptPrefix-1) p) ∨
    (ParentEdgeCount q=ParentEdgeCount p-1 ∧ ConsecutivePrefix keptPrefix p):=by
  obtain ⟨a,b,ha,hb,hab,hs⟩:=hs
  rcases hs with ⟨h0,h1,h2,rfl⟩|⟨h0,h1,rfl⟩
  · left
    constructor
    · rw[edge_count_replace p (a-1) b (by omega),h0,if_pos rfl,if_neg (by omega)];omega
    · intro x hx
      have hxq:=hq x (by omega)
      by_cases he:x=a
      · subst x
        rw[Znth_replace_Znth_Same 0 p (a-1) b (by omega)] at hxq
        have hn:=hq (a+1) (by omega)
        rw[Znth_replace_Znth_Diff 0 p (a-1) (a+1-1) b (by omega) (by omega) (by omega)] at hn
        have hbidx:b-1=a+1-1:=by omega
        rw[hbidx] at h1
        omega
      · rw[Znth_replace_Znth_Diff 0 p (a-1) (x-1) b (by omega) (by omega) (by omega)] at hxq
        exact hxq
  · right
    constructor
    · rw[edge_count_replace p (a-1) 0 (by omega),h0,if_neg (by omega),if_pos rfl];omega
    · intro x hx
      have hxq:=hq x hx
      by_cases he:x=a
      · subst x
        rw[Znth_replace_Znth_Same 0 p (a-1) 0 (by omega)] at hxq
        omega
      · rw[Znth_replace_Znth_Diff 0 p (a-1) (x-1) 0 (by omega) (by omega) (by omega)] at hxq
        exact hxq

inductive Trace (n:Int):List Int → Int → List Int → Prop
  | refl (p):Trace n p 0 p
  | step {p q r k}:NestStep n p q → Trace n q k r → Trace n p (k+1) r

theorem trace_length {n k:Int} {p q:List Int} (ht:Trace n p k q):Zlength q=Zlength p:=by
  induction ht with
  | refl=>rfl
  | step hs ht ih=>exact ih.trans (step_length _ _ _ hs)

theorem trace_nonneg {n k:Int} {p q:List Int} (ht:Trace n p k q):0≤k:=by
  induction ht with
  | refl=>omega
  | step hs ht ih=>omega

theorem trace_trans {n j k:Int} {p q r:List Int} (h1:Trace n p j q) (h2:Trace n q k r):Trace n p (j+k) r:=by
  induction h1 with
  | refl=>simpa only[Int.zero_add] using h2
  | @step p q r j hs ht ih=>
    have hh:=Trace.step hs (ih h2)
    convert hh using 1 <;> omega

theorem trace_summary {n k:Int} {p q:List Int} (hl:Zlength p=n) (ht:Trace n p k q):
    ∃ins rem:Int,0≤ins ∧ 0≤rem ∧ k=ins+rem ∧ ParentEdgeCount q=ParentEdgeCount p+ins-rem ∧
    ∀keptPrefix, keptPrefix≤n → ConsecutivePrefix keptPrefix q → ConsecutivePrefix (keptPrefix-ins) p:=by
  induction ht with
  | refl p=>
    refine ⟨0,0,by omega,by omega,by omega,by omega,?_⟩
    intro pref hp hq
    simpa only[Int.sub_zero] using hq
  | @step p q r k hs ht ih=>
    have hq:Zlength q=n:=(step_length _ _ _ hs).trans hl
    obtain ⟨ins,rem,hi,hr,hk,he,hprefix⟩:=ih hq
    rcases step_count n p q hl hs with hc|hc
    · refine ⟨ins+1,rem,by omega,hr,by omega,by omega,?_⟩
      intro pref hp hfinal
      have hb:=step_prefix_back n (pref-ins) p q hl (by omega) hs (hprefix pref hp hfinal)
      rcases hb with ⟨hc',hb⟩|⟨hc',hb⟩
      · convert hb using 1 <;> omega
      · omega
    · refine ⟨ins,rem+1,hi,by omega,by omega,by omega,?_⟩
      intro pref hp hfinal
      have hb:=step_prefix_back n (pref-ins) p q hl (by omega) hs (hprefix pref hp hfinal)
      rcases hb with ⟨hc',hb⟩|⟨hc',hb⟩
      · omega
      · exact hb

theorem range_aux_length (lo:Int) (n:Nat):Zlength (Zrange_aux lo n)=n:=by
  induction n generalizing lo with
  | zero=>rfl
  | succ n ih=>rw[Zrange_aux,Zlength_cons,ih];omega

theorem range_length (lo hi:Int) (h:lo≤hi):Zlength (Zrange lo hi)=hi-lo:=by
  rw[Zrange,range_aux_length]
  omega

theorem pre_total (n:Int) (chains:List (List Int)) (hn:1≤n) (hp:Pre n chains):Zlength chains.flatten=n:=by
  have hh:=congrArg Int.ofNat hp.2.1.length_eq
  change Zlength chains.flatten=Zlength (Zrange 1 (n+1)) at hh
  rw[range_length 1 (n+1) (by omega)] at hh
  omega

theorem row_length (chains:List (List Int)) (row:List Int) (hr:row∈chains):Zlength row≤Zlength chains.flatten:=by
  induction chains with
  | nil=>exact False.elim (List.not_mem_nil hr)
  | cons x xs ih=>
    simp only[List.mem_cons] at hr
    rw[List.flatten_cons,Zlength_app]
    rcases hr with rfl|hr
    · have hh:=Zlength_nonneg xs.flatten;omega
    · have hh:=ih hr;have hx:=Zlength_nonneg x;omega

theorem pre_member (n:Int) (chains:List (List Int)) (hp:Pre n chains) (x:Int) (hx:x∈chains.flatten):1≤x ∧ x≤n:=by
  have hh: x∈Zrange 1 (n+1):=hp.2.1.mem_iff.mp hx
  have hh':=(In_Zrange 1 (n+1) x).mpr hh
  omega

theorem candidate_bounds (n:Int) (chains:List (List Int)) (q:Int) (hn:1≤n) (hp:Pre n chains)
    (hq:UsablePrefixCandidate chains q):1≤q ∧ q≤n:=by
  rcases hq with rfl|⟨row,hr,hq,hh⟩
  · omega
  · have hl:=row_length chains row hr
    rw[pre_total n chains hn hp] at hl
    omega

noncomputable def prefixMax (chains:List (List Int)):Nat → Int
  | 0=>1
  | k+1=>if UsablePrefixCandidate chains (k+1) then max (prefixMax chains k) (k+1) else prefixMax chains k

theorem prefixMax_candidate (chains:List (List Int)) (k:Nat):UsablePrefixCandidate chains (prefixMax chains k):=by
  induction k with
  | zero=>exact Or.inl rfl
  | succ k ih=>
    rw[prefixMax]
    split
    next h=>
      by_cases he:prefixMax chains k≤(k:Int)+1
      · rw[max_eq_right he];exact h
      · rw[max_eq_left (by omega)];exact ih
    next h=>exact ih

theorem prefixMax_ge (chains:List (List Int)) (k:Nat) (q:Int)
    (hq:UsablePrefixCandidate chains q) (hb:1≤q ∧ q≤k):q≤prefixMax chains k:=by
  induction k with
  | zero=>omega
  | succ k ih=>
    rw[prefixMax]
    by_cases he:q=(k:Int)+1
    · rw[←he,if_pos hq];exact le_max_right _ _
    · have hh:=ih (by omega)
      split
      · exact hh.trans (le_max_left _ _)
      · exact hh

theorem usable_characterization (n:Int) (chains:List (List Int)) (hn:1≤n) (hp:Pre n chains):IsUsablePrefix chains (usable_prefix chains):=by
  apply Classical.epsilon_spec
  refine ⟨prefixMax chains n.toNat,prefixMax_candidate chains n.toNat,?_⟩
  intro q hq
  exact prefixMax_ge chains n.toNat q hq (by have hh:=candidate_bounds n chains q hn hp hq;omega)

theorem usable_bounds (n:Int) (chains:List (List Int)) (hn:1≤n) (hp:Pre n chains):1≤usable_prefix chains ∧ usable_prefix chains≤n:=
  candidate_bounds n chains _ hn hp (usable_characterization n chains hn hp).1

theorem edge_count_target_list (state:List Int) (hne:state≠[])
    (hall:∀i,0≤i ∧ i<Zlength state-1 → Znth i state 0≠0) (hlast:Znth (Zlength state-1) state 0=0):
    ParentEdgeCount state=Zlength state-1:=by
  induction state with
  | nil=>exact False.elim (hne rfl)
  | cons x xs ih=>
    cases xs with
    | nil=>
      change x=0 at hlast
      subst x
      rfl
    | cons y ys=>
      have hx:x≠0:=hall 0 (by rw[Zlength_cons,Zlength_cons];have hn:=Zlength_nonneg ys;omega)
      have htail:∀i,0≤i ∧ i<Zlength (y::ys)-1 → Znth i (y::ys) 0≠0:=by
        intro i hi
        have hh:=hall (i+1) (by rw[Zlength_cons];omega)
        rw[Znth_cons 0 (i+1) x (y::ys) (by omega),show i+1-1=i by omega] at hh
        exact hh
      have hlast':Znth (Zlength (y::ys)-1) (y::ys) 0=0:=by
        rw[Zlength_cons] at hlast
        rw[Znth_cons 0 (Zlength (y::ys)+1-1) x (y::ys) (by rw[Zlength_cons];have hh:=Zlength_nonneg ys;omega)] at hlast
        rw[show Zlength (y::ys)+1-1-1=Zlength (y::ys)-1 by omega] at hlast
        exact hlast
      have hi:=ih (by intro he;cases he) htail hlast'
      rw[ParentEdgeCount,if_neg hx,Zlength_cons,hi]
      omega

theorem target_count (n:Int) (state:List Int) (hn:1≤n) (ht:TargetChain n state):ParentEdgeCount state=n-1:=by
  obtain ⟨hl,hp,he⟩:=ht
  have hne:state≠[]:=by intro he;subst state;change 0=n at hl;omega
  rw[edge_count_target_list state hne ?_ ?_,hl]
  · intro i hi
    have hh:=hp (i+1) (by omega)
    rw[show i+1-1=i by omega] at hh
    omega
  · simpa only[hl] using he

theorem trace_lower_bound (n k kept moves:Int) (p q:List Int) (hn:1≤n) (hkept:1≤kept)
    (hl:Zlength p=n) (he:ParentEdgeCount p=n-k)
    (hp:∀r,1≤r → ConsecutivePrefix r p → r≤kept) (ht:Trace n p moves q) (hq:TargetChain n q):
    (n-k-(kept-1))+(n-kept)≤moves:=by
  obtain ⟨ins,rem,hi,hr,hm,hcount,hprefix⟩:=trace_summary hl ht
  have hc:=target_count n q hn hq
  have hb:=hprefix n (by omega) hq.2.1
  have hh:n-ins≤kept:=by
    by_cases hpos:1≤n-ins
    · exact hp _ hpos hb
    · omega
  omega

theorem member_index (xs:List Int) (x:Int) (hx:x∈xs):∃i:Int,0≤i ∧ i<Zlength xs ∧ Znth i xs 0=x:=by
  obtain ⟨i,hi,hx⟩:=List.mem_iff_getElem.mp hx
  refine ⟨i,by omega,by change (i:Int)<(xs.length:Int);omega,?_⟩
  change xs.getD i 0=x
  rw[List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some]
  exact hx

theorem one_row (n:Int) (chains:List (List Int)) (hn:1≤n) (hp:Pre n chains):
    ∃row,row∈chains ∧ row≠[] ∧ Znth 0 row 0=1:=by
  have h1:1∈chains.flatten:=hp.2.1.mem_iff.mpr ((In_Zrange 1 (n+1) 1).mp (by omega))
  obtain ⟨row,hr,hone⟩:=List.mem_flatten.mp h1
  refine ⟨row,hr,hp.2.2.1.mem hr,?_⟩
  obtain ⟨i,hi,hil,he⟩:=member_index row 1 hone
  by_cases hzero:i=0
  · simpa only[hzero] using he
  · have hs:Znth 0 row 0<Znth i row 0:=hp.2.2.2.mem hr 0 i (by omega) (by omega) hil
    have hmem:Znth 0 row 0∈row:=by
      cases row with
      | nil=>change i<0 at hil;omega
      | cons x xs=>exact List.mem_cons_self
    have hb:=pre_member n chains hp _ (List.mem_flatten.mpr ⟨row,hr,hmem⟩)
    omega

theorem chain_prefix_candidate (n kept:Int) (chains:List (List Int)) (p:List Int) (hn:1≤n)
    (hp:Pre n chains) (hparent:ChainParent n chains p) (hk:1≤kept) (hprefix:ConsecutivePrefix kept p):
    UsablePrefixCandidate chains kept:=by
  obtain ⟨row,hr,hne,hfirst⟩:=one_row n chains hn hp
  obtain ⟨hadj,hroot⟩:=hparent.2.2 row hr
  have hwalk:∀i:Nat,(i:Int)<kept → (i:Int)<Zlength row ∧ Znth i row 0=(i:Int)+1:=by
    intro i
    induction i with
    | zero=>
      intro hi
      refine ⟨?_,?_⟩
      · cases row with
        | nil=>exact False.elim (hne rfl)
        | cons x xs=>rw[Zlength_cons];have hh:=Zlength_nonneg xs;omega
      · exact hfirst
    | succ i ih=>
      intro hi
      obtain ⟨hil,hv⟩:=ih (by omega)
      have hedge:=hprefix ((i:Int)+1) (by omega)
      have hnotlast:(i:Int)<Zlength row-1:=by
        by_contra hh
        have he:(i:Int)=Zlength row-1:=by omega
        rw[←he,hv] at hroot
        omega
      have hnxt:=hadj i (by omega)
      rw[hv] at hnxt
      refine ⟨by omega,?_⟩
      have he:((i+1:Nat):Int)=(i:Int)+1:=by omega
      rw[he]
      omega
  right
  refine ⟨row,hr,⟨hk,?_⟩,?_⟩
  · have hh:=hwalk (kept-1).toNat (by omega)
    omega
  · intro i hi
    have hh:=hwalk i.toNat (by omega)
    simpa only[Int.toNat_of_nonneg hi.1] using hh.2

def RowPairs : List Int → List (Int×Int)
  | []=>[]
  | x::xs=>(x,xs.headD 0)::RowPairs xs

def InputPairs (chains:List (List Int)):List (Int×Int):=(chains.map RowPairs).flatten

def ParentLookup (x:Int):List (Int×Int) → Int
  | []=>0
  | (a,b)::xs=>if x=a then b else ParentLookup x xs

def CanonicalParent (n:Int) (chains:List (List Int)):List Int:=
  List.ofFn (fun i:Fin n.toNat=>ParentLookup ((i.val:Int)+1) (InputPairs chains))

theorem row_keys (row:List Int):(RowPairs row).map Prod.fst=row:=by
  induction row with
  | nil=>rfl
  | cons x xs ih=>simp only[RowPairs,List.map_cons,ih]

theorem input_keys (chains:List (List Int)):(InputPairs chains).map Prod.fst=chains.flatten:=by
  induction chains with
  | nil=>rfl
  | cons x xs ih=>
    change (RowPairs x++InputPairs xs).map Prod.fst=(x::xs).flatten
    rw[List.map_append,row_keys,ih,List.flatten_cons]

theorem input_keys_nodup (n:Int) (chains:List (List Int)) (hp:Pre n chains):
    ((InputPairs chains).map Prod.fst).Nodup:=by
  rw[input_keys]
  exact hp.2.1.nodup_iff.mpr (NoDup_Zrange 1 (n+1))

theorem lookup_present (pairs:List (Int×Int)) (x y:Int) (hn:(pairs.map Prod.fst).Nodup)
    (hm:(x,y)∈pairs):ParentLookup x pairs=y:=by
  induction pairs with
  | nil=>exact False.elim (List.not_mem_nil hm)
  | cons p ps ih=>
    obtain ⟨ha,hnd⟩:=List.nodup_cons.mp hn
    rcases List.mem_cons.mp hm with he|hm
    · subst p
      simp only[ParentLookup,if_true]
    · have hne:x≠p.1:=by
        intro he
        apply ha
        have hx:x∈ps.map Prod.fst:=List.mem_map.mpr ⟨(x,y),hm,rfl⟩
        simpa only[he] using hx
      simp only[ParentLookup,if_neg hne,ih hnd hm]

theorem lookup_source (pairs:List (Int×Int)) (x:Int):ParentLookup x pairs=0 ∨ (x,ParentLookup x pairs)∈pairs:=by
  induction pairs with
  | nil=>exact Or.inl rfl
  | cons p ps ih=>
    by_cases he:x=p.1
    · rw[ParentLookup,if_pos he]
      right
      have hh:(x,p.2)=p:=Prod.ext he rfl
      exact List.mem_cons.mpr (Or.inl hh)
    · rw[ParentLookup,if_neg he]
      rcases ih with hh|hh
      · exact Or.inl hh
      · exact Or.inr (List.mem_cons.mpr (Or.inr hh))

theorem row_pair_increasing (row:List Int) (hm:mono_inc row) (x y:Int) (hp:(x,y)∈RowPairs row):
    y=0 ∨ (x<y ∧ y∈row):=by
  induction row with
  | nil=>exact False.elim (List.not_mem_nil hp)
  | cons a xs ih=>
    obtain ⟨hfirst,htail⟩:=(mono_inc_cons a xs).mp hm
    rcases List.mem_cons.mp hp with he|hp
    · cases xs with
      | nil=>have hh:=congrArg Prod.snd he;exact Or.inl hh
      | cons b bs=>
        have hx:x=a:=congrArg Prod.fst he
        have hy:y=b:=congrArg Prod.snd he
        subst x;subst y
        exact Or.inr ⟨hfirst.mem List.mem_cons_self,List.mem_cons.mpr (Or.inr List.mem_cons_self)⟩
    · rcases ih htail hp with h0|⟨hlt,hm⟩
      · exact Or.inl h0
      · exact Or.inr ⟨hlt,List.mem_cons.mpr (Or.inr hm)⟩

theorem input_pair_increasing (n:Int) (chains:List (List Int)) (hp:Pre n chains) (x y:Int) (hm:(x,y)∈InputPairs chains):
    y=0 ∨ (x<y ∧ 1≤y ∧ y≤n):=by
  obtain ⟨pairs,hpairs,hm⟩:=List.mem_flatten.mp hm
  obtain ⟨row,hr,rfl⟩:=List.mem_map.mp hpairs
  rcases row_pair_increasing row (hp.2.2.2.mem hr) x y hm with h0|⟨hlt,hy⟩
  · exact Or.inl h0
  · exact Or.inr ⟨hlt,pre_member n chains hp y (List.mem_flatten.mpr ⟨row,hr,hy⟩)⟩

theorem row_pair_nth_nat (row:List Int) (i:Nat) (hi:i<row.length):
    (RowPairs row).getD i (0,0)=(row.getD i 0,row.getD (i+1) 0):=by
  induction row generalizing i with
  | nil=>simp only[List.length_nil] at hi;omega
  | cons x xs ih=>
    cases i with
    | zero=>cases xs <;> rfl
    | succ i=>
      have hh:i<xs.length:=by simpa only[List.length_cons,Nat.succ_lt_succ_iff] using hi
      simpa only[RowPairs,List.getD_cons_succ] using ih i hh

theorem row_pair_mem (row:List Int) (i:Int) (hi:0≤i ∧ i<Zlength row):
    (Znth i row 0,Znth (i+1) row 0)∈RowPairs row:=by
  have hh:=row_pair_nth_nat row i.toNat (by change 0≤i ∧ i<(row.length:Int) at hi;omega)
  have hnext:(i+1).toNat=i.toNat+1:=by omega
  have hl:Zlength (RowPairs row)=Zlength row:=by
    have he:=congrArg List.length (row_keys row)
    simp only[List.length_map] at he
    exact congrArg Int.ofNat he
  have hm:=Znth_In_Zlength (RowPairs row) (0,0) i (by omega)
  change (RowPairs row).getD i.toNat (0,0)∈RowPairs row at hm
  rw[hh] at hm
  simpa only[Znth,hnext] using hm

theorem lookup_row (n:Int) (chains:List (List Int)) (hp:Pre n chains) (row:List Int) (hr:row∈chains)
    (i:Int) (hi:0≤i ∧ i<Zlength row):ParentLookup (Znth i row 0) (InputPairs chains)=Znth (i+1) row 0:=by
  apply lookup_present _ _ _ (input_keys_nodup n chains hp)
  exact List.mem_flatten.mpr ⟨RowPairs row,List.mem_map.mpr ⟨row,hr,rfl⟩,row_pair_mem row i hi⟩

theorem canonical_length (n:Int) (chains:List (List Int)) (hn:0≤n):Zlength (CanonicalParent n chains)=n:=by
  change ((List.ofFn _).length:Int)=n
  rw[List.length_ofFn]
  omega

theorem canonical_read (n:Int) (chains:List (List Int)) (x:Int) (hx:1≤x ∧ x≤n):
    Znth (x-1) (CanonicalParent n chains) 0=ParentLookup x (InputPairs chains):=by
  unfold Znth CanonicalParent
  rw[List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by rw[List.length_ofFn];omega)]
  simp only[Option.getD_some,List.getElem_ofFn]
  congr 1
  omega

theorem canonical_increasing (n:Int) (chains:List (List Int)) (hp:Pre n chains) (x:Int) (hx:1≤x ∧ x≤n):
    Znth (x-1) (CanonicalParent n chains) 0=0 ∨
    (x<Znth (x-1) (CanonicalParent n chains) 0 ∧ Znth (x-1) (CanonicalParent n chains) 0≤n):=by
  rw[canonical_read n chains x hx]
  rcases lookup_source (InputPairs chains) x with h0|hm
  · exact Or.inl h0
  · rcases input_pair_increasing n chains hp x _ hm with h0|⟨hlt,hy,hn⟩
    · exact Or.inl h0
    · exact Or.inr ⟨hlt,hn⟩

theorem canonical_parent (n:Int) (chains:List (List Int)) (hn:1≤n) (hp:Pre n chains):ChainParent n chains (CanonicalParent n chains):=by
  refine ⟨canonical_length n chains (by omega),?_,?_⟩
  · intro x hx
    rcases canonical_increasing n chains hp x hx with h0|⟨hlt,hy⟩
    · exact Or.inl h0
    · exact Or.inr ⟨by omega,hy⟩
  · intro row hr
    have hne:=hp.2.2.1.mem hr
    have hlen:1≤Zlength row:=by
      cases row with
      | nil=>exact False.elim (hne rfl)
      | cons x xs=>rw[Zlength_cons];have hh:=Zlength_nonneg xs;omega
    have hx (i:Int) (hi:0≤i ∧ i<Zlength row):1≤Znth i row 0 ∧ Znth i row 0≤n:=
      pre_member n chains hp _ (List.mem_flatten.mpr ⟨row,hr,Znth_In_Zlength row 0 i hi⟩)
    constructor
    · intro i hi
      rw[canonical_read n chains _ (hx i (by omega)),lookup_row n chains hp row hr i (by omega)]
    · rw[canonical_read n chains _ (hx (Zlength row-1) (by omega)),lookup_row n chains hp row hr (Zlength row-1) (by omega)]
      rw[show Zlength row-1+1=Zlength row by omega]
      unfold Znth
      rw[List.getD_eq_getElem?_getD,List.getElem?_eq_none (by exact Nat.le_refl row.length)]
      rfl

theorem nth_map {A B:Type} (f:A → B) (xs:List A) (i:Int) (d:A) (d':B) (hi:0≤i ∧ i<Zlength xs):
    Znth i (xs.map f) d'=f (Znth i xs d):=ListLib.Znth_map f xs i d d' hi

theorem map_length {A B:Type} (f:A → B) (xs:List A):Zlength (xs.map f)=Zlength xs:=by
  change ((xs.map f).length:Int)=(xs.length:Int)
  rw[List.length_map]

theorem range_aux_nth (lo:Int) (k:Nat) (i:Int) (hi:0≤i ∧ i<(k:Int)):Znth i (Zrange_aux lo k) 0=lo+i:=by
  induction k generalizing lo i with
  | zero=>omega
  | succ k ih=>
    rw[Zrange_aux]
    by_cases hz:i=0
    · subst i;change lo=lo+0;omega
    · rw[Znth_cons 0 i lo (Zrange_aux (lo+1) k) (by omega),ih (lo+1) (i-1) (by omega)]
      omega

theorem range_nth (lo hi i:Int) (hb:0≤i ∧ i<hi-lo):Znth i (Zrange lo hi) 0=lo+i:=by
  exact range_aux_nth lo (hi-lo).toNat i (by omega)

theorem list_ext_iff (xs ys:List Int) (d:Int):xs=ys ↔ (Zlength xs=Zlength ys ∧ ∀i,0≤i ∧ i<Zlength xs → Znth i xs d=Znth i ys d):=ListLib.list_eq_ext xs ys d

theorem range_parent_identity (n:Int) (p:List Int) (hn:0≤n) (hl:Zlength p=n):
    (Zrange 1 (n+1)).map (fun x=>Znth (x-1) p 0)=p:=by
  apply (list_ext_iff _ _ 0).mpr
  have hlen:Zlength (Zrange 1 (n+1))=n:=by rw[range_length 1 (n+1) (by omega)];omega
  refine ⟨by rw[map_length,hlen,hl],?_⟩
  intro i hi
  rw[map_length,hlen] at hi
  rw[nth_map _ _ i 0 0 (by omega),range_nth 1 (n+1) i (by omega),show 1+i-1=i by omega]

theorem edge_count_app (xs ys:List Int):ParentEdgeCount (xs++ys)=ParentEdgeCount xs+ParentEdgeCount ys:=by
  induction xs with
  | nil=>simp only[List.nil_append,ParentEdgeCount,Int.zero_add]
  | cons x xs ih=>rw[List.cons_append,ParentEdgeCount,ParentEdgeCount,ih];omega

theorem edge_count_perm {xs ys:List Int} (h:xs.Perm ys):ParentEdgeCount xs=ParentEdgeCount ys:=by
  induction h with
  | nil=>rfl
  | cons x hp ih=>simp only[ParentEdgeCount,ih]
  | swap x y xs=>simp only[ParentEdgeCount];omega
  | trans h1 h2 ih1 ih2=>exact ih1.trans ih2

theorem parent_row_count (n:Int) (chains:List (List Int)) (p row:List Int) (hp:Pre n chains)
    (hparent:ChainParent n chains p) (hr:row∈chains):
    ParentEdgeCount (row.map (fun x=>Znth (x-1) p 0))=Zlength row-1:=by
  have hne:=hp.2.2.1.mem hr
  have hlen:1≤Zlength row:=by
    cases row with
    | nil=>exact False.elim (hne rfl)
    | cons x xs=>rw[Zlength_cons];have hh:=Zlength_nonneg xs;omega
  obtain ⟨hadj,hroot⟩:=hparent.2.2 row hr
  have hm:=map_length (fun x=>Znth (x-1) p 0) row
  rw[edge_count_target_list _ ?_ ?_ ?_,hm]
  · intro he
    rw[he] at hm
    change 0=Zlength row at hm
    omega
  · intro i hi
    rw[hm] at hi
    rw[nth_map _ _ i 0 0 (by omega),hadj i hi]
    have hv:=pre_member n chains hp _ (List.mem_flatten.mpr ⟨row,hr,Znth_In_Zlength row 0 (i+1) (by omega)⟩)
    omega
  · rw[hm,nth_map _ _ (Zlength row-1) 0 0 (by omega)]
    exact hroot

theorem mapped_rows_count (chains:List (List Int)) (f:Int → Int)
    (hc:∀row,row∈chains → ParentEdgeCount (row.map f)=Zlength row-1):
    ParentEdgeCount (chains.flatten.map f)=Zlength chains.flatten-Zlength chains:=by
  induction chains with
  | nil=>rfl
  | cons row rows ih=>
    rw[List.flatten_cons,List.map_append,edge_count_app,hc row List.mem_cons_self,ih (by intro x hx;exact hc x (List.mem_cons.mpr (Or.inr hx))),Zlength_app,Zlength_cons]
    omega

theorem parent_edges (n:Int) (chains:List (List Int)) (p:List Int) (hn:1≤n) (hp:Pre n chains)
    (hparent:ChainParent n chains p):ParentEdgeCount p=n-Zlength chains:=by
  have hperm:=hp.2.1.map (fun x=>Znth (x-1) p 0)
  rw[range_parent_identity n p (by omega) hparent.1] at hperm
  rw[←edge_count_perm hperm,mapped_rows_count chains (fun x=>Znth (x-1) p 0) (by intro row hr;exact parent_row_count n chains p row hp hparent hr),pre_total n chains hn hp]

def Table (n:Int) (f:Int → Int):List Int:=List.ofFn (fun i:Fin n.toNat=>f ((i.val:Int)+1))
def Cleared (n:Int) (p:List Int) (t:Int):List Int:=Table n (fun x=>if x<t then Znth (x-1) p 0 else 0)
def PrefixParent (n kept:Int):List Int:=Table n (fun x=>if x<kept then x+1 else 0)

theorem table_length (n:Int) (f:Int → Int) (hn:0≤n):Zlength (Table n f)=n:=by
  change ((List.ofFn _).length:Int)=n
  rw[List.length_ofFn]
  omega

theorem table_read (n:Int) (f:Int → Int) (x:Int) (hx:1≤x ∧ x≤n):Znth (x-1) (Table n f) 0=f x:=by
  unfold Znth Table
  rw[List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by rw[List.length_ofFn];omega)]
  simp only[Option.getD_some,List.getElem_ofFn]
  congr 1
  omega

theorem state_ext (n:Int) (p q:List Int) (hp:Zlength p=n) (hq:Zlength q=n)
    (he:∀x,1≤x ∧ x≤n → Znth (x-1) p 0=Znth (x-1) q 0):p=q:=by
  apply (list_ext_iff _ _ 0).mpr
  refine ⟨hp.trans hq.symm,?_⟩
  intro i hi
  simpa only[Int.add_sub_cancel] using he (i+1) (by omega)

theorem cleared_read (n:Int) (p:List Int) (t x:Int) (hx:1≤x ∧ x≤n):
    Znth (x-1) (Cleared n p t) 0=if x<t then Znth (x-1) p 0 else 0:=table_read _ _ _ hx

theorem prefix_read (n kept x:Int) (hx:1≤x ∧ x≤n):
    Znth (x-1) (PrefixParent n kept) 0=if x<kept then x+1 else 0:=table_read _ _ _ hx

theorem cleared_initial (n:Int) (p:List Int) (hn:0≤n) (hl:Zlength p=n):Cleared n p (n+1)=p:=by
  apply state_ext n (Cleared n p (n+1)) p (table_length _ _ hn) hl
  intro x hx
  rw[cleared_read n p (n+1) x hx,if_pos (by omega)]

theorem cleared_prefix (n kept:Int) (p:List Int) (hn:0≤n) (hp:ConsecutivePrefix kept p):Cleared n p kept=PrefixParent n kept:=by
  apply state_ext n (Cleared n p kept) (PrefixParent n kept) (table_length _ _ hn) (table_length _ _ hn)
  intro x hx
  rw[cleared_read n p kept x hx,prefix_read n kept x hx]
  by_cases he:x<kept
  · rw[if_pos he,if_pos he,hp x (by omega)]
  · rw[if_neg he,if_neg he]

theorem cleared_replace (n t:Int) (p:List Int) (ht:1≤t ∧ t≤n):
    Cleared n p t=replace_Znth (t-1) 0 (Cleared n p (t+1)):=by
  have hl:Zlength (Cleared n p (t+1))=n:=table_length _ _ (by omega)
  apply state_ext n (Cleared n p t) (replace_Znth (t-1) 0 (Cleared n p (t+1))) (table_length _ _ (by omega)) (by rw[replace_length,hl])
  intro x hx
  rw[cleared_read n p t x hx]
  by_cases he:x=t
  · subst x
    rw[if_neg (by omega),Znth_replace_Znth_Same 0 _ (t-1) 0 (by omega)]
  · rw[Znth_replace_Znth_Diff 0 _ (t-1) (x-1) 0 (by omega) (by omega) (by omega),cleared_read n p (t+1) x hx]
    by_cases hh:x<t
    · rw[if_pos hh,if_pos (by omega)]
    · rw[if_neg hh,if_neg (by omega)]

theorem clearing_step (n t:Int) (p:List Int) (ht:1≤t ∧ t≤n)
    (hinc:∀x,1≤x ∧ x≤n → Znth (x-1) p 0=0 ∨ (x<Znth (x-1) p 0 ∧ Znth (x-1) p 0≤n)):
    Trace n (Cleared n p (t+1)) (ParentEdgeCount (Cleared n p (t+1))-ParentEdgeCount (Cleared n p t)) (Cleared n p t):=by
  have hl:Zlength (Cleared n p (t+1))=n:=table_length _ _ (by omega)
  have htread:Znth (t-1) (Cleared n p (t+1)) 0=Znth (t-1) p 0:=by
    rw[cleared_read n p (t+1) t ht,if_pos (by omega)]
  rcases hinc t ht with hzero|hparent
  · have he:Cleared n p t=Cleared n p (t+1):=by
      rw[cleared_replace n t p ht,←hzero,←htread,replace_Znth_Znth]
    rw[he,Int.sub_self]
    exact Trace.refl _
  · have hs:NestStep n (Cleared n p (t+1)) (Cleared n p t):=by
      refine ⟨t,Znth (t-1) p 0,ht,⟨by omega,hparent.2⟩,by omega,Or.inr ⟨htread,?_,cleared_replace n t p ht⟩⟩
      rw[cleared_read n p (t+1) _ (by omega),if_neg (by omega)]
    have hc:ParentEdgeCount (Cleared n p t)=ParentEdgeCount (Cleared n p (t+1))-1:=by
      rw[cleared_replace n t p ht,edge_count_replace _ (t-1) 0 (by omega),htread,if_neg (by omega),if_pos rfl]
      omega
    rw[hc,show ParentEdgeCount (Cleared n p (t+1))-(ParentEdgeCount (Cleared n p (t+1))-1)=1 by omega]
    exact Trace.step hs (Trace.refl _)

theorem clearing_trace_nat (n kept:Int) (p:List Int) (hk:1≤kept)
    (hinc:∀x,1≤x ∧ x≤n → Znth (x-1) p 0=0 ∨ (x<Znth (x-1) p 0 ∧ Znth (x-1) p 0≤n))
    (r:Nat) (hr:kept+(r:Int)≤n+1):
    Trace n (Cleared n p (kept+r)) (ParentEdgeCount (Cleared n p (kept+r))-ParentEdgeCount (Cleared n p kept)) (Cleared n p kept):=by
  induction r with
  | zero=>simp only[Nat.cast_zero,Int.add_zero,Int.sub_self];exact Trace.refl _
  | succ r ih=>
    have hprev:=ih (by omega)
    have hs:=clearing_step n (kept+r) p (by omega) hinc
    have ht:=trace_trans hs hprev
    have he:kept+((r+1:Nat):Int)=kept+(r:Int)+1:=by omega
    rw[he]
    convert ht using 1 <;> omega

theorem prefix_replace (n kept:Int) (hk:1≤kept ∧ kept<n):
    PrefixParent n (kept+1)=replace_Znth (kept-1) (kept+1) (PrefixParent n kept):=by
  have hl:Zlength (PrefixParent n kept)=n:=table_length _ _ (by omega)
  apply state_ext n (PrefixParent n (kept+1)) (replace_Znth (kept-1) (kept+1) (PrefixParent n kept)) (table_length _ _ (by omega)) (by rw[replace_length,hl])
  intro x hx
  rw[prefix_read n (kept+1) x hx]
  by_cases he:x=kept
  · subst x
    rw[if_pos (by omega),Znth_replace_Znth_Same 0 _ (kept-1) (kept+1) (by omega)]
  · rw[Znth_replace_Znth_Diff 0 _ (kept-1) (x-1) (kept+1) (by omega) (by omega) (by omega),prefix_read n kept x hx]
    by_cases hh:x<kept
    · rw[if_pos hh,if_pos (by omega)]
    · rw[if_neg hh,if_neg (by omega)]

theorem prefix_step (n kept:Int) (hk:1≤kept ∧ kept<n):NestStep n (PrefixParent n kept) (PrefixParent n (kept+1)):=by
  refine ⟨kept,kept+1,⟨hk.1,by omega⟩,⟨by omega,by omega⟩,by omega,Or.inl ⟨?_,?_,?_,prefix_replace n kept hk⟩⟩
  · rw[prefix_read n kept kept (by omega),if_neg (by omega)]
  · rw[prefix_read n kept (kept+1) (by omega),if_neg (by omega)]
  · intro z hz
    rw[prefix_read n kept z hz]
    split <;> omega

theorem prefix_count_step (n kept:Int) (hk:1≤kept ∧ kept<n):ParentEdgeCount (PrefixParent n (kept+1))=ParentEdgeCount (PrefixParent n kept)+1:=by
  have hl:Zlength (PrefixParent n kept)=n:=table_length _ _ (by omega)
  have hzero:Znth (kept-1) (PrefixParent n kept) 0=0:=by rw[prefix_read n kept kept (by omega),if_neg (by omega)]
  rw[prefix_replace n kept hk,edge_count_replace _ (kept-1) (kept+1) (by omega),hzero,if_pos rfl,if_neg (by omega)]
  omega

theorem edge_count_zero (xs:List Int) (hz:∀x,x∈xs → x=0):ParentEdgeCount xs=0:=by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>
    have hx:=hz x List.mem_cons_self
    rw[ParentEdgeCount,hx,if_pos rfl,ih (by intro y hy;exact hz y (List.mem_cons.mpr (Or.inr hy)))]
    omega

theorem prefix_count_base (n:Int) (hn:1≤n):ParentEdgeCount (PrefixParent n 1)=0:=by
  apply edge_count_zero
  intro x hx
  obtain ⟨i,hi,hil,he⟩:=member_index _ x hx
  have hl:Zlength (PrefixParent n 1)=n:=table_length _ _ (by omega)
  have hh:=prefix_read n 1 (i+1) (by omega)
  rw[Int.add_sub_cancel,if_neg (by omega),he] at hh
  exact hh

theorem prefix_count (n kept:Int) (hk:1≤kept ∧ kept≤n):ParentEdgeCount (PrefixParent n kept)=kept-1:=by
  have hnat:∀r:Nat,(r:Int)+1≤n → ParentEdgeCount (PrefixParent n ((r:Int)+1))=r:=by
    intro r
    induction r with
    | zero=>intro hr;exact prefix_count_base n hr
    | succ r ih=>
      intro hr
      have he:((r+1:Nat):Int)+1=((r:Int)+1)+1:=by omega
      rw[he,prefix_count_step n ((r:Int)+1) (by omega),ih (by omega)]
      omega
  have hh:=hnat (kept-1).toNat (by omega)
  simpa only[Int.toNat_of_nonneg (by omega : 0≤kept-1),Int.sub_add_cancel] using hh

theorem nesting_trace_nat (n kept:Int) (hk:1≤kept) (r:Nat) (hr:kept+(r:Int)≤n):
    Trace n (PrefixParent n kept) r (PrefixParent n (kept+r)):=by
  induction r with
  | zero=>simpa only[Nat.cast_zero,Int.add_zero] using Trace.refl (n:=n) (PrefixParent n kept)
  | succ r ih=>
    have hp:=ih (by omega)
    have hs:=Trace.step (prefix_step n (kept+r) (by omega)) (Trace.refl _)
    have ht:=trace_trans hp hs
    convert ht using 1 <;> congr 1 <;> omega

theorem prefix_target (n:Int) (hn:1≤n):TargetChain n (PrefixParent n n):=by
  refine ⟨table_length _ _ (by omega),?_,?_⟩
  · intro x hx
    rw[prefix_read n n x (by omega),if_pos hx.2]
  · rw[prefix_read n n n (by omega),if_neg (by omega)]

theorem trace_history {n steps:Int} {p q:List Int} (ht:Trace n p steps q):
    ∃st:List (List Int),Zlength st=steps+1 ∧ Znth 0 st []=p ∧
      (∀i,0≤i ∧ i<steps → NestStep n (Znth i st []) (Znth (i+1) st [])) ∧ Znth steps st []=q:=by
  induction ht with
  | refl p=>exact ⟨[p],rfl,rfl,by intro i hi;omega,rfl⟩
  | @step p q r k hs ht ih=>
    obtain ⟨st,hl,hfirst,hsteps,hlast⟩:=ih
    have hk:=trace_nonneg ht
    refine ⟨p::st,by rw[Zlength_cons,hl],rfl,?_,?_⟩
    · intro i hi
      by_cases hz:i=0
      · subst i
        change NestStep n p (Znth 0 st [])
        rw[hfirst]
        exact hs
      · rw[Znth_cons [] i p st (by omega),Znth_cons [] (i+1) p st (by omega)]
        have hh:=hsteps (i-1) (by omega)
        simpa only[Int.sub_add_cancel,Int.add_sub_cancel] using hh
    · rw[Znth_cons [] (k+1) p st (by omega),Int.add_sub_cancel]
      exact hlast

theorem indexed_trace (n:Int) (st:List (List Int)) (k:Nat)
    (hs:∀i,0≤i ∧ i<(k:Int) → NestStep n (Znth i st []) (Znth (i+1) st [])):
    Trace n (Znth 0 st []) k (Znth k st []):=by
  induction k with
  | zero=>exact Trace.refl _
  | succ k ih=>
    have hp:=ih (by intro i hi;exact hs i (by omega))
    have hstep:=Trace.step (hs k (by omega)) (Trace.refl _)
    have hh:=trace_trans hp hstep
    simpa only[Nat.cast_add,Nat.cast_one] using hh

theorem reach_trace (n moves:Int) (chains:List (List Int)) (hm:0≤moves) (hr:ReachMatryoshka n moves chains):
    ∃p q,ChainParent n chains p ∧ Trace n p moves q ∧ TargetChain n q:=by
  obtain ⟨p,st,hp,hl,hfirst,hs,htarget⟩:=hr
  refine ⟨p,Znth moves st [],hp,?_,htarget⟩
  have hh:=indexed_trace n st moves.toNat (by intro i hi;exact hs i (by omega))
  simpa only[Int.toNat_of_nonneg hm,hfirst] using hh

theorem trace_reach (n moves:Int) (chains:List (List Int)) (p q:List Int)
    (hp:ChainParent n chains p) (ht:Trace n p moves q) (hq:TargetChain n q):ReachMatryoshka n moves chains:=by
  obtain ⟨st,hl,hfirst,hs,hlast⟩:=trace_history ht
  exact ⟨p,st,hp,hl,hfirst,hs,by rw[hlast];exact hq⟩

theorem candidate_prefix (n kept:Int) (chains:List (List Int)) (p:List Int)
    (hp:ChainParent n chains p) (hk:UsablePrefixCandidate chains kept):ConsecutivePrefix kept p:=by
  rcases hk with rfl|⟨row,hr,hb,hseq⟩
  · intro x hx;omega
  · intro x hx
    have hh:Znth (Znth (x-1) row 0-1) p 0=Znth ((x-1)+1) row 0:=(hp.2.2 row hr).1 (x-1) (by omega)
    rw[hseq (x-1) (by omega),Int.sub_add_cancel,hseq x (by omega)] at hh
    exact hh

theorem attaining_trace (n:Int) (chains:List (List Int)) (hn:1≤n) (hp:Pre n chains):
    Trace n (CanonicalParent n chains)
      ((n-Zlength chains-(usable_prefix chains-1))+(n-usable_prefix chains)) (PrefixParent n n):=by
  let p:=CanonicalParent n chains
  let kept:=usable_prefix chains
  have hparent:ChainParent n chains p:=canonical_parent n chains hn hp
  have hk:1≤kept ∧ kept≤n:=usable_bounds n chains hn hp
  have hprefix:ConsecutivePrefix kept p:=candidate_prefix n kept chains p hparent (usable_characterization n chains hn hp).1
  have hclear:=clearing_trace_nat n kept p hk.1 (canonical_increasing n chains hp) (n+1-kept).toNat (by omega)
  have hend:kept+((n+1-kept).toNat:Int)=n+1:=by omega
  rw[hend,cleared_initial n p (by omega) hparent.1,cleared_prefix n kept p (by omega) hprefix] at hclear
  have hnest:=nesting_trace_nat n kept hk.1 (n-kept).toNat (by omega)
  have hnestend:kept+((n-kept).toNat:Int)=n:=by omega
  rw[hnestend] at hnest
  have hh:=trace_trans hclear hnest
  rw[parent_edges n chains p hn hp hparent,prefix_count n kept hk] at hh
  simpa only[Int.toNat_of_nonneg (by omega : 0≤n-kept)] using hh

theorem optimal (n:Int) (chains:List (List Int)) (hn:1≤n) (hp:Pre n chains):
    Spec n chains ((n-Zlength chains-(usable_prefix chains-1))+(n-usable_prefix chains)):=by
  have ht:=attaining_trace n chains hn hp
  have hnonneg:=trace_nonneg ht
  refine ⟨_,⟨⟨hnonneg,trace_reach n _ chains _ _ (canonical_parent n chains hn hp) ht (prefix_target n hn)⟩,?_⟩,rfl⟩
  intro moves hm
  obtain ⟨p,q,hparent,htrace,htarget⟩:=reach_trace n moves chains hm.1 hm.2
  apply trace_lower_bound n (Zlength chains) (usable_prefix chains) moves p q hn (usable_bounds n chains hn hp).1 hparent.1 (parent_edges n chains p hn hp hparent) _ htrace htarget
  intro kept hk hprefix
  exact (usable_characterization n chains hn hp).2 kept (chain_prefix_candidate n kept chains p hn hp hparent hk hprefix)

theorem nonempty_row_count (rows:List (List Int)) (hn:Forall (·≠[]) rows):Zlength rows≤Zlength rows.flatten:=by
  induction rows with
  | nil=>rfl
  | cons row rows ih=>
    cases hn with
    | cons hrow hrows=>
      have hi:=ih hrows
      have hr:1≤Zlength row:=by cases row with
        | nil=>exact False.elim (hrow rfl)
        | cons x xs=>rw[Zlength_cons];have hh:=Zlength_nonneg xs;omega
      rw[Zlength_cons,List.flatten_cons,Zlength_app]
      omega

theorem collection_bounds (n:Int) (chains:List (List Int)) (hn:1≤n) (hp:Pre n chains):1≤Zlength chains ∧ Zlength chains≤n:=by
  have hl:=pre_total n chains hn hp
  have hc:=nonempty_row_count chains hp.2.2.1
  constructor
  · cases chains with
    | nil=>change 0=n at hl;omega
    | cons row rows=>rw[Zlength_cons];have hh:=Zlength_nonneg rows;omega
  · omega

theorem costs_formula (rows:List (List Int)):AUXLib.sum (rows.map (fun row=>Zlength row-1))=Zlength rows.flatten-Zlength rows:=by
  induction rows with
  | nil=>rfl
  | cons row rows ih=>
    change (Zlength row-1)+AUXLib.sum (rows.map (fun row=>Zlength row-1))=Zlength (row::rows).flatten-Zlength (row::rows)
    rw[ih,List.flatten_cons,Zlength_app,Zlength_cons]
    omega

theorem prefix_cost_take (chains:List (List Int)) (i:Int):PrefixExtractionCost chains i=AUXLib.sum ((chains.take i.toNat).map (fun row=>Zlength row-1)):=by
  change AUXLib.sum (((chains.map Zlength).take i.toNat).map (fun x=>x-1))=_
  rw[←List.map_take,List.map_map]
  rfl

theorem costs_take_bounds (rows:List (List Int)) (hn:Forall (·≠[]) rows) (k:Nat):
    0≤AUXLib.sum ((rows.take k).map (fun row=>Zlength row-1)) ∧
    AUXLib.sum ((rows.take k).map (fun row=>Zlength row-1))≤AUXLib.sum (rows.map (fun row=>Zlength row-1)):=by
  induction rows generalizing k with
  | nil=>simp only[List.take_nil,List.map_nil,AUXLib.sum,List.foldr_nil];omega
  | cons row rows ih=>
    cases hn with
    | cons hrow hrows=>
      have hr:1≤Zlength row:=by cases row with
        | nil=>exact False.elim (hrow rfl)
        | cons x xs=>rw[Zlength_cons];have hh:=Zlength_nonneg xs;omega
      cases k with
      | zero=>
        have hh:=ih hrows 0
        change 0≤0 ∧ 0≤(Zlength row-1)+AUXLib.sum (rows.map (fun row=>Zlength row-1))
        have hz:0≤AUXLib.sum (rows.map (fun row=>Zlength row-1)):=by
          have hc:=nonempty_row_count rows hrows
          rw[costs_formula];omega
        omega
      | succ k=>
        have hh:=ih hrows k
        change 0≤(Zlength row-1)+AUXLib.sum ((rows.take k).map (fun row=>Zlength row-1)) ∧
          (Zlength row-1)+AUXLib.sum ((rows.take k).map (fun row=>Zlength row-1))≤(Zlength row-1)+AUXLib.sum (rows.map (fun row=>Zlength row-1))
        omega

theorem prefix_cost_bounds (n:Int) (chains:List (List Int)) (i:Int) (hn:1≤n) (hp:Pre n chains):
    0≤PrefixExtractionCost chains i ∧ PrefixExtractionCost chains i≤n:=by
  rw[prefix_cost_take]
  have hh:=costs_take_bounds chains hp.2.2.1 i.toNat
  rw[costs_formula chains,pre_total n chains hn hp] at hh
  have hc:=Zlength_nonneg chains
  omega

theorem prefix_cost_full (n:Int) (chains:List (List Int)) (hn:1≤n) (hp:Pre n chains):
    PrefixExtractionCost chains (Zlength chains)=n-Zlength chains:=by
  rw[prefix_cost_take]
  have ht:chains.take (Zlength chains).toNat=chains:=by exact List.take_length
  rw[ht,costs_formula,pre_total n chains hn hp]

theorem prefix_cost_step (chains:List (List Int)) (i:Int) (hi:0≤i ∧ i<Zlength chains):
    PrefixExtractionCost chains (i+1)=PrefixExtractionCost chains i+Znth i (ChainLengths chains) 0-1:=by
  have hl:Zlength (ChainLengths chains)=Zlength chains:=map_length Zlength chains
  have hnat:i.toNat<(ChainLengths chains).length:=by change 0≤i ∧ i<(chains.length:Int) at hi;change i.toNat<(chains.map Zlength).length;rw[List.length_map];omega
  change AUXLib.sum (((ChainLengths chains).take (i+1).toNat).map (fun x=>x-1))=AUXLib.sum (((ChainLengths chains).take i.toNat).map (fun x=>x-1))+Znth i (ChainLengths chains) 0-1
  rw[show (i+1).toNat=i.toNat+1 by omega,List.take_succ_eq_append_getElem hnat,List.map_append,AUXLib.sum_app]
  have hz:Znth i (ChainLengths chains) 0=(ChainLengths chains)[i.toNat]:=by
    unfold Znth
    rw[List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hnat,Option.getD_some]
  rw[hz]
  simp only[List.map_cons,List.map_nil,AUXLib.sum,List.foldr_cons,List.foldr_nil]
  omega

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P042_555A_case_of_matryoshkas_lib
