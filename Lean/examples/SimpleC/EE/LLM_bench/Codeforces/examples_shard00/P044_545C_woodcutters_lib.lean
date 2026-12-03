import SimpleC.SL.LeanPrinterPrelude
import AUXLib.MonotonicList
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P044_545C_woodcutters_lib
open AUXLib

def Choice (c:Int) : Prop := c= -1 ∨ c=0 ∨ c=1
def TreeOccupation (tree:Int×Int) (choice left right:Int) : Prop :=
  (choice= -1 ∧ left=tree.1-tree.2 ∧ right=tree.1) ∨
  (choice=0 ∧ left=tree.1 ∧ right=tree.1) ∨
  (choice=1 ∧ left=tree.1 ∧ right=tree.1+tree.2)
def ValidFelling (trees:List (Int×Int)) (choices:List Int) : Prop :=
  Zlength choices=Zlength trees ∧ Forall Choice choices ∧
  ∀i,0≤i ∧ i<Zlength trees-1→ ∃li ri lj rj,
    TreeOccupation (Znth i trees (0,0)) (Znth i choices 0) li ri ∧
    TreeOccupation (Znth (i+1) trees (0,0)) (Znth (i+1) choices 0) lj rj ∧ ri<lj

def Pre (trees:List (Int×Int)) : Prop :=
  (1≤Zlength trees ∧ Zlength trees≤100000) ∧ Forall (fun p=> (1≤p.1 ∧ p.1≤1000000000) ∧ (1≤p.2 ∧ p.2≤1000000000)) trees ∧ mono_inc (trees.map Prod.fst)
def FellingCount (choices:List Int) : Int := Zlength (choices.filter (fun c=>c != 0))
def Spec (trees:List (Int×Int)) (out:Int) : Prop :=
  (∃choices,ValidFelling trees choices ∧ FellingCount choices=out) ∧ ∀choices,ValidFelling trees choices→ FellingCount choices≤out

def PrefixFellingAdmissible (trees:List (Int×Int)) (processed:Int) (choices:List Int) (endpoint:Int) : Prop :=
  (1≤processed ∧ processed<Zlength trees) ∧ ValidFelling (sublist 0 processed trees) choices ∧
  (∃left,TreeOccupation (Znth (processed-1) trees (0,0)) (Znth (processed-1) choices 0) left endpoint) ∧
  endpoint<(Znth processed trees (0,0)).1

def PrefixFellingState (trees:List (Int×Int)) (processed occupied answer:Int) : Prop :=
  ∃choices,PrefixFellingAdmissible trees processed choices occupied ∧ answer=1+FellingCount choices ∧
    ∀competitor competitor_endpoint,PrefixFellingAdmissible trees processed competitor competitor_endpoint→
      FellingCount competitor≤FellingCount choices ∧ (FellingCount competitor=FellingCount choices→ occupied≤competitor_endpoint)

def LeftEnd (tree:Int×Int) (c:Int) : Int := if c= -1 then tree.1-tree.2 else tree.1
def RightEnd (tree:Int×Int) (c:Int) : Int := if c=1 then tree.1+tree.2 else tree.1

theorem occupation_fields (t:Int×Int) (c l r:Int) (h:TreeOccupation t c l r) : Choice c ∧ l=LeftEnd t c ∧ r=RightEnd t c := by
  rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> norm_num[Choice,LeftEnd,RightEnd]

theorem occupation_make (t:Int×Int) (c:Int) (h:Choice c) : TreeOccupation t c (LeftEnd t c) (RightEnd t c) := by
  rcases h with rfl|rfl|rfl <;> norm_num[TreeOccupation,LeftEnd,RightEnd]

theorem occupation_bounds (t:Int×Int) (c l r:Int) (hh:0≤t.2) (h:TreeOccupation t c l r) : l≤t.1 ∧ t.1≤r := by
  rcases h with ⟨_,rfl,rfl⟩|⟨_,rfl,rfl⟩|⟨_,rfl,rfl⟩ <;> omega

theorem occupation_unique (t:Int×Int) (c l r l' r':Int) (h:TreeOccupation t c l r) (h':TreeOccupation t c l' r') : l=l' ∧ r=r' := by
  have h1:=occupation_fields t c l r h
  have h2:=occupation_fields t c l' r' h'
  exact ⟨h1.2.1.trans h2.2.1.symm,h1.2.2.trans h2.2.2.symm⟩

theorem slice_length {α:Type} (xs:List α) (i:Int) (hi:0≤i ∧ i≤Zlength xs) : Zlength (sublist 0 i xs)=i := by
  have hh:Zlength (sublist 0 i xs)=i-0 := ListLib.Zlength_sublist 0 i xs ⟨by omega,hi.1⟩ hi.2
  omega

theorem slice_read {α:Type} (xs:List α) (d:α) (i j:Int) (hj:0≤j ∧ j<i) : Znth j (sublist 0 i xs) d=Znth j xs d := by
  have hh:=Znth_sublist d 0 j i xs (by omega) (by omega : 0≤j ∧ j<i-0)
  simpa only[Int.add_zero] using hh

theorem append_read {α:Type} (xs ys:List α) (d:α) (i:Int) (hi:0≤i ∧ i<Zlength xs) : Znth i (xs++ys) d=Znth i xs d := ListLib.app_Znth1 d xs ys i hi

theorem append_last {α:Type} (xs:List α) (x d:α) : Znth (Zlength xs) (xs++[x]) d=x := by
  rw[app_Znth2 d xs [x] (Zlength xs) (le_refl _),Int.sub_self,Znth0_cons]

theorem slice_snoc {α:Type} (xs:List α) (d:α) (i:Int) (hi:0≤i ∧ i<Zlength xs) :
    sublist 0 (i+1) xs=sublist 0 i xs++[Znth i xs d] := by
  rw[sublist_split 0 (i+1) i xs (by omega) (by omega),sublist_single d i xs hi]

theorem snoc_decompose {α:Type} (xs:List α) (d:α) (i:Int) (hi:0≤i) (hlen:Zlength xs=i+1) : xs=sublist 0 i xs++[Znth i xs d] := by
  rw[←slice_snoc xs d i (by omega)]
  exact (sublist_self xs (i+1) hlen.symm).symm

theorem choice_at (trees:List (Int×Int)) (cs:List Int) (hv:ValidFelling trees cs) (i:Int) (hi:0≤i ∧ i<Zlength trees) : Choice (Znth i cs 0) :=
  (Forall_Znth Choice 0 cs).mp hv.2.1 i (by rw[hv.1];exact hi)

theorem valid_fields (trees:List (Int×Int)) (cs:List Int) : ValidFelling trees cs ↔
    Zlength cs=Zlength trees ∧ Forall Choice cs ∧
    ∀i,0≤i ∧ i<Zlength trees-1→ RightEnd (Znth i trees (0,0)) (Znth i cs 0)<LeftEnd (Znth (i+1) trees (0,0)) (Znth (i+1) cs 0) := by
  constructor
  · rintro ⟨hlen,hchoices,hpairs⟩
    refine ⟨hlen,hchoices,?_⟩
    intro i hi
    rcases hpairs i hi with ⟨li,ri,lj,rj,h1,h2,hlt⟩
    rw[(occupation_fields _ _ _ _ h1).2.2,(occupation_fields _ _ _ _ h2).2.1] at hlt
    exact hlt
  · rintro ⟨hlen,hchoices,hpairs⟩
    refine ⟨hlen,hchoices,?_⟩
    intro i hi
    exact ⟨_,_,_,_,occupation_make _ _ ((Forall_Znth Choice 0 cs).mp hchoices i (by omega)),occupation_make _ _ ((Forall_Znth Choice 0 cs).mp hchoices (i+1) (by omega)),hpairs i hi⟩

theorem pre_bounds (trees:List (Int×Int)) (hp:Pre trees) (i:Int) (hi:0≤i ∧ i<Zlength trees) :
    (1≤(Znth i trees (0,0)).1 ∧ (Znth i trees (0,0)).1≤1000000000) ∧ (1≤(Znth i trees (0,0)).2 ∧ (Znth i trees (0,0)).2≤1000000000) :=
  (Forall_Znth _ (0,0) trees).mp hp.2.1 i hi

theorem pre_order (trees:List (Int×Int)) (hp:Pre trees) (i j:Int) (hi:0≤i) (hij:i<j) (hj:j<Zlength trees) :
    (Znth i trees (0,0)).1<(Znth j trees (0,0)).1 := by
  have hlen:Zlength (trees.map Prod.fst)=Zlength trees := ListLib.Zlength_map _ _
  have hh:=hp.2.2 i j hi hij (by omega)
  have hr1:Znth i (trees.map Prod.fst) 0=(Znth i trees (0,0)).1 := ListLib.Znth_map _ _ i (0,0) 0 (by change 0≤i ∧ i<Zlength trees;omega)
  have hr2:Znth j (trees.map Prod.fst) 0=(Znth j trees (0,0)).1 := ListLib.Znth_map _ _ j (0,0) 0 (by change 0≤j ∧ j<Zlength trees;omega)
  rw[hr1,hr2] at hh
  exact hh

theorem valid_extend (trees:List (Int×Int)) (cs:List Int) (i oldleft oldend c newleft newend:Int)
    (hi:1≤i ∧ i<Zlength trees) (hv:ValidFelling (sublist 0 i trees) cs)
    (hold:TreeOccupation (Znth (i-1) trees (0,0)) (Znth (i-1) cs 0) oldleft oldend)
    (hnew:TreeOccupation (Znth i trees (0,0)) c newleft newend) (hsep:oldend<newleft) :
    ValidFelling (sublist 0 (i+1) trees) (cs++[c]) := by
  have hlen:Zlength cs=i := hv.1.trans (slice_length trees i (by omega))
  have ho:=occupation_fields _ _ _ _ hold
  have hn:=occupation_fields _ _ _ _ hnew
  apply (valid_fields _ _).mpr
  refine ⟨?_,?_,?_⟩
  · rw[Zlength_app,Zlength_cons,Zlength_nil,slice_length trees (i+1) (by omega),hlen];omega
  · apply Forall.iff_forall_mem.mpr
    intro x hx
    rcases List.mem_append.mp hx with hx|hx
    · exact Forall.iff_forall_mem.mp hv.2.1 x hx
    · have he:=List.mem_singleton.mp hx;rw[he];exact hn.1
  · intro j hj
    rw[slice_length trees (i+1) (by omega)] at hj
    rw[slice_read trees (0,0) (i+1) j (by omega),slice_read trees (0,0) (i+1) (j+1) (by omega)]
    by_cases he:j=i-1
    · subst j
      rw[append_read cs [c] 0 (i-1) (by omega),show i-1+1=Zlength cs by omega,append_last,hlen,←ho.2.2,←hn.2.1]
      exact hsep
    · rw[append_read cs [c] 0 j (by omega),append_read cs [c] 0 (j+1) (by omega)]
      have hh:=(valid_fields _ _).mp hv |>.2.2 j (by rw[slice_length trees i (by omega)];omega)
      rw[slice_read trees (0,0) i j (by omega),slice_read trees (0,0) i (j+1) (by omega)] at hh
      exact hh

theorem valid_prefix (trees:List (Int×Int)) (cs:List Int) (i:Int) (hi:0≤i ∧ i≤Zlength trees) (hv:ValidFelling trees cs) :
    ValidFelling (sublist 0 i trees) (sublist 0 i cs) := by
  have hlen:=hv.1
  apply (valid_fields _ _).mpr
  refine ⟨by rw[slice_length trees i hi,slice_length cs i (by omega)],?_,?_⟩
  · apply (Forall_Znth Choice 0 _).mpr
    intro j hj
    rw[slice_length cs i (by omega)] at hj
    rw[slice_read cs 0 i j hj]
    exact choice_at trees cs hv j (by omega)
  · intro j hj
    rw[slice_length trees i hi] at hj
    rw[slice_read trees (0,0) i j (by omega),slice_read cs 0 i j (by omega),slice_read trees (0,0) i (j+1) (by omega),slice_read cs 0 i (j+1) (by omega)]
    exact ((valid_fields _ _).mp hv).2.2 j (by omega)

theorem slice_prefix {α:Type} (xs:List α) (i j:Int) (hi:0≤i ∧ i≤j) : sublist 0 i (sublist 0 j xs)=sublist 0 i xs := by
  simp only[sublist,Int.toNat_zero,List.drop_zero,List.take_take]
  rw[Nat.min_eq_left (by omega : i.toNat≤j.toNat)]

theorem prefix_admissible (trees:List (Int×Int)) (cs:List Int) (i j:Int)
    (hi:1≤i ∧ i<j) (hj:j≤Zlength trees) (hv:ValidFelling (sublist 0 j trees) cs)
    (hh:0≤(Znth i trees (0,0)).2) :
    PrefixFellingAdmissible trees i (sublist 0 i cs) (RightEnd (Znth (i-1) trees (0,0)) (Znth (i-1) cs 0)) := by
  have hlen:Zlength cs=j := hv.1.trans (slice_length trees j (by omega))
  have hv':=valid_prefix (sublist 0 j trees) cs i ⟨by omega,by rw[slice_length trees j (by omega)];omega⟩ hv
  rw[slice_prefix trees i j (by omega)] at hv'
  have hchoice:=choice_at (sublist 0 j trees) cs hv (i-1) (by rw[slice_length trees j (by omega)];omega)
  have hchoice':=choice_at (sublist 0 j trees) cs hv i (by rw[slice_length trees j (by omega)];omega)
  refine ⟨⟨hi.1,by omega⟩,hv',?_,?_⟩
  · rw[slice_read cs 0 i (i-1) (by omega)]
    exact ⟨_,occupation_make _ _ hchoice⟩
  · have hpair:=((valid_fields _ _).mp hv).2.2 (i-1) (by rw[slice_length trees j (by omega)];omega)
    rw[slice_read trees (0,0) j (i-1) (by omega),slice_read trees (0,0) j (i-1+1) (by omega),Int.sub_add_cancel] at hpair
    have hl:=(occupation_bounds _ _ _ _ hh (occupation_make (Znth i trees (0,0)) _ hchoice')).1
    omega

theorem admissible_decompose (trees:List (Int×Int)) (cs:List Int) (i endpoint:Int) (hp:Pre trees)
    (hi:1≤i) (ha:PrefixFellingAdmissible trees (i+1) cs endpoint) :
    ∃prev c oldend newleft,cs=prev++[c] ∧ PrefixFellingAdmissible trees i prev oldend ∧
      TreeOccupation (Znth i trees (0,0)) c newleft endpoint ∧ oldend<newleft := by
  have hlen:Zlength cs=i+1 := ha.2.1.1.trans (slice_length trees (i+1) (by have :=ha.1;omega))
  have hh:0≤(Znth i trees (0,0)).2 := by have :=pre_bounds trees hp i (by have :=ha.1;omega);omega
  have hadm:=prefix_admissible trees cs i (i+1) (by omega) (by have :=ha.1;omega) ha.2.1 hh
  rcases ha.2.2.1 with ⟨newleft,hnew⟩
  rw[Int.add_sub_cancel] at hnew
  refine ⟨sublist 0 i cs,Znth i cs 0,_,newleft,snoc_decompose cs 0 i (by omega) hlen,hadm,hnew,?_⟩
  have hpair:=((valid_fields _ _).mp ha.2.1).2.2 (i-1) (by rw[slice_length trees (i+1) (by have :=ha.1;omega)];omega)
  rw[slice_read trees (0,0) (i+1) (i-1) (by omega),slice_read trees (0,0) (i+1) (i-1+1) (by omega),Int.sub_add_cancel] at hpair
  rw[(occupation_fields _ _ _ _ hnew).2.1]
  exact hpair

theorem admissible_extend (trees:List (Int×Int)) (cs:List Int) (i oldend c newleft newend:Int)
    (ha:PrefixFellingAdmissible trees i cs oldend) (hi:i+1<Zlength trees)
    (hnew:TreeOccupation (Znth i trees (0,0)) c newleft newend) (hsep:oldend<newleft)
    (hnext:newend<(Znth (i+1) trees (0,0)).1) : PrefixFellingAdmissible trees (i+1) (cs++[c]) newend := by
  have hlen:Zlength cs=i := ha.2.1.1.trans (slice_length trees i (by have :=ha.1;omega))
  rcases ha.2.2.1 with ⟨oldleft,hold⟩
  refine ⟨⟨by have :=ha.1;omega,hi⟩,valid_extend trees cs i oldleft oldend c newleft newend ha.1 ha.2.1 hold hnew hsep,?_,hnext⟩
  rw[Int.add_sub_cancel,←hlen,append_last,hlen]
  exact ⟨newleft,hnew⟩

theorem count_snoc (cs:List Int) (c:Int) : FellingCount (cs++[c])=FellingCount cs+(if c=0 then 0 else 1) := by
  unfold FellingCount
  rw[List.filter_append,Zlength_app]
  by_cases hc:c=0
  · subst c
    rfl
  · have hb:(c != 0)=true := by simp only[bne_iff_ne];exact hc
    rw[if_neg hc]
    have hf:([c]:List Int).filter (fun x=>x != 0)=[c] := by
      rw[List.filter_cons,if_pos hb]
      rfl
    rw[hf,Zlength_cons,Zlength_nil,Int.zero_add]

theorem count_bounds (cs:List Int) : 0≤FellingCount cs ∧ FellingCount cs≤Zlength cs := by
  unfold FellingCount
  constructor
  · exact Zlength_nonneg _
  · have hh:=List.length_filter_le (fun c:Int=>c != 0) cs
    change (List.length (cs.filter (fun c=>c != 0)):Int)≤(cs.length:Int)
    omega

theorem count_step_bounds (cs:List Int) (c:Int) : FellingCount cs≤FellingCount (cs++[c]) ∧ FellingCount (cs++[c])≤FellingCount cs+1 := by
  rw[count_snoc]
  split_ifs <;> omega

theorem initial (trees:List (Int×Int)) (hp:Pre trees) (hn:2≤Zlength trees) : PrefixFellingState trees 1 (Znth 0 trees (0,0)).1 2 := by
  have hlen:Zlength (sublist 0 1 trees)=1 := slice_length trees 1 (by omega)
  have hv:ValidFelling (sublist 0 1 trees) [-1] := by
    refine ⟨by rw[hlen];rfl,Forall.cons (Or.inl rfl) Forall.nil,?_⟩
    intro i hi;rw[hlen] at hi;omega
  have ho:TreeOccupation (Znth 0 trees (0,0)) (-1) ((Znth 0 trees (0,0)).1-(Znth 0 trees (0,0)).2) (Znth 0 trees (0,0)).1 := Or.inl ⟨rfl,rfl,rfl⟩
  refine ⟨[-1],⟨⟨by omega,by omega⟩,hv,⟨_,ho⟩,pre_order trees hp 0 1 (by omega) (by omega) (by omega)⟩,by decide,?_⟩
  intro cs endpoint ha
  have hc:Zlength cs=1 := ha.2.1.1.trans hlen
  have hb:=count_bounds cs
  have hh:0≤(Znth 0 trees (0,0)).2 := by have :=pre_bounds trees hp 0 (by omega);omega
  rcases ha.2.2.1 with ⟨l,hl⟩
  exact ⟨by change FellingCount cs≤1;omega,fun _=>(occupation_bounds _ _ _ _ hh hl).2⟩

theorem step_left (trees:List (Int×Int)) (i occupied answer:Int) (hp:Pre trees) (hi:1≤i) (hn:i+1<Zlength trees)
    (hs:PrefixFellingState trees i occupied answer) (hleft:(Znth i trees (0,0)).1-(Znth i trees (0,0)).2>occupied) :
    PrefixFellingState trees (i+1) (Znth i trees (0,0)).1 (answer+1) := by
  rcases hs with ⟨cs,ha,he,hopt⟩
  have hnew:TreeOccupation (Znth i trees (0,0)) (-1) ((Znth i trees (0,0)).1-(Znth i trees (0,0)).2) (Znth i trees (0,0)).1 := Or.inl ⟨rfl,rfl,rfl⟩
  have hc:FellingCount (cs++[-1])=FellingCount cs+1 := by rw[count_snoc];rfl
  refine ⟨cs++[-1],admissible_extend trees cs i occupied (-1) _ _ ha hn hnew hleft (pre_order trees hp i (i+1) (by omega) (by omega) hn),by rw[hc];omega,?_⟩
  intro competitor endpoint hcomp
  obtain ⟨prev,c,oldend,l,rfl,hprev,hocc,hsep⟩:=admissible_decompose trees competitor i endpoint hp hi hcomp
  have hh:=hopt prev oldend hprev
  have hb:=count_step_bounds prev c
  have hhgt:0≤(Znth i trees (0,0)).2 := by have :=pre_bounds trees hp i (by omega);omega
  exact ⟨by rw[hc];omega,fun _=>(occupation_bounds _ _ _ _ hhgt hocc).2⟩

theorem step_right (trees:List (Int×Int)) (i occupied answer:Int) (hp:Pre trees) (hi:1≤i) (hn:i+1<Zlength trees)
    (hs:PrefixFellingState trees i occupied answer) (hleft:(Znth i trees (0,0)).1-(Znth i trees (0,0)).2≤occupied)
    (hright:(Znth i trees (0,0)).1+(Znth i trees (0,0)).2<(Znth (i+1) trees (0,0)).1) :
    PrefixFellingState trees (i+1) ((Znth i trees (0,0)).1+(Znth i trees (0,0)).2) (answer+1) := by
  rcases hs with ⟨cs,ha,he,hopt⟩
  have hnew:TreeOccupation (Znth i trees (0,0)) 1 (Znth i trees (0,0)).1 ((Znth i trees (0,0)).1+(Znth i trees (0,0)).2) := Or.inr (Or.inr ⟨rfl,rfl,rfl⟩)
  have hc:FellingCount (cs++[1])=FellingCount cs+1 := by rw[count_snoc];rfl
  refine ⟨cs++[1],admissible_extend trees cs i occupied 1 _ _ ha hn hnew ha.2.2.2 hright,by rw[hc];omega,?_⟩
  intro competitor endpoint hcomp
  obtain ⟨prev,c,oldend,l,rfl,hprev,hocc,hsep⟩:=admissible_decompose trees competitor i endpoint hp hi hcomp
  have hh:=hopt prev oldend hprev
  have hb:=count_step_bounds prev c
  refine ⟨by rw[hc];omega,?_⟩
  intro heq
  rw[hc,count_snoc] at heq
  rcases hocc with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · norm_num at heq
    have :=hh.2 (by omega);omega
  · norm_num at heq;omega
  · exact le_refl _

theorem step_stand (trees:List (Int×Int)) (i occupied answer:Int) (hp:Pre trees) (hi:1≤i) (hn:i+1<Zlength trees)
    (hs:PrefixFellingState trees i occupied answer) (hleft:(Znth i trees (0,0)).1-(Znth i trees (0,0)).2≤occupied)
    (hright:(Znth (i+1) trees (0,0)).1≤(Znth i trees (0,0)).1+(Znth i trees (0,0)).2) :
    PrefixFellingState trees (i+1) (Znth i trees (0,0)).1 answer := by
  rcases hs with ⟨cs,ha,he,hopt⟩
  have hnew:TreeOccupation (Znth i trees (0,0)) 0 (Znth i trees (0,0)).1 (Znth i trees (0,0)).1 := Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)
  have hc:FellingCount (cs++[0])=FellingCount cs := by rw[count_snoc,if_pos rfl,Int.add_zero]
  refine ⟨cs++[0],admissible_extend trees cs i occupied 0 _ _ ha hn hnew ha.2.2.2 (pre_order trees hp i (i+1) (by omega) (by omega) hn),by rw[hc];exact he,?_⟩
  intro competitor endpoint hcomp
  have hnext:=hcomp.2.2.2
  obtain ⟨prev,c,oldend,l,rfl,hprev,hocc,hsep⟩:=admissible_decompose trees competitor i endpoint hp hi hcomp
  have hh:=hopt prev oldend hprev
  have hb:=count_step_bounds prev c
  have hhgt:0≤(Znth i trees (0,0)).2 := by have :=pre_bounds trees hp i (by omega);omega
  refine ⟨?_,fun _=>(occupation_bounds _ _ _ _ hhgt hocc).2⟩
  rw[hc,count_snoc]
  rcases hocc with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · norm_num
    by_cases heq:FellingCount prev=FellingCount cs
    · have :=hh.2 heq;omega
    · omega
  · norm_num;exact hh.1
  · omega

theorem complete (trees:List (Int×Int)) (occupied answer:Int) (hp:Pre trees) (hn:2≤Zlength trees)
    (hs:PrefixFellingState trees (Zlength trees-1) occupied answer) : Spec trees answer := by
  rcases hs with ⟨cs,ha,he,hopt⟩
  let last:=Znth (Zlength trees-1) trees (0,0)
  have hnew:TreeOccupation last 1 last.1 (last.1+last.2) := Or.inr (Or.inr ⟨rfl,rfl,rfl⟩)
  rcases ha.2.2.1 with ⟨l,hold⟩
  have hv:=valid_extend trees cs (Zlength trees-1) l occupied 1 last.1 (last.1+last.2) (by omega) ha.2.1 hold hnew ha.2.2.2
  rw[Int.sub_add_cancel,sublist_self trees (Zlength trees) rfl] at hv
  have hc:FellingCount (cs++[1])=answer := by rw[count_snoc];norm_num;omega
  refine ⟨⟨cs++[1],hv,hc⟩,?_⟩
  intro competitor hcomp
  have hcomp':ValidFelling (sublist 0 (Zlength trees) trees) competitor := by rw[sublist_self trees (Zlength trees) rfl];exact hcomp
  have hh:0≤last.2 := by have :=pre_bounds trees hp (Zlength trees-1) (by omega);dsimp only[last];omega
  have hprefix:=prefix_admissible trees competitor (Zlength trees-1) (Zlength trees) (by omega) (le_refl _) hcomp' hh
  have hbest:=hopt _ _ hprefix
  have hdec:=snoc_decompose competitor 0 (Zlength trees-1) (by omega) (by have :=hcomp.1;omega)
  have hcb:=count_step_bounds (sublist 0 (Zlength trees-1) competitor) (Znth (Zlength trees-1) competitor 0)
  rw[←hdec] at hcb
  omega

theorem maximal_full (trees:List (Int×Int)) (cs:List Int) (hv:ValidFelling trees cs) (hc:FellingCount cs=Zlength trees) : Spec trees (Zlength trees) := by
  refine ⟨⟨cs,hv,hc⟩,?_⟩
  intro competitor hcomp
  have hh:=count_bounds competitor
  rw[hcomp.1] at hh
  exact hh.2

theorem small_spec (trees:List (Int×Int)) (hp:Pre trees) (hn:Zlength trees≤2) : Spec trees (Zlength trees) := by
  have hpos:=hp.1.1
  rcases (show Zlength trees=1 ∨ Zlength trees=2 by omega) with hlen|hlen
  · apply maximal_full trees [-1]
    · refine ⟨by rw[hlen];rfl,Forall.cons (Or.inl rfl) Forall.nil,?_⟩
      intro i hi;rw[hlen] at hi;omega
    · rw[hlen];rfl
  · apply maximal_full trees [-1,1]
    · apply (valid_fields _ _).mpr
      refine ⟨by rw[hlen];rfl,Forall.cons (Or.inl rfl) (Forall.cons (Or.inr (Or.inr rfl)) Forall.nil),?_⟩
      intro i hi
      have he:i=0 := by rw[hlen] at hi;omega
      subst i
      change RightEnd (Znth 0 trees (0,0)) (-1)<LeftEnd (Znth 1 trees (0,0)) 1
      norm_num only[RightEnd,LeftEnd,show (-1:Int)≠1 by decide,show (1:Int)≠ -1 by decide,if_neg]
      exact pre_order trees hp 0 1 (by omega) (by omega) (by omega)
    · rw[hlen];rfl

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P044_545C_woodcutters_lib
