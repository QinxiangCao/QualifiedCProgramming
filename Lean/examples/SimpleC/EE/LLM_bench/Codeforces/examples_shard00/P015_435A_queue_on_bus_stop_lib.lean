import SimpleC.SL.LeanPrinterPrelude
import AUXLib.MonotonicList
import MaxMinLib.MaxMin
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P015_435A_queue_on_bus_stop_lib
open AUXLib

def ValidBusLoading (groups : List Int) (capacity : Int) (cuts : List Int) : Prop :=
  2≤Zlength cuts ∧ Znth 0 cuts 0=0 ∧ Znth (Zlength cuts-1) cuts 0=Zlength groups ∧ mono_inc cuts ∧
  ∀ k, 0≤k ∧ k<Zlength cuts-1 → (sublist (Znth k cuts 0) (Znth (k+1) cuts 0) groups).foldr Int.add 0≤capacity
def Pre (capacity : Int) (groups : List Int) : Prop :=
  (1≤Zlength groups ∧ Zlength groups≤100) ∧ (1≤capacity ∧ capacity≤100) ∧ Forall (fun size=>1≤size ∧ size≤capacity) groups
def Spec (capacity : Int) (groups : List Int) (out : Int) : Prop :=
  MaxMinLib.min_value_of_subset (fun x y : Int=>x≤y) (ValidBusLoading groups capacity) (fun cuts=>Zlength cuts-1) out
def GreedyBusLoading (groups : List Int) (capacity : Int) (cuts : List Int) : Prop :=
  ValidBusLoading groups capacity cuts ∧ ∀ k, 0≤k ∧ k<Zlength cuts-2 →
    capacity<(sublist (Znth k cuts 0) (Znth (k+1) cuts 0+1) groups).foldr Int.add 0
def GreedyPrefixState (groups : List Int) (capacity buses used : Int) : Prop :=
  (groups=[] ∧ buses=1 ∧ used=0) ∨ ∃ cuts,GreedyBusLoading groups capacity cuts ∧ Zlength cuts=buses+1 ∧
    used=(sublist (Znth (Zlength cuts-2) cuts 0) (Zlength groups) groups).foldr Int.add 0

theorem len_snoc (l : List Int) (x : Int) : Zlength (l++[x])=Zlength l+1 := by
  rw [Zlength_app,Zlength_cons,Zlength_nil];omega
theorem nth_snoc_old (l : List Int) (x i : Int) (hi : 0≤i ∧ i<Zlength l) : Znth i (l++[x]) 0=Znth i l 0 := ListLib.app_Znth1 _ _ _ _ hi
theorem nth_snoc_last (l : List Int) (x : Int) : Znth (Zlength l) (l++[x]) 0=x := by
  rw [ListLib.app_Znth2 _ _ _ _ (by omega)]
  change Znth (Zlength l-Zlength l) [x] 0=x
  rw [Int.sub_self];rfl
theorem sublist_snoc_old (l : List Int) (x lo hi : Int) (hlo : 0≤lo ∧ lo≤hi) (hhi : hi≤Zlength l) : sublist lo hi (l++[x])=sublist lo hi l := ListLib.sublist_split_app_l _ _ _ _ hlo hhi
theorem sublist_same (l : List Int) (i : Int) : sublist i i l=[] := by
  unfold sublist
  exact List.drop_eq_nil_iff.mpr (by simp only [List.length_take];omega)
theorem sublist_snoc_end (l : List Int) (x lo : Int) (hlo : 0≤lo ∧ lo≤Zlength l) :
    sublist lo (Zlength l+1) (l++[x])=sublist lo (Zlength l) l++[x] := by
  rw [sublist_split lo (Zlength l+1) (Zlength l) (l++[x]) hlo (by rw [len_snoc];omega)]
  rw [sublist_snoc_old _ _ _ _ hlo (by rfl),sublist_single 0 _ _ (by rw [len_snoc];have:=Zlength_nonneg l;omega),nth_snoc_last]
theorem sublist_prefix_step (l : List Int) (i : Int) (hi : 0≤i ∧ i<Zlength l) :
    sublist 0 (i+1) l=sublist 0 i l++[Znth i l 0] := by
  rw [sublist_split 0 (i+1) i l (by omega) (by omega),sublist_single 0 i l hi]
theorem sum_app (xs ys : List Int) : (xs++ys).foldr Int.add 0=xs.foldr Int.add 0+ys.foldr Int.add 0 := by
  induction xs with
  | nil => change ys.foldr Int.add 0=0+ys.foldr Int.add 0;omega
  | cons x xs ih => change x+(xs++ys).foldr Int.add 0=x+xs.foldr Int.add 0+ys.foldr Int.add 0;rw [ih];omega
theorem sum_snoc (xs : List Int) (x : Int) : (xs++[x]).foldr Int.add 0=xs.foldr Int.add 0+x := by
  rw [sum_app];change xs.foldr Int.add 0+(x+0)=xs.foldr Int.add 0+x;omega

theorem mono_snoc (cuts : List Int) (last : Int) (hlen : 1≤Zlength cuts) (hm : mono_inc cuts)
    (hl : Znth (Zlength cuts-1) cuts 0<last) : mono_inc (cuts++[last]) := by
  intro a b ha hab hb
  rw [len_snoc] at hb
  by_cases he : b=Zlength cuts
  · subst b
    rw [nth_snoc_last,nth_snoc_old _ _ _ (by omega)]
    by_cases he : a=Zlength cuts-1
    · rw [he];exact hl
    · have := hm a (Zlength cuts-1) ha (by omega) (by omega);omega
  · rw [nth_snoc_old _ _ _ (by omega),nth_snoc_old _ _ _ (by omega)]
    exact hm a b ha hab (by omega)
theorem mono_replace_last (cuts : List Int) (last : Int) (hlen : 2≤Zlength cuts) (hm : mono_inc cuts)
    (hl : Znth (Zlength cuts-1) cuts 0<last) : mono_inc (replace_Znth (Zlength cuts-1) last cuts) := by
  intro a b ha hab hb
  rw [Zlength_replace_Znth] at hb
  rw [Znth_replace_Znth_Diff 0 cuts _ a _ (by omega) (by omega) (by omega)]
  by_cases he : b=Zlength cuts-1
  · subst b
    rw [Znth_replace_Znth_Same _ _ _ _ (by omega)]
    have := hm a (Zlength cuts-1) ha (by omega) (by omega);omega
  · rw [Znth_replace_Znth_Diff _ _ _ b _ (by omega) (by omega) (by omega)]
    exact hm a b ha hab hb

theorem valid_cut_bounds (groups : List Int) (capacity : Int) (cuts : List Int) (k : Int)
    (hv : ValidBusLoading groups capacity cuts) (hk : 0≤k ∧ k<Zlength cuts) :
    (0≤Znth k cuts 0 ∧ Znth k cuts 0≤Zlength groups) ∧ (k<Zlength cuts-1 → Znth k cuts 0<Zlength groups) := by
  obtain ⟨hlen,hfirst,hlast,hm,hcap⟩ := hv
  have hlo : 0≤Znth k cuts 0 := by
    by_cases he : k=0
    · rw [he,hfirst]
    · have := hm 0 k (by omega) (by omega) hk.2;omega
  have hstrict : k<Zlength cuts-1 → Znth k cuts 0<Zlength groups := by
    intro h
    have := hm k (Zlength cuts-1) hk.1 h (by omega);omega
  refine ⟨⟨hlo,?_⟩,hstrict⟩
  by_cases he : k=Zlength cuts-1
  · rw [he,hlast]
  · have := hstrict (by omega);omega

theorem greedy_singleton (capacity x : Int) (hx : 1≤x ∧ x≤capacity) : GreedyPrefixState [x] capacity 1 x := by
  right
  refine ⟨[0,1],⟨⟨by change (2:Int)≤2;omega,rfl,rfl,?_,?_⟩,?_⟩,rfl,?_⟩
  · intro a b ha hab hb
    change b<2 at hb
    have ha0 : a=0 := by omega
    have hb1 : b=1 := by omega
    subst a;subst b;decide
  · intro k hk
    change 0≤k ∧ k<2-1 at hk
    have he : k=0 := by omega
    subst k
    change x+0≤capacity
    omega
  · intro k hk
    change 0≤k ∧ k<2-2 at hk
    omega
  · change x=x+0;omega

theorem greedy_overflow_snoc (groups : List Int) (capacity buses used x : Int)
    (hx : 1≤x ∧ x≤capacity) (hover : capacity<used+x) (hs : GreedyPrefixState groups capacity buses used) :
    GreedyPrefixState (groups++[x]) capacity (buses+1) x := by
  rcases hs with ⟨he,hb,hu⟩|⟨cuts,⟨hv,hbound⟩,hcount,hused⟩
  · omega
  right
  have hbounds := valid_cut_bounds groups capacity cuts
  obtain ⟨hlen,hfirst,hlast,hm,hcap⟩ := hv
  have hv : ValidBusLoading groups capacity cuts := ⟨hlen,hfirst,hlast,hm,hcap⟩
  have hg := Zlength_nonneg groups
  have hlen' := len_snoc cuts (Zlength groups+1)
  refine ⟨cuts++[Zlength groups+1],⟨⟨by omega,?_,?_,?_,?_⟩,?_⟩,by omega,?_⟩
  · rw [nth_snoc_old _ _ _ (by omega)];exact hfirst
  · rw [hlen',show Zlength cuts+1-1=Zlength cuts by omega,nth_snoc_last,len_snoc]
  · apply mono_snoc cuts _ (by omega) hm
    omega
  · intro k hk
    rw [hlen'] at hk
    by_cases he : k=Zlength cuts-1
    · subst k
      rw [nth_snoc_old _ _ _ (by omega),show Zlength cuts-1+1=Zlength cuts by omega,nth_snoc_last,hlast]
      rw [sublist_snoc_end _ _ _ (by omega),sublist_same]
      change x+0≤capacity
      omega
    · have hk' : 0≤k ∧ k<Zlength cuts-1 := by omega
      have hb0 := hbounds k hv (by omega)
      have hb1 := hbounds (k+1) hv (by omega)
      have ho := hm k (k+1) (by omega) (by omega) (by omega)
      rw [nth_snoc_old _ _ _ (by omega),nth_snoc_old _ _ _ (by omega),sublist_snoc_old _ _ _ _ (by omega) (by omega)]
      exact hcap k hk'
  · intro k hk
    rw [hlen'] at hk
    rw [nth_snoc_old _ _ _ (by omega),nth_snoc_old _ _ _ (by omega)]
    have hb0 := hbounds k hv (by omega)
    have hb1 := hbounds (k+1) hv (by omega)
    have ho := hm k (k+1) (by omega) (by omega) (by omega)
    by_cases he : k=Zlength cuts-2
    · subst k
      rw [show Zlength cuts-2+1=Zlength cuts-1 by omega,hlast,sublist_snoc_end _ _ _ (by omega),sum_snoc,←hused]
      exact hover
    · have hbstrict := hb1.2 (by omega)
      rw [sublist_snoc_old _ _ _ _ (by omega) (by omega)]
      exact hbound k (by omega)
  · rw [hlen',show Zlength cuts+1-2=Zlength cuts-1 by omega,nth_snoc_old _ _ _ (by omega),hlast,len_snoc,sublist_snoc_end _ _ _ (by omega),sublist_same]
    change x=x+0;omega

theorem greedy_fit_snoc (groups : List Int) (capacity buses used x : Int)
    (hx : 1≤x ∧ x≤capacity) (hfit : used+x≤capacity) (hs : GreedyPrefixState groups capacity buses used) :
    GreedyPrefixState (groups++[x]) capacity buses (used+x) := by
  rcases hs with ⟨he,hb,hu⟩|⟨cuts,⟨hv,hbound⟩,hcount,hused⟩
  · subst groups;subst buses;subst used
    simpa only [List.nil_append,Int.zero_add] using greedy_singleton capacity x hx
  right
  have hbounds := valid_cut_bounds groups capacity cuts
  obtain ⟨hlen,hfirst,hlast,hm,hcap⟩ := hv
  have hv : ValidBusLoading groups capacity cuts := ⟨hlen,hfirst,hlast,hm,hcap⟩
  have hg := Zlength_nonneg groups
  have hlen' := Zlength_replace_Znth cuts (Zlength cuts-1) (Zlength groups+1)
  have hread : ∀ k,0≤k ∧ k<Zlength cuts-1 → Znth k (replace_Znth (Zlength cuts-1) (Zlength groups+1) cuts) 0=Znth k cuts 0 := by
    intro k hk
    exact Znth_replace_Znth_Diff _ _ _ _ _ (by omega) (by omega) (by omega)
  have hreadlast := Znth_replace_Znth_Same 0 cuts (Zlength cuts-1) (Zlength groups+1) (by omega)
  refine ⟨replace_Znth (Zlength cuts-1) (Zlength groups+1) cuts,⟨⟨by omega,?_,?_,?_,?_⟩,?_⟩,by omega,?_⟩
  · rw [hread 0 (by omega)];exact hfirst
  · rw [hlen',hreadlast,len_snoc]
  · apply mono_replace_last cuts _ hlen hm
    omega
  · intro k hk
    rw [hlen'] at hk
    rw [hread k (by omega)]
    have hb0 := hbounds k hv (by omega)
    by_cases he : k=Zlength cuts-2
    · subst k
      rw [show Zlength cuts-2+1=Zlength cuts-1 by omega,hreadlast,sublist_snoc_end _ _ _ hb0.1,sum_snoc,←hused]
      exact hfit
    · have hb1 := hbounds (k+1) hv (by omega)
      have ho := hm k (k+1) (by omega) (by omega) (by omega)
      rw [hread (k+1) (by omega),sublist_snoc_old _ _ _ _ (by omega) (by omega)]
      exact hcap k hk
  · intro k hk
    rw [hlen'] at hk
    have hb0 := hbounds k hv (by omega)
    have hb1 := hbounds (k+1) hv (by omega)
    have hbstrict := hb1.2 (by omega)
    have ho := hm k (k+1) (by omega) (by omega) (by omega)
    rw [hread k (by omega),hread (k+1) (by omega),sublist_snoc_old _ _ _ _ (by omega) (by omega)]
    exact hbound k hk
  · have hb0 := hbounds (Zlength cuts-2) hv (by omega)
    rw [hlen',hread _ (by omega),len_snoc,sublist_snoc_end _ _ _ hb0.1,sum_snoc,←hused]

theorem greedy_overflow_step (groups : List Int) (capacity buses used i : Int)
    (hi : 0≤i ∧ i<Zlength groups) (hx : 1≤Znth i groups 0 ∧ Znth i groups 0≤capacity)
    (hover : capacity<used+Znth i groups 0) (hs : GreedyPrefixState (sublist 0 i groups) capacity buses used) :
    GreedyPrefixState (sublist 0 (i+1) groups) capacity (buses+1) (Znth i groups 0) := by
  rw [sublist_prefix_step groups i hi]
  exact greedy_overflow_snoc _ _ _ _ _ hx hover hs

theorem greedy_fit_step (groups : List Int) (capacity buses used i : Int)
    (hi : 0≤i ∧ i<Zlength groups) (hx : 1≤Znth i groups 0 ∧ Znth i groups 0≤capacity)
    (hfit : used+Znth i groups 0≤capacity) (hs : GreedyPrefixState (sublist 0 i groups) capacity buses used) :
    GreedyPrefixState (sublist 0 (i+1) groups) capacity buses (used+Znth i groups 0) := by
  rw [sublist_prefix_step groups i hi]
  exact greedy_fit_snoc _ _ _ _ _ hx hfit hs

theorem sum_nonneg (xs : List Int) (h : ∀ k,0≤k ∧ k<Zlength xs → 0≤Znth k xs 0) : 0≤xs.foldr Int.add 0 := by
  have hf := (Forall_Znth (fun x : Int=>0≤x) 0 xs).mpr h
  induction xs with
  | nil => exact Int.le_refl 0
  | cons x xs ih =>
    cases hf with
    | cons hx ht =>
      have ih := ih ((Forall_Znth (fun x : Int=>0≤x) 0 xs).mp ht) ht
      change 0≤x+xs.foldr Int.add 0
      omega

theorem sum_sublist_nonneg (groups : List Int) (lo hi : Int)
    (h : ∀ k,0≤k ∧ k<Zlength groups → 0≤Znth k groups 0) (hl : 0≤lo ∧ lo≤hi) (hh : hi≤Zlength groups) :
    0≤(sublist lo hi groups).foldr Int.add 0 := by
  apply sum_nonneg
  intro k hk
  have hlen : Zlength (sublist lo hi groups)=hi-lo := ListLib.Zlength_sublist _ _ _ hl hh
  rw [Znth_sublist 0 lo k hi groups (by omega) (by omega)]
  exact h _ (by omega)

theorem sum_sublist_inclusion (groups : List Int) (a b c d : Int)
    (h : ∀ k,0≤k ∧ k<Zlength groups → 0≤Znth k groups 0)
    (hl : 0≤a ∧ a≤b) (hm : b≤c ∧ c≤d) (hh : d≤Zlength groups) :
    (sublist b c groups).foldr Int.add 0≤(sublist a d groups).foldr Int.add 0 := by
  rw [sublist_split a d b groups hl (by omega),sublist_split b d c groups (by omega) (by omega),sum_app,sum_app]
  have := sum_sublist_nonneg groups a b h hl (by omega)
  have := sum_sublist_nonneg groups c d h (by omega) hh
  omega

theorem greedy_optimal (groups : List Int) (capacity : Int) (cuts : List Int)
    (hp : ∀ k,0≤k ∧ k<Zlength groups → 1≤Znth k groups 0 ∧ Znth k groups 0≤capacity)
    (hg : GreedyBusLoading groups capacity cuts) : Spec capacity groups (Zlength cuts-1) := by
  obtain ⟨hv,hmax⟩ := hg
  have hcb := valid_cut_bounds groups capacity cuts
  obtain ⟨hclen,hcfirst,hclast,hcm,hccap⟩ := hv
  have hv : ValidBusLoading groups capacity cuts := ⟨hclen,hcfirst,hclast,hcm,hccap⟩
  have hn : ∀ k,0≤k ∧ k<Zlength groups → 0≤Znth k groups 0 := by
    intro k hk
    have := hp k hk;omega
  refine ⟨cuts,⟨hv,?_⟩,rfl⟩
  intro candidate hd
  have hdb := valid_cut_bounds groups capacity candidate
  obtain ⟨hdlen,hdfirst,hdlast,hdm,hdcap⟩ := hd
  have hd : ValidBusLoading groups capacity candidate := ⟨hdlen,hdfirst,hdlast,hdm,hdcap⟩
  have hdom : ∀ n : Nat,(n:Int)<Zlength cuts → (n:Int)<Zlength candidate → Znth n candidate 0≤Znth n cuts 0 := by
    intro n
    induction n with
    | zero => intro h1 h2;change Znth 0 candidate 0≤Znth 0 cuts 0;rw [hdfirst,hcfirst]
    | succ n ih =>
      intro h1 h2
      have ih := ih (by omega) (by omega)
      have h1' : (n:Int)+1<Zlength cuts := by omega
      have h2' : (n:Int)+1<Zlength candidate := by omega
      change Znth ((n:Int)+1) candidate 0≤Znth ((n:Int)+1) cuts 0
      by_cases he : (n:Int)=Zlength cuts-2
      · rw [show (n:Int)+1=Zlength cuts-1 by omega,hclast]
        have hb := hdb ((n:Int)+1) hd (by omega)
        rw [show (n:Int)+1=Zlength cuts-1 by omega] at hb
        exact hb.1.2
      · have hb0 := hcb n hv (by omega)
        have hb1 := hcb ((n:Int)+1) hv (by omega)
        have hd0 := hdb n hd (by omega)
        have hd1 := hdb ((n:Int)+1) hd (by omega)
        have ho := hcm n ((n:Int)+1) (by omega) (by omega) (by omega)
        have hm := hmax n (by omega)
        have hc := hdcap n (by omega)
        by_contra hlt
        have hs := sum_sublist_inclusion groups (Znth n candidate 0) (Znth n cuts 0)
          (Znth ((n:Int)+1) cuts 0+1) (Znth ((n:Int)+1) candidate 0) hn (by omega) (by omega) (by omega)
        omega
  change Zlength cuts-1≤Zlength candidate-1
  by_contra hshort
  have hidx : ((Zlength candidate-1).toNat:Int)=Zlength candidate-1 := by omega
  have hd' := hdom (Zlength candidate-1).toNat (by omega) (by omega)
  rw [hidx,hdlast] at hd'
  have hs := hcm (Zlength candidate-1) (Zlength cuts-1) (by omega) (by omega) (by omega)
  rw [hclast] at hs
  omega

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P015_435A_queue_on_bus_stop_lib
