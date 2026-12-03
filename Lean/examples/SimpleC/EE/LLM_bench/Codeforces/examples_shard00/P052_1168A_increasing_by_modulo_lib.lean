import SimpleC.SL.LeanPrinterPrelude
import AUXLib.MonotonicList
import AUXLib.ListLib.NPerm
import MaxMinLib.Interface
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P052_1168A_increasing_by_modulo_lib
open AUXLib MaxMinLib
noncomputable local instance (P : Prop) : Decidable P := Classical.propDecidable P

def ReachInRounds (m rounds : Int) (a b : List Int) : Prop :=
  Forall2 (fun before after=>∃ inc,(0≤inc ∧ inc≤rounds) ∧ after=Z.modulo (before+inc) m) a b
def Feasible (m : Int) (a : List Int) (rounds : Int) : Prop := ∃ b,ReachInRounds m rounds a b ∧ mono_nondec b
def GreedyPrefixState (m : Int) (a : List Int) (rounds i last : Int) : Prop :=
  (0≤i ∧ i≤Zlength a) ∧ (0≤last ∧ last<m) ∧ ((i=0 ∧ last=0) ∨ (0<i ∧ ∃ b,
    ReachInRounds m rounds (sublist 0 i a) b ∧ mono_nondec b ∧ Zlength b=i ∧ Znth (i-1) b 0=last ∧
    ∀ other,ReachInRounds m rounds (sublist 0 i a) other ∧ mono_nondec other → last≤Znth (i-1) other 0))
def Spec (m : Int) (a : List Int) (out : Int) : Prop :=
  min_value_of_subset (·≤·) (fun candidate:Int×List Int=>ReachInRounds m candidate.1 a candidate.2 ∧ mono_nondec candidate.2) Prod.fst out
def SearchState (m : Int) (a : List Int) (lo hi ans : Int) : Prop :=
  Feasible m a ans ∧ lo≤ans ∧ ∃ out,Spec m a out ∧ ((lo≤out ∧ out≤hi) ∨ out=ans)

theorem reach_length (m rounds : Int) (a b : List Int) (h : ReachInRounds m rounds a b) : Zlength b=Zlength a := by
  exact congrArg Int.ofNat h.length_eq.symm

theorem reach_iff (m rounds : Int) (a b : List Int) : ReachInRounds m rounds a b ↔
    Zlength a=Zlength b ∧ ∀ i,0≤i ∧ i<Zlength a → ∃ inc,(0≤inc ∧ inc≤rounds) ∧ Znth i b 0=Z.modulo (Znth i a 0+inc) m := by
  unfold ReachInRounds
  rw[Forall2_nth_iff Int Int _ a b 0 0]
  constructor
  · rintro ⟨hl,hp⟩
    refine ⟨congrArg Int.ofNat hl,?_⟩
    intro i hi
    exact hp i.toNat (by change 0≤i ∧ i<(a.length:Int) at hi;omega)
  · rintro ⟨hl,hp⟩
    have hlen : a.length=b.length := by change (a.length:Int)=(b.length:Int) at hl;omega
    refine ⟨hlen,?_⟩
    intro i hi
    exact hp i (by change 0≤(i:Int) ∧ (i:Int)<(a.length:Int);omega)

theorem prefix_length (xs : List Int) (i : Int) (hi : 0≤i ∧ i≤Zlength xs) : Zlength (sublist 0 i xs)=i := ListLib.Zlength_sublist0 i xs hi
theorem prefix_nth (xs : List Int) (i j : Int) (hj : 0≤j ∧ j<i) : Znth j (sublist 0 i xs) 0=Znth j xs 0 := ListLib.Znth_sublist0 0 j i xs hj

theorem reach_prefix (m rounds : Int) (a b : List Int) (i : Int) (hi : 0≤i ∧ i≤Zlength a) (h : ReachInRounds m rounds a b) :
    ReachInRounds m rounds (sublist 0 i a) (sublist 0 i b) := by
  have hl:=reach_length m rounds a b h
  apply (reach_iff m rounds _ _).mpr
  rw[prefix_length a i hi,prefix_length b i (by omega)]
  refine ⟨rfl,?_⟩
  intro j hj
  rw[prefix_nth a i j hj,prefix_nth b i j hj]
  exact (reach_iff m rounds a b).mp h |>.2 j (by omega)

theorem mono_prefix (xs : List Int) (i : Int) (hi : 0≤i ∧ i≤Zlength xs) (h : mono_nondec xs) : mono_nondec (sublist 0 i xs) := by
  intro p q hp hpq hq
  rw[prefix_length xs i hi] at hq
  rw[prefix_nth xs i p (by omega),prefix_nth xs i q (by omega)]
  exact h p q hp hpq (by omega)

theorem snoc_nth (xs : List Int) (v : Int) : Znth (Zlength xs) (xs++[v]) 0=v := by
  rw[app_Znth2 0 xs [v] (Zlength xs) (by omega),Int.sub_self]
  rfl

theorem prefix_snoc (xs : List Int) (i : Int) (hi : 0≤i ∧ i<Zlength xs) : sublist 0 (i+1) xs=sublist 0 i xs++[Znth i xs 0] := by
  rw[sublist_split 0 (i+1) i xs (by omega) (by omega),sublist_single 0 i xs hi]

theorem left_nth (xs ys : List Int) (i : Int) (hi : 0≤i ∧ i<Zlength xs) : Znth i (xs++ys) 0=Znth i xs 0 := ListLib.app_Znth1 0 xs ys i hi

theorem mono_snoc (xs : List Int) (v : Int) (h : mono_nondec xs)
    (hv : ∀ i,0≤i ∧ i<Zlength xs → Znth i xs 0≤v) : mono_nondec (xs++[v]) := by
  intro p q hp hpq hq
  have hl : Zlength (xs++[v])=Zlength xs+1 := by rw[Zlength_app];rfl
  rw[hl] at hq
  by_cases hq' : q<Zlength xs
  · rw[left_nth xs [v] p (by omega),left_nth xs [v] q (by omega)]
    exact h p q hp hpq hq'
  · have heq : q=Zlength xs := by omega
    rw[heq,snoc_nth]
    by_cases hp' : p<Zlength xs
    · rw[left_nth xs [v] p (by omega)];exact hv p ⟨hp,hp'⟩
    · have hep : p=Zlength xs := by omega
      rw[hep,snoc_nth]

theorem reach_snoc (m rounds : Int) (a b : List Int) (x y inc : Int) (h : ReachInRounds m rounds a b)
    (hi : 0≤inc ∧ inc≤rounds) (he : y=Z.modulo (x+inc) m) : ReachInRounds m rounds (a++[x]) (b++[y]) :=
  Forall2.append h (.cons ⟨inc,hi,he⟩ .nil)

theorem prefix_zero (m rounds : Int) (a : List Int) (hm : 0<m) : GreedyPrefixState m a rounds 0 0 :=
  ⟨⟨by omega,Zlength_nonneg a⟩,by omega,Or.inl ⟨rfl,rfl⟩⟩

theorem spec_iff (m : Int) (a : List Int) (out : Int) : Spec m a out ↔ Feasible m a out ∧ ∀ r,Feasible m a r → out≤r := by
  constructor
  · rintro ⟨⟨r,b⟩,⟨hr,hmin⟩,he⟩
    change r=out at he
    subst r
    exact ⟨⟨b,hr⟩,fun r ⟨b,hb⟩=>hmin (r,b) hb⟩
  · rintro ⟨⟨b,hb⟩,hmin⟩
    exact ⟨(out,b),⟨hb,fun c hc=>hmin c.1 ⟨c.2,hc⟩⟩,rfl⟩

theorem feasible_monotone (m : Int) (a : List Int) (r1 r2 : Int) (hr : r1≤r2) (h : Feasible m a r1) : Feasible m a r2 := by
  obtain ⟨b,hb,hm⟩:=h
  refine ⟨b,?_,hm⟩
  apply (reach_iff m r2 a b).mpr
  obtain ⟨hl,hp⟩:=(reach_iff m r1 a b).mp hb
  refine ⟨hl,?_⟩
  intro i hi
  obtain ⟨inc,hinc,he⟩:=hp i hi
  exact ⟨inc,by omega,he⟩

theorem feasible_nonnegative (m : Int) (a : List Int) (r : Int) (ha : 0<Zlength a) (h : Feasible m a r) : 0≤r := by
  obtain ⟨b,hb,hm⟩:=h
  obtain ⟨inc,hi,he⟩:=(reach_iff m r a b).mp hb |>.2 0 (by omega)
  omega

theorem feasible_upper (m : Int) (a : List Int) (hm : 1≤m) (ha : ∀ i,0≤i ∧ i<Zlength a → 0≤Znth i a 0 ∧ Znth i a 0<m) : Feasible m a (m-1) := by
  let b:=List.replicate a.length (m-1)
  have hl : Zlength b=Zlength a := by change ((List.replicate a.length (m-1)).length:Int)=(a.length:Int);rw[List.length_replicate]
  have hb : ∀ i,0≤i ∧ i<Zlength b → Znth i b 0=m-1 := by
    intro i hi
    change Znth i (List.replicate a.length (m-1)) 0=m-1
    exact Znth_repeat_lt 0 a.length i (m-1) (by rw[hl] at hi;exact hi)
  refine ⟨b,?_,?_⟩
  · apply (reach_iff m (m-1) a b).mpr
    refine ⟨hl.symm,?_⟩
    intro i hi
    have hv:=ha i hi
    refine ⟨m-1-Znth i a 0,by omega,?_⟩
    rw[hb i (by rw[hl];exact hi),show Znth i a 0+(m-1-Znth i a 0)=m-1 by omega]
    unfold Z.modulo
    rw[Int.fmod_eq_emod_of_nonneg _ (by omega),Int.emod_eq_of_lt (by omega) (by omega)]
  · intro i j hi hij hj
    rw[hb i (by omega),hb j (by omega)]

theorem least_feasible (m : Int) (a : List Int) (upper : Int) (ha : 0<Zlength a) (hu : Feasible m a upper) :
    ∃ out,Spec m a out ∧ (0≤out ∧ out≤upper) := by
  have hu0:=feasible_nonnegative m a upper ha hu
  have hex : ∃ n:Nat,Feasible m a (n:Int) := ⟨upper.toNat,by rw[Int.toNat_of_nonneg hu0];exact hu⟩
  let n:=Nat.find hex
  have hn : Feasible m a (n:Int) := Nat.find_spec hex
  have hmin : ∀ r,Feasible m a r → (n:Int)≤r := by
    intro r hr
    have hr0:=feasible_nonnegative m a r ha hr
    have hh:=Nat.find_min' hex (show Feasible m a (r.toNat:Int) by rw[Int.toNat_of_nonneg hr0];exact hr)
    change n≤r.toNat at hh
    omega
  exact ⟨n,(spec_iff m a n).mpr ⟨hn,hmin⟩,by have hh:=hmin upper hu;omega⟩

theorem search_initial (m : Int) (a : List Int) (hm : 1≤m) (hlen : 0<Zlength a)
    (ha : ∀ i,0≤i ∧ i<Zlength a → 0≤Znth i a 0 ∧ Znth i a 0<m) : SearchState m a 0 (m-1) (m-1) := by
  have hu:=feasible_upper m a hm ha
  obtain ⟨out,hs,ho⟩:=least_feasible m a (m-1) hlen hu
  exact ⟨hu,by omega,out,hs,Or.inl ho⟩

theorem search_yes (m : Int) (a : List Int) (lo hi ans mid : Int) (h : SearchState m a lo hi ans)
    (hf : Feasible m a mid) : SearchState m a lo (mid-1) mid := by
  obtain ⟨ha,hlo,out,hs,hr⟩:=h
  have hb:=(spec_iff m a out).mp hs |>.2 mid hf
  have hl : lo≤out := by rcases hr with hr|hr <;> omega
  refine ⟨hf,by omega,out,hs,?_⟩
  by_cases he : out=mid
  · exact Or.inr he
  · exact Or.inl (by omega)
theorem search_no (m : Int) (a : List Int) (lo hi ans mid : Int) (h : SearchState m a lo hi ans)
    (hf : ¬Feasible m a mid) : SearchState m a (mid+1) hi ans := by
  obtain ⟨ha,hlo,out,hs,hr⟩:=h
  have hb : mid<ans := by
    by_contra hn
    exact hf (feasible_monotone m a ans mid (by omega) ha)
  have hout : mid<out := by
    by_contra hn
    exact hf (feasible_monotone m a out mid (by omega) ((spec_iff m a out).mp hs).1)
  refine ⟨ha,by omega,out,hs,?_⟩
  rcases hr with hr|hr
  · exact Or.inl (by omega)
  · exact Or.inr hr
theorem search_done (m : Int) (a : List Int) (lo hi ans : Int) (h : SearchState m a lo hi ans) (hc : hi<lo) : Spec m a ans := by
  obtain ⟨ha,hlo,out,hs,hr⟩:=h
  rcases hr with hr|rfl
  · omega
  · exact hs

theorem prefix_prefix (a : List Int) (i j : Int) (hi : 0≤i ∧ i≤j) : sublist 0 i (sublist 0 j a)=sublist 0 i a := by
  unfold sublist
  simp only[Int.sub_zero,Int.toNat_zero,List.drop_zero,List.take_take,Nat.min_eq_left (show i.toNat≤j.toNat by omega)]

theorem old_witness (m rounds i last : Int) (a : List Int) (h : GreedyPrefixState m a rounds i last) :
    ∃ b,ReachInRounds m rounds (sublist 0 i a) b ∧ mono_nondec b ∧ Zlength b=i ∧ Znth (i-1) b 0=last ∧
      ∀ other,ReachInRounds m rounds (sublist 0 i a) other ∧ mono_nondec other → last≤Znth (i-1) other 0 := by
  rcases h.2.2 with ⟨rfl,rfl⟩|⟨hi,b,hb⟩
  · refine ⟨[],Forall2.nil,mono_nondec_nil,rfl,rfl,?_⟩
    intro other ho
    have hl:=reach_length m rounds (sublist 0 0 a) other ho.1
    change Zlength other=0 at hl
    have he : other=[] := by
      cases other with
      | nil => rfl
      | cons x xs =>
        rw[Zlength_cons] at hl
        have hh:=Zlength_nonneg xs
        omega
    rw[he]
    exact Int.le_refl 0
  · exact ⟨b,hb⟩

theorem greedy_extend (m rounds i last next inc : Int) (a : List Int) (hm : 0<m)
    (hi : 0≤i ∧ i<Zlength a) (h : GreedyPrefixState m a rounds i last)
    (hn : 0≤next ∧ next<m) (hln : last≤next) (hinc : 0≤inc ∧ inc≤rounds)
    (he : next=Z.modulo (Znth i a 0+inc) m)
    (hmin : ∀ endpoint inc',0≤inc' ∧ inc'≤rounds → endpoint=Z.modulo (Znth i a 0+inc') m → last≤endpoint → next≤endpoint) :
    GreedyPrefixState m a rounds (i+1) next := by
  obtain ⟨b,hr,hb,hl,hblast,hbest⟩:=old_witness m rounds i last a h
  refine ⟨by omega,hn,Or.inr ⟨by omega,b++[next],?_,?_,?_,?_,?_⟩⟩
  · rw[prefix_snoc a i hi]
    exact reach_snoc m rounds (sublist 0 i a) b (Znth i a 0) next inc hr hinc he
  · apply mono_snoc b next hb
    intro k hk
    have hh : Znth k b 0≤Znth (i-1) b 0 := hb k (i-1) hk.1 (by omega) (by omega)
    rw[hblast] at hh
    omega
  · rw[Zlength_app,hl]
    rfl
  · rw[show i+1-1=Zlength b by omega,snoc_nth]
  · intro other ho
    have hol:=reach_length m rounds (sublist 0 (i+1) a) other ho.1
    rw[prefix_length a (i+1) (by omega)] at hol
    have hpre:=reach_prefix m rounds (sublist 0 (i+1) a) other i (by rw[prefix_length a (i+1) (by omega)];omega) ho.1
    rw[prefix_prefix a i (i+1) (by omega)] at hpre
    have hmono:=mono_prefix other i (by omega) ho.2
    have hp:=hbest (sublist 0 i other) ⟨hpre,hmono⟩
    have hir : 0≤i ∧ i<Zlength (sublist 0 (i+1) a) := by rw[prefix_length a (i+1) (by omega)];omega
    obtain ⟨inc',hic',he'⟩:=(reach_iff m rounds _ other).mp ho.1 |>.2 i hir
    rw[prefix_nth a (i+1) i (by omega)] at he'
    have hlast : last≤Znth i other 0 := by
      by_cases hi0 : i=0
      · have hl0 : last=0 := by rcases h.2.2 with hh|hh <;> omega
        rw[hl0,he']
        unfold Z.modulo
        rw[Int.fmod_eq_emod_of_nonneg _ (by omega)]
        exact Int.emod_nonneg _ (by omega)
      · rw[prefix_nth other i (i-1) (by omega)] at hp
        have hh:=ho.2 (i-1) i (by omega) (by omega) (by omega)
        omega
    rw[show i+1-1=i by omega]
    exact hmin (Znth i other 0) inc' hic' he' hlast

theorem greedy_done (m rounds last : Int) (a : List Int) (ha : 0<Zlength a)
    (h : GreedyPrefixState m a rounds (Zlength a) last) : Feasible m a rounds := by
  obtain ⟨b,hr,hmono,hrest⟩:=old_witness m rounds (Zlength a) last a h
  rw[sublist_self a (Zlength a) rfl] at hr
  exact ⟨b,hr,hmono⟩

theorem greedy_failure (m rounds i last : Int) (a : List Int) (hm : 0<m) (hr : 0≤rounds)
    (hv : 0≤Znth i a 0) (hi : i<Zlength a) (hbelow : Znth i a 0+rounds<last)
    (hwrap : Znth i a 0+rounds<m) (h : GreedyPrefixState m a rounds i last) : ¬Feasible m a rounds := by
  rintro ⟨b,hb,hmono⟩
  have hip : 0<i := by rcases h.2.2 with hh|hh <;> omega
  have hl:=reach_length m rounds a b hb
  obtain ⟨old,ho,hom,hol,holast,hmin⟩:=old_witness m rounds i last a h
  have hp:=hmin (sublist 0 i b) ⟨reach_prefix m rounds a b i (by omega) hb,mono_prefix b i (by omega) hmono⟩
  rw[prefix_nth b i (i-1) (by omega)] at hp
  have hm' := hmono (i-1) i (by omega) (by omega) (by omega)
  obtain ⟨inc,hinc,he⟩:=(reach_iff m rounds a b).mp hb |>.2 i (by omega)
  unfold Z.modulo at he
  rw[Int.fmod_eq_emod_of_nonneg _ (by omega),Int.emod_eq_of_lt (by omega) (by omega)] at he
  omega

theorem rem_once (v m : Int) (hm : 0<m) (hv : m≤v ∧ v<2*m) : Z.rem v m=v-m := by
  unfold Z.rem
  rw[Int.tmod_eq_emod_of_nonneg (by omega)]
  have he : v=(v-m)+m := by omega
  calc v%m=((v-m)+m)%m := congrArg (fun x=>x%m) he
       _=(v-m)%m := Int.add_emod_right _ _
       _=v-m := Int.emod_eq_of_lt (by omega) (by omega)

theorem modulo_small (v m : Int) (hv : 0≤v ∧ v<m) : Z.modulo v m=v := by
  unfold Z.modulo
  rw[Int.fmod_eq_emod_of_nonneg _ (by omega),Int.emod_eq_of_lt hv.1 hv.2]

theorem modulo_once (v m : Int) (hm : 0<m) (hv : m≤v ∧ v<2*m) : Z.modulo v m=v-m := by
  unfold Z.modulo
  rw[Int.fmod_eq_emod_of_nonneg _ (by omega)]
  have he : v=(v-m)+m := by omega
  calc v%m=((v-m)+m)%m := congrArg (fun x=>x%m) he
       _=(v-m)%m := Int.add_emod_right _ _
       _=v-m := Int.emod_eq_of_lt (by omega) (by omega)

theorem greedy_keep (m rounds i last : Int) (a : List Int) (hm : 0<m) (hi : 0≤i ∧ i<Zlength a)
    (h : GreedyPrefixState m a rounds i last) (hchar : 0≤Znth i a 0 ∧ Znth i a 0<m)
    (hle : Znth i a 0≤last) (henough : last≤Znth i a 0+rounds) : GreedyPrefixState m a rounds (i+1) last := by
  apply greedy_extend m rounds i last last (last-Znth i a 0) a hm hi h h.2.1 (by omega) (by omega)
  · rw[show Znth i a 0+(last-Znth i a 0)=last by omega,modulo_small last m h.2.1]
  · intro endpoint inc' hi' he' hl;exact hl

theorem greedy_raise (m rounds i last : Int) (a : List Int) (hm : 0<m) (hi : 0≤i ∧ i<Zlength a)
    (h : GreedyPrefixState m a rounds i last) (hchar : 0≤Znth i a 0 ∧ Znth i a 0<m)
    (hr : 0≤rounds ∧ rounds<m) (hgreater : last<Znth i a 0)
    (hnowrap : Znth i a 0+rounds<m ∨ Znth i a 0+rounds-m<last) : GreedyPrefixState m a rounds (i+1) (Znth i a 0) := by
  apply greedy_extend m rounds i last (Znth i a 0) 0 a hm hi h hchar (by omega) (by omega)
  · rw[Int.add_zero,modulo_small _ _ hchar]
  · intro endpoint inc' hi' he' hl
    by_cases hb : Znth i a 0+inc'<m
    · rw[modulo_small _ m (by omega)] at he';omega
    · rw[modulo_once _ m hm (by omega)] at he'
      rcases hnowrap with hh|hh <;> omega

theorem greedy_wrap_keep (m rounds i last : Int) (a : List Int) (hm : 0<m) (hi : 0≤i ∧ i<Zlength a)
    (h : GreedyPrefixState m a rounds i last) (hchar : 0≤Znth i a 0 ∧ Znth i a 0<m)
    (hr : 0≤rounds ∧ rounds<m) (hgreater : last<Znth i a 0)
    (hwrap : m≤Znth i a 0+rounds) (hrem : last≤Z.rem (Znth i a 0+rounds) m) : GreedyPrefixState m a rounds (i+1) last := by
  rw[rem_once _ m hm (by omega)] at hrem
  apply greedy_extend m rounds i last last (m-Znth i a 0+last) a hm hi h h.2.1 (by omega) (by have hh:=h.2.1;omega)
  · rw[show Znth i a 0+(m-Znth i a 0+last)=last+m by omega,modulo_once _ m hm (by have hh:=h.2.1;omega)]
    omega
  · intro endpoint inc' hi' he' hl;exact hl

theorem midpoint_bounds (lo hi : Int) (hl : 0≤lo) (hh : lo≤hi) : lo≤Z.quot (lo+hi) 2 ∧ Z.quot (lo+hi) 2≤hi := by
  unfold Z.quot
  rw[Int.tdiv_eq_ediv_of_nonneg (by omega)]
  omega

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P052_1168A_increasing_by_modulo_lib
