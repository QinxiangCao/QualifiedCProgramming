import SimpleC.SL.LeanPrinterPrelude
import AUXLib.MonotonicList
import SetsClass.RelsDomain
set_option maxHeartbeats 1000000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P005_1891A_sorting_with_twos_lib
open AUXLib

def PowerOfTwoPrefix (len n : Int) : Prop := ∃ m : Int, 0≤m ∧ len=Z.pow 2 m ∧ len≤n
def OnePrefixDecrement (before after : List Int) : Prop :=
  ∃ len, PowerOfTwoPrefix len (Zlength before) ∧ Zlength after=Zlength before ∧
    ∀ i, 0≤i ∧ i<Zlength before → Znth i after 0=if i<len then Znth i before 0-1 else Znth i before 0
def Pre (a : List Int) : Prop := (1≤Zlength a ∧ Zlength a≤20) ∧ Forall (fun x => 0≤x ∧ x≤1000) a
def Spec (a : List Int) (out : Int) : Prop :=
  (out=0 ∨ out=1) ∧ (out=1 ↔ ∃ final, clos_refl_trans OnePrefixDecrement a final ∧ mono_nondec final)
def NonPowerOfTwo (x : Int) : Prop := ¬∃ m : Int, 0≤m ∧ x=Z.pow 2 m
def SortingWithTwosPrefix (a : List Int) (upto : Int) : Prop :=
  ∀ i, 1≤i ∧ i<upto → Znth (i-1) a 0≤Znth i a 0 ∨ PowerOfTwoPrefix i (Zlength a)

theorem pow_two_positive (m : Int) (hm : 0≤m) : 0<Z.pow 2 m := by
  obtain ⟨k,rfl⟩ := Int.eq_ofNat_of_zero_le hm
  change 0<(2:Int)^k
  positivity

theorem pow_land_pred_zero (m : Int) (hm : 0≤m) : Z.land (Z.pow 2 m) (Z.pow 2 m-1)=0 := by
  change Z.land (Z.pow 2 m) (Z.ones m)=0
  rw [Z.land_ones _ _ hm]
  unfold Z.modulo
  rw [Int.fmod_eq_emod_of_nonneg _ (pow_two_positive m hm).le,Int.emod_self]

theorem land_pred_power_iff (x : Int) (hx : 1≤x ∧ x≤20) :
    Z.land x (x-1)=0 ↔ ∃ m : Int, 0≤m ∧ x=Z.pow 2 m := by
  constructor
  · intro hb
    have hc : x=1 ∨ x=2 ∨ x=3 ∨ x=4 ∨ x=5 ∨ x=6 ∨ x=7 ∨ x=8 ∨ x=9 ∨ x=10 ∨ x=11 ∨ x=12 ∨ x=13 ∨ x=14 ∨ x=15 ∨ x=16 ∨ x=17 ∨ x=18 ∨ x=19 ∨ x=20 := by omega
    rcases hc with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst x <;> first
      | exact ⟨0,by omega,by decide⟩
      | exact ⟨1,by omega,by decide⟩
      | exact ⟨2,by omega,by decide⟩
      | exact ⟨3,by omega,by decide⟩
      | exact ⟨4,by omega,by decide⟩
      | (exfalso; revert hb; decide)
  · rintro ⟨m,hm,rfl⟩
    exact pow_land_pred_zero m hm

theorem one_prefix_decrement_exists (before : List Int) (len : Int) (hp : PowerOfTwoPrefix len (Zlength before)) :
    ∃ after, OnePrefixDecrement before after ∧
      ∀ i, 0≤i ∧ i<Zlength before → Znth i after 0=if i<len then Znth i before 0-1 else Znth i before 0 := by
  have hl0 : 0≤len := by obtain ⟨m,hm,he,hb⟩ := hp;have := pow_two_positive m hm;omega
  have hln := hp.choose_spec.2.2
  let front := (sublist 0 len before).map (fun x => x-1)
  let after := front++sublist len (Zlength before) before
  have hfront : Zlength front=len := by
    have hm : Zlength front=Zlength (sublist 0 len before) := ListLib.Zlength_map (fun x : Int => x-1) _
    exact hm.trans (ListLib.Zlength_sublist0 len before ⟨hl0,hln⟩)
  have hlen : Zlength after=Zlength before := by
    have ht : Zlength (sublist len (Zlength before) before)=Zlength before-len := ListLib.Zlength_sublist _ _ _ ⟨hl0,hln⟩ (by rfl)
    change Zlength (front++sublist len (Zlength before) before)=Zlength before
    rw [Zlength_app,hfront,ht];omega
  have hv : ∀ i, 0≤i ∧ i<Zlength before → Znth i after 0=if i<len then Znth i before 0-1 else Znth i before 0 := by
    intro i hi
    change Znth i (front++sublist len (Zlength before) before) 0=_
    by_cases hil : i<len
    · rw [if_pos hil]
      have he : Znth i (front++sublist len (Zlength before) before) 0=Znth i front 0 := ListLib.app_Znth1 0 _ _ _ (by change 0≤i ∧ i<Zlength front;omega)
      rw [he]
      have hsub : Zlength (sublist 0 len before)=len := ListLib.Zlength_sublist0 len before ⟨hl0,hln⟩
      have hm : Znth i front 0=Znth i (sublist 0 len before) 0-1 := ListLib.Znth_map (fun x : Int => x-1) _ i 0 0 (by change 0≤i ∧ i<Zlength (sublist 0 len before);omega)
      rw [hm,Znth_sublist 0 0 i len before (by omega) (by omega),Int.add_zero]
    · rw [if_neg hil,app_Znth2 0 front _ i (by omega),hfront,Znth_sublist 0 len (i-len) (Zlength before) before hl0 (by omega),show i-len+len=i by omega]
  exact ⟨after,⟨len,hp,hlen,hv⟩,hv⟩

theorem repeat_prefix_decrement (before : List Int) (len : Int) (k : Nat) (hp : PowerOfTwoPrefix len (Zlength before)) :
    ∃ after, clos_refl_trans OnePrefixDecrement before after ∧ Zlength after=Zlength before ∧
      ∀ i, 0≤i ∧ i<Zlength before → Znth i after 0=if i<len then Znth i before 0-(k:Int) else Znth i before 0 := by
  induction k with
  | zero =>
    refine ⟨before,⟨0,rfl⟩,rfl,?_⟩
    intro i hi;split <;> omega
  | succ k ih =>
    obtain ⟨mid,hr,hm,hpoint⟩ := ih
    obtain ⟨after,hs,ha⟩ := one_prefix_decrement_exists mid len (by rw [hm];exact hp)
    have hal := hs.choose_spec.2.1
    refine ⟨after,clos_refl_trans_snoc hr hs,hal.trans hm,?_⟩
    intro i hi
    have h1 := ha i (by omega)
    have h0 := hpoint i hi
    by_cases hl : i<len <;> simp only [hl,↓reduceIte] at h1 h0 ⊢ <;> omega

theorem step_preserves_descent (before after : List Int) (i : Int)
    (hs : OnePrefixDecrement before after) (hn : NonPowerOfTwo i)
    (hi : 1≤i ∧ i<Zlength before) (hd : Znth (i-1) before 0>Znth i before 0) :
    Zlength after=Zlength before ∧ Znth (i-1) after 0>Znth i after 0 := by
  obtain ⟨len,⟨m,hm,he,hb⟩,hl,hv⟩ := hs
  have hne : i≠len := by intro h;exact hn ⟨m,hm,h.trans he⟩
  have h1 := hv (i-1) (by omega)
  have h2 := hv i (by omega)
  refine ⟨hl,?_⟩
  by_cases hh : i<len
  · rw [if_pos hh] at h2
    rw [if_pos (by omega : i-1<len)] at h1
    omega
  · rw [if_neg hh] at h2
    rw [if_neg (by omega : ¬i-1<len)] at h1
    omega

theorem reachable_preserves_descent (before after : List Int) (i : Int)
    (hr : clos_refl_trans OnePrefixDecrement before after) (hn : NonPowerOfTwo i)
    (hi : 1≤i ∧ i<Zlength before) (hd : Znth (i-1) before 0>Znth i before 0) :
    Zlength after=Zlength before ∧ Znth (i-1) after 0>Znth i after 0 := by
  obtain ⟨k,hk⟩ := hr
  induction k generalizing before with
  | zero => have he : before=after := hk;subst after;exact ⟨rfl,hd⟩
  | succ k ih =>
    obtain ⟨mid,hs,ht⟩ := hk
    have hm := step_preserves_descent before mid i hs hn hi hd
    have ha := ih mid (by omega) hm.2 ht
    exact ⟨ha.1.trans hm.1,ha.2⟩

theorem descent_refutes_reachable_mono (before : List Int) (i : Int) (hn : NonPowerOfTwo i)
    (hi : 1≤i ∧ i<Zlength before) (hd : Znth (i-1) before 0>Znth i before 0) :
    ¬∃ after, clos_refl_trans OnePrefixDecrement before after ∧ mono_nondec after := by
  rintro ⟨after,hr,hm⟩
  have ha := reachable_preserves_descent before after i hr hn hi hd
  have hb := hm (i-1) i (by omega) (by omega) (by omega)
  omega

theorem sorting_prefix_reachable_upto (n : Nat) (a : List Int)
    (hlen : (n:Int)+1≤Zlength a) (hsort : SortingWithTwosPrefix a ((n:Int)+1)) :
    ∃ final, clos_refl_trans OnePrefixDecrement a final ∧ Zlength final=Zlength a ∧
      (∀ j, 1≤j ∧ j<(n:Int)+1 → Znth (j-1) final 0≤Znth j final 0) ∧
      (∀ j, (n:Int)≤j ∧ j<Zlength a → Znth j final 0=Znth j a 0) := by
  induction n with
  | zero =>
    refine ⟨a,⟨0,rfl⟩,rfl,?_,?_⟩
    · intro j hj;omega
    · intro j hj;rfl
  | succ n ih =>
    obtain ⟨mid,hr,hm,hs,ht⟩ := ih (by omega) (by intro j hj;exact hsort j (by omega))
    let b : Int := (n:Int)+1
    have hb : b<Zlength a := by dsimp only [b];omega
    have hb0 : 1≤b := by dsimp only [b];omega
    have hl := ht (b-1) (by dsimp only [b];omega)
    have hright := ht b (by dsimp only [b];omega)
    by_cases hboundary : Znth (b-1) mid 0≤Znth b mid 0
    · refine ⟨mid,hr,hm,?_,?_⟩
      · intro j hj
        by_cases hjb : j<b
        · exact hs j ⟨hj.1,hjb⟩
        · have he : j=b := by dsimp only [b] at *;omega
          subst j;exact hboundary
      · intro j hj;exact ht j (by omega)
    · have hp : PowerOfTwoPrefix b (Zlength mid) := by
        have h := hsort b (by dsimp only [b];omega)
        rcases h with ho|hp
        · rw [←hl,←hright] at ho;omega
        · rw [hm];exact hp
      let gap := Znth (b-1) mid 0-Znth b mid 0
      have hg : 0≤gap := by dsimp only [gap];omega
      obtain ⟨final,hsteps,hf,hv⟩ := repeat_prefix_decrement mid b gap.toNat hp
      have hreach : clos_refl_trans OnePrefixDecrement a final := by
        obtain ⟨k,hk⟩ := hr
        obtain ⟨m,hmm⟩ := hsteps
        exact ⟨k+m,nsteps_rel_add _ _ k m hk hmm⟩
      refine ⟨final,hreach,hf.trans hm,?_,?_⟩
      · intro j hj
        have h1 := hv (j-1) (by dsimp only [b] at *;omega)
        have h2 := hv j (by dsimp only [b] at *;omega)
        by_cases hjb : j<b
        · rw [if_pos hjb] at h2
          rw [if_pos (by omega : j-1<b)] at h1
          have ho := hs j ⟨hj.1,hjb⟩
          omega
        · have he : j=b := by dsimp only [b] at *;omega
          subst j
          rw [if_pos (by omega : b-1<b)] at h1
          rw [if_neg (Int.lt_irrefl b)] at h2
          have hgn : (gap.toNat:Int)=gap := Int.toNat_of_nonneg hg
          dsimp only [gap] at hgn
          omega
      · intro j hj
        have h1 := hv j (by omega)
        rw [if_neg (by dsimp only [b];omega : ¬j<b)] at h1
        exact h1.trans (ht j (by omega))

theorem sorting_prefix_reachable_monotone (a : List Int)
    (hlen : 1≤Zlength a) (hsort : SortingWithTwosPrefix a (Zlength a)) :
    ∃ final, clos_refl_trans OnePrefixDecrement a final ∧ mono_nondec final := by
  cases a with
  | nil => change 1≤(0:Int) at hlen;omega
  | cons x xs =>
    have hshape : Zlength (x::xs)=(xs.length:Int)+1 := by change ((xs.length+1:Nat):Int)=(xs.length:Int)+1;omega
    obtain ⟨final,hr,hl,hs,ht⟩ := sorting_prefix_reachable_upto xs.length (x::xs) (by omega) (by rw [←hshape];exact hsort)
    refine ⟨final,hr,(mono_nondec_iff_adjacent final).mpr ?_⟩
    intro i hi hb
    have h := hs (i+1) (by omega)
    rw [show i+1-1=i by omega] at h
    exact h

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P005_1891A_sorting_with_twos_lib
