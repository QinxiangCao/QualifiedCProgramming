import SimpleC.SL.LeanPrinterPrelude
import AUXLib.MonotonicList
import SetsClass.RelsDomain
set_option maxHeartbeats 1000000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P020_1994B_fun_game_lib
open AUXLib

def BinaryCharacterXor (x y : Int) : Int := if x=y then 48 else 49
def OneGameAction (before after : List Int) : Prop :=
  ∃ l r, (0≤l ∧ l≤r) ∧ r<Zlength before ∧ Zlength after=Zlength before ∧
    ∀ i, 0≤i ∧ i<Zlength before → Znth i after 0=
      if l≤i ∧ i≤r then BinaryCharacterXor (Znth i before 48) (Znth (i-l) before 48) else Znth i before 0
def Pre (s t : List Int) : Prop :=
  (1≤Zlength s ∧ Zlength s≤200000) ∧ Zlength t=Zlength s ∧
  Forall (fun c => c=48 ∨ c=49) s ∧ Forall (fun c => c=48 ∨ c=49) t
def Spec (s t : List Int) (out : Int) : Prop :=
  (out=0 ∨ out=1) ∧ (out=1 ↔ clos_refl_trans OneGameAction s t)

theorem xor_zero (x : Int) (hx : x=48 ∨ x=49) : BinaryCharacterXor x 48=x := by
  rcases hx with rfl|rfl <;> decide

theorem xor_one_diff (x y : Int) (hx : x=48 ∨ x=49) (hy : y=48 ∨ y=49) (hne : x≠y) :
    BinaryCharacterXor x 49=y := by
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> first | contradiction | decide

theorem action_preserves_zero_prefix (before after : List Int) (bound : Int)
    (hb : 0≤bound ∧ bound≤Zlength before)
    (hz : ∀ k, 0≤k ∧ k<bound → Znth k before 0=48) (ha : OneGameAction before after) :
    Zlength after=Zlength before ∧ ∀ k, 0≤k ∧ k<bound → Znth k after 0=48 := by
  obtain ⟨l,r,hl,hr,hlen,hv⟩ := ha
  refine ⟨hlen,?_⟩
  intro k hk
  rw [hv k (by omega)]
  by_cases hin : l≤k ∧ k≤r
  · rw [if_pos hin,Znth_indep before k 48 0 (by omega),Znth_indep before (k-l) 48 0 (by omega),hz k hk,hz (k-l) (by omega)]
    rfl
  · rw [if_neg hin];exact hz k hk

theorem reachable_preserves_zero_prefix (before after : List Int) (bound : Int)
    (hb : 0≤bound ∧ bound≤Zlength before)
    (hz : ∀ k, 0≤k ∧ k<bound → Znth k before 0=48) (hr : clos_refl_trans OneGameAction before after) :
    Zlength after=Zlength before ∧ ∀ k, 0≤k ∧ k<bound → Znth k after 0=48 := by
  obtain ⟨n,hs⟩ := hr
  induction n generalizing before with
  | zero => have he : before=after := hs;subst after;exact ⟨rfl,hz⟩
  | succ n ih =>
    obtain ⟨mid,ha,ht⟩ := hs
    have hm := action_preserves_zero_prefix before mid bound hb hz ha
    have hh := ih mid (by omega) hm.2 ht
    exact ⟨hh.1.trans hm.1,hh.2⟩

theorem action_toggle_after_first_one (before : List Int) (i q desired : Int)
    (hi : 0≤i ∧ i<q) (hq : q<Zlength before) (hfirst : Znth i before 0=49)
    (hz : ∀ k, 0≤k ∧ k<i → Znth k before 0=48)
    (hbits : ∀ k, 0≤k ∧ k<Zlength before → Znth k before 0=48 ∨ Znth k before 0=49)
    (hd : desired=48 ∨ desired=49) (hne : Znth q before 0≠desired) :
    OneGameAction before (replace_Znth q desired before) := by
  refine ⟨q-i,q,by omega,hq,Zlength_replace_Znth _ _ _,?_⟩
  intro k hk
  by_cases he : k=q
  · subst k
    rw [Znth_replace_Znth_Same 0 before q desired (by omega),if_pos (by omega : q-i≤q ∧ q≤q),show q-(q-i)=i by omega,
      Znth_indep before q 48 0 (by omega),Znth_indep before i 48 0 (by omega),hfirst]
    exact (xor_one_diff _ _ (hbits q (by omega)) hd hne).symm
  · rw [Znth_replace_Znth_Diff 0 before q k desired (by omega) hk (Ne.symm he)]
    by_cases hin : q-i≤k ∧ k≤q
    · rw [if_pos hin,Znth_indep before k 48 0 hk,Znth_indep before (k-(q-i)) 48 0 (by omega),hz (k-(q-i)) (by omega)]
      exact (xor_zero _ (hbits k hk)).symm
    · rw [if_neg hin]

theorem reachable_match_suffix (source target : List Int) (i : Int) (m : Nat)
    (hi : 0≤i ∧ i<Zlength source) (hlen : Zlength target=Zlength source)
    (hfirst : Znth i source 0=49) (hz : ∀ k, 0≤k ∧ k<i → Znth k source 0=48)
    (hbits : ∀ k, 0≤k ∧ k<Zlength source → Znth k source 0=48 ∨ Znth k source 0=49)
    (htbits : ∀ k, 0≤k ∧ k<Zlength target → Znth k target 0=48 ∨ Znth k target 0=49)
    (hm : i+1+(m:Int)≤Zlength source) :
    ∃ current, clos_refl_trans OneGameAction source current ∧ Zlength current=Zlength source ∧
      (∀ k, 0≤k ∧ k<i → Znth k current 0=48) ∧ Znth i current 0=49 ∧
      (∀ k, 0≤k ∧ k<Zlength current → Znth k current 0=48 ∨ Znth k current 0=49) ∧
      (∀ k, i<k ∧ k<i+1+(m:Int) → Znth k current 0=Znth k target 0) := by
  induction m with
  | zero => exact ⟨source,⟨0,rfl⟩,rfl,hz,hfirst,hbits,by intro k hk;omega⟩
  | succ m ih =>
    obtain ⟨current,hr,hl,hz',hf,hb,he⟩ := ih (by omega)
    let q : Int := i+1+(m:Int)
    have hq : 0≤q ∧ q<Zlength current := by dsimp only [q];omega
    by_cases hmatch : Znth q current 0=Znth q target 0
    · refine ⟨current,hr,hl,hz',hf,hb,?_⟩
      intro k hk
      by_cases hkq : k=q
      · subst k;exact hmatch
      · exact he k (by dsimp only [q] at hkq;omega)
    · let after := replace_Znth q (Znth q target 0) current
      have ha : OneGameAction current after := action_toggle_after_first_one current i q (Znth q target 0) (by dsimp only [q];omega) hq.2 hf hz' hb (htbits q (by omega)) hmatch
      have hal : Zlength after=Zlength current := Zlength_replace_Znth _ _ _
      refine ⟨after,clos_refl_trans_snoc hr ha,hal.trans hl,?_,?_,?_,?_⟩
      · intro k hk
        rw [Znth_replace_Znth_Diff 0 current q k _ hq (by omega) (by dsimp only [q];omega)]
        exact hz' k hk
      · rw [Znth_replace_Znth_Diff 0 current q i _ hq (by omega) (by dsimp only [q];omega)]
        exact hf
      · intro k hk
        change Znth k (replace_Znth q _ current) 0=48 ∨ Znth k (replace_Znth q _ current) 0=49
        by_cases hkq : k=q
        · subst k;rw [Znth_replace_Znth_Same 0 current q _ hq];exact htbits q (by omega)
        · rw [Znth_replace_Znth_Diff 0 current q k _ hq (by omega) (Ne.symm hkq)]
          exact hb k (by omega)
      · intro k hk
        change Znth k (replace_Znth q _ current) 0=Znth k target 0
        by_cases hkq : k=q
        · subst k;exact Znth_replace_Znth_Same 0 current q _ hq
        · rw [Znth_replace_Znth_Diff 0 current q k _ hq (by omega) (Ne.symm hkq)]
          exact he k (by dsimp only [q] at hkq;omega)

theorem action_clear_through_first_one (before after : List Int) (i : Int)
    (hi : 0≤i ∧ i<Zlength before) (hlen : Zlength after=Zlength before)
    (hz : ∀ k, 0≤k ∧ k≤i → Znth k after 0=48)
    (ht : ∀ k, i<k ∧ k<Zlength before → Znth k after 0=Znth k before 0) : OneGameAction before after := by
  refine ⟨0,i,by omega,hi.2,hlen,?_⟩
  intro k hk
  by_cases hin : 0≤k ∧ k≤i
  · rw [if_pos hin,hz k hin,Int.sub_zero]
    exact (if_pos rfl).symm
  · rw [if_neg hin];exact ht k (by omega)

theorem reachable_from_first_one (source target : List Int) (i : Int)
    (hi : 0≤i ∧ i<Zlength source) (hlen : Zlength target=Zlength source)
    (hf : Znth i source 0=49) (hz : ∀ k, 0≤k ∧ k<i → Znth k source 0=48)
    (hb : ∀ k, 0≤k ∧ k<Zlength source → Znth k source 0=48 ∨ Znth k source 0=49)
    (htb : ∀ k, 0≤k ∧ k<Zlength target → Znth k target 0=48 ∨ Znth k target 0=49)
    (htz : ∀ k, 0≤k ∧ k<i → Znth k target 0=48) : clos_refl_trans OneGameAction source target := by
  let m := (Zlength source-i-1).toNat
  have hm : i+1+(m:Int)=Zlength source := by dsimp only [m];omega
  obtain ⟨current,hr,hl,hcz,hcf,hcb,he⟩ := reachable_match_suffix source target i m hi hlen hf hz hb htb (by omega)
  rcases htb i (by omega) with hti|hti
  · apply clos_refl_trans_snoc hr
    apply action_clear_through_first_one current target i (by omega) (by omega)
    · intro k hk
      by_cases hki : k=i
      · subst k;exact hti
      · exact htz k (by omega)
    · intro k hk;exact (he k (by omega)).symm
  · have heq : current=target := by
      apply (ListLib.list_eq_ext current target 0).mpr
      refine ⟨by change Zlength current=Zlength target;omega,?_⟩
      intro k hk
      change 0≤k ∧ k<Zlength current at hk
      change Znth k current 0=Znth k target 0
      by_cases hki : k<i
      · rw [hcz k (by omega),htz k (by omega)]
      · by_cases hke : k=i
        · subst k;rw [hcf,hti]
        · exact he k (by omega)
    rw [←heq];exact hr
end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P020_1994B_fun_game_lib
