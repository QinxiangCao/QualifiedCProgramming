import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_step
namespace CF09P093
open AUXLib

theorem sublist_window (s:List Int) (i j:Int) (_hi:0≤i) (hj:0≤j) :
    sublist i (j+1) s=window s i.toNat j.toNat := by
  unfold sublist window
  rw [List.drop_take]
  have he:(j+1).toNat=j.toNat+1:=by omega
  rw [he]

theorem znth_nat {α:Type} (s:List α) (d:α) (k:Nat) : Znth (k:Int) s d=s.getD k d := by
  simp only [Znth,Int.toNat_natCast]

theorem mergeable_spreadstep {s:List Int} {i j:Nat} (hj:j<s.length)
    (hm:mergeable s i j=true) : SpreadStep s (fill s i j) := by
  obtain ⟨hij,hsi,hsj,hge,hlt⟩:=(mergeable_iff s i j).mp hm
  refine ⟨(i:Int),(j:Int),⟨by omega,by omega⟩,?_,?_,?_,?_,?_,?_⟩
  · simp only [Zlength,Int.ofNat_eq_coe]; omega
  · exact hsi
  · exact hsj
  · rw [sublist_window s _ _ (by omega) (by omega)]
    simp only [Int.toNat_natCast]
    have hw:((j+1-i:Nat):Int)=(j:Int)-(i:Int)+1:=by omega
    change (j:Int)-(i:Int)+1≤2*ones_count (window s i j)
    omega
  · simp only [Zlength,fill_length]
  · intro q hq
    have hqn:q=(q.toNat:Int):=by omega
    rw [hqn,znth_nat,znth_nat,fill_nth s i j q.toNat (by
      simp only [Zlength,Int.ofNat_eq_coe] at hq; omega)]
    by_cases h:i≤q.toNat ∧ q.toNat≤j
    · rw [if_pos h,if_pos (by omega)]
    · rw [if_neg h,if_neg (by omega)]

theorem one_step_spreadstep {s t:List Int} (h:one_step s=some t) : SpreadStep s t := by
  obtain ⟨i,j,hm,hi,hj,rfl⟩:=one_step_inv h
  exact mergeable_spreadstep hj hm

inductive Chain : List Int → List Int → Prop where
  | refl (s) : Chain s s
  | step {a b c} : SpreadStep a b → Chain b c → Chain a c

theorem chain_saturate_fuel (k:Nat) (s:List Int) : Chain s (saturate_fuel k s) := by
  induction k generalizing s with
  | zero => exact .refl s
  | succ k ih =>
    simp only [saturate_fuel]
    cases he:one_step s with
    | none => exact .refl s
    | some t => exact .step (one_step_spreadstep he) (ih t)

theorem chain_rated {s t:List Int} (hc:Chain s t) (ht:Forall (fun x => x=1) t) : Rated s := by
  induction hc with
  | refl s =>
    refine ⟨[s],by simp only [ne_eq,List.cons_ne_self,not_false_eq_true],rfl,?_,?_⟩
    · exact ht
    · intro i hi
      change 0≤i ∧ i<1-1 at hi
      omega
  | @step a b c hs hc ih =>
    obtain ⟨st,hne,hzero,hlast,hsteps⟩:=ih ht
    have hpos:0<Zlength st := by
      simp only [Zlength,Int.ofNat_eq_coe]
      have hh:=List.length_pos_iff.mpr hne
      omega
    refine ⟨a::st,by simp only [ne_eq,List.cons_ne_nil,not_false_eq_true],rfl,?_,?_⟩
    · rw [Zlength_cons,add_sub_cancel_right,Znth_cons [] _ _ _ hpos]
      exact hlast
    · intro i hi
      rw [Zlength_cons] at hi
      by_cases he:i=0
      · subst i
        change SpreadStep a (Znth 0 st [])
        rw [hzero]
        exact hs
      · rw [Znth_cons [] i a st (by omega),Znth_cons [] (i+1) a st (by omega)]
        have hh:=hsteps (i-1) (by omega)
        simpa only [sub_add_cancel,add_sub_cancel_right] using hh

theorem rated_chain (st:List (List Int)) (hne:st≠[])
    (hsteps:∀i:Int,0≤i ∧ i<Zlength st-1 → SpreadStep (Znth i st []) (Znth (i+1) st [])) :
    Chain (Znth 0 st []) (Znth (Zlength st-1) st []) := by
  induction st with
  | nil => contradiction
  | cons a st ih =>
    cases st with
    | nil => exact .refl a
    | cons b tail =>
      have hpos:0<Zlength (b::tail):=by
        have hh:=Zlength_nonneg tail
        rw [Zlength_cons]; omega
      have hs:SpreadStep a b:=hsteps 0 (by rw [Zlength_cons]; omega)
      have hc:=ih (by simp only [ne_eq,List.cons_ne_nil,not_false_eq_true]) (by
        intro i hi
        have hh:=hsteps (i+1) (by rw [Zlength_cons]; omega)
        rw [Znth_cons [] (i+1) a (b::tail) (by omega),
          Znth_cons [] (i+1+1) a (b::tail) (by omega)] at hh
        simpa only [add_sub_cancel_right] using hh)
      rw [Zlength_cons,add_sub_cancel_right,Znth_cons [] _ _ _ hpos]
      exact Chain.step hs hc
end CF09P093
