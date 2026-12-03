import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_fill
namespace CF09P093
open AUXLib

theorem mergeable_iff (s:List Int) (i j:Nat) : mergeable s i j=true ↔
    i<j ∧ s.getD i 0=1 ∧ s.getD j 0=1 ∧
    ((j+1-i:Nat):Int)≤2*ones_count (window s i j) ∧
    ones_count (window s i j)<((j+1-i:Nat):Int) := by
  simp only [mergeable,ones_count,Bool.and_eq_true,decide_eq_true_eq]
  tauto

theorem in_pairs (n i j:Nat) : (i,j)∈pairs n ↔ i<n ∧ j<n := by
  simp only [pairs,List.mem_flatMap,List.mem_map,List.mem_range,Prod.mk.injEq]
  constructor
  · rintro ⟨a,ha,b,hb,hab⟩
    rcases hab with ⟨rfl,rfl⟩
    exact ⟨ha,hb⟩
  · rintro ⟨hi,hj⟩
    exact ⟨i,hi,j,hj,rfl,rfl⟩

theorem one_step_inv {s t:List Int} (h:one_step s=some t) :
    ∃i j, mergeable s i j=true ∧ i<s.length ∧ j<s.length ∧ t=fill s i j := by
  unfold one_step at h
  split at h
  · contradiction
  · rename_i p rest he
    have hm:p∈(pairs s.length).filter (fun q => mergeable s q.1 q.2) := by
      rw [he]
      exact List.mem_cons_self
    obtain ⟨hp,hmerge⟩:=List.mem_filter.mp hm
    obtain ⟨hi,hj⟩:=(in_pairs _ _ _).mp hp
    exact ⟨p.1,p.2,hmerge,hi,hj,(Option.some.inj h).symm⟩

theorem one_step_none_not_mergeable {s:List Int} (hn:one_step s=none)
    {i j:Nat} (hi:i<s.length) (hj:j<s.length) : mergeable s i j=false := by
  have he:(pairs s.length).filter (fun p => mergeable s p.1 p.2)=[] := by
    unfold one_step at hn
    split at hn
    · assumption
    · contradiction
  cases hm:mergeable s i j with
  | false => rfl
  | true =>
    have hh:(i,j)∈(pairs s.length).filter (fun p => mergeable s p.1 p.2) :=
      List.mem_filter.mpr ⟨(in_pairs _ _ _).mpr ⟨hi,hj⟩,hm⟩
    rw [he] at hh
    contradiction

theorem one_step_progress {s t:List Int} (hs:binary s) (he:one_step s=some t) :
    t.length=s.length ∧ binary t ∧ dom s t ∧ ones_count s<ones_count t := by
  obtain ⟨i,j,hm,hi,hj,rfl⟩:=one_step_inv he
  obtain ⟨hij,hsi,hsj,hge,hlt⟩:=(mergeable_iff s i j).mp hm
  have hlen:j+1≤s.length:=by omega
  have hwl:=window_length s i j hlen
  obtain ⟨k,hk,hzero⟩:=binary_zero_witness (window_binary i j hs) (by rw [hwl]; exact hlt)
  rw [hwl] at hk
  rw [window_nth s i j k hk] at hzero
  have hne:s≠fill s i j := by
    intro heq
    have hfill:=fill_nth s i j (i+k) (by omega)
    rw [←heq,hzero,if_pos (by omega)] at hfill
    contradiction
  have hsum:=dom_sum (fill_length s i j).symm hs (fill_binary i j hs) (dom_fill s i j)
  refine ⟨fill_length s i j,fill_binary i j hs,dom_fill s i j,?_⟩
  have hh:ones_count s≠ones_count (fill s i j):=fun h => hne (hsum.2 h)
  omega

theorem saturate_fuel_props (k:Nat) (s:List Int) (hs:binary s) :
    (saturate_fuel k s).length=s.length ∧ binary (saturate_fuel k s) ∧ dom s (saturate_fuel k s) := by
  induction k generalizing s with
  | zero => exact ⟨rfl,hs,dom_refl s⟩
  | succ k ih =>
    simp only [saturate_fuel]
    cases he:one_step s with
    | none => exact ⟨rfl,hs,dom_refl s⟩
    | some t =>
      obtain ⟨hl,ht,hd,hcount⟩:=one_step_progress hs he
      obtain ⟨hl',ht',hd'⟩:=ih t ht
      exact ⟨hl'.trans hl,ht',dom_trans hd hd'⟩

theorem saturate_fuel_fix (k:Nat) (s:List Int) (hs:binary s)
    (hk:(s.length:Int)-ones_count s≤(k:Int)) : one_step (saturate_fuel k s)=none := by
  induction k generalizing s with
  | zero =>
    change one_step s=none
    cases he:one_step s with
    | none => rfl
    | some t =>
      obtain ⟨hl,ht,hd,hcount⟩:=one_step_progress hs he
      have hh:=ones_le_length ht
      rw [hl] at hh
      omega
  | succ k ih =>
    simp only [saturate_fuel]
    cases he:one_step s with
    | none => exact he
    | some t =>
      obtain ⟨hl,ht,hd,hcount⟩:=one_step_progress hs he
      apply ih t ht
      rw [hl]
      omega

theorem saturate_fix {s:List Int} (hs:binary s) : one_step (saturate s)=none := by
  apply saturate_fuel_fix _ s hs
  have hh:=ones_count_nonnegative hs
  omega

theorem saturate_props {s:List Int} (hs:binary s) :
    (saturate s).length=s.length ∧ binary (saturate s) ∧ dom s (saturate s) :=
  saturate_fuel_props _ s hs
end CF09P093
