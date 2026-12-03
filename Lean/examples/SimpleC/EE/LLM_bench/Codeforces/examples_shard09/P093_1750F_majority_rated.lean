import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_chain
namespace CF09P093
open AUXLib

theorem spread_dom {a b t:List Int} (ha:binary a) (ht:binary t) (hlen:a.length=t.length)
    (hd:dom a t) (hn:one_step t=none) (hs:SpreadStep a b) :
    dom b t ∧ binary b ∧ b.length=a.length := by
  obtain ⟨i,j,⟨hi,hij⟩,hj,hai,haj,hsum,hbl,hpoint⟩:=hs
  have hi':i=(i.toNat:Int):=by omega
  have hj':j=(j.toNat:Int):=by omega
  have hijn:i.toNat<j.toNat:=by omega
  have hjlen:j.toNat<a.length:=by
    simp only [Zlength,Int.ofNat_eq_coe] at hj; omega
  have hbln:b.length=a.length:=by
    simp only [Zlength,Int.ofNat_eq_coe] at hbl; omega
  have hbpoint:∀k:Nat,k<a.length → b.getD k 0=if i.toNat≤k ∧ k≤j.toNat then 1 else a.getD k 0 := by
    intro k hk
    have hh:=hpoint (k:Int) (by simp only [Zlength,Int.ofNat_eq_coe]; omega)
    simp only [znth_nat] at hh
    by_cases he:i.toNat≤k ∧ k≤j.toNat
    · rw [if_pos he,if_pos (by omega)] at *
      exact hh
    · rw [if_neg he,if_neg (by omega)] at *
      exact hh
  have hb:binary b:=by
    apply nth_binary
    intro k hk
    rw [hbln] at hk
    rw [hbpoint k hk]
    split_ifs
    · exact Or.inr rfl
    · exact binary_nth ha k
  have hti:t.getD i.toNat 0=1:=hd _ hai
  have htj:t.getD j.toNat 0=1:=hd _ haj
  have hwa:=window_length a i.toNat j.toNat (by omega)
  have hwt:=window_length t i.toNat j.toNat (by omega)
  have hle:ones_count (window a i.toNat j.toNat)≤ones_count (window t i.toNat j.toNat):=
    (dom_sum (hwa.trans hwt.symm) (window_binary _ _ ha) (window_binary _ _ ht)
      (window_dom (by omega) (by omega) hd)).1
  rw [sublist_window a i j hi (by omega)] at hsum
  change j-i+1≤2*ones_count (window a i.toNat j.toNat) at hsum
  have hall:window t i.toNat j.toNat=all_ones (window t i.toNat j.toNat).length:=by
    by_contra he
    have hlt:=not_all_ones_sum (window_binary _ _ ht) he
    rw [hwt] at hlt
    have hm:mergeable t i.toNat j.toNat=true:=
      (mergeable_iff _ _ _).mpr ⟨hijn,hti,htj,by omega,hlt⟩
    rw [one_step_none_not_mergeable hn (by omega) (by omega)] at hm
    contradiction
  have hwindow:∀k:Nat,k<j.toNat+1-i.toNat → t.getD (i.toNat+k) 0=1:=by
    intro k hk
    rw [←window_nth t i.toNat j.toNat k hk,hall,hwt]
    simp only [all_ones,List.getD,List.getElem?_replicate,if_pos hk,Option.getD_some]
  refine ⟨?_,hb,hbln⟩
  intro k hk
  have hkl:k<a.length:=by have hh:=nth_one_lt hk; omega
  rw [hbpoint k hkl] at hk
  split_ifs at hk with he
  · have hh:=hwindow (k-i.toNat) (by omega)
    have heq:i.toNat+(k-i.toNat)=k:=by omega
    rw [heq] at hh
    exact hh
  · exact hd k hk

theorem chain_dom {u v:List Int} (hc:Chain u v) (t:List Int) (ht:binary t) (hn:one_step t=none)
    (hlen:u.length=t.length) (hu:binary u) (hd:dom u t) : dom v t ∧ v.length=t.length ∧ binary v := by
  induction hc with
  | refl s => exact ⟨hd,hlen,hu⟩
  | step hs hc ih =>
    obtain ⟨hd',hb,hl⟩:=spread_dom hu ht hlen hd hn hs
    exact ih (hl.trans hlen) hb hd'

theorem forall_one_nth {s:List Int} (h:Forall (fun x => x=1) s) {k:Nat} (hk:k<s.length) : s.getD k 0=1 := by
  induction h generalizing k with
  | nil => simp only [List.length_nil] at hk; omega
  | cons hx hs ih =>
    cases k with
    | zero => exact hx
    | succ k => exact ih (by simp only [List.length_cons] at hk; omega)

theorem forall_one_repeat (n:Nat) : Forall (fun x:Int => x=1) (List.replicate n 1) := by
  induction n with
  | zero => exact .nil
  | succ n ih => exact .cons rfl ih

theorem rated_iff_saturate {s:List Int} (hs:binary s) : Rated s ↔ saturate s=all_ones s.length := by
  constructor
  · rintro ⟨st,hne,hfirst,hlast,hsteps⟩
    have hc:=rated_chain st hne hsteps
    rw [hfirst] at hc
    obtain ⟨hlen,hbin,hdom⟩:=saturate_props hs
    obtain ⟨hd,hl,hb⟩:=chain_dom hc (saturate s) hbin (saturate_fix hs) hlen.symm hs hdom
    rw [←hlen]
    apply all_ones_of_nth
    intro k hk
    exact hd k (forall_one_nth hlast (by omega))
  · intro he
    apply chain_rated (chain_saturate_fuel s.length s)
    change Forall (fun x => x=1) (saturate s)
    rw [he]
    exact forall_one_repeat _

theorem rated_dec_correct {s:List Int} (hs:binary s) : Rated s ↔ rated_bool s=true := by
  simp only [rated_bool,decide_eq_true_eq]
  exact rated_iff_saturate hs
end CF09P093
