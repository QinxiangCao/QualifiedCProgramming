import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_append
namespace CF09P093
open AUXLib

theorem list_ext_nth {a b:List Int} (hl:a.length=b.length)
    (hp:∀k:Nat,k<a.length → a.getD k 0=b.getD k 0) : a=b := by
  induction a generalizing b with
  | nil => exact (List.length_eq_zero_iff.mp hl.symm).symm
  | cons x xs ih =>
    cases b with
    | nil => simp only [List.length_cons,List.length_nil] at hl; omega
    | cons y ys =>
      have hx:x=y:=hp 0 (by simp only [List.length_cons]; omega)
      have ht:xs=ys:=ih (by simpa only [List.length_cons,Nat.add_right_cancel_iff] using hl)
        (fun k hk => hp (k+1) (by simp only [List.length_cons]; omega))
      rw [hx,ht]

theorem ones_prefix_firstn (s:List Int) : s.take (ones_prefix s)=all_ones (ones_prefix s) := by
  induction s with
  | nil => rfl
  | cons x xs ih =>
    by_cases hx:x=1
    · subst x
      simp only [ones_prefix,ite_true,List.take_succ_cons,all_ones,List.replicate_succ] at *
      rw [ih]
    · simp only [ones_prefix,if_neg hx,List.take_zero,all_ones,List.replicate_zero]

theorem ones_prefix_stop (s:List Int) : s.getD (ones_prefix s) 0≠1 := by
  induction s with
  | nil => change (0:Int)≠1; omega
  | cons x xs ih =>
    by_cases hx:x=1
    · simp only [ones_prefix,if_pos hx,List.getD_cons_succ]; exact ih
    · simp only [ones_prefix,if_neg hx,List.getD_cons_zero]; exact hx

theorem ones_prefix_ones (s:List Int) (k:Nat) (hk:k<ones_prefix s) : s.getD k 0=1 := by
  induction s generalizing k with
  | nil => simp only [ones_prefix] at hk; omega
  | cons x xs ih =>
    by_cases hx:x=1
    · simp only [ones_prefix,if_pos hx] at hk
      cases k with
      | zero => exact hx
      | succ k => exact ih k (by omega)
    · simp only [ones_prefix,if_neg hx] at hk; omega

theorem ones_prefix_le (s:List Int) : ones_prefix s≤s.length := by
  induction s with
  | nil => exact le_refl _
  | cons x xs ih => simp only [ones_prefix,List.length_cons]; split_ifs <;> omega

theorem ones_prefix_eq (s:List Int) (n:Nat) (h1:∀k:Nat,k<n → s.getD k 0=1)
    (h2:s.getD n 0≠1) : ones_prefix s=n := by
  have hlo:n≤ones_prefix s:=by
    by_contra hn
    exact ones_prefix_stop s (h1 _ (by omega))
  have hhi:ones_prefix s≤n:=by
    by_contra hn
    exact h2 (ones_prefix_ones s n (by omega))
  omega

theorem stop_len_le {s:List Int} (hs:binary s) : stop_len s≤s.length := by
  have hh:=ones_prefix_le (saturate s)
  rw [(saturate_props hs).1] at hh
  exact hh

theorem stop_len_pos {s:List Int} (hs:binary s) (hzero:s.getD 0 0=1) : 1≤stop_len s := by
  have hz:=(saturate_props hs).2.2 0 hzero
  have hn:ones_prefix (saturate s)≠0:=by
    intro he
    have hh:=ones_prefix_stop (saturate s)
    rw [he] at hh
    exact hh hz
  change 1≤ones_prefix (saturate s)
  omega

theorem window_take (s:List Int) (n i j:Nat) (hj:j+1≤n) : window (s.take n) i j=window s i j := by
  unfold window
  rw [←List.drop_take,←List.drop_take,List.take_take,Nat.min_eq_left hj]

theorem chain_take {a z:List Int} (hc:Chain a z) (ha:binary a) (n:Nat) (hn:n<a.length)
    (hz:z.getD n 0=0) : Chain (a.take n) (z.take n) := by
  induction hc with
  | refl s => exact .refl _
  | @step a b c hs hc ih =>
    have hl:=(spreadstep_basic hs).1
    have hb:=spreadstep_binary hs ha
    have hrest:=ih hb (by omega) hz
    obtain ⟨i,j,⟨hi,hij⟩,hj,hai,haj,hsum,hbl,hpoint⟩:=hs
    have hjlen:j.toNat<a.length:=by simp only [Zlength,Int.ofNat_eq_coe] at hj; omega
    have hi':i=(i.toNat:Int):=by omega
    have hj':j=(j.toNat:Int):=by omega
    have hbn:∀k:Nat,k<a.length → b.getD k 0=if i≤(k:Int) ∧ (k:Int)≤j then 1 else a.getD k 0:=by
      intro k hk
      exact hpoint (k:Int) (by simp only [Zlength,Int.ofNat_eq_coe]; omega)
    by_cases hcase:j.toNat<n
    · have hss:SpreadStep (a.take n) (b.take n):=by
        have hla:(a.take n).length=n:=by rw [List.length_take,Nat.min_eq_left (by omega)]
        have hlb:(b.take n).length=n:=by rw [List.length_take,Nat.min_eq_left (by omega)]
        refine ⟨i,j,⟨hi,hij⟩,?_,?_,?_,?_,?_,?_⟩
        · simp only [Zlength,Int.ofNat_eq_coe,hla]; omega
        · simpa only [Znth,List.getD,List.getElem?_take_of_lt (show i.toNat<n by omega)] using hai
        · simpa only [Znth,List.getD,List.getElem?_take_of_lt hcase] using haj
        · rw [sublist_window _ i j hi (by omega),window_take a n _ _ (by omega)]
          rw [sublist_window a i j hi (by omega)] at hsum
          exact hsum
        · simp only [Zlength,hla,hlb]
        · intro q hq
          have hqn:q.toNat<n:=by simp only [Zlength,Int.ofNat_eq_coe,hla] at hq; omega
          simp only [Znth,List.getD,List.getElem?_take_of_lt hqn]
          exact hpoint q (by simp only [Zlength,Int.ofNat_eq_coe,hla] at hq ⊢; omega)
      exact .step hss hrest
    · by_cases hcase':i.toNat<n
      · have hbn1:b.getD n 0=1:=by rw [hbn n hn,if_pos (by omega)]
        have hcn1:=(chain_basic hc hb).2.2 n hbn1
        omega
      · have heq:b.take n=a.take n:=by
          apply list_ext_nth
          · simp only [List.length_take,hl]
          · intro k hk
            have hkn:k<n:=by simp only [List.length_take] at hk; omega
            simp only [List.getD,List.getElem?_take_of_lt hkn]
            change b.getD k 0=a.getD k 0
            rw [hbn k (by omega),if_neg (by omega)]
        rw [←heq]
        exact hrest

theorem spreadstep_head {a b:List Int} (hs:SpreadStep a b) (hb:b.getD 0 0=1) : a.getD 0 0=1 := by
  obtain ⟨i,j,⟨hi,hij⟩,hj,hai,haj,hsum,hlen,hpoint⟩:=hs
  have hh:=hpoint 0 (by omega)
  by_cases he:i≤0 ∧ 0≤j
  · have hi0:i=0:=by omega
    subst i
    exact hai
  · rw [if_neg he] at hh
    exact hh.symm.trans hb

theorem chain_head {a b:List Int} (hc:Chain a b) (hb:b.getD 0 0=1) : a.getD 0 0=1 := by
  induction hc with
  | refl s => exact hb
  | step hs hc ih => exact spreadstep_head hs (ih hb)

theorem rated_head {s:List Int} (hs:binary s) (hr:Rated s) (hlen:0<s.length) : s.getD 0 0=1 := by
  apply chain_head (chain_saturate_fuel s.length s)
  change (saturate s).getD 0 0=1
  rw [(rated_iff_saturate hs).mp hr]
  simp only [all_ones,List.getD,List.getElem?_replicate,if_pos hlen,Option.getD_some]
end CF09P093
