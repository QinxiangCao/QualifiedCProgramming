import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_enumeration
namespace CF09P093
open AUXLib

theorem spreadstep_basic {a b:List Int} (h:SpreadStep a b) : b.length=a.length ∧
    ∀k:Nat,k<a.length → b.getD k 0=1 ∨ b.getD k 0=a.getD k 0 := by
  obtain ⟨i,j,hij,hj,hi1,hj1,hsum,hlen,hpoint⟩:=h
  refine ⟨by simp only [Zlength,Int.ofNat_eq_coe] at hlen; omega,?_⟩
  intro k hk
  have hh:=hpoint (k:Int) (by simp only [Zlength,Int.ofNat_eq_coe]; omega)
  simp only [znth_nat] at hh
  rw [hh]
  split_ifs <;> tauto

theorem spreadstep_dom {a b:List Int} (hs:SpreadStep a b) : dom a b := by
  intro k hk
  rcases (spreadstep_basic hs).2 k (nth_one_lt hk) with h | h
  · exact h
  · rw [h]; exact hk

theorem spreadstep_binary {a b:List Int} (h:SpreadStep a b) (hb:binary a) : binary b := by
  obtain ⟨hl,hp⟩:=spreadstep_basic h
  apply nth_binary
  intro k hk
  rw [hl] at hk
  rcases hp k hk with h | h
  · exact Or.inr h
  · rw [h]; exact binary_nth hb k

theorem chain_basic {a b:List Int} (hc:Chain a b) (hb:binary a) :
    b.length=a.length ∧ binary b ∧ dom a b := by
  induction hc with
  | refl s => exact ⟨rfl,hb,dom_refl s⟩
  | step hs hc ih =>
    obtain ⟨hl,ht,hd⟩:=ih (spreadstep_binary hs hb)
    exact ⟨hl.trans (spreadstep_basic hs).1,ht,dom_trans (spreadstep_dom hs) hd⟩

theorem chain_trans {a b c:List Int} (h1:Chain a b) (h2:Chain b c) : Chain a c := by
  induction h1 with
  | refl s => exact h2
  | step hs hc ih => exact .step hs (ih h2)

theorem fill_from_app (a b:List Int) (k i j:Nat) :
    fill_from k i j (a++b)=fill_from k i j a++fill_from (k+a.length) i j b := by
  induction a generalizing k with
  | nil => simp only [List.nil_append,fill_from,List.length_nil,Nat.add_zero]
  | cons x xs ih =>
    simp only [List.cons_append,fill_from,List.length_cons]
    rw [ih]
    have hh:k+1+xs.length=k+(xs.length+1):=by omega
    rw [hh]

theorem fill_from_id (s:List Int) (k i j:Nat) (hj:j<k) : fill_from k i j s=s := by
  induction s generalizing k with
  | nil => rfl
  | cons x xs ih =>
    simp only [fill_from,if_neg (show ¬(i≤k ∧ k≤j) by omega)]
    rw [ih (k+1) (by omega)]

theorem fill_app (p t:List Int) (i j:Nat) (hj:j<p.length) : fill (p++t) i j=fill p i j++t := by
  unfold fill
  rw [fill_from_app,fill_from_id t (0+p.length) i j (by omega)]

theorem window_app (p t:List Int) (i j:Nat) (hj:j+1≤p.length) : window (p++t) i j=window p i j := by
  unfold window
  rw [←List.drop_take,←List.drop_take,List.take_append_of_le_length hj]

theorem mergeable_app (p t:List Int) (i j:Nat) (hij:i<j) (hj:j+1≤p.length) :
    mergeable (p++t) i j=mergeable p i j := by
  unfold mergeable
  rw [window_app p t i j hj]
  simp only [List.getD,List.getElem?_append_left (show i<p.length by omega),
    List.getElem?_append_left (show j<p.length by omega)]

theorem chain_lift (k:Nat) (p t:List Int) : Chain (p++t) (saturate_fuel k p++t) := by
  induction k generalizing p with
  | zero => exact .refl _
  | succ k ih =>
    simp only [saturate_fuel]
    cases he:one_step p with
    | none => exact .refl _
    | some q =>
      obtain ⟨i,j,hm,hi,hj,hq⟩:=one_step_inv he
      have hij:=((mergeable_iff _ _ _).mp hm).1
      have hm':mergeable (p++t) i j=true:=by rw [mergeable_app p t i j hij (by omega)]; exact hm
      have hs:=mergeable_spreadstep (s:=p++t) (by simp only [List.length_append]; omega) hm'
      rw [fill_app p t i j hj,←hq] at hs
      exact .step hs (ih q)

theorem saturate_unique {s t:List Int} (hs:binary s) (hc:Chain s t) (hn:one_step t=none) : t=saturate s := by
  obtain ⟨hl,ht,hd⟩:=chain_basic hc hs
  obtain ⟨hl',ht',hd'⟩:=saturate_props hs
  have h1:dom (saturate s) t:=(chain_dom (chain_saturate_fuel s.length s) t ht hn hl.symm hs hd).1
  have h2:dom t (saturate s):=(chain_dom hc (saturate s) ht' (saturate_fix hs) hl'.symm hs hd').1
  exact dom_antisymm (hl.trans hl'.symm) ht ht' h2 h1

theorem binary_app {a b:List Int} (ha:binary a) (hb:binary b) : binary (a++b) := by
  induction ha with
  | nil => exact hb
  | cons hx hs ih => exact Forall.cons hx ih

theorem rated_prefix_is_block {p t:List Int} (hp:binary p) (ht:binary t) (hr:Rated p) :
    stop_len (p++t)=stop_len (all_ones p.length++t) := by
  have hs:saturate p=all_ones p.length:=(rated_iff_saturate hp).mp hr
  have hc:Chain (p++t) (all_ones p.length++t):=by rw [←hs]; exact chain_lift _ p t
  have hbin:binary (all_ones p.length++t):=binary_app (binary_repeat1 _) ht
  have hc':Chain (p++t) (saturate (all_ones p.length++t)):=chain_trans hc (chain_saturate_fuel _ _)
  have he:=saturate_unique (binary_app hp ht) hc' (saturate_fix hbin)
  unfold stop_len
  rw [he]
end CF09P093
