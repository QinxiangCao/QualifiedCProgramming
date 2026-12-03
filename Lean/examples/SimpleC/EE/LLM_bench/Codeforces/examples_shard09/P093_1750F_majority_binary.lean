import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_saturation
namespace CF09P093
open AUXLib

theorem binary_cons_iff (x:Int) (xs:List Int) : binary (x::xs) ↔ (x=0 ∨ x=1) ∧ binary xs := by
  constructor
  · intro h
    cases h with
    | cons hx hs => exact ⟨hx,hs⟩
  · rintro ⟨hx,hs⟩
    exact Forall.cons hx hs

theorem dom_cons_tail {x y:Int} {s t:List Int} (h:dom (x::s) (y::t)) : dom s t := by
  intro k hk
  exact h (k+1) hk

theorem dom_sum {s t:List Int} (hlen:s.length=t.length) (hs:binary s) (ht:binary t) (hd:dom s t) :
    ones_count s≤ones_count t ∧ (ones_count s=ones_count t → s=t) := by
  induction s generalizing t with
  | nil =>
    have he:t=[]:=List.length_eq_zero_iff.mp hlen.symm
    subst t
    exact ⟨le_refl _,fun _ => rfl⟩
  | cons x xs ih =>
    cases t with
    | nil => simp only [List.length_cons,List.length_nil] at hlen; omega
    | cons y ys =>
      obtain ⟨hx,hxs⟩:=(binary_cons_iff x xs).mp hs
      obtain ⟨hy,hys⟩:=(binary_cons_iff y ys).mp ht
      have hxy:x≤y := by
        have hh:x=1 → y=1 := hd 0
        omega
      have hh:=ih (by simpa only [List.length_cons,Nat.add_right_cancel_iff] using hlen) hxs hys (dom_cons_tail hd)
      change x+ones_count xs≤y+ones_count ys ∧ (x+ones_count xs=y+ones_count ys → x::xs=y::ys)
      refine ⟨by omega,?_⟩
      intro he
      have hhead:x=y:=by omega
      have htail:xs=ys:=hh.2 (by omega)
      rw [hhead,htail]

theorem dom_antisymm {s t:List Int} (hlen:s.length=t.length) (hs:binary s) (ht:binary t)
    (h1:dom s t) (h2:dom t s) : s=t := by
  have ha:=dom_sum hlen hs ht h1
  have hb:=dom_sum hlen.symm ht hs h2
  exact ha.2 (by omega)

theorem dom_all_ones (s:List Int) : dom s (all_ones s.length) := by
  intro k hk
  have hr:=nth_one_lt hk
  simp only [all_ones,List.getD,List.getElem?_replicate,if_pos hr,Option.getD_some]

theorem ones_le_length {s:List Int} (hs:binary s) : ones_count s≤(s.length:Int) := by
  have hh:=dom_sum (t:=all_ones s.length) (by simp only [all_ones,List.length_replicate]) hs (binary_repeat1 _) (dom_all_ones s)
  simpa only [all_ones,ones_count_repeat1] using hh.1

theorem all_ones_of_nth (s:List Int) (h:∀k:Nat,k<s.length → s.getD k 0=1) : s=all_ones s.length := by
  induction s with
  | nil => rfl
  | cons x xs ih =>
    have hx:x=1:=h 0 (by simp only [List.length_cons]; omega)
    have htail:xs=all_ones xs.length:=ih (fun k hk => h (k+1) (by simp only [List.length_cons]; omega))
    simp only [List.length_cons,all_ones,List.replicate_succ]
    rw [hx]
    exact congrArg (List.cons 1) htail

theorem not_all_ones_sum {s:List Int} (hs:binary s) (hne:s≠all_ones s.length) : ones_count s<(s.length:Int) := by
  have hh:=dom_sum (t:=all_ones s.length) (by simp only [all_ones,List.length_replicate]) hs (binary_repeat1 _) (dom_all_ones s)
  have hle:=ones_le_length hs
  have hne':ones_count s≠(s.length:Int) := by
    intro he
    apply hne
    apply hh.2
    simpa only [all_ones,ones_count_repeat1] using he
  omega

theorem binary_zero_witness {s:List Int} (hs:binary s) (hh:ones_count s<(s.length:Int)) :
    ∃k:Nat,k<s.length ∧ s.getD k 0=0 := by
  by_contra hn
  have hones:s=all_ones s.length := by
    apply all_ones_of_nth
    intro k hk
    have hv:=binary_nth hs k
    by_cases he:s.getD k 0=0
    · exact False.elim (hn ⟨k,hk,he⟩)
    · tauto
  have he:ones_count s=(s.length:Int) := by
    calc
      ones_count s=ones_count (all_ones s.length) := congrArg ones_count hones
      _ = (s.length:Int) := ones_count_repeat1 _
  omega
end CF09P093
