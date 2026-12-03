import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_binary
namespace CF09P093
open AUXLib

theorem fill_from_nth (s:List Int) (k i j n:Nat) (hn:n<s.length) :
    (fill_from k i j s).getD n 0=if i≤k+n ∧ k+n≤j then 1 else s.getD n 0 := by
  induction s generalizing k n with
  | nil => simp only [List.length_nil] at hn; omega
  | cons x xs ih =>
    cases n with
    | zero => simp only [fill_from,List.getD_cons_zero,Nat.add_zero]
    | succ n =>
      rw [fill_from,List.getD_cons_succ,ih (k+1) n (by simp only [List.length_cons] at hn; omega)]
      have he:k+1+n=k+(n+1):=by omega
      rw [he,List.getD_cons_succ]

theorem fill_nth (s:List Int) (i j n:Nat) (hn:n<s.length) :
    (fill s i j).getD n 0=if i≤n ∧ n≤j then 1 else s.getD n 0 := by
  simpa only [Nat.zero_add] using fill_from_nth s 0 i j n hn

theorem fill_binary {s:List Int} (i j:Nat) (hs:binary s) : binary (fill s i j) := by
  apply nth_binary
  intro k hk
  rw [fill_length] at hk
  rw [fill_nth s i j k hk]
  split_ifs
  · exact Or.inr rfl
  · exact binary_nth hs k

theorem dom_fill (s:List Int) (i j:Nat) : dom s (fill s i j) := by
  intro k hk
  rw [fill_nth s i j k (nth_one_lt hk)]
  split_ifs <;> first | rfl | exact hk

theorem window_length (s:List Int) (i j:Nat) (hj:j+1≤s.length) : (window s i j).length=j+1-i := by
  simp only [window,List.length_take,List.length_drop]
  omega

theorem window_nth (s:List Int) (i j k:Nat) (hk:k<j+1-i) :
    (window s i j).getD k 0=s.getD (i+k) 0 := by
  simp only [window,List.getD,List.getElem?_take_of_lt hk,List.getElem?_drop]

theorem binary_drop (s:List Int) (n:Nat) (hs:binary s) : binary (s.drop n) := by
  apply nth_binary
  intro k hk
  simp only [List.getD,List.getElem?_drop]
  exact binary_nth hs (n+k)

theorem binary_take (s:List Int) (n:Nat) (hs:binary s) : binary (s.take n) := by
  apply nth_binary
  intro k hk
  have hkn:k<n:=by simp only [List.length_take] at hk; omega
  simp only [List.getD,List.getElem?_take_of_lt hkn]
  exact binary_nth hs k

theorem window_binary {s:List Int} (i j:Nat) (hs:binary s) : binary (window s i j) :=
  binary_take _ _ (binary_drop s i hs)

theorem window_dom {s t:List Int} {i j:Nat} (hj:j+1≤s.length) (hjt:j+1≤t.length)
    (hd:dom s t) : dom (window s i j) (window t i j) := by
  intro k hk
  have hr:=nth_one_lt hk
  rw [window_length s i j hj] at hr
  rw [window_nth s i j k hr] at hk
  rw [window_nth t i j k hr]
  exact hd (i+k) hk
end CF09P093
