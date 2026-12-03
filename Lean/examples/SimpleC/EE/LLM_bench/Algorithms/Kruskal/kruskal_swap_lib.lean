import SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_sort_lib
namespace KruskalUnionFind
open AUXLib

private theorem replace_nth_app_left (l r : List Int) (n : Nat) (a : Int) (hn : n<l.length) :
    replace_nth n (l++r) a=replace_nth n l a++r := by
  induction l generalizing n with
  | nil => simp only [List.length_nil] at hn; omega
  | cons x xs ih =>
    cases n with
    | zero => rfl
    | succ n =>
      simp only [List.cons_append,replace_nth]
      congr 1
      exact ih n (by simpa only [List.length_cons,Nat.succ_lt_succ_iff] using hn)

theorem replace_app_left (l r : List Int) (i a : Int) (hi : 0≤i ∧ i<Zlength l) :
    replace_Znth i a (l++r)=replace_Znth i a l++r := by
  apply replace_nth_app_left
  have hh : i<(l.length:Int) := hi.2
  omega

theorem split_replace_merge (l : List Int) (lo hi n a b : Int)
    (hlo : 0≤lo ∧ lo<hi) (hhi : hi<n) (hlen : Zlength l=n) :
    replace_Znth lo a (sublist 0 hi l) ++ replace_Znth 0 b (sublist hi n l)=
    replace_Znth hi b (replace_Znth lo a l) := by
  have hparts : l=sublist 0 hi l++sublist hi n l := by
    rw [← sublist_split 0 n hi l (by omega) (by omega),sublist_self l n hlen.symm]
  have hp : Zlength (sublist 0 hi l)=hi := by
    simp only [Zlength,sublist,Int.toNat_zero,List.drop_zero,List.length_take]
    have hn : hi.toNat≤l.length := by have hh : (l.length:Int)=n := hlen; omega
    rw [Nat.min_eq_left hn,Int.ofNat_eq_coe,Int.toNat_of_nonneg (by omega)]
  have hin : replace_Znth lo a l=replace_Znth lo a (sublist 0 hi l)++sublist hi n l := by
    conv_lhs => rw [hparts]
    exact replace_app_left _ _ lo a (by omega)
  have hp' : Zlength (replace_Znth lo a (sublist 0 hi l))=hi :=
    (Zlength_replace_Znth ..).trans hp
  rw [hin,replace_Znth_app_r hi b _ _ (by omega),
    replace_Znth_nothing hi _ b (by omega),hp',Int.sub_self]
theorem swap_other (l : List Int) (i j k d : Int)
    (hi : 0≤i ∧ i<Zlength l) (hj : 0≤j ∧ j<Zlength l)
    (hk : 0≤k) (hki : k≠i) (hkj : k≠j) :
    Znth k (swap l i j d) d=Znth k l d := by
  by_cases hlt : k<Zlength l
  · rw [swap_lookup l i j k d hi hj ⟨hk,hlt⟩,if_neg hki,if_neg hkj]
  · have overflow : ∀xs:List Int, Zlength xs≤k → Znth k xs d=d := by
      intro xs hx
      have hn : ¬k.toNat<xs.length := by have hh : (xs.length:Int)≤k := hx; omega
      simp only [Znth,List.getD,List.getElem?_eq_none (by omega : xs.length≤k.toNat),Option.getD_none]
    rw [overflow (swap l i j d) (by rw [swap_length]; omega),overflow l (by omega)]

theorem outside_swap (bu bv bw bo cu cv cw co : List Int) (left right i j : Int)
    (hs : same_outside_edge_arrays_range bu bv bw bo cu cv cw co left right)
    (huv : Zlength cu=Zlength cv) (hvw : Zlength cv=Zlength cw) (hwo : Zlength cw=Zlength co)
    (hi : 0≤i ∧ i<Zlength cu) (hj : 0≤j ∧ j<Zlength cu)
    (hir : left≤i ∧ i≤right) (hjr : left≤j ∧ j≤right) :
    same_outside_edge_arrays_range bu bv bw bo (swap cu i j 0) (swap cv i j 0)
      (swap cw i j 0) (swap co i j (-1)) left right := by
  intro k hk hout
  rw [swap_other cu i j k 0 hi hj hk (by omega) (by omega),
    swap_other cv i j k 0 (by omega) (by omega) hk (by omega) (by omega),
    swap_other cw i j k 0 (by omega) (by omega) hk (by omega) (by omega),
    swap_other co i j k (-1) (by omega) (by omega) hk (by omega) (by omega)]
  exact hs k hk hout
end KruskalUnionFind
