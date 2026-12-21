import AUXLib.BinaryTreePredecessor

/-! The first thirteen named predecessor helper lemmas of Coq
`PredModule/BstPred.v`. Set inclusion is pointwise implication; set equality
is `set_equiv`. Native key equality is local, and no integer/key representation
or address layout is assumed. -/
namespace AUXLib.BinaryTree.Paths.PredecessorFacts

universe u v
variable {Key : Type u} {Value : Type v}
variable [DecidableEq Key]
local instance : DecidableSetoid Key := DecidableSetoid.ofEq Key

section Inclusion
variable [LT Key]

omit [DecidableEq Key] in
theorem keys_inclusion_lt1 (ks1 ks2 : KeySet Key) (k : Key)
    (hsub : ∀ q, ks1 q → ks2 q) (hlt : keys_key_lt ks2 k) :
    keys_key_lt ks1 k := fun q hq => hlt q (hsub q hq)

omit [DecidableEq Key] in
theorem keys_inclusion_lt2 (ks1 ks2 : KeySet Key) (k : Key)
    (hsub : ∀ q, ks1 q → ks2 q) (hlt : key_keys_lt k ks2) :
    key_keys_lt k ks1 := fun q hq => hlt q (hsub q hq)

end Inclusion

theorem make_tree_keys_include (k : Key) (v : Value)
    (l r l' r' : Tree Key Value)
    (hl : ∀ q, key_set l q → key_set l' q)
    (hr : ∀ q, key_set r q → key_set r' q) :
    ∀ q, key_set (.make_tree l k v r) q → key_set (.make_tree l' k v r') q := by
  intro q hq
  rcases hq with hlq | heq | hrq
  · exact Or.inl (hl q hlq)
  · exact Or.inr (Or.inl heq)
  · exact Or.inr (Or.inr (hr q hrq))

theorem key_set_combine_tree_app (pt : partial_tree Key Value) (tr : Tree Key Value)
    (k : Key) (v : Value) (tr' : Tree Key Value) :
    set_equiv (key_set (combine_tree (pt ++ [RH k v tr']) tr))
      (set_union (set_union (key_set (combine_tree pt tr)) (Sets_singleton_setoid k))
        (key_set tr')) := by
  rw [combine_tree_make_tree]
  intro q
  change (key_set tr' q ∨ q = k ∨ key_set (combine_tree pt tr) q) ↔
    (key_set (combine_tree pt tr) q ∨ q = k) ∨ key_set tr' q
  constructor
  · rintro (hleft | heq | hright)
    · exact Or.inr hleft
    · exact Or.inl (Or.inr heq)
    · exact Or.inl (Or.inl hright)
  · rintro ((hright | heq) | hleft)
    · exact Or.inr (Or.inr hright)
    · exact Or.inr (Or.inl heq)
    · exact Or.inl hleft

theorem key_set_combine_tree_find_pre (l : Tree Key Value) (k : Key) (v : Value)
    (r : Tree Key Value) :
    let res := find_pre l k v r
    set_equiv
      (set_union (key_set (combine_tree res.pt res.l_tree)) (Sets_singleton_setoid res.k))
      (set_union (set_union (key_set l) (key_set r)) (Sets_singleton_setoid k)) := by
  dsimp only
  intro q
  change
    (key_set (combine_tree (find_pre l k v r).pt (find_pre l k v r).l_tree) q ∨
      q = (find_pre l k v r).k) ↔ (key_set l q ∨ key_set r q) ∨ q = k
  have split : key_set (.make_tree l k v r) q ↔
      key_set (combine_tree (find_pre l k v r).pt (find_pre l k v r).l_tree) q ∨
        q = (find_pre l k v r).k := by
    constructor
    · intro hq
      rcases key_set_tree_kv_exists.mp hq with ⟨w, hw⟩
      rcases (find_pre_tree_kv_split l k v r q w).mp hw with hrem | hpre
      · exact Or.inl (tree_kv_key_set hrem)
      · exact Or.inr hpre.1
    · rintro (hrem | hpre)
      · exact find_pre_remaining_key_subset l k v r q hrem
      · subst q
        exact tree_kv_key_set (find_pre_key_mem l k v r)
  constructor
  · intro hq
    rcases split.mpr hq with hl | heq | hr
    · exact Or.inl (Or.inl hl)
    · exact Or.inr heq
    · exact Or.inl (Or.inr hr)
  · rintro ((hl | hr) | heq)
    · exact split.mp (Or.inl hl)
    · exact split.mp (Or.inr (Or.inr hr))
    · exact split.mp (Or.inr (Or.inl heq))

theorem key_set_in_root (l : Tree Key Value) (k : Key) (v : Value) (r : Tree Key Value) :
    key_set (.make_tree l k v r) k := Or.inr (Or.inl rfl)

variable [LT Key]

theorem pre_key_subset_tree (l : Tree Key Value) (k : Key) (v : Value)
    (r : Tree Key Value) (_hst : SearchTree (.make_tree l k v r)) :
    key_set (.make_tree l k v r) (find_pre l k v r).k :=
  tree_kv_key_set (find_pre_key_mem l k v r)

theorem pre_key_lt_root (l : Tree Key Value) (k : Key) (v : Value)
    (r : Tree Key Value) (root : Key) (rootValue : Value) (sibling : Tree Key Value)
    (hst : SearchTree (.make_tree (.make_tree l k v r) root rootValue sibling)) :
    (find_pre l k v r).k < root :=
  hst.1 _ (pre_key_subset_tree l k v r hst.2.2.1)

theorem pre_key_gt_root (l : Tree Key Value) (k : Key) (v : Value)
    (r : Tree Key Value) (root : Key) (rootValue : Value) (sibling : Tree Key Value)
    (hst : SearchTree (.make_tree sibling root rootValue (.make_tree l k v r))) :
    root < (find_pre l k v r).k :=
  hst.2.1 _ (pre_key_subset_tree l k v r hst.2.2.2)

theorem pre_key_gt_left_tr_key
    (htrans : ∀ {x y z : Key}, x < y → y < z → x < z)
    (l : Tree Key Value) (k : Key) (v : Value) (r : Tree Key Value)
    (hst : SearchTree (.make_tree l k v r)) :
    keys_key_lt
      (key_set (combine_tree (find_pre l k v r).pt (find_pre l k v r).l_tree))
      (find_pre l k v r).k :=
  find_pre_remaining_lt_key htrans l k v r hst

theorem rt_key_lt_combine_pre (root : Key) (rootValue : Value) (sibling : Tree Key Value)
    (k : Key) (v : Value) (l r : Tree Key Value)
    (hst : SearchTree (.make_tree sibling root rootValue (.make_tree l k v r))) :
    key_keys_lt root
      (key_set (combine_tree (find_pre l k v r).pt (find_pre l k v r).l_tree)) := by
  intro q hq
  exact hst.2.1 q (find_pre_remaining_key_subset l k v r q hq)

theorem searchtree_pre_combine (l : Tree Key Value) (k : Key) (v : Value)
    (r : Tree Key Value) (hst : SearchTree (.make_tree l k v r)) :
    SearchTree (combine_tree (find_pre l k v r).pt (find_pre l k v r).l_tree) :=
  find_pre_remaining_SearchTree l k v r hst

variable [DecidableLT Key]

/-- The source keeps SearchTree as an input, but set inclusion itself does not
need irreflexivity, transitivity or totality of the comparison relation. -/
theorem delete_keys_include (x : Key) (tr : Tree Key Value) (hst : SearchTree tr) :
    ∀ q, key_set (tree_delete' x tr) q → key_set tr q := by
  induction tr with
  | empty =>
    intro q hq
    exact hq
  | make_tree l k v r ihl ihr =>
    intro q hq
    by_cases hlt : x < k
    · rw [tree_delete'.eq_def] at hq
      dsimp only at hq
      simp only [hlt, if_pos] at hq
      exact make_tree_keys_include k v (tree_delete' x l) r l r
        (ihl hst.2.2.1) (fun _ h => h) q hq
    · by_cases heq : x = k
      · cases l with
        | empty =>
          rw [tree_delete'_make_tree_eq_empty x k v r hlt heq] at hq
          exact Or.inr (Or.inr hq)
        | make_tree ll lk lv lr =>
          rw [tree_delete'_make_tree_eq_node x k lk v lv r ll lr hlt heq] at hq
          rcases hq with hrem | hpre | hr
          · exact Or.inl (find_pre_remaining_key_subset ll lk lv lr q hrem)
          · have heq' : q = (find_pre ll lk lv lr).k := hpre
            subst q
            exact Or.inl (tree_kv_key_set (find_pre_key_mem ll lk lv lr))
          · exact Or.inr (Or.inr hr)
      · rw [tree_delete'.eq_def] at hq
        dsimp only at hq
        simp only [hlt, heq, if_false] at hq
        exact make_tree_keys_include k v l (tree_delete' x r) l r
          (fun _ h => h) (ihr hst.2.2.2) q hq

end AUXLib.BinaryTree.Paths.PredecessorFacts
