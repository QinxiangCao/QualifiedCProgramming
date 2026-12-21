import AUXLib.BinaryTreePredecessor

/-! The fourteen value-membership helper statements from Coq BstPred.v,
derived from the stronger generic predecessor split theorem. -/
namespace AUXLib.BinaryTree.Paths.PredecessorFacts

universe u v
variable {Key : Type u} {Value : Type v} [DecidableEq Key]
local instance valueFactsNativeEq : DecidableSetoid Key := DecidableSetoid.ofEq Key
open Tree (make_tree)

/-- Coq's node-pair constructor adapter is definitionally the same constructor
in BinaryTree.Tree, so its two membership interpretations coincide. -/
theorem tree_kv_make_tree_equiv (l : Tree Key Value) (k : Key) (v : Value)
    (r : Tree Key Value) (q : Key) (w : Value) :
    tree_kv (make_tree l k v r) q w ↔
      tree_kv (make_tree l (k, v).1 (k, v).2 r) q w := Iff.rfl

variable [LT Key]

theorem tree_kv_key_l (l : Tree Key Value) (k : Key) (v : Value)
    (r : Tree Key Value) (q : Key) (w : Value)
    (hs : SearchTree (make_tree l k v r)) (h : tree_kv l q w) : q < k :=
  hs.1 q (tree_kv_key_set h)

theorem tree_kv_key_r (l : Tree Key Value) (k : Key) (v : Value)
    (r : Tree Key Value) (q : Key) (w : Value)
    (hs : SearchTree (make_tree l k v r)) (h : tree_kv r q w) : k < q :=
  hs.2.1 q (tree_kv_key_set h)

omit [LT Key] in
theorem tree_kv_combine_tree_iff (k₀ : Key) (v₀ : Value) (tr₀ tr : Tree Key Value)
    (pt : partial_tree Key Value) (k : Key) (v : Value) :
    tree_kv (combine_tree (pt ++ [RH k₀ v₀ tr₀]) tr) k v ↔
      tree_kv (combine_tree pt tr) k v ∨ tree_kv tr₀ k v ∨ (k = k₀ ∧ v = v₀) := by
  rw [combine_tree_make_tree, tree_kv_make_tree_iff]
  constructor
  · rintro (hl | hm | hr)
    · exact Or.inr (Or.inl hl)
    · exact Or.inr (Or.inr hm)
    · exact Or.inl hr
  · rintro (hr | hl | hm)
    · exact Or.inr (Or.inr hr)
    · exact Or.inl hl
    · exact Or.inr (Or.inl hm)

theorem tree_kv_key_combine_lt (l₁ : Tree Key Value) (k₁ : Key) (v₁ : Value)
    (r₁ : Tree Key Value) (k : Key) (v : Value) (r : Tree Key Value)
    (q : Key) (w : Value)
    (hs : SearchTree (make_tree (make_tree l₁ k₁ v₁ r₁) k v r))
    (h : tree_kv (combine_tree (find_pre l₁ k₁ v₁ r₁).pt
      (find_pre l₁ k₁ v₁ r₁).l_tree) q w) : q < k :=
  tree_kv_key_l _ _ _ _ q w hs
    ((find_pre_tree_kv_split l₁ k₁ v₁ r₁ q w).2 (Or.inl h))

theorem tree_kv_key_combine_gt (l : Tree Key Value) (k₁ : Key) (v₁ : Value)
    (l₂ : Tree Key Value) (k : Key) (v : Value) (r₂ : Tree Key Value)
    (q : Key) (w : Value)
    (hs : SearchTree (make_tree l k₁ v₁ (make_tree l₂ k v r₂)))
    (h : tree_kv (combine_tree (find_pre l₂ k v r₂).pt
      (find_pre l₂ k v r₂).l_tree) q w) : k₁ < q :=
  tree_kv_key_r _ _ _ _ q w hs
    ((find_pre_tree_kv_split l₂ k v r₂ q w).2 (Or.inl h))

theorem tree_kv_pre (l : Tree Key Value) (k : Key) (v : Value)
    (r : Tree Key Value) (_hs : SearchTree (make_tree l k v r)) :
    tree_kv (make_tree l k v r) (find_pre l k v r).k (find_pre l k v r).v :=
  find_pre_key_mem l k v r

theorem tree_kv_lt_pre (hirr : ∀ x : Key, ¬ x < x)
    (l : Tree Key Value) (k : Key) (v : Value) (r : Tree Key Value)
    (q : Key) (w : Value) (_hs : SearchTree (make_tree l k v r))
    (h : tree_kv (make_tree l k v r) q w) (hlt : q < (find_pre l k v r).k) :
    tree_kv (combine_tree (find_pre l k v r).pt (find_pre l k v r).l_tree) q w := by
  rcases (find_pre_tree_kv_split l k v r q w).1 h with hrem | hpre
  · exact hrem
  · exact (hirr _ (hpre.1 ▸ hlt)).elim

theorem tree_kv_combine_make (l : Tree Key Value) (k : Key) (v : Value)
    (r : Tree Key Value) (q : Key) (w : Value)
    (_hs : SearchTree (make_tree l k v r))
    (h : tree_kv (combine_tree (find_pre l k v r).pt (find_pre l k v r).l_tree) q w) :
    tree_kv (make_tree l k v r) q w :=
  (find_pre_tree_kv_split l k v r q w).2 (Or.inl h)

theorem tree_kv_pre_max
    (htrans : ∀ {x y z : Key}, x < y → y < z → x < z)
    (hirr : ∀ x : Key, ¬ x < x)
    (l : Tree Key Value) (k : Key) (v : Value) (r : Tree Key Value)
    (q : Key) (w : Value) (hs : SearchTree (make_tree l k v r))
    (h : tree_kv (make_tree l k v r) q w) : ¬ (find_pre l k v r).k < q := by
  intro hgt
  rcases (find_pre_tree_kv_split l k v r q w).1 h with hrem | hpre
  · have hlt := find_pre_remaining_lt_key htrans l k v r hs q (tree_kv_key_set hrem)
    exact hirr q (htrans hlt hgt)
  · exact hirr _ (hpre.1 ▸ hgt)

theorem tree_kv_unique_in_pre
    (htrans : ∀ {x y z : Key}, x < y → y < z → x < z)
    (hirr : ∀ x : Key, ¬ x < x)
    (l : Tree Key Value) (k : Key) (v : Value) (r : Tree Key Value)
    (q : Key) (w : Value) (hs : SearchTree (make_tree l k v r))
    (h : tree_kv (make_tree l k v r) q w) (heq : q = (find_pre l k v r).k) :
    w = (find_pre l k v r).v := by
  rcases (find_pre_tree_kv_split l k v r q w).1 h with hrem | hpre
  · have hlt := find_pre_remaining_lt_key htrans l k v r hs q (tree_kv_key_set hrem)
    exact (hirr _ (heq ▸ hlt)).elim
  · exact hpre.2

section Delete
variable [DecidableLT Key]
variable (htrans : ∀ {x y z : Key}, x < y → y < z → x < z)
variable (hirr : ∀ x : Key, ¬ x < x)
variable (htotal : ∀ x y : Key, x < y ∨ x = y ∨ y < x)
include htrans hirr htotal

theorem tree_kv_key_l_del (l : Tree Key Value) (k : Key) (v : Value)
    (r : Tree Key Value) (q : Key) (w : Value) (target : Key)
    (hs : SearchTree (make_tree l k v r)) (h : tree_kv (tree_delete' target l) q w) : q < k :=
  tree_kv_key_l l k v r q w hs
    ((tree_delete'_tree_kv htrans hirr htotal l target q w hs.2.2.1).1 h).2

theorem tree_kv_key_r_del (l : Tree Key Value) (k : Key) (v : Value)
    (r : Tree Key Value) (q : Key) (w : Value) (target : Key)
    (hs : SearchTree (make_tree l k v r)) (h : tree_kv (tree_delete' target r) q w) : k < q :=
  tree_kv_key_r l k v r q w hs
    ((tree_delete'_tree_kv htrans hirr htotal r target q w hs.2.2.2).1 h).2

theorem tree_kv_delete_neq (tr : Tree Key Value) (k : Key) (v : Value) (target : Key)
    (hs : SearchTree tr) (h : tree_kv (tree_delete' target tr) k v) : target ≠ k := by
  have hne := ((tree_delete'_tree_kv htrans hirr htotal tr target k v hs).1 h).1
  exact fun h => hne h.symm

end Delete
end AUXLib.BinaryTree.Paths.PredecessorFacts
