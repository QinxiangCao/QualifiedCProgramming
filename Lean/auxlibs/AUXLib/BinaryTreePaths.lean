import AUXLib.BinaryTree

/-!
Generic tree paths and predecessor deletion from `PredModule/BstPred.v`.
The head of a path is the frame immediately surrounding its hole. Consequently
paths are consumed from the inside out; appending a frame adds an outer parent.
No address layout or fixed key/value type enters this mathematical layer.
-/

namespace AUXLib.BinaryTree.Paths

universe u v

variable {Key : Type u} {Value : Type v}

inductive half_tree (Key : Type u) (Value : Type v) : Type (max u v) where
  | LH (k : Key) (v : Value) (right : Tree Key Value)
  | RH (k : Key) (v : Value) (left : Tree Key Value)
  deriving Repr

export half_tree (LH RH)

abbrev partial_tree (Key : Type u) (Value : Type v) := List (half_tree Key Value)

def combine_tree : partial_tree Key Value → Tree Key Value → Tree Key Value
  | [], tr => tr
  | LH k v r :: pt, tr => combine_tree pt (.make_tree tr k v r)
  | RH k v l :: pt, tr => combine_tree pt (.make_tree l k v tr)

def empty_partial_tree : partial_tree Key Value := []

theorem combine_tree_nil (tr : Tree Key Value) : combine_tree [] tr = tr := rfl

theorem combine_tree_LH (pt : partial_tree Key Value) (k : Key) (v : Value)
    (r tr : Tree Key Value) :
    combine_tree (LH k v r :: pt) tr = combine_tree pt (.make_tree tr k v r) := rfl

theorem combine_tree_RH (pt : partial_tree Key Value) (k : Key) (v : Value)
    (l tr : Tree Key Value) :
    combine_tree (RH k v l :: pt) tr = combine_tree pt (.make_tree l k v tr) := rfl

theorem combine_tree_empty_partial_tree (tr : Tree Key Value) :
    combine_tree empty_partial_tree tr = tr := rfl

theorem combine_tree_append (pt₁ pt₂ : partial_tree Key Value)
    (tr : Tree Key Value) :
    combine_tree (pt₁ ++ pt₂) tr = combine_tree pt₂ (combine_tree pt₁ tr) := by
  induction pt₁ generalizing tr with
  | nil => rfl
  | cons h pt ih =>
      cases h <;> simp only [List.cons_append, combine_tree] <;> apply ih

theorem combine_tree_make_tree (pt : partial_tree Key Value) (k : Key) (v : Value)
    (l tr : Tree Key Value) :
    combine_tree (pt ++ [RH k v l]) tr = .make_tree l k v (combine_tree pt tr) := by
  rw [combine_tree_append]
  rfl

theorem combine_tree_make_tree_left (pt : partial_tree Key Value) (k : Key) (v : Value)
    (r tr : Tree Key Value) :
    combine_tree (pt ++ [LH k v r]) tr = .make_tree (combine_tree pt tr) k v r := by
  rw [combine_tree_append]
  rfl

theorem combine_tree_pt_assoc (pt₁ pt₂ : partial_tree Key Value)
    (tr : Tree Key Value) :
    combine_tree pt₁ (combine_tree pt₂ tr) = combine_tree (pt₂ ++ pt₁) tr :=
  (combine_tree_append pt₂ pt₁ tr).symm

namespace get_right_most

structure result (Key : Type u) (Value : Type v) : Type (max u v) where
  pt : partial_tree Key Value
  k : Key
  v : Value
  l_tree : Tree Key Value
  deriving Repr

end get_right_most

def find_pre (t_left : Tree Key Value) (k₀ : Key) (v₀ : Value) :
    Tree Key Value → get_right_most.result Key Value
  | .empty => ⟨[], k₀, v₀, t_left⟩
  | .make_tree a y w b =>
      let res := find_pre a y w b
      ⟨res.pt ++ [RH k₀ v₀ t_left], res.k, res.v, res.l_tree⟩

theorem find_pre_empty (l : Tree Key Value) (k : Key) (v : Value) :
    find_pre l k v .empty = ⟨[], k, v, l⟩ := rfl

theorem find_pre_make_tree (l a b : Tree Key Value) (k y : Key) (v w : Value) :
    find_pre l k v (.make_tree a y w b) =
      let res := find_pre a y w b
      ⟨res.pt ++ [RH k v l], res.k, res.v, res.l_tree⟩ := rfl

/-- Filling the returned path with the complete predecessor node reconstructs
the original input tree, without any search-tree or ordering assumptions. -/
theorem find_pre_reconstruct (l : Tree Key Value) (k : Key) (v : Value)
    (r : Tree Key Value) :
    let res := find_pre l k v r
    combine_tree res.pt (.make_tree res.l_tree res.k res.v .empty) =
      .make_tree l k v r := by
  induction r generalizing l k v with
  | empty => rfl
  | make_tree a y w b iha ihb =>
      simp only [find_pre]
      rw [combine_tree_make_tree, ihb]

/-- Every frame returned by predecessor search follows a right-child edge. -/
theorem find_pre_right_frames (l : Tree Key Value) (k : Key) (v : Value)
    (r : Tree Key Value) :
    ∀ h ∈ (find_pre l k v r).pt,
      ∃ (k' : Key) (v' : Value) (l' : Tree Key Value), h = RH k' v' l' := by
  induction r generalizing l k v with
  | empty => simp [find_pre]
  | make_tree a y w b iha ihb =>
      intro h hh
      simp only [find_pre, List.mem_append, List.mem_singleton] at hh
      rcases hh with hh | hh
      · exact ihb a y w h hh
      · exact ⟨k, v, l, hh⟩

/- `BstKeyValueSig` uses native equality. As in the existing generic
`BinaryTree.delete`, comparison is compiled to LT / EQ / remaining branch.
The order laws are proof obligations for correctness, not computational
arguments required by this recursive definition. -/
def tree_delete' [LT Key] [DecidableEq Key] [DecidableLT Key]
    (x : Key) : Tree Key Value → Tree Key Value
  | .empty => .empty
  | .make_tree a y v b =>
      if x < y then .make_tree (tree_delete' x a) y v b
      else if x = y then
        match a with
        | .empty => b
        | .make_tree c z w d =>
            let res := find_pre c z w d
            .make_tree (combine_tree res.pt res.l_tree) res.k res.v b
      else .make_tree a y v (tree_delete' x b)

theorem tree_delete'_empty [LT Key] [DecidableEq Key] [DecidableLT Key]
    (x : Key) : tree_delete' x (Tree.empty : Tree Key Value) = .empty := rfl

theorem tree_delete'_make_tree_lt [LT Key] [DecidableEq Key] [DecidableLT Key]
    (x y : Key) (v : Value) (a b : Tree Key Value) (hlt : x < y) :
    tree_delete' x (.make_tree a y v b) = .make_tree (tree_delete' x a) y v b := by
  rw [tree_delete'.eq_def]
  dsimp only
  rw [if_pos hlt]

theorem tree_delete'_make_tree_eq_empty [LT Key] [DecidableEq Key] [DecidableLT Key]
    (x y : Key) (v : Value) (b : Tree Key Value) (hlt : ¬ x < y) (heq : x = y) :
    tree_delete' x (.make_tree .empty y v b) = b := by
  rw [tree_delete'.eq_def]
  dsimp only
  rw [if_neg hlt, if_pos heq]

theorem tree_delete'_make_tree_eq_node [LT Key] [DecidableEq Key] [DecidableLT Key]
    (x y z : Key) (v w : Value) (b c d : Tree Key Value)
    (hlt : ¬ x < y) (heq : x = y) :
    tree_delete' x (.make_tree (.make_tree c z w d) y v b) =
      let res := find_pre c z w d
      .make_tree (combine_tree res.pt res.l_tree) res.k res.v b := by
  rw [tree_delete'.eq_def]
  dsimp only
  rw [if_neg hlt, if_pos heq]

theorem tree_delete'_make_tree_gt [LT Key] [DecidableEq Key] [DecidableLT Key]
    (x y : Key) (v : Value) (a b : Tree Key Value) (hlt : ¬ x < y) (hne : x ≠ y) :
    tree_delete' x (.make_tree a y v b) = .make_tree a y v (tree_delete' x b) := by
  rw [tree_delete'.eq_def]
  dsimp only
  rw [if_neg hlt, if_neg hne]

end AUXLib.BinaryTree.Paths
