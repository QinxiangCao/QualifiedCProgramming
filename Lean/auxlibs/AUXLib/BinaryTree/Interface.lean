import AUXLib.ListLib

/-! Abstract interfaces from AUXLib/BinaryTree.v: NODE_SIG, BIN_TREE_SIG,
VALUE_SIG, and BinaryTreeBasic. The concrete BST dependency slice is separate. -/

namespace AUXLib.BinaryTree

universe u v w

structure NODE_SIG where
  t : Type u

structure BIN_TREE_SIG (Node : NODE_SIG.{u}) where
  t : Type v
  empty : t
  make_tree : Node.t → t → t → t
  t_ind : ∀ P : t → Prop, P empty →
    (∀ n l, P l → ∀ r, P r → P (make_tree n l r)) → ∀ tr, P tr
  t_rec : ∀ P : t → Type, P empty →
    (∀ n l, P l → ∀ r, P r → P (make_tree n l r)) → ∀ tr, P tr
  t_rect : ∀ P : t → Type w, P empty →
    (∀ n l, P l → ∀ r, P r → P (make_tree n l r)) → ∀ tr, P tr
  t_rec_empty : ∀ P f1 f2, t_rec P f1 f2 empty = f1
  t_rec_make_tree : ∀ P f1 f2 n tr1 tr2,
    t_rec P f1 f2 (make_tree n tr1 tr2) =
      f2 n tr1 (t_rec P f1 f2 tr1) tr2 (t_rec P f1 f2 tr2)
  t_rect_empty : ∀ P f1 f2, t_rect P f1 f2 empty = f1
  t_rect_make_tree : ∀ P f1 f2 n tr1 tr2,
    t_rect P f1 f2 (make_tree n tr1 tr2) =
      f2 n tr1 (t_rect P f1 f2 tr1) tr2 (t_rect P f1 f2 tr2)

namespace BIN_TREE_SIG

variable {Node : NODE_SIG.{u}} (BinTree : BIN_TREE_SIG.{u, v, w} Node)

def t_case (P : BinTree.t → Type) (f1 : P BinTree.empty)
    (f2 : ∀ n l r, P (BinTree.make_tree n l r)) (tr : BinTree.t) : P tr :=
  BinTree.t_rec P f1 (fun n l _ r _ => f2 n l r) tr

def t_caset (P : BinTree.t → Type w) (f1 : P BinTree.empty)
    (f2 : ∀ n l r, P (BinTree.make_tree n l r)) (tr : BinTree.t) : P tr :=
  BinTree.t_rect P f1 (fun n l _ r _ => f2 n l r) tr

theorem t_case_empty (P : BinTree.t → Type) (f1 : P BinTree.empty)
    (f2 : ∀ n l r, P (BinTree.make_tree n l r)) :
    BinTree.t_case P f1 f2 BinTree.empty = f1 := BinTree.t_rec_empty _ _ _

theorem t_case_make_tree (P : BinTree.t → Type) (f1 : P BinTree.empty)
    (f2 : ∀ n l r, P (BinTree.make_tree n l r)) (n : Node.t) (tr1 tr2 : BinTree.t) :
    BinTree.t_case P f1 f2 (BinTree.make_tree n tr1 tr2) = f2 n tr1 tr2 :=
  BinTree.t_rec_make_tree _ _ _ _ _ _

theorem t_caset_empty (P : BinTree.t → Type w) (f1 : P BinTree.empty)
    (f2 : ∀ n l r, P (BinTree.make_tree n l r)) :
    BinTree.t_caset P f1 f2 BinTree.empty = f1 := BinTree.t_rect_empty _ _ _

theorem t_caset_make_tree (P : BinTree.t → Type w) (f1 : P BinTree.empty)
    (f2 : ∀ n l r, P (BinTree.make_tree n l r)) (n : Node.t) (tr1 tr2 : BinTree.t) :
    BinTree.t_caset P f1 f2 (BinTree.make_tree n tr1 tr2) = f2 n tr1 tr2 :=
  BinTree.t_rect_make_tree _ _ _ _ _ _

end BIN_TREE_SIG

structure VALUE_SIG (Node : NODE_SIG.{u}) where
  t : Type v
  of_node : Node.t → t
  eq_dec : ∀ x y : t, Decidable (x = y)

namespace BinaryTreeBasic

variable {Node : NODE_SIG.{u}} (BinTree : BIN_TREE_SIG.{u, v, max u w} Node)

-- ULift preserves independent node and motive universes without restricting Node.t.
def elements (tr : BinTree.t) : List Node.t :=
  (BinTree.t_rect (fun _ => ULift.{w} (List Node.t)) ⟨[]⟩
    (fun n _ l _ r => ⟨n :: l.down ++ r.down⟩) tr).down

theorem elements_empty : elements BinTree BinTree.empty = [] := by
  unfold elements
  rw [BinTree.t_rect_empty]

private theorem elements_make_tree_eq (n : Node.t) (l r : BinTree.t) :
    elements BinTree (BinTree.make_tree n l r) =
      n :: elements BinTree l ++ elements BinTree r := by
  unfold elements
  rw [BinTree.t_rect_make_tree]

theorem elements_make_tree (n : Node.t) (l r : BinTree.t) (n0 : Node.t) :
    AUXLib.In n0 (elements BinTree (BinTree.make_tree n l r)) ↔
      n = n0 ∨ AUXLib.In n0 (elements BinTree l) ∨ AUXLib.In n0 (elements BinTree r) := by
  simp [elements_make_tree_eq, AUXLib.In, eq_comm]

def In (n : Node.t) (tr : BinTree.t) : Prop := AUXLib.In n (elements BinTree tr)

theorem not_in_empty (n : Node.t) : ¬In BinTree n BinTree.empty := by
  simp [In, elements_empty, AUXLib.In]

theorem in_empty_iff (n : Node.t) : In BinTree n BinTree.empty ↔ False :=
  ⟨fun h => not_in_empty BinTree n h, False.elim⟩

theorem in_make_tree_iff (n : Node.t) (l r : BinTree.t) (n0 : Node.t) :
    In BinTree n0 (BinTree.make_tree n l r) ↔
      n = n0 ∨ In BinTree n0 l ∨ In BinTree n0 r := elements_make_tree BinTree n l r n0

theorem forall_in_empty (P : Node.t → Prop) :
    (∀ n, In BinTree n BinTree.empty → P n) ↔ True := by
  constructor
  · intro _; trivial
  · intro _ n h
    exact (not_in_empty BinTree n h).elim

theorem forall_in_make_tree (P : Node.t → Prop) (n : Node.t) (l r : BinTree.t) :
    (∀ n0, In BinTree n0 (BinTree.make_tree n l r) → P n0) ↔
      P n ∧ (∀ n0, In BinTree n0 l → P n0) ∧ (∀ n0, In BinTree n0 r → P n0) := by
  constructor
  · intro h
    exact ⟨h n ((in_make_tree_iff BinTree n l r n).mpr (Or.inl rfl)),
      fun n0 hn => h n0 ((in_make_tree_iff BinTree n l r n0).mpr (Or.inr (Or.inl hn))),
      fun n0 hn => h n0 ((in_make_tree_iff BinTree n l r n0).mpr (Or.inr (Or.inr hn)))⟩
  · rintro ⟨hn, hl, hr⟩ n0 h
    rcases (in_make_tree_iff BinTree n l r n0).mp h with he | he | he
    · exact he ▸ hn
    · exact hl n0 he
    · exact hr n0 he

end BinaryTreeBasic

end AUXLib.BinaryTree
