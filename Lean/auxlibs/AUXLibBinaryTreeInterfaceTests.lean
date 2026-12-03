import AUXLib.BinaryTree.Interface
import Lean

set_option warningAsError true

open AUXLib.BinaryTree

universe u v w

private inductive NodeTree (A : Type u) where
  | empty
  | node (a : A) (left right : NodeTree A)

private def nodeRec {A : Type u} {P : NodeTree A → Sort w} (h0 : P .empty)
    (hs : ∀ n l, P l → ∀ r, P r → P (.node n l r)) : ∀ tr, P tr
  | .empty => h0
  | .node a l r => hs a l (nodeRec h0 hs l) r (nodeRec h0 hs r)

private def model (A : Type u) : BIN_TREE_SIG.{u, u, w} ⟨A⟩ where
  t := NodeTree A
  empty := .empty
  make_tree := .node
  t_ind := fun _ h0 hs => nodeRec h0 hs
  t_rec := fun _ h0 hs => nodeRec h0 hs
  t_rect := fun _ h0 hs => nodeRec h0 hs
  t_rec_empty := fun _ _ _ => rfl
  t_rec_make_tree := fun _ _ _ _ _ _ => rfl
  t_rect_empty := fun _ _ _ => rfl
  t_rect_make_tree := fun _ _ _ _ _ _ => rfl

private def liftedModel (A : Type u) : BIN_TREE_SIG.{u, max u v, w} ⟨A⟩ where
  t := ULift.{v} (NodeTree A)
  empty := ⟨.empty⟩
  make_tree := fun n l r => ⟨.node n l.down r.down⟩
  t_ind := fun P h0 hs tr => nodeRec (P := fun x => P ⟨x⟩) h0
    (fun n l hl r hr => hs n ⟨l⟩ hl ⟨r⟩ hr) tr.down
  t_rec := fun P h0 hs tr => nodeRec (P := fun x => P ⟨x⟩) h0
    (fun n l hl r hr => hs n ⟨l⟩ hl ⟨r⟩ hr) tr.down
  t_rect := fun P h0 hs tr => nodeRec (P := fun x => P ⟨x⟩) h0
    (fun n l hl r hr => hs n ⟨l⟩ hl ⟨r⟩ hr) tr.down
  t_rec_empty := fun _ _ _ => rfl
  t_rec_make_tree := fun _ _ _ _ _ _ => rfl
  t_rect_empty := fun _ _ _ => rfl
  t_rect_make_tree := fun _ _ _ _ _ _ => rfl

example : BinaryTreeBasic.elements (liftedModel.{0, 3, 4} Nat)
    ⟨.node 7 .empty .empty⟩ = [7] := rfl

example : BinaryTreeBasic.elements (model Int)
    (.node 2 (.node 1 .empty .empty) (.node 3 .empty .empty)) = [2, 1, 3] := rfl

example : (model Nat).t_case (fun _ => Nat) 0 (fun x _ _ => x)
    (.node 5 .empty .empty) = 5 := rfl

example : (model.{3, 4} (Type 2)).t_caset (fun _ => Type 3) PUnit (fun x _ _ => ULift.{3} x)
    (.node (ULift.{2} Nat) .empty .empty) = ULift.{3} (ULift.{2} Nat) := rfl

example {Node : NODE_SIG.{u}} (T : BIN_TREE_SIG.{u, v, max u w} Node)
    (n : Node.t) (l r : T.t) (n0 : Node.t) :
    AUXLib.In n0 (BinaryTreeBasic.elements T (T.make_tree n l r)) ↔
      n = n0 ∨ AUXLib.In n0 (BinaryTreeBasic.elements T l) ∨
      AUXLib.In n0 (BinaryTreeBasic.elements T r) := BinaryTreeBasic.elements_make_tree T n l r n0

example {Node : NODE_SIG.{u}} (T : BIN_TREE_SIG.{u, v, max u w} Node)
    (n : Node.t) (l r : T.t) (n0 : Node.t) :
    BinaryTreeBasic.In T n0 (T.make_tree n l r) ↔
      n = n0 ∨ BinaryTreeBasic.In T n0 l ∨ BinaryTreeBasic.In T n0 r :=
  BinaryTreeBasic.in_make_tree_iff T n l r n0

example {Node : NODE_SIG.{u}} (T : BIN_TREE_SIG.{u, v, max u w} Node) (P : Node.t → Prop) :
    (∀ n, BinaryTreeBasic.In T n T.empty → P n) ↔ True := BinaryTreeBasic.forall_in_empty T P

example {Node : NODE_SIG.{u}} (T : BIN_TREE_SIG.{u, v, w} Node)
    (P : T.t → Type w) (h0 : P T.empty)
    (hs : ∀ n l, P l → ∀ r, P r → P (T.make_tree n l r)) : ∀ tr, P tr :=
  T.t_rect P h0 hs

example {Node : NODE_SIG.{u}} (T : BIN_TREE_SIG.{u, v, w} Node)
    (P : T.t → Prop) (h0 : P T.empty)
    (hs : ∀ n l, P l → ∀ r, P r → P (T.make_tree n l r)) : ∀ tr, P tr :=
  T.t_ind P h0 hs

example : NODE_SIG.{3} := ⟨Type 2⟩
example : VALUE_SIG.{3, 0} ⟨Type 2⟩ :=
  { t := Int, of_node := fun _ => 0, eq_dec := fun _ _ => inferInstance }

#check NODE_SIG.mk
#check NODE_SIG.t
#check BIN_TREE_SIG.mk
#check BIN_TREE_SIG.t
#check BIN_TREE_SIG.empty
#check BIN_TREE_SIG.make_tree
#check BIN_TREE_SIG.t_ind
#check BIN_TREE_SIG.t_rec
#check BIN_TREE_SIG.t_rect
#check BIN_TREE_SIG.t_rec_empty
#check BIN_TREE_SIG.t_rec_make_tree
#check BIN_TREE_SIG.t_rect_empty
#check BIN_TREE_SIG.t_rect_make_tree
#check BIN_TREE_SIG.t_case
#check BIN_TREE_SIG.t_caset
#check BIN_TREE_SIG.t_case_empty
#check BIN_TREE_SIG.t_case_make_tree
#check BIN_TREE_SIG.t_caset_empty
#check BIN_TREE_SIG.t_caset_make_tree
#check VALUE_SIG.mk
#check VALUE_SIG.t
#check VALUE_SIG.of_node
#check VALUE_SIG.eq_dec
#check BinaryTreeBasic.elements
#check BinaryTreeBasic.elements_empty
#check BinaryTreeBasic.elements_make_tree
#check BinaryTreeBasic.In
#check BinaryTreeBasic.not_in_empty
#check BinaryTreeBasic.in_empty_iff
#check BinaryTreeBasic.in_make_tree_iff
#check BinaryTreeBasic.forall_in_empty
#check BinaryTreeBasic.forall_in_make_tree

#print axioms BinaryTreeBasic.elements_make_tree
#print axioms BIN_TREE_SIG.t_caset_make_tree
