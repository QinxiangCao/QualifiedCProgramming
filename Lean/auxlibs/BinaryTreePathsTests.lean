import AUXLib.BinaryTreePaths
import Lean.PrivateName
import Lean.Util.CollectAxioms

set_option autoImplicit false

open AUXLib.BinaryTree AUXLib.BinaryTree.Paths
open Lean Elab Command

namespace BinaryTreePathsTests

universe u v
variable {Key : Type u} {Value : Type v}

def signature_half_tree : Type u → Type v → Type (max u v) := half_tree
def signature_partial_tree : Type u → Type v → Type (max u v) := partial_tree
def signature_combine : partial_tree Key Value → Tree Key Value → Tree Key Value := combine_tree
def signature_empty : partial_tree Key Value := empty_partial_tree
def signature_result : Type u → Type v → Type (max u v) := get_right_most.result
def signature_find : Tree Key Value → Key → Value → Tree Key Value →
    get_right_most.result Key Value := find_pre
def signature_delete [LT Key] [DecidableEq Key] [DecidableLT Key] :
    Key → Tree Key Value → Tree Key Value := tree_delete'

def signature_nil : ∀ tr : Tree Key Value, combine_tree [] tr = tr := combine_tree_nil
def signature_LH : ∀ (pt : partial_tree Key Value) (k : Key) (v : Value)
    (r tr : Tree Key Value),
    combine_tree (LH k v r :: pt) tr = combine_tree pt (.make_tree tr k v r) := combine_tree_LH
def signature_RH : ∀ (pt : partial_tree Key Value) (k : Key) (v : Value)
    (l tr : Tree Key Value),
    combine_tree (RH k v l :: pt) tr = combine_tree pt (.make_tree l k v tr) := combine_tree_RH
def signature_empty_combine : ∀ tr : Tree Key Value,
    combine_tree empty_partial_tree tr = tr := combine_tree_empty_partial_tree
def signature_append : ∀ (p q : partial_tree Key Value) (tr : Tree Key Value),
    combine_tree (p ++ q) tr = combine_tree q (combine_tree p tr) := combine_tree_append
def signature_make_tree : ∀ (pt : partial_tree Key Value) (k : Key) (v : Value)
    (l tr : Tree Key Value),
    combine_tree (pt ++ [RH k v l]) tr = .make_tree l k v (combine_tree pt tr) :=
  combine_tree_make_tree
def signature_make_tree_left : ∀ (pt : partial_tree Key Value) (k : Key) (v : Value)
    (r tr : Tree Key Value),
    combine_tree (pt ++ [LH k v r]) tr = .make_tree (combine_tree pt tr) k v r :=
  combine_tree_make_tree_left
def signature_assoc : ∀ (p q : partial_tree Key Value) (tr : Tree Key Value),
    combine_tree p (combine_tree q tr) = combine_tree (q ++ p) tr := combine_tree_pt_assoc
def signature_find_empty : ∀ (l : Tree Key Value) (k : Key) (v : Value),
    find_pre l k v .empty = ⟨[], k, v, l⟩ := find_pre_empty
def signature_find_node : ∀ (l a b : Tree Key Value) (k y : Key) (v w : Value),
    find_pre l k v (.make_tree a y w b) =
      let res := find_pre a y w b
      ⟨res.pt ++ [RH k v l], res.k, res.v, res.l_tree⟩ := find_pre_make_tree
def signature_reconstruct : ∀ (l : Tree Key Value) (k : Key) (v : Value)
    (r : Tree Key Value),
    let res := find_pre l k v r
    combine_tree res.pt (.make_tree res.l_tree res.k res.v .empty) =
      .make_tree l k v r := find_pre_reconstruct
def signature_right_frames : ∀ (l : Tree Key Value) (k : Key) (v : Value)
    (r : Tree Key Value), ∀ h ∈ (find_pre l k v r).pt,
    ∃ (k' : Key) (v' : Value) (l' : Tree Key Value), h = RH k' v' l' := find_pre_right_frames
def signature_delete_empty [LT Key] [DecidableEq Key] [DecidableLT Key] :
    ∀ x : Key, tree_delete' x (Tree.empty : Tree Key Value) = .empty := tree_delete'_empty
def signature_delete_lt [LT Key] [DecidableEq Key] [DecidableLT Key] :
    ∀ (x y : Key) (v : Value) (a b : Tree Key Value), x < y →
    tree_delete' x (.make_tree a y v b) = .make_tree (tree_delete' x a) y v b :=
  tree_delete'_make_tree_lt
def signature_delete_eq_empty [LT Key] [DecidableEq Key] [DecidableLT Key] :
    ∀ (x y : Key) (v : Value) (b : Tree Key Value), ¬ x < y → x = y →
    tree_delete' x (.make_tree .empty y v b) = b := tree_delete'_make_tree_eq_empty
def signature_delete_eq_node [LT Key] [DecidableEq Key] [DecidableLT Key] :
    ∀ (x y z : Key) (v w : Value) (b c d : Tree Key Value), ¬ x < y → x = y →
    tree_delete' x (.make_tree (.make_tree c z w d) y v b) =
      let res := find_pre c z w d
      .make_tree (combine_tree res.pt res.l_tree) res.k res.v b := tree_delete'_make_tree_eq_node
def signature_delete_gt [LT Key] [DecidableEq Key] [DecidableLT Key] :
    ∀ (x y : Key) (v : Value) (a b : Tree Key Value), ¬ x < y → x ≠ y →
    tree_delete' x (.make_tree a y v b) = .make_tree a y v (tree_delete' x b) :=
  tree_delete'_make_tree_gt

inductive Label where
  | low | middle | high | top
  deriving DecidableEq

private def rank : Label → Nat
  | .low => 0 | .middle => 1 | .high => 2 | .top => 3
local instance : LT Label := ⟨fun a b => rank a < rank b⟩
local instance : DecidableLT Label := fun a b => inferInstanceAs (Decidable (rank a < rank b))

def leaf (k : Label) (v : String) : Tree Label String := .make_tree .empty k v .empty
def retained : Tree Label String := leaf .low "retained"
def branch : Tree Label String :=
  .make_tree .empty .middle "middle" (.make_tree retained .high "predecessor" .empty)
def sample : Tree Label String := .make_tree .empty .low "outer" branch

theorem inside_out_LH_RH :
    combine_tree [LH .middle "inside" .empty, RH .top "outside" .empty] retained =
      .make_tree .empty .top "outside" (.make_tree retained .middle "inside" .empty) := rfl
theorem inside_out_RH_LH :
    combine_tree [RH .middle "inside" .empty, LH .top "outside" .empty] retained =
      .make_tree (.make_tree .empty .middle "inside" retained) .top "outside" .empty := rfl
theorem find_multilevel : find_pre .empty .low "outer" branch =
    ⟨[RH .middle "middle" .empty, RH .low "outer" .empty],
      .high, "predecessor", retained⟩ := rfl
theorem reconstruct_multilevel :
    let res := find_pre .empty .low "outer" branch
    combine_tree res.pt (.make_tree res.l_tree res.k res.v .empty) = sample :=
  find_pre_reconstruct .empty .low "outer" branch
theorem predecessor_left_preserved :
    let res := find_pre .empty .low "outer" branch
    combine_tree res.pt res.l_tree =
      .make_tree .empty .low "outer" (.make_tree .empty .middle "middle" retained) := rfl
theorem root_delete_predecessor :
    tree_delete' .top (.make_tree sample .top "root" .empty) =
      .make_tree
        (.make_tree .empty .low "outer" (.make_tree .empty .middle "middle" retained))
        .high "predecessor" .empty := rfl
theorem delete_lt_shape : tree_delete' .low (.make_tree (leaf .low "left") .middle "root" .empty) =
    leaf .middle "root" := rfl
theorem delete_gt_shape : tree_delete' .high (.make_tree .empty .middle "root" (leaf .high "right")) =
    leaf .middle "root" := rfl
theorem delete_eq_no_left_shape : tree_delete' .middle
    (.make_tree .empty .middle "root" (leaf .high "right")) = leaf .high "right" := rfl

end BinaryTreePathsTests

run_cmd do
  let sourceDefs := #[``partial_tree, ``combine_tree, ``empty_partial_tree, ``find_pre, ``tree_delete']
  let sourceThms := #[``combine_tree_nil, ``combine_tree_LH, ``combine_tree_RH,
    ``combine_tree_empty_partial_tree, ``combine_tree_append, ``combine_tree_make_tree,
    ``combine_tree_make_tree_left, ``combine_tree_pt_assoc, ``find_pre_empty, ``find_pre_make_tree,
    ``find_pre_reconstruct, ``find_pre_right_frames, ``tree_delete'_empty,
    ``tree_delete'_make_tree_lt, ``tree_delete'_make_tree_eq_empty,
    ``tree_delete'_make_tree_eq_node, ``tree_delete'_make_tree_gt]
  let signatures := #[``BinaryTreePathsTests.signature_half_tree, ``BinaryTreePathsTests.signature_partial_tree,
    ``BinaryTreePathsTests.signature_combine, ``BinaryTreePathsTests.signature_empty,
    ``BinaryTreePathsTests.signature_result, ``BinaryTreePathsTests.signature_find,
    ``BinaryTreePathsTests.signature_delete, ``BinaryTreePathsTests.signature_nil,
    ``BinaryTreePathsTests.signature_LH, ``BinaryTreePathsTests.signature_RH,
    ``BinaryTreePathsTests.signature_empty_combine, ``BinaryTreePathsTests.signature_append,
    ``BinaryTreePathsTests.signature_make_tree, ``BinaryTreePathsTests.signature_make_tree_left,
    ``BinaryTreePathsTests.signature_assoc, ``BinaryTreePathsTests.signature_find_empty,
    ``BinaryTreePathsTests.signature_find_node, ``BinaryTreePathsTests.signature_reconstruct,
    ``BinaryTreePathsTests.signature_right_frames, ``BinaryTreePathsTests.signature_delete_empty,
    ``BinaryTreePathsTests.signature_delete_lt, ``BinaryTreePathsTests.signature_delete_eq_empty,
    ``BinaryTreePathsTests.signature_delete_eq_node, ``BinaryTreePathsTests.signature_delete_gt]
  let behaviors := #[``BinaryTreePathsTests.inside_out_LH_RH, ``BinaryTreePathsTests.inside_out_RH_LH,
    ``BinaryTreePathsTests.find_multilevel, ``BinaryTreePathsTests.reconstruct_multilevel,
    ``BinaryTreePathsTests.predecessor_left_preserved, ``BinaryTreePathsTests.root_delete_predecessor,
    ``BinaryTreePathsTests.delete_lt_shape, ``BinaryTreePathsTests.delete_gt_shape,
    ``BinaryTreePathsTests.delete_eq_no_left_shape]
  let env ← getEnv
  for name in #[``half_tree, ``get_right_most.result] do
    match env.find? name with
    | some (.inductInfo _) => pure ()
    | _ => throwError "missing Paths inductive/structure: {name}"
  for name in sourceDefs ++ signatures do
    match env.find? name with
    | some (.defnInfo _) => pure ()
    | _ => throwError "missing Paths definition/signature: {name}"
  for name in sourceThms ++ behaviors do
    match env.find? name with
    | some (.thmInfo _) => pure ()
    | _ => throwError "missing Paths theorem/behavior: {name}"
  unless sourceThms.size = 17 && signatures.size = 24 && behaviors.size = 9 &&
      behaviors.toList.eraseDups.length = 9 do
    throwError "Paths manifests lost required declarations"
  let mut sourceCount := 0
  let mut testCount := 0
  for (name, info) in env.constants.toList do
    let publicName := privateToUserName name
    let isSource := (`AUXLib.BinaryTree.Paths).isPrefixOf publicName
    let isTest := (`BinaryTreePathsTests).isPrefixOf publicName
    if isSource || isTest then
      if isSource then sourceCount := sourceCount + 1
      if isTest then testCount := testCount + 1
      match info with
      | .axiomInfo _ => throwError "Paths source/test axiom: {name}"
      | _ => pure ()
      for ax in (← collectAxioms name) do
        unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "{name} depends on unexpected axiom {ax}"
  unless sourceCount ≥ 24 && testCount ≥ 33 do
    throwError "incomplete Paths audit: source={sourceCount}, tests={testCount}"
  logInfo m!"Paths: 24 generic signatures, 9 non-Int/String behaviors; {sourceCount} source and {testCount} test/private declarations audited without new axioms or sorryAx"
