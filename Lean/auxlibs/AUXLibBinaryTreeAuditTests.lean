import AUXLibBinaryTreeKeyAPI

set_option warningAsError true
open AUXLib.BinaryTree
open Lean Meta Elab Command

section EmptyUnfold
attribute [local simp] MAP_SIG.empty
run_cmd do
  let s ← liftTermElabM getSimpTheorems
  unless s.toUnfold.contains ``MAP_SIG.empty && !s.lemmaNames.contains (.decl ``MAP_SIG.empty) do
    throwError "test no longer exercises unfold-only registration"
/-- error: source-absent global simp: MAP_SIG.empty -/
#guard_msgs in
check_btree_api MAP_SIG.empty "def" AUXLib.BinaryTree.Map
end EmptyUnfold

section DomainUnfold
attribute [local simp] MAP_SIG.domain
/-- error: source-absent global simp: MAP_SIG.domain -/
#guard_msgs in
check_btree_api MAP_SIG.domain "def" AUXLib.BinaryTree.Map
end DomainUnfold

section RecursiveEquation
run_cmd do
  let eqns ← liftTermElabM <| getEqnsFor? ``KEY_NOTAIION_SIG.keys_union
  let some n := eqns.bind (·[0]?) | throwError "missing recursive equation for test"
  elabCommand (← `(attribute [local simp] $(mkIdent n):ident))
  let s ← liftTermElabM getSimpTheorems
  unless s.lemmaNames.contains (.decl n) && !s.toUnfold.contains ``KEY_NOTAIION_SIG.keys_union do
    throwError "test no longer exercises equation-only registration"
/-- error: source-absent global simp: KEY_NOTAIION_SIG.keys_union -/
#guard_msgs in
check_btree_api KEY_NOTAIION_SIG.keys_union "def" AUXLib.BinaryTree.Key
end RecursiveEquation

section ForwardPost
attribute [local simp] SearchTree.SearchTree_make_tree
/-- error: source-absent global simp: SearchTree.SearchTree_make_tree -/
#guard_msgs in
check_btree_api SearchTree.SearchTree_make_tree "theorem" AUXLib.BinaryTree.SearchTree
end ForwardPost

section ForwardPre
attribute [local simp ↓] SearchTree.SearchTree_make_tree
/-- error: source-absent global simp: SearchTree.SearchTree_make_tree -/
#guard_msgs in
check_btree_api SearchTree.SearchTree_make_tree "theorem" AUXLib.BinaryTree.SearchTree
end ForwardPre

section ReversePost
attribute [local simp ←] SearchTree.SearchTree_make_tree
/-- error: source-absent global simp: SearchTree.SearchTree_make_tree -/
#guard_msgs in
check_btree_api SearchTree.SearchTree_make_tree "theorem" AUXLib.BinaryTree.SearchTree
end ReversePost

section ReversePre
attribute [local simp ↓ ←] SearchTree.SearchTree_make_tree
/-- error: source-absent global simp: SearchTree.SearchTree_make_tree -/
#guard_msgs in
check_btree_api SearchTree.SearchTree_make_tree "theorem" AUXLib.BinaryTree.SearchTree
end ReversePre

section RemovedAttribute
attribute [local simp ←] SearchTree.SearchTree_make_tree
attribute [-simp] SearchTree.SearchTree_make_tree
check_btree_api SearchTree.SearchTree_make_tree "theorem" AUXLib.BinaryTree.SearchTree
end RemovedAttribute

check_btree_api MAP_SIG.empty "def" AUXLib.BinaryTree.Map
check_btree_api MAP_SIG.domain "def" AUXLib.BinaryTree.Map
check_btree_api KEY_NOTAIION_SIG.keys_union "def" AUXLib.BinaryTree.Key
check_btree_api SearchTree.SearchTree_make_tree "theorem" AUXLib.BinaryTree.SearchTree
