import AUXLib.BinaryTree.Delete
import AUXLibBinaryTreeDeleteContracts
import AUXLibBinaryTreeInsertTests

set_option warningAsError true
open AUXLib AUXLib.BinaryTree KEY_NOTAIION_SIG

namespace AUXLibBinaryTreeDeleteTests
open AUXLibBinaryTreeKeyTests (node key highNode highKey)
open AUXLibBinaryTreeMapTests (tree highTree model)
open AUXLibBinaryTreeLookupTests (value leaf sample sampleMap sample_search sample_abs malformed)
open AUXLibBinaryTreeInsertTests (higherValue higherKey)
open BinTreeDelete

example : delete tree key (2,true) sample = tree.make_tree (1,true) tree.empty (leaf (3,true)) := rfl
example : swap_delete tree key (2,true) sample = tree.make_tree (3,true) (leaf (1,true)) tree.empty := rfl
example : pushdown_delete tree key (2,true) sample = tree.make_tree (3,true) (leaf (1,true)) tree.empty := rfl
example : delete tree key (1,false) sample = tree.make_tree (2,false) tree.empty (leaf (3,true)) := rfl
example : swap_delete tree key (1,false) sample = tree.make_tree (2,false) tree.empty (leaf (3,true)) := rfl
example : pushdown_delete tree key (1,false) sample = tree.make_tree (2,false) tree.empty (leaf (3,true)) := rfl
example : delete tree key (3,false) sample = tree.make_tree (2,false) (leaf (1,true)) tree.empty := rfl
example : swap_delete tree key (3,false) sample = tree.make_tree (2,false) (leaf (1,true)) tree.empty := rfl
example : pushdown_delete tree key (3,false) sample = tree.make_tree (2,false) (leaf (1,true)) tree.empty := rfl
example : delete tree key (0,false) sample = sample := rfl
example : swap_delete tree key (4,false) sample = sample := rfl
example : pushdown_delete tree key (0,false) sample = sample := rfl
example : delete tree key (2,true) (leaf (2,false)) = tree.empty := rfl
example : swap_delete tree key (2,true) (leaf (2,false)) = tree.empty := rfl
example : pushdown_delete tree key (2,true) (leaf (2,false)) = tree.empty := rfl
example : delete_min tree tree.empty = tree.empty := rfl
example : min_node tree (9,true) tree.empty = (9,true) := rfl
example : delete_min tree sample = tree.make_tree (2,false) tree.empty (leaf (3,true)) := rfl
example : min_node tree (9,true) sample = (1,true) := rfl

def rightBranch : tree.t := tree.make_tree (4,true) (leaf (3,false)) (leaf (5,true))
def deep : tree.t := tree.make_tree (2,false) (leaf (1,true)) rightBranch
example : delete tree key (2,true) deep = tree.make_tree (1,true) tree.empty rightBranch := rfl
example : swap_delete tree key (2,true) deep =
    tree.make_tree (3,false) (leaf (1,true)) (tree.make_tree (4,true) tree.empty (leaf (5,true))) := rfl
example : pushdown_delete tree key (2,true) deep =
    tree.make_tree (4,true) (tree.make_tree (3,false) (leaf (1,true)) tree.empty) (leaf (5,true)) := rfl
example : min_node tree (8,true) rightBranch = (3,false) := rfl
example : delete_min tree rightBranch = tree.make_tree (4,true) tree.empty (leaf (5,true)) := rfl
example : swap_delete tree key (2,true) (tree.make_tree (2,false) tree.empty rightBranch) = rightBranch := rfl
example : swap_delete tree key (2,true) (tree.make_tree (2,false) rightBranch tree.empty) = rightBranch := rfl
example : tree_pre_merge tree tree.empty rightBranch = rightBranch := rfl
example : pushdown_left tree rightBranch tree.empty = rightBranch := rfl

-- No algorithm scans an incorrectly ordered subtree for a misplaced key.
example : delete tree key (3,false) malformed = malformed := rfl
example : swap_delete tree key (3,false) malformed = malformed := rfl
example : pushdown_delete tree key (3,false) malformed = malformed := rfl
example : min_node tree (0,false) malformed = (3,true) := rfl
example (q : key.t) (v : value.t) :
    Abstraction.tree_kv tree key value malformed q v ↔
      (key.eq q (3,true) ∧ v = (31 : Nat)) ∨ Abstraction.tree_kv tree key value (leaf (2,false)) q v :=
  delete_min_tree_kv tree key value (2,false) (leaf (3,true)) tree.empty q v
def duplicates : tree.t := tree.make_tree (2,false) (leaf (2,true)) tree.empty
example : delete tree key (2,true) duplicates = leaf (2,true) := rfl
example : swap_delete tree key (2,true) duplicates = leaf (2,true) := rfl
example : pushdown_delete tree key (2,true) duplicates = leaf (2,true) := rfl

theorem deleted_search (n : key.t) : SearchTree.SearchTree tree key (delete tree key n sample) :=
  delete_SearchTree tree key sample n sample_search
theorem swapped_search (n : key.t) : SearchTree.SearchTree tree key (swap_delete tree key n sample) :=
  swap_delete_SearchTree tree key sample n sample_search
theorem pushed_search (n : key.t) : SearchTree.SearchTree tree key (pushdown_delete tree key n sample) :=
  pushdown_delete_SearchTree tree key sample n sample_search
theorem deleted_abs (n : key.t) : Abstraction.Abs tree key value (delete tree key n sample)
    (MAP_SIG.delete key value n sampleMap) := delete_Abs tree key value sample sampleMap n sample_search sample_abs
theorem swapped_abs (n : key.t) : Abstraction.Abs tree key value (swap_delete tree key n sample)
    (MAP_SIG.delete key value n sampleMap) := swap_delete_Abs tree key value sample sampleMap n sample_search sample_abs
theorem pushed_abs (n : key.t) : Abstraction.Abs tree key value (pushdown_delete tree key n sample)
    (MAP_SIG.delete key value n sampleMap) := pushdown_delete_Abs tree key value sample sampleMap n sample_search sample_abs

example (n q : key.t) : BinTreeLookup.look_up tree key value q (delete tree key n sample) =
    MAP_SIG.delete key value n sampleMap q := by
  apply BinTreeLookup.look_up_Correctness tree key value _ _ q (deleted_search n) (deleted_abs n)
  rintro ⟨x,b⟩ ⟨y,c⟩ h
  change x = y at h
  subst y
  rfl
example (n q : key.t) : BinTreeLookup.look_up tree key value q (swap_delete tree key n sample) =
    MAP_SIG.delete key value n sampleMap q := by
  apply BinTreeLookup.look_up_Correctness tree key value _ _ q (swapped_search n) (swapped_abs n)
  rintro ⟨x,b⟩ ⟨y,c⟩ h
  change x = y at h
  subst y
  rfl
example (n q : key.t) : BinTreeLookup.look_up tree key value q (pushdown_delete tree key n sample) =
    MAP_SIG.delete key value n sampleMap q := by
  apply BinTreeLookup.look_up_Correctness tree key value _ _ q (pushed_search n) (pushed_abs n)
  rintro ⟨x,b⟩ ⟨y,c⟩ h
  change x = y at h
  subst y
  rfl

-- Node, tree, key, value and motive levels remain independent.
example (q : highKey.t) (tr : highTree.t)
    (hs : SearchTree.SearchTree.{2,4,6,3} highTree highKey tr)
    (m : highKey.t → Option higherValue.t) (ha : Abstraction.Abs.{2,4,6,3,8} highTree highKey higherValue tr m) :
    Abstraction.Abs.{2,4,6,3,8} highTree highKey higherValue (BinTreeDelete.delete.{2,4,6,3} highTree highKey q tr)
      (MAP_SIG.delete highKey higherValue q m) := delete_Abs.{2,4,6,3,8} highTree highKey higherValue tr m q hs ha
example (q : highKey.t) (tr : highTree.t)
    (hs : SearchTree.SearchTree.{2,4,6,3} highTree highKey tr)
    (m : highKey.t → Option higherValue.t) (ha : Abstraction.Abs.{2,4,6,3,8} highTree highKey higherValue tr m) :
    Abstraction.Abs.{2,4,6,3,8} highTree highKey higherValue (BinTreeDelete.swap_delete.{2,4,6,3} highTree highKey q tr)
      (MAP_SIG.delete highKey higherValue q m) := swap_delete_Abs.{2,4,6,3,8} highTree highKey higherValue tr m q hs ha
example (q : highKey.t) (tr : highTree.t)
    (hs : SearchTree.SearchTree.{2,4,6,3} highTree highKey tr)
    (m : highKey.t → Option higherValue.t) (ha : Abstraction.Abs.{2,4,6,3,8} highTree highKey higherValue tr m) :
    Abstraction.Abs.{2,4,6,3,8} highTree highKey higherValue (BinTreeDelete.pushdown_delete.{2,4,6,3} highTree highKey q tr)
      (MAP_SIG.delete highKey higherValue q m) := pushdown_delete_Abs.{2,4,6,3,8} highTree highKey higherValue tr m q hs ha
example : swap_delete tree higherKey (2,⟨true⟩) sample = tree.make_tree (3,true) (leaf (1,true)) tree.empty := rfl
example : delete tree higherKey (2,⟨true⟩) sample = tree.make_tree (1,true) tree.empty (leaf (3,true)) := rfl
example : pushdown_delete tree higherKey (2,⟨true⟩) sample = tree.make_tree (3,true) (leaf (1,true)) tree.empty := rfl
example (n : highNode.t) : BinTreeDelete.min_node.{2,4,6} highTree n (highTree.make_tree n highTree.empty highTree.empty) = n := rfl

-- min_node returns a node, so its motive need not contain the tree carrier.
def nodeMotiveTree := model.{2,4,2} highNode
example (n : highNode.t) : BinTreeDelete.min_node.{2,4,2} nodeMotiveTree n
    (nodeMotiveTree.make_tree n nodeMotiveTree.empty nodeMotiveTree.empty) = n := rfl

example {N : NODE_SIG} (_K : KEY_SIG N) : True := by
  fail_if_success have : Proper (_K.eq ==> SetEquiv _K) (Sets_singleton_setoid _K) := inferInstance
  fail_if_success have : Proper (SetEquiv _K ==> SetEquiv _K ==> Iff) (keys_keys_lt _K) := inferInstance
  fail_if_success have : Proper (SetEquiv _K ==> _K.eq ==> Iff) (keys_key_lt _K) := inferInstance
  fail_if_success have : Proper (_K.eq ==> SetEquiv _K ==> Iff) (key_keys_lt _K) := inferInstance
  trivial

end AUXLibBinaryTreeDeleteTests

section DecisionNotation
binary_tree_dec_notation
open AUXLibBinaryTreeKeyTests (key)
def decisionPattern (x y : key.t) : Nat :=
  match key.dec x y with
  | LT => 0
  | EQ => 1
  | GT => 2
example : decisionPattern (1,false) (2,true) = 0 := rfl
example : decisionPattern (2,false) (2,true) = 1 := rfl
example : decisionPattern (3,false) (2,true) = 2 := rfl
example : sumor (Sumbool True False) False := by
  refine' LT
  trivial
example : sumor (Sumbool False False) True := by
  refine' EQ
  trivial
example : sumor (Sumbool False True) False := by
  refine' GT
  trivial
end DecisionNotation

-- The source constructor patterns must not replace Lean's order class outside the scope.
example : LT Nat := inferInstance
