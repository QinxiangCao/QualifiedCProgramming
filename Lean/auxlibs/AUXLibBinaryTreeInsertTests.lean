import AUXLib.BinaryTree
import AUXLibBinaryTreeInsertContracts
import AUXLibBinaryTreeLookupTests

set_option warningAsError true
open AUXLib AUXLib.BinaryTree KEY_NOTAIION_SIG

namespace AUXLibBinaryTreeInsertTests
open AUXLibBinaryTreeKeyTests (node key highNode highKey rankOrder)
open AUXLibBinaryTreeMapTests (tree model highTree highValue)
open AUXLibBinaryTreeLookupTests (value leaf sample sampleMap sample_search sample_abs malformed)

example (n : node.t) : BinTreeInsert.insert tree key n tree.empty = leaf n :=
  BinTreeInsert.insert_empty tree key n
example : BinTreeInsert.insert tree key (0,true) sample =
    tree.make_tree (2,false) (tree.make_tree (1,true) (leaf (0,true)) tree.empty) (leaf (3,true)) := rfl
example : BinTreeInsert.insert tree key (4,false) sample =
    tree.make_tree (2,false) (leaf (1,true)) (tree.make_tree (3,true) tree.empty (leaf (4,false))) := rfl
example : BinTreeInsert.insert tree key (2,true) sample =
    tree.make_tree (2,true) (leaf (1,true)) (leaf (3,true)) := rfl
example : BinTreeInsert.insert tree key (1,false) sample =
    tree.make_tree (2,false) (leaf (1,false)) (leaf (3,true)) := rfl
example : BinTreeInsert.insert tree key (3,false) sample =
    tree.make_tree (2,false) (leaf (1,true)) (leaf (3,false)) := rfl
example : BinTreeInsert.insert tree key (2,false) (BinTreeInsert.insert tree key (2,true) sample) = sample := rfl

example (l r : tree.t) : BinTreeInsert.insert tree key (1,false) (tree.make_tree (2,true) l r) =
    tree.make_tree (2,true) (BinTreeInsert.insert tree key (1,false) l) r :=
  BinTreeInsert.insert_make_tree_lt tree key _ _ _ _ (by change (1 : Nat) < 2; decide)
example (l r : tree.t) : BinTreeInsert.insert tree key (2,false) (tree.make_tree (2,true) l r) =
    tree.make_tree (2,false) l r := BinTreeInsert.insert_make_tree_eq tree key _ _ _ _ rfl
example (l r : tree.t) : BinTreeInsert.insert tree key (3,false) (tree.make_tree (2,true) l r) =
    tree.make_tree (2,true) l (BinTreeInsert.insert tree key (3,false) r) :=
  BinTreeInsert.insert_make_tree_gt tree key _ _ _ _ (by change (2 : Nat) < 3; decide)

-- Unlike preservation of SearchTree and Abs, key-set preservation needs no invariant.
example (n : node.t) (tr : tree.t) (q : key.t) :
    SearchTree.key_set tree key (BinTreeInsert.insert tree key n tr) q ↔
      key.eq q n ∨ SearchTree.key_set tree key tr q := BinTreeInsert.insert_key_set tree key n tr q
example : BinTreeInsert.insert tree key (3,false) malformed =
    tree.make_tree (2,false) (leaf (3,true)) (leaf (3,false)) := rfl
example (n : node.t) (q : key.t) :
    SearchTree.key_set tree key (BinTreeInsert.insert tree key n malformed) q ↔
      key.eq q n ∨ SearchTree.key_set tree key malformed q :=
  BinTreeInsert.insert_key_set tree key n malformed q

theorem inserted_search (n : node.t) : SearchTree.SearchTree tree key (BinTreeInsert.insert tree key n sample) :=
  BinTreeInsert.insert_SearchTree tree key sample n sample_search
theorem inserted_abs (n : node.t) : Abstraction.Abs tree key value (BinTreeInsert.insert tree key n sample)
    (MAP_SIG.insert key value n (value.of_node n) sampleMap) :=
  BinTreeInsert.insert_Abs tree key value sample sampleMap n sample_search sample_abs
example (n : node.t) (q : key.t) :
    BinTreeLookup.look_up tree key value q (BinTreeInsert.insert tree key n sample) =
      MAP_SIG.insert key value n (value.of_node n) sampleMap q := by
  apply BinTreeLookup.look_up_Correctness tree key value _ _ q (inserted_search n) (inserted_abs n)
  rintro ⟨x,b⟩ ⟨y,c⟩ h
  change x = y at h
  subst y
  rfl
example : BinTreeLookup.look_up tree key value (2,false) (BinTreeInsert.insert tree key (2,true) sample) =
    some (21 : Nat) := rfl
example : BinTreeLookup.look_up tree key value (1,false) (BinTreeInsert.insert tree key (2,true) sample) =
    some (11 : Nat) := rfl

-- Values may live above the recursive motive; insertion returns trees, not values.
def higherValue : VALUE_SIG.{2,8} highNode :=
  ⟨ULift.{8} Nat, fun n => ⟨n.down * 10⟩, fun _ _ => inferInstance⟩
example (n : highNode.t) : BinTreeInsert.insert.{2,4,6,3} highTree highKey n highTree.empty =
    highTree.make_tree n highTree.empty highTree.empty := BinTreeInsert.insert_empty.{2,4,6,3} highTree highKey n
example (n : highNode.t) : SearchTree.SearchTree.{2,4,6,3} highTree highKey
    (BinTreeInsert.insert.{2,4,6,3} highTree highKey n highTree.empty) :=
  BinTreeInsert.insert_SearchTree.{2,4,6,3} highTree highKey _ n (SearchTree.SearchTree_empty.{2,4,6,3} highTree highKey)
example (n : highNode.t) : Abstraction.Abs.{2,4,6,3,8} highTree highKey higherValue
    (BinTreeInsert.insert.{2,4,6,3} highTree highKey n highTree.empty)
    (MAP_SIG.insert highKey higherValue (highKey.of_node n) (higherValue.of_node n)
      (MAP_SIG.empty highKey higherValue)) :=
  BinTreeInsert.insert_Abs.{2,4,6,3,8} highTree highKey higherValue _ _ n
    (SearchTree.SearchTree_empty.{2,4,6,3} highTree highKey) (Abstraction.Abs_empty.{2,4,6,3,8} highTree highKey higherValue)
example : BinTreeLookup.look_up.{2,4,6,3,5} highTree highKey highValue (3,⟨true⟩)
    (BinTreeInsert.insert.{2,4,6,3} highTree highKey ⟨3⟩ highTree.empty) = some ⟨3⟩ := rfl

-- An unrelated high key carrier must not increase the tree's motive requirement.
def higherKey : KEY_SIG.{0,7} node :=
  KEY_SIG.ofOrder node (rankOrder (Nat × ULift.{7} Bool) Prod.fst) (fun n => (n.1, ⟨n.2⟩))
example : BinTreeInsert.insert tree higherKey (2,true) sample =
    tree.make_tree (2,true) (leaf (1,true)) (leaf (3,true)) := rfl
example : SearchTree.SearchTree tree higherKey (BinTreeInsert.insert tree higherKey (2,true) tree.empty) :=
  BinTreeInsert.insert_SearchTree tree higherKey _ _ (SearchTree.SearchTree_empty tree higherKey)

example {N : NODE_SIG} (_K : KEY_SIG N) : True := by
  fail_if_success have : Proper (_K.eq ==> SetEquiv _K) (Sets_singleton_setoid _K) := inferInstance
  fail_if_success have : Proper (SetEquiv _K ==> SetEquiv _K ==> Iff) (keys_keys_lt _K) := inferInstance
  trivial

end AUXLibBinaryTreeInsertTests
