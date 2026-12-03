import AUXLib.BinaryTree
import AUXLibBinaryTreeLookupContracts
import AUXLibBinaryTreeMapTests

set_option warningAsError true
open AUXLib AUXLib.BinaryTree BinTreeLookup KEY_NOTAIION_SIG

namespace AUXLibBinaryTreeLookupTests
open AUXLibBinaryTreeKeyTests (node key highNode highKey)
open AUXLibBinaryTreeMapTests (tree model highTree highValue highLeaf highMap highAbs leaf_search)

def value : VALUE_SIG node := ⟨Nat, fun n => n.1 * 10 + if n.2 then 1 else 0, fun _ _ => inferInstance⟩
def leaf (n : Nat × Bool) := tree.make_tree n tree.empty tree.empty
def sample := tree.make_tree (2,false) (leaf (1,true)) (leaf (3,true))

example : look_up tree key value (0,false) tree.empty = none := rfl
example : look_up tree key value (1,false) sample = some (11 : Nat) := rfl
example : look_up tree key value (2,true) sample = some (20 : Nat) := rfl
example : look_up tree key value (3,false) sample = some (31 : Nat) := rfl
example : look_up tree key value (0,false) sample = none := rfl
example : look_up tree key value (4,true) sample = none := rfl
example : (2,false) ≠ (2,true) ∧ key.eq (2,false) (2,true) := ⟨by decide, rfl⟩

-- Branch equations do not assume a search-tree invariant.
example (l r : tree.t) : look_up tree key value (1,false) (tree.make_tree (2,true) l r) =
    look_up tree key value (1,false) l :=
  BinTreeLookup.look_up_make_tree_lt tree key value _ _ _ _ (by change (1 : Nat) < 2; decide)
example (l r : tree.t) : look_up tree key value (2,false) (tree.make_tree (2,true) l r) = some (21 : Nat) :=
  BinTreeLookup.look_up_make_tree_eq tree key value _ _ _ _ rfl
example (l r : tree.t) : look_up tree key value (3,false) (tree.make_tree (2,true) l r) =
    look_up tree key value (3,false) r :=
  BinTreeLookup.look_up_make_tree_gt tree key value _ _ _ _ (by change (2 : Nat) < 3; decide)

private theorem leaf_keys (n : node.t) (k : key.t) :
    SearchTree.key_set tree key (leaf n) k ↔ key.eq k n := by
  have h := SearchTree.key_set_make_tree tree key n tree.empty tree.empty k
  have he : SearchTree.key_set tree key tree.empty k ↔ False := SearchTree.key_set_empty tree key k
  simpa only [KEY_NOTAIION_SIG.Union, KEY_NOTAIION_SIG.Sets_singleton_setoid, he, false_or, or_false] using h

theorem sample_search : SearchTree.SearchTree tree key sample := by
  apply (SearchTree.SearchTree_make_tree tree key _ _ _).mpr
  refine ⟨?_, ?_, leaf_search tree key _, leaf_search tree key _⟩
  · intro k hk
    have he := (leaf_keys (1,true) k).mp hk
    change k.1 = 1 at he
    change k.1 < 2
    omega
  · intro k hk
    have he := (leaf_keys (3,true) k).mp hk
    change k.1 = 3 at he
    change 2 < k.1
    omega

def leafMap (n : node.t) := MAP_SIG.merge key value
  (MAP_SIG.merge key value (MAP_SIG.empty key value)
    (MAP_SIG.singleton key value n (value.of_node n))) (MAP_SIG.empty key value)
def sampleMap := MAP_SIG.merge key value
  (MAP_SIG.merge key value (leafMap (1,true)) (MAP_SIG.singleton key value (2,false) (20 : Nat))) (leafMap (3,true))
theorem leaf_abs (n : node.t) : Abstraction.Abs tree key value (leaf n) (leafMap n) :=
  Abstraction.Abs_make_tree tree key value n _ _ _ _ (leaf_search tree key n)
    (Abstraction.Abs_empty tree key value) (Abstraction.Abs_empty tree key value)
theorem sample_abs : Abstraction.Abs tree key value sample sampleMap :=
  Abstraction.Abs_make_tree tree key value (2,false) _ _ _ _ sample_search (leaf_abs (1,true)) (leaf_abs (3,true))
theorem sample_map_congr (k1 k2 : key.t) (h : key.eq k1 k2) : sampleMap k1 = sampleMap k2 := by
  rcases k1 with ⟨x,b⟩
  rcases k2 with ⟨y,c⟩
  change x = y at h
  subst y
  rfl
example (k : key.t) : look_up tree key value k sample = sampleMap k :=
  look_up_Correctness tree key value sample sampleMap k sample_search sample_abs sample_map_congr

-- A malformed tree still computes by the source algorithm, not by membership search.
def malformed := tree.make_tree (2,false) (leaf (3,true)) tree.empty
example : look_up tree key value (3,false) malformed = none := rfl
example : Abstraction.tree_kv tree key value malformed (3,false) (31 : Nat) := by
  apply (Abstraction.tree_kv_make_tree_iff tree key value _ _ _ _ _).mpr
  apply Or.inl
  exact (Abstraction.tree_kv_make_tree_iff tree key value _ _ _ _ _).mpr (Or.inr (Or.inl ⟨rfl,rfl⟩))
example : ¬SearchTree.SearchTree tree key malformed := by
  intro h
  have hlt := ((SearchTree.SearchTree_make_tree tree key _ _ _).mp h).1
    (3,false) ((leaf_keys (3,true) (3,false)).mpr rfl)
  change (3 : Nat) < 2 at hlt
  omega

-- Independent node/tree/key/value/motive levels: 2/4/3/5/6.
example : BinTreeLookup.look_up.{2,4,6,3,5} highTree highKey highValue (1,⟨true⟩) highLeaf = some ⟨1⟩ := rfl
example : BinTreeLookup.look_up.{2,4,6,3,5} highTree highKey highValue (0,⟨true⟩) highLeaf = none := rfl
example (k : highKey.t) : BinTreeLookup.look_up.{2,4,6,3,5} highTree highKey highValue k highLeaf = highMap k := by
  apply BinTreeLookup.look_up_Correctness.{2,4,6,3,5} highTree highKey highValue _ _ k
    (leaf_search.{2,4,6,3} highTree highKey ⟨1⟩) highAbs
  rintro ⟨x,b⟩ ⟨y,c⟩ h
  change x = y at h
  subst y
  rfl

-- Lookup alone needs a motive large enough for values, not for nodes or keys.
def lowTree := model.{2,4,0} highNode
def lowValue : VALUE_SIG highNode := ⟨Nat, fun n => n.down, fun _ _ => inferInstance⟩
example : look_up lowTree highKey lowValue (1,⟨true⟩)
    (lowTree.make_tree ⟨1⟩ lowTree.empty lowTree.empty) = some (1 : Nat) := rfl

example {N : NODE_SIG} (_K : KEY_SIG N) : True := by
  fail_if_success have : Proper (_K.eq ==> SetEquiv _K) (KEY_NOTAIION_SIG.Sets_singleton_setoid _K) := inferInstance
  fail_if_success have : Proper (SetEquiv _K ==> SetEquiv _K ==> Iff) (KEY_NOTAIION_SIG.keys_keys_lt _K) := inferInstance
  trivial

end AUXLibBinaryTreeLookupTests
