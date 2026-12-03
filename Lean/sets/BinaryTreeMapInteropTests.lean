import SetsClass.Compatibility.BinaryTree
import AUXLib.BinaryTree.Abstraction
import AUXLib.SetoidRewrite

set_option warningAsError true
open AUXLib.BinaryTree KEY_NOTAIION_SIG
open scoped SetsNotation SetsClass.BinaryTreeKeyScope
universe u v w k a
variable {N : NODE_SIG.{u}} (T : BIN_TREE_SIG.{u,v,max u w} N) (K : KEY_SIG.{u,k} N) (V : VALUE_SIG.{u,a} N)

example (tr : T.t) (x : K.t) : SearchTree.key_set T K tr x ↔ SetsEle.In x (SearchTree.key_set T K tr) :=
  SearchTree.key_set_equiv T K tr x
example : SearchTree.key_set T K T.empty ≃ₛ (Sets.empty : K.t → Prop) := SearchTree.key_set_empty T K
example (n : N.t) (l r : T.t) : SearchTree.key_set T K (T.make_tree n l r) ≃ₛ
    ((SearchTree.key_set T K l ∪ Sets_singleton_setoid K (K.of_node n)) ∪ SearchTree.key_set T K r) :=
  SearchTree.key_set_make_tree T K n l r
example (x : K.t) (m : K.t → Option V.t) :
    MAP_SIG.domain K V (MAP_SIG.delete K V x m) ≃ₛ
      (MAP_SIG.domain K V m ∩ Sets.complement (Sets_singleton_setoid K x)) := MapFacts.delete_domain K V x m
example (tr : T.t) (m : K.t → Option V.t) (h : Abstraction.Abs T K V tr m) :
    SearchTree.key_set T K tr ≃ₛ MAP_SIG.domain K V m := Abstraction.Abs_domain T K V tr m h
example (tr : T.t) (m : K.t → Option V.t) (s : K.t → Prop) (h : Abstraction.Abs T K V tr m)
    (hp : keys_keys_lt K (SearchTree.key_set T K tr) s) : keys_keys_lt K (MAP_SIG.domain K V m) s := by
  have he : SearchTree.key_set T K tr ≃ₛ MAP_SIG.domain K V m := Abstraction.Abs_domain T K V tr m h
  rel_rw [he] at hp
  exact hp
example (n : N.t) (l r : T.t) (s : K.t → Prop)
    (hp : keys_keys_lt K (SearchTree.key_set T K (T.make_tree n l r)) s) :
    keys_keys_lt K ((SearchTree.key_set T K l ∪ Sets_singleton_setoid K (K.of_node n)) ∪ SearchTree.key_set T K r) s := by
  have he : SearchTree.key_set T K (T.make_tree n l r) ≃ₛ
      ((SearchTree.key_set T K l ∪ Sets_singleton_setoid K (K.of_node n)) ∪ SearchTree.key_set T K r) :=
    SearchTree.key_set_make_tree T K n l r
  rel_rw [he] at hp
  exact hp
