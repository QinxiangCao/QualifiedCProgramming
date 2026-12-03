import SetsClass.Compatibility.BinaryTree
import AUXLib.BinaryTree.Delete
import AUXLib.SetoidRewrite

set_option warningAsError true
open AUXLib.BinaryTree KEY_NOTAIION_SIG
open scoped SetsNotation SetsClass.BinaryTreeKeyScope
universe u v w k
variable {N : NODE_SIG.{u}} (T : BIN_TREE_SIG.{u,v,max u v w} N) (K : KEY_SIG.{u,k} N)

example (n : K.t) (tr : T.t) (hs : SearchTree.SearchTree.{u,v,max v w,k} T K tr) :
    SearchTree.key_set.{u,v,max v w,k} T K (BinTreeDelete.delete.{u,v,max u w,k} T K n tr) ≃ₛ
      (Sets.complement (Sets_singleton_setoid K n) ∩ SearchTree.key_set.{u,v,max v w,k} T K tr) :=
  BinTreeDelete.delete_key_set T K n tr hs
example (n : K.t) (tr : T.t) (hs : SearchTree.SearchTree.{u,v,max v w,k} T K tr) :
    SearchTree.key_set.{u,v,max v w,k} T K (BinTreeDelete.swap_delete.{u,v,w,k} T K n tr) ≃ₛ
      (Sets.complement (Sets_singleton_setoid K n) ∩ SearchTree.key_set.{u,v,max v w,k} T K tr) :=
  BinTreeDelete.swap_delete_key_set T K n tr hs
example (n : K.t) (tr : T.t) (hs : SearchTree.SearchTree.{u,v,max v w,k} T K tr) :
    SearchTree.key_set.{u,v,max v w,k} T K (BinTreeDelete.pushdown_delete.{u,v,max u w,k} T K n tr) ≃ₛ
      (Sets.complement (Sets_singleton_setoid K n) ∩ SearchTree.key_set.{u,v,max v w,k} T K tr) :=
  BinTreeDelete.pushdown_delete_key_set T K n tr hs
example (n : N.t) (l r : T.t) (hs : SearchTree.SearchTree.{u,v,max v w,k} T K (T.make_tree n l r)) :
    SearchTree.key_set.{u,v,max v w,k} T K (BinTreeDelete.delete_min.{u,v,max u w} T (T.make_tree n l r)) ≃ₛ
      (SearchTree.key_set.{u,v,max v w,k} T K (T.make_tree n l r) ∩
        Sets.complement (Sets_singleton_setoid K (K.of_node (BinTreeDelete.min_node.{u,v,max v w} T n (T.make_tree n l r))))) :=
  BinTreeDelete.delete_min_key_set T K n l r hs

example (n : K.t) (tr : T.t) (s : K.t → Prop) (hs : SearchTree.SearchTree.{u,v,max v w,k} T K tr)
    (ho : keys_keys_lt K (SearchTree.key_set.{u,v,max v w,k} T K (BinTreeDelete.delete.{u,v,max u w,k} T K n tr)) s) :
    keys_keys_lt K (Sets.complement (Sets_singleton_setoid K n) ∩ SearchTree.key_set.{u,v,max v w,k} T K tr) s := by
  have he : SearchTree.key_set.{u,v,max v w,k} T K (BinTreeDelete.delete.{u,v,max u w,k} T K n tr) ≃ₛ
      (Sets.complement (Sets_singleton_setoid K n) ∩ SearchTree.key_set.{u,v,max v w,k} T K tr) :=
    BinTreeDelete.delete_key_set T K n tr hs
  rel_rw [he] at ho
  exact ho
