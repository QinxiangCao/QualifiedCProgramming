import AUXLib.BinaryTree.Insert
import AUXLibBinaryTreeKeyContracts

set_option warningAsError true
open AUXLib.BinaryTree
universe u v w k a

check_key_type BinTreeInsert.insert : ∀ {N : NODE_SIG.{u}} (T : BIN_TREE_SIG.{u,v,max v w} N)
  (_K : KEY_SIG.{u,k} N), N.t → T.t → T.t
check_key_type BinTreeInsert.insert_empty : ∀ {N : NODE_SIG.{u}} (T : BIN_TREE_SIG.{u,v,max v w} N)
  (K : KEY_SIG.{u,k} N) (n : N.t),
  BinTreeInsert.insert.{u,v,w,k} T K n T.empty = T.make_tree n T.empty T.empty
check_key_type BinTreeInsert.insert_make_tree_lt : ∀ {N : NODE_SIG.{u}} (T : BIN_TREE_SIG.{u,v,max v w} N)
  (K : KEY_SIG.{u,k} N) (n0 n : N.t) (l r : T.t), K.lt (K.of_node n0) (K.of_node n) →
  BinTreeInsert.insert.{u,v,w,k} T K n0 (T.make_tree n l r) =
    T.make_tree n (BinTreeInsert.insert.{u,v,w,k} T K n0 l) r
check_key_type BinTreeInsert.insert_make_tree_eq : ∀ {N : NODE_SIG.{u}} (T : BIN_TREE_SIG.{u,v,max v w} N)
  (K : KEY_SIG.{u,k} N) (n0 n : N.t) (l r : T.t), K.eq (K.of_node n0) (K.of_node n) →
  BinTreeInsert.insert.{u,v,w,k} T K n0 (T.make_tree n l r) = T.make_tree n0 l r
check_key_type BinTreeInsert.insert_make_tree_gt : ∀ {N : NODE_SIG.{u}} (T : BIN_TREE_SIG.{u,v,max v w} N)
  (K : KEY_SIG.{u,k} N) (n0 n : N.t) (l r : T.t), K.lt (K.of_node n) (K.of_node n0) →
  BinTreeInsert.insert.{u,v,w,k} T K n0 (T.make_tree n l r) =
    T.make_tree n l (BinTreeInsert.insert.{u,v,w,k} T K n0 r)
check_key_type BinTreeInsert.insert_key_set : ∀ {N : NODE_SIG.{u}} (T : BIN_TREE_SIG.{u,v,max u v w} N)
  (K : KEY_SIG.{u,k} N) (n : N.t) (tr : T.t),
  KEY_NOTAIION_SIG.SetEquiv K
    (SearchTree.key_set.{u,v,max v w,k} T K (BinTreeInsert.insert.{u,v,max u w,k} T K n tr))
    (KEY_NOTAIION_SIG.Union K (KEY_NOTAIION_SIG.Sets_singleton_setoid K (K.of_node n))
      (SearchTree.key_set.{u,v,max v w,k} T K tr))
check_key_type BinTreeInsert.insert_SearchTree : ∀ {N : NODE_SIG.{u}} (T : BIN_TREE_SIG.{u,v,max u v w} N)
  (K : KEY_SIG.{u,k} N) (tr : T.t) (n : N.t),
  SearchTree.SearchTree.{u,v,max v w,k} T K tr →
    SearchTree.SearchTree.{u,v,max v w,k} T K (BinTreeInsert.insert.{u,v,max u w,k} T K n tr)
check_key_type BinTreeInsert.insert_Abs : ∀ {N : NODE_SIG.{u}} (T : BIN_TREE_SIG.{u,v,max u v w} N)
  (K : KEY_SIG.{u,k} N) (V : VALUE_SIG.{u,a} N) (tr : T.t) (m : K.t → Option V.t) (n : N.t),
  SearchTree.SearchTree.{u,v,max v w,k} T K tr → Abstraction.Abs.{u,v,max v w,k,a} T K V tr m →
    Abstraction.Abs.{u,v,max v w,k,a} T K V (BinTreeInsert.insert.{u,v,max u w,k} T K n tr)
      (MAP_SIG.insert K V (K.of_node n) (V.of_node n) m)

example {N : NODE_SIG.{u}} (T : BIN_TREE_SIG.{u,v,max v w} N) (K : KEY_SIG.{u,k} N) (n0 : N.t) :
    BinTreeInsert.insert.{u,v,w,k} T K n0 =
      (fun tr => (T.t_rect (fun _ => ULift.{w} T.t) ⟨T.make_tree n0 T.empty T.empty⟩
        (fun n l tr_l r tr_r => match K.dec (K.of_node n0) (K.of_node n) with
          | .inleft (.left _) => ⟨T.make_tree n tr_l.down r⟩
          | .inright _ => ⟨T.make_tree n0 l r⟩
          | .inleft (.right _) => ⟨T.make_tree n l tr_r.down⟩) tr).down) := rfl

#print axioms BinTreeInsert.insert
#print axioms BinTreeInsert.insert_key_set
#print axioms BinTreeInsert.insert_SearchTree
#print axioms BinTreeInsert.insert_Abs
