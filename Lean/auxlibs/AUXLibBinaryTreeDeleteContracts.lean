import AUXLib.BinaryTree.Delete
import AUXLibBinaryTreeKeyContracts

set_option warningAsError true
open AUXLib.BinaryTree KEY_NOTAIION_SIG BinTreeDelete
universe u v w k a

-- These test-only commands factor the module parameters, not the source statement.
set_option quotPrecheck false
set_option hygiene false in
local macro "check_delete_tree " d:ident " : " ty:term : command =>
  `(check_key_type $d : ∀ {N : NODE_SIG.{u}} (T : BIN_TREE_SIG.{u,v,max v w} N), $ty)
set_option hygiene false in
local macro "check_delete_key " d:ident " : " ty:term : command =>
  `(check_key_type $d : ∀ {N : NODE_SIG.{u}} (T : BIN_TREE_SIG.{u,v,max v w} N) (K : KEY_SIG.{u,k} N), $ty)
set_option hygiene false in
local macro "check_delete_node " d:ident " : " ty:term : command =>
  `(check_key_type $d : ∀ {N : NODE_SIG.{u}} (T : BIN_TREE_SIG.{u,v,max u w} N), $ty)
set_option hygiene false in
local macro "check_delete_sem " d:ident " : " ty:term : command =>
  `(check_key_type $d : ∀ {N : NODE_SIG.{u}} (T : BIN_TREE_SIG.{u,v,max u v w} N) (K : KEY_SIG.{u,k} N), $ty)
set_option hygiene false in
local macro "check_delete_val " d:ident " : " ty:term : command =>
  `(check_key_type $d : ∀ {N : NODE_SIG.{u}} (T : BIN_TREE_SIG.{u,v,max u v w} N) (K : KEY_SIG.{u,k} N)
    (V : VALUE_SIG.{u,a} N), $ty)
set_option quotPrecheck true

check_delete_tree tree_pre_merge : T.t → T.t → T.t
check_delete_key delete : K.t → T.t → T.t
check_delete_tree delete_min : T.t → T.t
check_delete_node min_node : N.t → T.t → N.t
check_delete_sem swap_delete : K.t → T.t → T.t
check_delete_tree pushdown_left : T.t → T.t → T.t
check_delete_key pushdown_delete : K.t → T.t → T.t

check_delete_tree tree_pre_merge_empty : ∀ tr, tree_pre_merge.{u,v,w} T T.empty tr = tr
check_delete_tree tree_pre_merge_maketree : ∀ n l r tr,
  tree_pre_merge.{u,v,w} T (T.make_tree n l r) tr = T.make_tree n l (tree_pre_merge.{u,v,w} T r tr)
check_delete_key delete_empty : ∀ n, delete.{u,v,w,k} T K n T.empty = T.empty
check_delete_key delete_make_tree_lt : ∀ key n l r, K.lt key (K.of_node n) →
  delete.{u,v,w,k} T K key (T.make_tree n l r) = T.make_tree n (delete.{u,v,w,k} T K key l) r
check_delete_key delete_make_tree_eq : ∀ key n l r, K.eq key (K.of_node n) →
  delete.{u,v,w,k} T K key (T.make_tree n l r) = tree_pre_merge.{u,v,w} T l r
check_delete_key delete_make_tree_gt : ∀ key n l r, K.lt (K.of_node n) key →
  delete.{u,v,w,k} T K key (T.make_tree n l r) = T.make_tree n l (delete.{u,v,w,k} T K key r)
check_delete_tree delete_min_empty : delete_min.{u,v,w} T T.empty = T.empty
check_delete_tree delete_min_size_1 : ∀ n r, delete_min.{u,v,w} T (T.make_tree n T.empty r) = r
check_delete_tree delete_min_make_tree : ∀ n0 r0 n1 l1 r1,
  delete_min.{u,v,w} T (T.make_tree n0 (T.make_tree n1 l1 r1) r0) =
    T.make_tree n0 (delete_min.{u,v,w} T (T.make_tree n1 l1 r1)) r0
check_delete_node min_node_empty : ∀ n, min_node.{u,v,w} T n T.empty = n
check_delete_node min_node_size_1 : ∀ n n0 r, min_node.{u,v,w} T n (T.make_tree n0 T.empty r) = n0
check_delete_node min_node_make_tree : ∀ n n0 n1 l1 r1 r,
  min_node.{u,v,w} T n (T.make_tree n0 (T.make_tree n1 l1 r1) r) = min_node.{u,v,w} T n (T.make_tree n1 l1 r1)
check_delete_node min_node_same_def : ∀ n0 n1 n l r,
  min_node.{u,v,w} T n0 (T.make_tree n l r) = min_node.{u,v,w} T n1 (T.make_tree n l r)

check_delete_sem swap_delete_empty : ∀ n, swap_delete.{u,v,w,k} T K n T.empty = T.empty
check_delete_sem swap_delete_make_tree_lt : ∀ key n l r, K.lt key (K.of_node n) →
  swap_delete.{u,v,w,k} T K key (T.make_tree n l r) = T.make_tree n (swap_delete.{u,v,w,k} T K key l) r
check_delete_sem swap_delete_make_tree_gt : ∀ key n l r, K.lt (K.of_node n) key →
  swap_delete.{u,v,w,k} T K key (T.make_tree n l r) = T.make_tree n l (swap_delete.{u,v,w,k} T K key r)
check_delete_sem swap_delete_make_tree_eq_r_empty : ∀ key n l, K.eq key (K.of_node n) →
  swap_delete.{u,v,w,k} T K key (T.make_tree n l T.empty) = l
check_delete_sem swap_delete_make_tree_eq_l_empty : ∀ key n r, K.eq key (K.of_node n) →
  swap_delete.{u,v,w,k} T K key (T.make_tree n T.empty r) = r
check_delete_sem swap_delete_make_tree_eq : ∀ key n n1 l1 r1 n2 l2 r2, K.eq key (K.of_node n) →
  swap_delete.{u,v,w,k} T K key (T.make_tree n (T.make_tree n1 l1 r1) (T.make_tree n2 l2 r2)) =
    T.make_tree (min_node.{u,v,max v w} T n (T.make_tree n2 l2 r2)) (T.make_tree n1 l1 r1)
      (delete_min.{u,v,max u w} T (T.make_tree n2 l2 r2))

check_delete_tree pushdown_left_empty : ∀ tl, pushdown_left.{u,v,w} T tl T.empty = tl
check_delete_tree pushdown_left_make_tree : ∀ n l1 l2 r,
  pushdown_left.{u,v,w} T l1 (T.make_tree n l2 r) = T.make_tree n (pushdown_left.{u,v,w} T l1 l2) r
check_delete_key pushdown_delete_empty : ∀ n, pushdown_delete.{u,v,w,k} T K n T.empty = T.empty
check_delete_key pushdown_delete_make_tree_lt : ∀ key n l r, K.lt key (K.of_node n) →
  pushdown_delete.{u,v,w,k} T K key (T.make_tree n l r) = T.make_tree n (pushdown_delete.{u,v,w,k} T K key l) r
check_delete_key pushdown_delete_make_tree_eq : ∀ key n l r, K.eq key (K.of_node n) →
  pushdown_delete.{u,v,w,k} T K key (T.make_tree n l r) = pushdown_left.{u,v,w} T l r
check_delete_key pushdown_delete_make_tree_gt : ∀ key n l r, K.lt (K.of_node n) key →
  pushdown_delete.{u,v,w,k} T K key (T.make_tree n l r) = T.make_tree n l (pushdown_delete.{u,v,w,k} T K key r)

set_option quotPrecheck false
set_option hygiene false in
local notation "ks" => SearchTree.key_set.{u,v,max v w,k} T K
set_option hygiene false in
local notation "st" => SearchTree.SearchTree.{u,v,max v w,k} T K
set_option hygiene false in
local notation "kv" => Abstraction.tree_kv.{u,v,max v w,k,a} T K V
set_option hygiene false in
local notation "abs" => Abstraction.Abs.{u,v,max v w,k,a} T K V
set_option quotPrecheck true

check_delete_sem tree_pre_merge_key_set : ∀ l r,
  SetEquiv K (ks (tree_pre_merge.{u,v,max u w} T l r)) (Union K (ks l) (ks r))
check_delete_sem tree_pre_merge_SearchTree : ∀ l r, keys_keys_lt K (ks l) (ks r) → st l → st r →
  st (tree_pre_merge.{u,v,max u w} T l r)
check_delete_val tree_pre_merge_Abs : ∀ l r ml mr, keys_keys_lt K (ks l) (ks r) → st l → st r →
  abs l ml → abs r mr → abs (tree_pre_merge.{u,v,max u w} T l r) (MAP_SIG.merge K V ml mr)
check_delete_val tree_pre_merge_tree_kv : ∀ l r q val,
  kv l q val ∨ kv r q val ↔ kv (tree_pre_merge.{u,v,max u w} T l r) q val
check_delete_sem delete_key_set : ∀ n tr, st tr →
  SetEquiv K (ks (delete.{u,v,max u w,k} T K n tr)) (Intersect K (fun q => ¬Sets_singleton_setoid K n q) (ks tr))
check_delete_sem delete_SearchTree : ∀ tr n, st tr → st (delete.{u,v,max u w,k} T K n tr)
check_delete_val delete_Abs : ∀ tr m n, st tr → abs tr m →
  abs (delete.{u,v,max u w,k} T K n tr) (MAP_SIG.delete K V n m)

check_delete_sem min_node_in_tree : ∀ n0 n l r,
  ks (T.make_tree n l r) (K.of_node (min_node.{u,v,max v w} T n0 (T.make_tree n l r)))
check_delete_sem min_node_set_in_tree : ∀ n0 n l r q,
  Sets_singleton_setoid K (K.of_node (min_node.{u,v,max v w} T n0 (T.make_tree n l r))) q →
    ks (T.make_tree n l r) q
check_delete_sem min_node_lt : ∀ n0 n l r, st (T.make_tree n l r) →
  key_keys_lt K (K.of_node (min_node.{u,v,max v w} T n0 (T.make_tree n l r)))
    (ks (delete_min.{u,v,max u w} T (T.make_tree n l r)))
check_delete_sem delete_min_key_set : ∀ n l r, st (T.make_tree n l r) →
  SetEquiv K (ks (delete_min.{u,v,max u w} T (T.make_tree n l r)))
    (Intersect K (ks (T.make_tree n l r))
      (fun q => ¬Sets_singleton_setoid K (K.of_node (min_node.{u,v,max v w} T n (T.make_tree n l r))) q))
check_delete_sem delete_min_Searchtree : ∀ tr, st tr → st (delete_min.{u,v,max u w} T tr)
check_delete_val delete_min_tree_kv : ∀ n l r q val,
  kv (T.make_tree n l r) q val ↔
    (K.eq q (K.of_node (min_node.{u,v,max v w} T n (T.make_tree n l r))) ∧
      val = V.of_node (min_node.{u,v,max v w} T n (T.make_tree n l r))) ∨
    kv (delete_min.{u,v,max u w} T (T.make_tree n l r)) q val
check_delete_sem swap_delete_key_set : ∀ n tr, st tr →
  SetEquiv K (ks (swap_delete.{u,v,w,k} T K n tr)) (Intersect K (fun q => ¬Sets_singleton_setoid K n q) (ks tr))
check_delete_sem swap_delete_SearchTree : ∀ tr n, st tr → st (swap_delete.{u,v,w,k} T K n tr)
check_delete_val swap_delete_Abs : ∀ tr m n, st tr → abs tr m →
  abs (swap_delete.{u,v,w,k} T K n tr) (MAP_SIG.delete K V n m)

check_delete_sem pushdown_left_key_set : ∀ l r,
  SetEquiv K (ks (pushdown_left.{u,v,max u w} T l r)) (Union K (ks l) (ks r))
check_delete_sem pushdown_left_SearchTree : ∀ l r, st l → st r → keys_keys_lt K (ks l) (ks r) →
  st (pushdown_left.{u,v,max u w} T l r)
check_delete_val pushdown_left_tree_kv : ∀ l r q val,
  kv (pushdown_left.{u,v,max u w} T l r) q val ↔ kv l q val ∨ kv r q val
check_delete_sem pushdown_delete_key_set : ∀ n tr, st tr →
  SetEquiv K (ks (pushdown_delete.{u,v,max u w,k} T K n tr)) (Intersect K (fun q => ¬Sets_singleton_setoid K n q) (ks tr))
check_delete_sem pushdown_delete_SearchTree : ∀ tr n, st tr → st (pushdown_delete.{u,v,max u w,k} T K n tr)
check_delete_val pushdown_delete_Abs : ∀ tr m n, st tr → abs tr m →
  abs (pushdown_delete.{u,v,max u w,k} T K n tr) (MAP_SIG.delete K V n m)

section DefinitionShapes
variable {N : NODE_SIG.{u}} (T : BIN_TREE_SIG.{u,v,max u v w} N) (K : KEY_SIG.{u,k} N)

example : tree_pre_merge.{u,v,max u w} T = fun l r =>
    (T.t_rect (fun _ => ULift.{max u w} (T.t → T.t)) ⟨fun tr => tr⟩
      (fun n l _ _ dr => ⟨fun tr => T.make_tree n l (dr.down tr)⟩) l).down r := rfl
example (q : K.t) : delete.{u,v,max u w,k} T K q = fun tr =>
    (T.t_rect (fun _ => ULift.{max u w} T.t) ⟨T.empty⟩
      (fun n l dl r dr => match K.dec q (K.of_node n) with
        | .inleft (.left _) => ⟨T.make_tree n dl.down r⟩
        | .inright _ => ⟨tree_pre_merge.{u,v,max u w} T l r⟩
        | .inleft (.right _) => ⟨T.make_tree n l dr.down⟩) tr).down := rfl
example : delete_min.{u,v,max u w} T = fun tr =>
    (T.t_rect (fun _ => ULift.{max u w} T.t) ⟨T.empty⟩
      (fun n l dl r _ => T.t_caset (fun _ => ULift.{max u w} T.t) ⟨r⟩
        (fun _ _ _ => ⟨T.make_tree n dl.down r⟩) l) tr).down := rfl
example (n0 : N.t) : min_node.{u,v,max v w} T n0 = fun tr =>
    (T.t_rect (fun _ => ULift.{max v w} N.t) ⟨n0⟩
      (fun n l dl _ _ => T.t_caset (fun _ => ULift.{max v w} N.t) ⟨n⟩
        (fun _ _ _ => dl) l) tr).down := rfl
example (q : K.t) : swap_delete.{u,v,w,k} T K q = fun tr =>
    (T.t_rect (fun _ => ULift.{max u w} T.t) ⟨T.empty⟩
      (fun n l dl r dr => match K.dec q (K.of_node n) with
        | .inleft (.left _) => ⟨T.make_tree n dl.down r⟩
        | .inright _ => T.t_caset (fun _ => ULift.{max u w} T.t) ⟨l⟩
            (fun _ _ _ => T.t_caset (fun _ => ULift.{max u w} T.t) ⟨r⟩
              (fun _ _ _ => ⟨T.make_tree (min_node.{u,v,max v w} T n r) l
                (delete_min.{u,v,max u w} T r)⟩) l) r
        | .inleft (.right _) => ⟨T.make_tree n l dr.down⟩) tr).down := rfl
example (tl : T.t) : pushdown_left.{u,v,max u w} T tl = fun tr =>
    (T.t_rect (fun _ => ULift.{max u w} T.t) ⟨tl⟩
      (fun n _ dl r _ => ⟨T.make_tree n dl.down r⟩) tr).down := rfl
example (q : K.t) : pushdown_delete.{u,v,max u w,k} T K q = fun tr =>
    (T.t_rect (fun _ => ULift.{max u w} T.t) ⟨T.empty⟩
      (fun n l dl r dr => match K.dec q (K.of_node n) with
        | .inleft (.left _) => ⟨T.make_tree n dl.down r⟩
        | .inright _ => ⟨pushdown_left.{u,v,max u w} T l r⟩
        | .inleft (.right _) => ⟨T.make_tree n l dr.down⟩) tr).down := rfl
end DefinitionShapes

#print axioms tree_pre_merge
#print axioms delete
#print axioms min_node
#print axioms swap_delete
#print axioms delete_key_set
#print axioms delete_Abs
#print axioms min_node_lt
#print axioms delete_min_tree_kv
#print axioms swap_delete_SearchTree
#print axioms swap_delete_Abs
#print axioms pushdown_delete_Abs
