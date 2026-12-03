import AUXLib.BinaryTree.Abstraction
import AUXLibBinaryTreeKeyContracts

set_option warningAsError true
open AUXLib.BinaryTree KEY_NOTAIION_SIG
universe u v w k a

check_key_type MAP_SIG.equiv : ∀ {N : NODE_SIG.{u}} (K : KEY_SIG.{u,k} N) (V : VALUE_SIG.{u,a} N),
  (K.t → Option V.t) → (K.t → Option V.t) → Prop
check_key_type MAP_SIG.empty : ∀ {N : NODE_SIG.{u}} (K : KEY_SIG.{u,k} N) (V : VALUE_SIG.{u,a} N), K.t → Option V.t
check_key_type MAP_SIG.singleton : ∀ {N : NODE_SIG.{u}} (K : KEY_SIG.{u,k} N) (V : VALUE_SIG.{u,a} N), K.t → V.t → K.t → Option V.t
check_key_type MAP_SIG.merge : ∀ {N : NODE_SIG.{u}} (K : KEY_SIG.{u,k} N) (V : VALUE_SIG.{u,a} N),
  (K.t → Option V.t) → (K.t → Option V.t) → K.t → Option V.t
check_key_type MAP_SIG.filter_lt : ∀ {N : NODE_SIG.{u}} (K : KEY_SIG.{u,k} N) (V : VALUE_SIG.{u,a} N), K.t → (K.t → Option V.t) → K.t → Option V.t
check_key_type MAP_SIG.filter_gt : ∀ {N : NODE_SIG.{u}} (K : KEY_SIG.{u,k} N) (V : VALUE_SIG.{u,a} N), K.t → (K.t → Option V.t) → K.t → Option V.t
check_key_type MAP_SIG.insert : ∀ {N : NODE_SIG.{u}} (K : KEY_SIG.{u,k} N) (V : VALUE_SIG.{u,a} N), K.t → V.t → (K.t → Option V.t) → K.t → Option V.t
check_key_type MAP_SIG.delete : ∀ {N : NODE_SIG.{u}} (K : KEY_SIG.{u,k} N) (V : VALUE_SIG.{u,a} N), K.t → (K.t → Option V.t) → K.t → Option V.t
check_key_type MAP_SIG.domain : ∀ {N : NODE_SIG.{u}} (K : KEY_SIG.{u,k} N) (V : VALUE_SIG.{u,a} N), (K.t → Option V.t) → K.t → Prop

check_key_type MapFacts.empty_iff : ∀ {N : NODE_SIG.{u}} (K : KEY_SIG.{u,k} N) (V : VALUE_SIG.{u,a} N) (k : K.t) (v : V.t),
  MAP_SIG.empty K V k = some v ↔ False
check_key_type MapFacts.single_iff : ∀ {N : NODE_SIG.{u}} (K : KEY_SIG.{u,k} N) (V : VALUE_SIG.{u,a} N) (k : K.t) (v : V.t) (k0 : K.t) (v0 : V.t),
  MAP_SIG.singleton K V k v k0 = some v0 ↔ K.eq k0 k ∧ v0 = v
check_key_type MapFacts.merge_iff : ∀ {N : NODE_SIG.{u}} (K : KEY_SIG.{u,k} N) (V : VALUE_SIG.{u,a} N) (m1 m2 : K.t → Option V.t) (k : K.t) (v : V.t),
  keys_keys_lt K (MAP_SIG.domain K V m1) (MAP_SIG.domain K V m2) →
  (MAP_SIG.merge K V m1 m2 k = some v ↔ m1 k = some v ∨ m2 k = some v)
check_key_type MapFacts.filter_lt_iff : ∀ {N : NODE_SIG.{u}} (K : KEY_SIG.{u,k} N) (V : VALUE_SIG.{u,a} N) (m : K.t → Option V.t) (k0 k : K.t) (v : V.t),
  MAP_SIG.filter_lt K V k0 m k = some v ↔ m k = some v ∧ K.lt k k0
check_key_type MapFacts.filter_gt_iff : ∀ {N : NODE_SIG.{u}} (K : KEY_SIG.{u,k} N) (V : VALUE_SIG.{u,a} N) (m : K.t → Option V.t) (k0 k : K.t) (v : V.t),
  MAP_SIG.filter_gt K V k0 m k = some v ↔ m k = some v ∧ K.lt k0 k
check_key_type MapFacts.filter_lt_eq : ∀ {N : NODE_SIG.{u}} (K : KEY_SIG.{u,k} N) (V : VALUE_SIG.{u,a} N) (m : K.t → Option V.t) (k0 k : K.t),
  K.lt k k0 → MAP_SIG.filter_lt K V k0 m k = m k
check_key_type MapFacts.filter_gt_eq : ∀ {N : NODE_SIG.{u}} (K : KEY_SIG.{u,k} N) (V : VALUE_SIG.{u,a} N) (m : K.t → Option V.t) (k0 k : K.t),
  K.lt k0 k → MAP_SIG.filter_gt K V k0 m k = m k
check_key_type MapFacts.insert_iff : ∀ {N : NODE_SIG.{u}} (K : KEY_SIG.{u,k} N) (V : VALUE_SIG.{u,a} N) (k : K.t) (v : V.t) (m : K.t → Option V.t) (k0 : K.t) (v0 : V.t),
  MAP_SIG.insert K V k v m k0 = some v0 ↔ (K.eq k0 k ∧ v0 = v) ∨ (¬K.eq k0 k ∧ m k0 = some v0)
check_key_type MapFacts.delete_iff : ∀ {N : NODE_SIG.{u}} (K : KEY_SIG.{u,k} N) (V : VALUE_SIG.{u,a} N) (k : K.t) (m : K.t → Option V.t) (k0 : K.t) (v0 : V.t),
  MAP_SIG.delete K V k m k0 = some v0 ↔ ¬K.eq k0 k ∧ m k0 = some v0
check_key_type MapFacts.empty_domain : ∀ {N : NODE_SIG.{u}} (K : KEY_SIG.{u,k} N) (V : VALUE_SIG.{u,a} N),
  SetEquiv K (MAP_SIG.domain K V (MAP_SIG.empty K V)) (Empty K)
check_key_type MapFacts.singleton_domain : ∀ {N : NODE_SIG.{u}} (K : KEY_SIG.{u,k} N) (V : VALUE_SIG.{u,a} N) (k : K.t) (v : V.t),
  SetEquiv K (MAP_SIG.domain K V (MAP_SIG.singleton K V k v)) (Sets_singleton_setoid K k)
check_key_type MapFacts.merge_domain : ∀ {N : NODE_SIG.{u}} (K : KEY_SIG.{u,k} N) (V : VALUE_SIG.{u,a} N) (m1 m2 : K.t → Option V.t),
  keys_keys_lt K (MAP_SIG.domain K V m1) (MAP_SIG.domain K V m2) →
  SetEquiv K (MAP_SIG.domain K V (MAP_SIG.merge K V m1 m2)) (Union K (MAP_SIG.domain K V m1) (MAP_SIG.domain K V m2))
check_key_type MapFacts.insert_domain : ∀ {N : NODE_SIG.{u}} (K : KEY_SIG.{u,k} N) (V : VALUE_SIG.{u,a} N) (k : K.t) (v : V.t) (m : K.t → Option V.t),
  SetEquiv K (MAP_SIG.domain K V (MAP_SIG.insert K V k v m)) (Union K (Sets_singleton_setoid K k) (MAP_SIG.domain K V m))
check_key_type MapFacts.delete_domain : ∀ {N : NODE_SIG.{u}} (K : KEY_SIG.{u,k} N) (V : VALUE_SIG.{u,a} N) (k : K.t) (m : K.t → Option V.t),
  SetEquiv K (MAP_SIG.domain K V (MAP_SIG.delete K V k m)) (Intersect K (MAP_SIG.domain K V m) (fun k0 => ¬Sets_singleton_setoid K k k0))
check_key_type MapFacts.domain_list_lt_merge : ∀ {N : NODE_SIG.{u}} (K : KEY_SIG.{u,k} N) (V : VALUE_SIG.{u,a} N)
  (ms1 : List (K.t → Option V.t)) (m2 m3 : K.t → Option V.t) (ms4 : List (K.t → Option V.t)),
  keys_list_lt K ((ms1 ++ m2 :: m3 :: ms4).map (MAP_SIG.domain K V)) →
  keys_list_lt K ((ms1 ++ MAP_SIG.merge K V m2 m3 :: ms4).map (MAP_SIG.domain K V))
check_key_type MapFacts.domain_list_lt_unmerge : ∀ {N : NODE_SIG.{u}} (K : KEY_SIG.{u,k} N) (V : VALUE_SIG.{u,a} N)
  (ms1 : List (K.t → Option V.t)) (m2 m3 : K.t → Option V.t) (ms4 : List (K.t → Option V.t)),
  keys_keys_lt K (MAP_SIG.domain K V m2) (MAP_SIG.domain K V m3) →
  keys_list_lt K ((ms1 ++ MAP_SIG.merge K V m2 m3 :: ms4).map (MAP_SIG.domain K V)) →
  keys_list_lt K ((ms1 ++ m2 :: m3 :: ms4).map (MAP_SIG.domain K V))
check_key_type MapFacts.domain_sublist_lt : ∀ {N : NODE_SIG.{u}} (K : KEY_SIG.{u,k} N) (V : VALUE_SIG.{u,a} N)
  (ms1 ms2 ms3 : List (K.t → Option V.t)),
  keys_list_lt K ((ms1 ++ (ms2 ++ ms3)).map (MAP_SIG.domain K V)) → keys_list_lt K (ms2.map (MAP_SIG.domain K V))

check_key_type SearchTree.key_set : ∀ {N : NODE_SIG.{u}} (T : BIN_TREE_SIG.{u,v,max u w} N) (K : KEY_SIG.{u,k} N), T.t → K.t → Prop
check_key_type SearchTree.SearchTree : ∀ {N : NODE_SIG.{u}} (T : BIN_TREE_SIG.{u,v,max u w} N) (_K : KEY_SIG.{u,k} N), T.t → Prop
check_key_type SearchTree.SearchTree_empty : ∀ {N : NODE_SIG.{u}} (T : BIN_TREE_SIG.{u,v,max u w} N) (K : KEY_SIG.{u,k} N), SearchTree.SearchTree T K T.empty
check_key_type SearchTree.SearchTree_make_tree : ∀ {N : NODE_SIG.{u}} (T : BIN_TREE_SIG.{u,v,max u w} N) (K : KEY_SIG.{u,k} N) (n : N.t) (l r : T.t),
  SearchTree.SearchTree T K (T.make_tree n l r) ↔ keys_key_lt K (SearchTree.key_set T K l) (K.of_node n) ∧
    key_keys_lt K (K.of_node n) (SearchTree.key_set T K r) ∧ SearchTree.SearchTree T K l ∧ SearchTree.SearchTree T K r
check_key_type SearchTree.key_set_equiv : ∀ {N : NODE_SIG.{u}} (T : BIN_TREE_SIG.{u,v,max u w} N) (K : KEY_SIG.{u,k} N) (tr : T.t) (k : K.t),
  SearchTree.key_set T K tr k ↔ SearchTree.key_set T K tr k
check_key_type SearchTree.key_set_empty : ∀ {N : NODE_SIG.{u}} (T : BIN_TREE_SIG.{u,v,max u w} N) (K : KEY_SIG.{u,k} N),
  SetEquiv K (SearchTree.key_set T K T.empty) (Empty K)
check_key_type SearchTree.key_set_make_tree : ∀ {N : NODE_SIG.{u}} (T : BIN_TREE_SIG.{u,v,max u w} N) (K : KEY_SIG.{u,k} N) (n : N.t) (l r : T.t),
  SetEquiv K (SearchTree.key_set T K (T.make_tree n l r))
    (Union K (Union K (SearchTree.key_set T K l) (Sets_singleton_setoid K (K.of_node n))) (SearchTree.key_set T K r))
check_key_type SearchTree.key_set_list_lt_make_tree : ∀ {N : NODE_SIG.{u}} (T : BIN_TREE_SIG.{u,v,max u w} N) (K : KEY_SIG.{u,k} N)
  (ss tt : List (K.t → Prop)) (n : N.t) (l r : T.t),
  SearchTree.SearchTree T K (T.make_tree n l r) → keys_list_lt K (ss ++ SearchTree.key_set T K (T.make_tree n l r) :: tt) →
  keys_list_lt K (ss ++ SearchTree.key_set T K l :: Sets_singleton_setoid K (K.of_node n) :: SearchTree.key_set T K r :: tt)

check_key_type Abstraction.tree_kv : ∀ {N : NODE_SIG.{u}} (T : BIN_TREE_SIG.{u,v,max u w} N) (K : KEY_SIG.{u,k} N) (V : VALUE_SIG.{u,a} N), T.t → K.t → V.t → Prop
check_key_type Abstraction.tree_kv_empty : ∀ {N : NODE_SIG.{u}} (T : BIN_TREE_SIG.{u,v,max u w} N) (K : KEY_SIG.{u,k} N) (V : VALUE_SIG.{u,a} N) (k : K.t) (v : V.t),
  ¬Abstraction.tree_kv T K V T.empty k v
check_key_type Abstraction.tree_kv_empty_iff : ∀ {N : NODE_SIG.{u}} (T : BIN_TREE_SIG.{u,v,max u w} N) (K : KEY_SIG.{u,k} N) (V : VALUE_SIG.{u,a} N) (k : K.t) (v : V.t),
  Abstraction.tree_kv T K V T.empty k v ↔ False
check_key_type Abstraction.tree_kv_make_tree_iff : ∀ {N : NODE_SIG.{u}} (T : BIN_TREE_SIG.{u,v,max u w} N) (K : KEY_SIG.{u,k} N) (V : VALUE_SIG.{u,a} N)
  (n : N.t) (l r : T.t) (k : K.t) (v : V.t),
  Abstraction.tree_kv T K V (T.make_tree n l r) k v ↔ Abstraction.tree_kv T K V l k v ∨
    (K.eq k (K.of_node n) ∧ v = V.of_node n) ∨ Abstraction.tree_kv T K V r k v
check_key_type Abstraction.tree_kv_key_set : ∀ {N : NODE_SIG.{u}} (T : BIN_TREE_SIG.{u,v,max u w} N) (K : KEY_SIG.{u,k} N) (V : VALUE_SIG.{u,a} N)
  (tr : T.t) (k : K.t) (v : V.t), Abstraction.tree_kv T K V tr k v → SearchTree.key_set T K tr k
check_key_type Abstraction.Abs : ∀ {N : NODE_SIG.{u}} (T : BIN_TREE_SIG.{u,v,max u w} N) (K : KEY_SIG.{u,k} N) (V : VALUE_SIG.{u,a} N), T.t → (K.t → Option V.t) → Prop
check_key_type Abstraction.Abs_domain : ∀ {N : NODE_SIG.{u}} (T : BIN_TREE_SIG.{u,v,max u w} N) (K : KEY_SIG.{u,k} N) (V : VALUE_SIG.{u,a} N)
  (tr : T.t) (m : K.t → Option V.t), Abstraction.Abs T K V tr m → SetEquiv K (SearchTree.key_set T K tr) (MAP_SIG.domain K V m)
check_key_type Abstraction.Abs_empty : ∀ {N : NODE_SIG.{u}} (T : BIN_TREE_SIG.{u,v,max u w} N) (K : KEY_SIG.{u,k} N) (V : VALUE_SIG.{u,a} N),
  Abstraction.Abs T K V T.empty (MAP_SIG.empty K V)
check_key_type Abstraction.Abs_empty_inv : ∀ {N : NODE_SIG.{u}} (T : BIN_TREE_SIG.{u,v,max u w} N) (K : KEY_SIG.{u,k} N) (V : VALUE_SIG.{u,a} N)
  (m : K.t → Option V.t), Abstraction.Abs T K V T.empty m → MAP_SIG.equiv K V m (MAP_SIG.empty K V)
check_key_type Abstraction.Abs_make_tree : ∀ {N : NODE_SIG.{u}} (T : BIN_TREE_SIG.{u,v,max u w} N) (K : KEY_SIG.{u,k} N) (V : VALUE_SIG.{u,a} N)
  (n : N.t) (l r : T.t) (ml mr : K.t → Option V.t), SearchTree.SearchTree T K (T.make_tree n l r) →
  Abstraction.Abs T K V l ml → Abstraction.Abs T K V r mr →
  Abstraction.Abs T K V (T.make_tree n l r) (MAP_SIG.merge K V (MAP_SIG.merge K V ml (MAP_SIG.singleton K V (K.of_node n) (V.of_node n))) mr)
check_key_type Abstraction.Abs_make_tree_revert : ∀ {N : NODE_SIG.{u}} (T : BIN_TREE_SIG.{u,v,max u w} N) (K : KEY_SIG.{u,k} N) (V : VALUE_SIG.{u,a} N)
  (n : N.t) (l r : T.t) (m : K.t → Option V.t), SearchTree.SearchTree T K (T.make_tree n l r) → Abstraction.Abs T K V (T.make_tree n l r) m →
  Abstraction.Abs T K V l (MAP_SIG.filter_lt K V (K.of_node n) m) ∧ Abstraction.Abs T K V r (MAP_SIG.filter_gt K V (K.of_node n) m) ∧
    m (K.of_node n) = some (V.of_node n)
