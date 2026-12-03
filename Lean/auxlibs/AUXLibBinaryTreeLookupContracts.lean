import AUXLib.BinaryTree.Lookup
import AUXLibBinaryTreeKeyContracts

set_option warningAsError true
open AUXLib.BinaryTree BinTreeLookup
universe u v w k a

check_key_type look_up : ∀ {N : NODE_SIG.{u}} (T : BIN_TREE_SIG.{u,v,max a w} N)
  (K : KEY_SIG.{u,k} N) (V : VALUE_SIG.{u,a} N), K.t → T.t → Option V.t
check_key_type look_up_empty : ∀ {N : NODE_SIG.{u}} (T : BIN_TREE_SIG.{u,v,max a w} N)
  (K : KEY_SIG.{u,k} N) (V : VALUE_SIG.{u,a} N) (n : K.t),
  look_up.{u,v,w,k,a} T K V n T.empty = none
check_key_type look_up_make_tree_lt : ∀ {N : NODE_SIG.{u}} (T : BIN_TREE_SIG.{u,v,max a w} N)
  (K : KEY_SIG.{u,k} N) (V : VALUE_SIG.{u,a} N) (n0 : K.t) (n : N.t) (l r : T.t),
  K.lt n0 (K.of_node n) → look_up.{u,v,w,k,a} T K V n0 (T.make_tree n l r) = look_up.{u,v,w,k,a} T K V n0 l
check_key_type look_up_make_tree_eq : ∀ {N : NODE_SIG.{u}} (T : BIN_TREE_SIG.{u,v,max a w} N)
  (K : KEY_SIG.{u,k} N) (V : VALUE_SIG.{u,a} N) (n0 : K.t) (n : N.t) (l r : T.t),
  K.eq n0 (K.of_node n) → look_up.{u,v,w,k,a} T K V n0 (T.make_tree n l r) = some (V.of_node n)
check_key_type look_up_make_tree_gt : ∀ {N : NODE_SIG.{u}} (T : BIN_TREE_SIG.{u,v,max a w} N)
  (K : KEY_SIG.{u,k} N) (V : VALUE_SIG.{u,a} N) (n0 : K.t) (n : N.t) (l r : T.t),
  K.lt (K.of_node n) n0 → look_up.{u,v,w,k,a} T K V n0 (T.make_tree n l r) = look_up.{u,v,w,k,a} T K V n0 r
check_key_type look_up_Correctness : ∀ {N : NODE_SIG.{u}} (T : BIN_TREE_SIG.{u,v,max u a w} N)
  (K : KEY_SIG.{u,k} N) (V : VALUE_SIG.{u,a} N) (tr : T.t) (m : K.t → Option V.t) (n : K.t),
  SearchTree.SearchTree.{u,v,max a w,k} T K tr → Abstraction.Abs.{u,v,max a w,k,a} T K V tr m →
  (∀ k1 k2, K.eq k1 k2 → m k1 = m k2) → look_up.{u,v,max u w,k,a} T K V n tr = m n

example {N : NODE_SIG.{u}} (T : BIN_TREE_SIG.{u,v,max a w} N)
    (K : KEY_SIG.{u,k} N) (V : VALUE_SIG.{u,a} N) (key : K.t) :
    look_up.{u,v,w,k,a} T K V key =
      (fun tr => (T.t_rect (fun _ => ULift.{w} (Option V.t)) ⟨none⟩
        (fun n _ left _ right => match K.dec key (K.of_node n) with
          | .inleft (.left _) => left
          | .inright _ => ⟨some (V.of_node n)⟩
          | .inleft (.right _) => right) tr).down) := rfl

#print axioms look_up
#print axioms look_up_Correctness
