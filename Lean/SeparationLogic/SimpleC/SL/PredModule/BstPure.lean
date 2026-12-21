import SimpleC.SL.PredModule.BstKeyValue
import AUXLib.BinaryTreeOrderedInsert
import AUXLib.BinaryTreeOrderedDelete
import AUXLib.BinaryTreePaths
import AUXLib.BinaryTreePredecessor

namespace SimpleC.SL.PredModule.BstPredWithStoreSig

open AUXLib

universe u v w

variable (KV : BstKeyValueSig.{u, v})

abbrev key := KV.key
abbrev value := KV.value
abbrev tree := AUXLib.BinaryTree.Tree KV.key KV.value
abbrev mapping := AUXLib.BinaryTree.Mapping KV.key KV.value
abbrev half_tree := AUXLib.BinaryTree.Paths.half_tree KV.key KV.value
abbrev partial_tree := AUXLib.BinaryTree.Paths.partial_tree KV.key KV.value
abbrev combine_tree (pt : partial_tree KV) (tr : tree KV) :=
  AUXLib.BinaryTree.Paths.combine_tree pt tr
abbrev empty_partial_tree : partial_tree KV := []

namespace get_right_most
abbrev result := AUXLib.BinaryTree.Paths.get_right_most.result KV.key KV.value
end get_right_most

abbrev find_pre (l : tree KV) (k : KV.key) (v : KV.value) (r : tree KV) :=
  AUXLib.BinaryTree.Paths.find_pre l k v r

theorem combine_tree_make_tree (pt : partial_tree KV) (k : KV.key) (v : KV.value)
    (l tr : tree KV) :
    combine_tree KV (pt ++ [.RH k v l]) tr = .make_tree l k v (combine_tree KV pt tr) :=
  AUXLib.BinaryTree.Paths.combine_tree_make_tree pt k v l tr

theorem combine_tree_pt_assoc (pt1 pt2 : partial_tree KV) (tr : tree KV) :
    combine_tree KV pt1 (combine_tree KV pt2 tr) = combine_tree KV (pt2 ++ pt1) tr :=
  AUXLib.BinaryTree.Paths.combine_tree_pt_assoc pt1 pt2 tr

namespace Node
abbrev t := KV.key × KV.value
end Node

namespace BinTree

abbrev t := tree KV
abbrev empty : t KV := .empty
abbrev make_tree (n : Node.t KV) (l r : t KV) : t KV :=
  .make_tree l n.1 n.2 r

/-- One universe-polymorphic eliminator covers Coq's Prop/Set/Type eliminators.
The node-first step has exactly the source BinTree interface's argument order. -/
def t_rect (P : t KV → Sort w) (he : P (empty KV))
    (hm : ∀ n l, P l → ∀ r, P r → P (make_tree KV n l r)) :
    ∀ tr, P tr
  | .empty => he
  | .make_tree l k v r =>
      hm (k, v) l (t_rect P he hm l) r (t_rect P he hm r)

abbrev t_rec := @t_rect
abbrev t_ind := @t_rect

theorem t_rect_empty (P : t KV → Sort w) (he : P (empty KV))
    (hm : ∀ n l, P l → ∀ r, P r → P (make_tree KV n l r)) :
    t_rect KV P he hm (empty KV) = he := rfl

theorem t_rect_make_tree (P : t KV → Sort w) (he : P (empty KV))
    (hm : ∀ n l, P l → ∀ r, P r → P (make_tree KV n l r))
    (n : Node.t KV) (l r : t KV) :
    t_rect KV P he hm (make_tree KV n l r) =
      hm n l (t_rect KV P he hm l) r (t_rect KV P he hm r) := rfl

theorem t_rec_empty (P : t KV → Sort w) (he : P (empty KV))
    (hm : ∀ n l, P l → ∀ r, P r → P (make_tree KV n l r)) :
    t_rec KV P he hm (empty KV) = he := rfl

theorem t_rec_make_tree (P : t KV → Sort w) (he : P (empty KV))
    (hm : ∀ n l, P l → ∀ r, P r → P (make_tree KV n l r))
    (n : Node.t KV) (l r : t KV) :
    t_rec KV P he hm (make_tree KV n l r) =
      hm n l (t_rec KV P he hm l) r (t_rec KV P he hm r) := rfl

def t_caset (P : t KV → Sort w) (he : P (empty KV))
    (hm : ∀ n l r, P (make_tree KV n l r)) : ∀ tr, P tr :=
  t_rect KV P he (fun n l _ r _ => hm n l r)

abbrev t_case := @t_caset

theorem t_caset_empty (P : t KV → Sort w) (he : P (empty KV))
    (hm : ∀ n l r, P (make_tree KV n l r)) :
    t_caset KV P he hm (empty KV) = he := rfl

theorem t_caset_make_tree (P : t KV → Sort w) (he : P (empty KV))
    (hm : ∀ n l r, P (make_tree KV n l r)) (n : Node.t KV) (l r : t KV) :
    t_caset KV P he hm (make_tree KV n l r) = hm n l r := rfl

theorem t_case_empty (P : t KV → Sort w) (he : P (empty KV))
    (hm : ∀ n l r, P (make_tree KV n l r)) :
    t_case KV P he hm (empty KV) = he := rfl

theorem t_case_make_tree (P : t KV → Sort w) (he : P (empty KV))
    (hm : ∀ n l r, P (make_tree KV n l r)) (n : Node.t KV) (l r : t KV) :
    t_case KV P he hm (make_tree KV n l r) = hm n l r := rfl

end BinTree

namespace Key
abbrev t := KV.key
abbrev eq : KV.key → KV.key → Prop := Eq
abbrev lt := KV.key_lt
abbrev le := KV.key_le
abbrev compare := KV.key_compare
abbrev compare_spec := KV.key_compare_spec
abbrev eq_dec := KV.key_eq_dec
abbrev of_node (n : Node.t KV) := n.1
theorem lt_strorder : BstStrictOrder (lt KV) := KV.key_lt_strorder
theorem lt_compat (x x' y y' : KV.key) (hx : x = x') (hy : y = y') :
    lt KV x y ↔ lt KV x' y' := KV.key_lt_compat x x' y y' hx hy
theorem le_lteq (x y : KV.key) : le KV x y ↔ lt KV x y ∨ x = y :=
  KV.key_le_lteq x y
theorem eq_equiv : _root_.Equivalence (eq KV) := ⟨Eq.refl, Eq.symm, Eq.trans⟩
end Key

namespace Value
abbrev t := KV.value
abbrev of_node (n : Node.t KV) := n.2
abbrev eq_dec := KV.value_eq_dec
end Value

-- Instances stay local: two libraries may use the same carrier with different
-- comparisons. The public functions below retain KV as an explicit parameter.
local instance : LT KV.key := KV.ltInstance
local instance : DecidableEq KV.key := KV.key_eq_dec
local instance : DecidableSetoid KV.key := KV.decidableSetoid
local instance : DecidableLT KV.key := KV.decidableLT

namespace Key

/-- The source Key.dec three-way decision, with proofs derived from this KV.
No independent comparison or additional law is requested from callers. -/
def dec (x y : KV.key) : OrderDecision x y :=
  if hlt : x < y then .lt hlt
  else if heq : x = y then .eq heq
  else .gt (by
    rcases KV.key_trichotomy x y with h | h | h
    · exact False.elim (hlt h)
    · exact False.elim (heq h)
    · exact h)

end Key

abbrev key_set (tr : tree KV) := AUXLib.BinaryTree.key_set tr
abbrev tree_kv (tr : tree KV) (k : KV.key) (v : KV.value) :=
  AUXLib.BinaryTree.tree_kv tr k v

namespace Map

abbrev t := mapping KV
abbrev equiv (a b : t KV) := AUXLib.BinaryTree.Map.equiv a b
abbrev empty : t KV := AUXLib.BinaryTree.Map.empty
abbrev singleton (k : KV.key) (v : KV.value) := AUXLib.BinaryTree.Map.singleton k v
abbrev merge (a b : t KV) :=
  letI : DecidableEq KV.value := KV.value_eq_dec
  AUXLib.BinaryTree.Map.merge a b
abbrev filter_lt (k : KV.key) (m : t KV) := AUXLib.BinaryTree.Map.filter_lt k m
abbrev filter_gt (k : KV.key) (m : t KV) := AUXLib.BinaryTree.Map.filter_gt k m
abbrev insert (k : KV.key) (v : KV.value) (m : t KV) := AUXLib.BinaryTree.Map.insert k v m
abbrev delete (k : KV.key) (m : t KV) := AUXLib.BinaryTree.Map.delete k m
abbrev domain (m : t KV) := AUXLib.BinaryTree.Map.domain m

end Map

abbrev SearchTree (tr : tree KV) := AUXLib.BinaryTree.SearchTree tr
abbrev Abs (tr : tree KV) (m : mapping KV) := AUXLib.BinaryTree.Abs tr m
abbrev tree_insert (k : KV.key) (v : KV.value) (tr : tree KV) :=
  AUXLib.BinaryTree.insert k v tr
abbrev tree_pre_merge (tl tr : tree KV) := AUXLib.BinaryTree.tree_pre_merge tl tr
abbrev tree_delete (k : KV.key) (tr : tree KV) := AUXLib.BinaryTree.delete k tr
abbrev tree_delete' (k : KV.key) (tr : tree KV) := AUXLib.BinaryTree.Paths.tree_delete' k tr
abbrev map_insert (k : KV.key) (v : KV.value) (m : mapping KV) :=
  AUXLib.BinaryTree.Map.insert k v m
abbrev map_delete (k : KV.key) (m : mapping KV) := AUXLib.BinaryTree.Map.delete k m

theorem tree_insert_same_def (k : KV.key) (v : KV.value) :
    tree_insert KV k v = AUXLib.BinaryTree.insert k v := rfl
theorem tree_pre_merge_same_def (tl tr : tree KV) :
    tree_pre_merge KV tl tr = AUXLib.BinaryTree.tree_pre_merge tl tr := rfl
theorem tree_delete_same_def (k : KV.key) (tr : tree KV) :
    tree_delete KV k tr = AUXLib.BinaryTree.delete k tr := rfl

theorem insert_SearchTree (tr : tree KV) (k : KV.key) (v : KV.value)
    (h : SearchTree KV tr) : SearchTree KV (tree_insert KV k v tr) :=
  AUXLib.BinaryTree.OrderedFacts.insert_SearchTree KV.key_lt_strorder.irrefl
    KV.key_lt_strorder.trans KV.key_trichotomy tr k v h

theorem insert_Abs (tr : tree KV) (m : mapping KV) (k : KV.key) (v : KV.value)
    (hs : SearchTree KV tr) (hm : Abs KV tr m) :
    Abs KV (tree_insert KV k v tr) (map_insert KV k v m) :=
  AUXLib.BinaryTree.OrderedFacts.insert_Abs KV.key_lt_strorder.irrefl
    KV.key_lt_strorder.trans KV.key_trichotomy tr m k v hs hm

theorem delete_SearchTree (tr : tree KV) (k : KV.key) (h : SearchTree KV tr) :
    SearchTree KV (tree_delete KV k tr) :=
  AUXLib.BinaryTree.OrderedFacts.delete_SearchTree KV.key_lt_strorder.irrefl
    KV.key_lt_strorder.trans KV.key_trichotomy tr k h

theorem delete_Abs (tr : tree KV) (m : mapping KV) (k : KV.key)
    (hs : SearchTree KV tr) (hm : Abs KV tr m) :
    Abs KV (tree_delete KV k tr) (map_delete KV k m) :=
  AUXLib.BinaryTree.OrderedFacts.delete_Abs KV.key_lt_strorder.irrefl
    KV.key_lt_strorder.trans KV.key_trichotomy tr m k hs hm

theorem delete'_SearchTree (tr : tree KV) (k : KV.key) (h : SearchTree KV tr) :
    SearchTree KV (tree_delete' KV k tr) :=
  AUXLib.BinaryTree.Paths.PredecessorFacts.delete'_SearchTree KV.key_lt_strorder.trans
    KV.key_lt_strorder.irrefl KV.key_trichotomy tr k h

theorem delete'_Abs (tr : tree KV) (m : mapping KV) (k : KV.key)
    (hs : SearchTree KV tr) (hm : Abs KV tr m) :
    Abs KV (tree_delete' KV k tr) (map_delete KV k m) :=
  AUXLib.BinaryTree.Paths.PredecessorFacts.delete'_Abs KV.key_lt_strorder.trans
    KV.key_lt_strorder.irrefl KV.key_trichotomy tr m k hs hm

end SimpleC.SL.PredModule.BstPredWithStoreSig
