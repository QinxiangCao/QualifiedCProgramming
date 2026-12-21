import SimpleC.SL.PredModule.BstPure
import BstPureTests
import Lean.PrivateName
import Lean.Util.CollectAxioms

set_option autoImplicit false

namespace BstPureContractTests
open SimpleC.SL.PredModule SimpleC.SL.PredModule.BstPredWithStoreSig

universe u v w
variable (KV : BstKeyValueSig.{u,v})

theorem key_alias : key KV = KV.key := rfl
theorem value_alias : value KV = KV.value := rfl
theorem tree_alias : tree KV = AUXLib.BinaryTree.Tree KV.key KV.value := rfl
theorem mapping_alias : mapping KV = (KV.key → Option KV.value) := rfl
theorem half_tree_alias : half_tree KV = AUXLib.BinaryTree.Paths.half_tree KV.key KV.value := rfl
theorem partial_tree_alias : partial_tree KV = List (half_tree KV) := rfl
theorem combine_alias : combine_tree KV = @AUXLib.BinaryTree.Paths.combine_tree KV.key KV.value := rfl
theorem empty_path_alias : empty_partial_tree KV = ([] : partial_tree KV) := rfl
theorem result_alias : get_right_most.result KV =
    AUXLib.BinaryTree.Paths.get_right_most.result KV.key KV.value := rfl
theorem find_alias : find_pre KV = @AUXLib.BinaryTree.Paths.find_pre KV.key KV.value := rfl
theorem node_alias : Node.t KV = (KV.key × KV.value) := rfl
theorem bintree_alias : BinTree.t KV = tree KV := rfl
theorem empty_alias : BinTree.empty KV = (AUXLib.BinaryTree.Tree.empty : tree KV) := rfl
theorem node_make_alias : BinTree.make_tree KV =
    (fun (n : KV.key × KV.value) (l r : tree KV) => AUXLib.BinaryTree.Tree.make_tree l n.1 n.2 r) := rfl

def rect_signature : (P : tree KV → Sort w) → P (BinTree.empty KV) →
    (∀ n l, P l → ∀ r, P r → P (BinTree.make_tree KV n l r)) → ∀ tr, P tr := BinTree.t_rect KV
def rec_signature : (P : tree KV → Sort w) → P (BinTree.empty KV) →
    (∀ n l, P l → ∀ r, P r → P (BinTree.make_tree KV n l r)) → ∀ tr, P tr := BinTree.t_rec KV
def ind_signature : (P : tree KV → Prop) → P (BinTree.empty KV) →
    (∀ n l, P l → ∀ r, P r → P (BinTree.make_tree KV n l r)) → ∀ tr, P tr := BinTree.t_ind KV
def caset_signature : (P : tree KV → Sort w) → P (BinTree.empty KV) →
    (∀ n l r, P (BinTree.make_tree KV n l r)) → ∀ tr, P tr := BinTree.t_caset KV
def case_signature : (P : tree KV → Sort w) → P (BinTree.empty KV) →
    (∀ n l r, P (BinTree.make_tree KV n l r)) → ∀ tr, P tr := BinTree.t_case KV

def rect_empty_signature : ∀ (P : tree KV → Sort w) (he : P (BinTree.empty KV))
    (hm : ∀ n l, P l → ∀ r, P r → P (BinTree.make_tree KV n l r)),
    BinTree.t_rect KV P he hm (BinTree.empty KV) = he := BinTree.t_rect_empty KV
def rect_node_signature : ∀ (P : tree KV → Sort w) (he : P (BinTree.empty KV))
    (hm : ∀ n l, P l → ∀ r, P r → P (BinTree.make_tree KV n l r))
    (n : Node.t KV) (l r : tree KV),
    BinTree.t_rect KV P he hm (BinTree.make_tree KV n l r) =
      hm n l (BinTree.t_rect KV P he hm l) r (BinTree.t_rect KV P he hm r) :=
  BinTree.t_rect_make_tree KV
def rec_empty_signature : ∀ (P : tree KV → Sort w) (he : P (BinTree.empty KV))
    (hm : ∀ n l, P l → ∀ r, P r → P (BinTree.make_tree KV n l r)),
    BinTree.t_rec KV P he hm (BinTree.empty KV) = he := BinTree.t_rec_empty KV
def rec_node_signature : ∀ (P : tree KV → Sort w) (he : P (BinTree.empty KV))
    (hm : ∀ n l, P l → ∀ r, P r → P (BinTree.make_tree KV n l r))
    (n : Node.t KV) (l r : tree KV),
    BinTree.t_rec KV P he hm (BinTree.make_tree KV n l r) =
      hm n l (BinTree.t_rec KV P he hm l) r (BinTree.t_rec KV P he hm r) :=
  BinTree.t_rec_make_tree KV
def caset_empty_signature : ∀ (P : tree KV → Sort w) (he : P (BinTree.empty KV))
    (hm : ∀ n l r, P (BinTree.make_tree KV n l r)),
    BinTree.t_caset KV P he hm (BinTree.empty KV) = he := BinTree.t_caset_empty KV
def caset_node_signature : ∀ (P : tree KV → Sort w) (he : P (BinTree.empty KV))
    (hm : ∀ n l r, P (BinTree.make_tree KV n l r)) (n : Node.t KV) (l r : tree KV),
    BinTree.t_caset KV P he hm (BinTree.make_tree KV n l r) = hm n l r := BinTree.t_caset_make_tree KV
def case_empty_signature : ∀ (P : tree KV → Sort w) (he : P (BinTree.empty KV))
    (hm : ∀ n l r, P (BinTree.make_tree KV n l r)),
    BinTree.t_case KV P he hm (BinTree.empty KV) = he := BinTree.t_case_empty KV
def case_node_signature : ∀ (P : tree KV → Sort w) (he : P (BinTree.empty KV))
    (hm : ∀ n l r, P (BinTree.make_tree KV n l r)) (n : Node.t KV) (l r : tree KV),
    BinTree.t_case KV P he hm (BinTree.make_tree KV n l r) = hm n l r := BinTree.t_case_make_tree KV

theorem key_type_alias : Key.t KV = KV.key := rfl
theorem key_eq_alias : Key.eq KV = (Eq : KV.key → KV.key → Prop) := rfl
theorem key_lt_alias : Key.lt KV = KV.key_lt := rfl
theorem key_le_alias : Key.le KV = KV.key_le := rfl
theorem key_compare_alias : Key.compare KV = KV.key_compare := rfl
def key_compare_spec_signature : ∀ x y : KV.key,
    BstCompareSpec (x = y) (KV.key_lt x y) (KV.key_lt y x) (KV.key_compare x y) := Key.compare_spec KV
def key_dec_signature : DecidableEq KV.key := Key.eq_dec KV
theorem key_of_node_alias : Key.of_node KV = (Prod.fst : KV.key × KV.value → KV.key) := rfl
def key_strict_signature : BstStrictOrder (Key.lt KV) := Key.lt_strorder KV
def key_compat_signature : ∀ (x x' y y' : KV.key), x = x' → y = y' →
    (Key.lt KV x y ↔ Key.lt KV x' y') := Key.lt_compat KV
def key_le_signature : ∀ x y : KV.key, Key.le KV x y ↔ Key.lt KV x y ∨ x = y := Key.le_lteq KV
def key_equiv_signature : _root_.Equivalence (Key.eq KV) := Key.eq_equiv KV
theorem value_type_alias : Value.t KV = KV.value := rfl
theorem value_of_node_alias : Value.of_node KV = (Prod.snd : KV.key × KV.value → KV.value) := rfl
def value_dec_signature : DecidableEq KV.value := Value.eq_dec KV

local instance : LT KV.key := KV.ltInstance
local instance : DecidableEq KV.key := KV.key_eq_dec
local instance : AUXLib.DecidableSetoid KV.key := KV.decidableSetoid
local instance : DecidableLT KV.key := KV.decidableLT

def key_decision_signature : ∀ x y : KV.key, AUXLib.OrderDecision x y := Key.dec KV
theorem key_set_alias : key_set KV = AUXLib.BinaryTree.key_set (Key := KV.key) (Value := KV.value) := rfl
theorem tree_kv_alias : tree_kv KV = AUXLib.BinaryTree.tree_kv (Key := KV.key) (Value := KV.value) := rfl
theorem map_type_alias : Map.t KV = mapping KV := rfl
theorem map_equiv_alias : Map.equiv KV = AUXLib.BinaryTree.Map.equiv (Key := KV.key) (Value := KV.value) := rfl
theorem map_empty_alias : Map.empty KV = (AUXLib.BinaryTree.Map.empty : mapping KV) := rfl
theorem map_singleton_alias : Map.singleton KV =
    AUXLib.BinaryTree.Map.singleton (Key := KV.key) (Value := KV.value) := rfl
theorem map_merge_alias : Map.merge KV =
    (letI : DecidableEq KV.value := KV.value_eq_dec
     AUXLib.BinaryTree.Map.merge (Key := KV.key) (Value := KV.value)) := rfl
theorem map_filter_lt_alias : Map.filter_lt KV =
    AUXLib.BinaryTree.Map.filter_lt (Key := KV.key) (Value := KV.value) := rfl
theorem map_filter_gt_alias : Map.filter_gt KV =
    AUXLib.BinaryTree.Map.filter_gt (Key := KV.key) (Value := KV.value) := rfl
theorem map_insert_facade_alias : Map.insert KV =
    AUXLib.BinaryTree.Map.insert (Key := KV.key) (Value := KV.value) := rfl
theorem map_delete_facade_alias : Map.delete KV =
    AUXLib.BinaryTree.Map.delete (Key := KV.key) (Value := KV.value) := rfl
theorem map_domain_alias : Map.domain KV =
    AUXLib.BinaryTree.Map.domain (Key := KV.key) (Value := KV.value) := rfl

theorem search_alias : SearchTree KV =
    AUXLib.BinaryTree.SearchTree (Key := KV.key) (Value := KV.value) := rfl
theorem abs_alias : Abs KV = AUXLib.BinaryTree.Abs (Key := KV.key) (Value := KV.value) := rfl
theorem insert_alias : tree_insert KV =
    AUXLib.BinaryTree.insert (Key := KV.key) (Value := KV.value) := rfl
theorem merge_alias : tree_pre_merge KV = @AUXLib.BinaryTree.tree_pre_merge KV.key KV.value := rfl
theorem delete_alias : tree_delete KV =
    AUXLib.BinaryTree.delete (Key := KV.key) (Value := KV.value) := rfl
theorem predecessor_delete_alias : tree_delete' KV =
    AUXLib.BinaryTree.Paths.tree_delete' (Key := KV.key) (Value := KV.value) := rfl
theorem map_insert_alias : map_insert KV =
    AUXLib.BinaryTree.Map.insert (Key := KV.key) (Value := KV.value) := rfl
theorem map_delete_alias : map_delete KV =
    AUXLib.BinaryTree.Map.delete (Key := KV.key) (Value := KV.value) := rfl

def path_make_signature : ∀ (pt : partial_tree KV) (k : KV.key) (v : KV.value) (l tr : tree KV),
    combine_tree KV (pt ++ [.RH k v l]) tr = .make_tree l k v (combine_tree KV pt tr) :=
  combine_tree_make_tree KV
def path_assoc_signature : ∀ (p q : partial_tree KV) (tr : tree KV),
    combine_tree KV p (combine_tree KV q tr) = combine_tree KV (q ++ p) tr := combine_tree_pt_assoc KV
def insert_same_signature : ∀ (k : KV.key) (v : KV.value),
    tree_insert KV k v = AUXLib.BinaryTree.insert k v := tree_insert_same_def KV
def merge_same_signature : ∀ l r : tree KV,
    tree_pre_merge KV l r = AUXLib.BinaryTree.tree_pre_merge l r := tree_pre_merge_same_def KV
def delete_same_signature : ∀ (k : KV.key) (tr : tree KV),
    tree_delete KV k tr = AUXLib.BinaryTree.delete k tr := tree_delete_same_def KV
def insert_search_signature : ∀ (tr : tree KV) (k : KV.key) (v : KV.value),
    SearchTree KV tr → SearchTree KV (tree_insert KV k v tr) := insert_SearchTree KV
def insert_abs_signature : ∀ (tr : tree KV) (m : mapping KV) (k : KV.key) (v : KV.value),
    SearchTree KV tr → Abs KV tr m → Abs KV (tree_insert KV k v tr) (map_insert KV k v m) := insert_Abs KV
def delete_search_signature : ∀ (tr : tree KV) (k : KV.key),
    SearchTree KV tr → SearchTree KV (tree_delete KV k tr) := delete_SearchTree KV
def delete_abs_signature : ∀ (tr : tree KV) (m : mapping KV) (k : KV.key),
    SearchTree KV tr → Abs KV tr m → Abs KV (tree_delete KV k tr) (map_delete KV k m) := delete_Abs KV
def predecessor_search_signature : ∀ (tr : tree KV) (k : KV.key),
    SearchTree KV tr → SearchTree KV (tree_delete' KV k tr) := delete'_SearchTree KV
def predecessor_abs_signature : ∀ (tr : tree KV) (m : mapping KV) (k : KV.key),
    SearchTree KV tr → Abs KV tr m → Abs KV (tree_delete' KV k tr) (map_delete KV k m) := delete'_Abs KV

theorem key_dec_lt_branch : (match Key.dec BstZKeyValue 1 3 with
    | .lt _ => True | _ => False) := by trivial
theorem key_dec_eq_branch : (match Key.dec BstZKeyValue 3 3 with
    | .eq _ => True | _ => False) := by trivial
theorem key_dec_gt_branch : (match Key.dec BstZKeyValue 3 1 with
    | .gt _ => True | _ => False) := by trivial

private abbrev boolKV : BstKeyValueSig :=
  { BstZKeyValue with value := Bool, value_eq_dec := inferInstance }
theorem map_merge_bool_conflict :
    Map.merge boolKV (fun _ => some true) (fun _ => some false) 7 = none := rfl
theorem map_merge_bool_agreement :
    Map.merge boolKV (fun _ => some true) (fun _ => some true) 7 = some true := rfl

end BstPureContractTests

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let base := `BstPureContractTests
  let aliases := #[`key_alias, `value_alias, `tree_alias, `mapping_alias, `half_tree_alias,
    `partial_tree_alias, `combine_alias, `empty_path_alias, `result_alias, `find_alias,
    `node_alias, `bintree_alias, `empty_alias, `node_make_alias, `key_type_alias,
    `key_eq_alias, `key_lt_alias, `key_le_alias, `key_compare_alias, `key_of_node_alias,
    `value_type_alias, `value_of_node_alias, `search_alias, `abs_alias, `insert_alias,
    `merge_alias, `delete_alias, `predecessor_delete_alias, `map_insert_alias, `map_delete_alias,
    `key_set_alias, `tree_kv_alias, `map_type_alias, `map_equiv_alias, `map_empty_alias,
    `map_singleton_alias, `map_merge_alias, `map_filter_lt_alias, `map_filter_gt_alias,
    `map_insert_facade_alias, `map_delete_facade_alias, `map_domain_alias]
  let signatures := #[`rect_signature, `rec_signature, `ind_signature, `caset_signature, `case_signature,
    `rect_empty_signature, `rect_node_signature, `rec_empty_signature, `rec_node_signature,
    `caset_empty_signature, `caset_node_signature, `case_empty_signature, `case_node_signature,
    `key_compare_spec_signature, `key_dec_signature, `key_strict_signature, `key_compat_signature,
    `key_le_signature, `key_equiv_signature, `value_dec_signature,
    `path_make_signature, `path_assoc_signature, `insert_same_signature, `merge_same_signature,
    `delete_same_signature, `insert_search_signature, `insert_abs_signature,
    `delete_search_signature, `delete_abs_signature,
    `predecessor_search_signature, `predecessor_abs_signature, `key_decision_signature]
  let behaviors := #[`key_dec_lt_branch, `key_dec_eq_branch, `key_dec_gt_branch,
    `map_merge_bool_conflict, `map_merge_bool_agreement]
  for suffix in aliases ++ behaviors do
    match env.find? (base ++ suffix) with
    | some (.thmInfo _) => pure ()
    | _ => throwError "missing BST pure alias contract: {suffix}"
  for suffix in signatures do
    match env.find? (base ++ suffix) with
    | some (.defnInfo _) => pure ()
    | _ => throwError "missing BST pure signature contract: {suffix}"
  unless aliases.size = 42 && signatures.size = 32 && behaviors.size = 5 &&
      aliases.toList.eraseDups.length = 42 && signatures.toList.eraseDups.length = 32 &&
      behaviors.toList.eraseDups.length = 5 do
    throwError "BST pure contract manifests lost declarations"
  let mut count := 0
  for (name, info) in env.constants.toList do
    let n := privateToUserName name
    if base.isPrefixOf n then
      count := count + 1
      match info with
      | .axiomInfo _ => throwError "BST pure contract axiom: {name}"
      | _ => pure ()
      for ax in (← collectAxioms name) do
        unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "{name} depends on unexpected axiom {ax}"
  unless count ≥ 79 do throwError "incomplete BST pure contract audit: {count}"
  logInfo m!"BST pure: 42 semantic alias contracts, 32 complete generic signatures and five decision/map behaviors; {count} contract/private declarations audited"
