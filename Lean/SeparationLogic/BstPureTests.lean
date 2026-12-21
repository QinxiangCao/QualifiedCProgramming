import SimpleC.SL.PredModule.BstPure
import Lean.PrivateName
import Lean.Util.CollectAxioms

set_option autoImplicit false

namespace BstPureTests
open SimpleC.SL.PredModule
open SimpleC.SL.PredModule.BstPredWithStoreSig

universe u v w

def recursor_signature : (KV : BstKeyValueSig.{u,v}) → (P : tree KV → Sort w) →
    P (BinTree.empty KV) →
    (∀ n l, P l → ∀ r, P r → P (BinTree.make_tree KV n l r)) → ∀ tr, P tr :=
  @BinTree.t_rect

def case_signature : (KV : BstKeyValueSig.{u,v}) → (P : tree KV → Sort w) →
    P (BinTree.empty KV) →
    (∀ n l r, P (BinTree.make_tree KV n l r)) → ∀ tr, P tr := @BinTree.t_caset

theorem insert_signature : ∀ (KV : BstKeyValueSig) (tr : tree KV) k v,
    SearchTree KV tr → SearchTree KV (tree_insert KV k v tr) := @insert_SearchTree
theorem delete_signature : ∀ (KV : BstKeyValueSig) (tr : tree KV) k,
    SearchTree KV tr → SearchTree KV (tree_delete KV k tr) := @delete_SearchTree
theorem insert_abs_signature : ∀ (KV : BstKeyValueSig) (tr : tree KV) m k v,
    SearchTree KV tr → Abs KV tr m →
      Abs KV (tree_insert KV k v tr) (map_insert KV k v m) := @insert_Abs
theorem delete_abs_signature : ∀ (KV : BstKeyValueSig) (tr : tree KV) m k,
    SearchTree KV tr → Abs KV tr m →
      Abs KV (tree_delete KV k tr) (map_delete KV k m) := @delete_Abs

private abbrev ascending : BstKeyValueSig :=
  { BstZKeyValue with value := String, value_eq_dec := inferInstance }

private abbrev descending : BstKeyValueSig where
  key := Int
  value := String
  key_lt := fun x y => y < x
  key_lt_strorder := ⟨fun _ h => by omega, fun h h' => by omega⟩
  key_compare := fun x y => if y < x then .lt else if x = y then .eq else .gt
  key_compare_spec := by
    intro x y
    split
    · exact .lt (by assumption)
    · split
      · exact .eq (by assumption)
      · exact .gt (by omega)
  key_eq_dec := inferInstance
  key_le := fun x y => y ≤ x
  key_le_lteq := by intros; omega
  value_eq_dec := inferInstance

private def root : AUXLib.BinaryTree.Tree Int String := .make_tree .empty 3 "root" .empty

theorem ascending_insert_goes_left : tree_insert ascending 1 "left" root =
    .make_tree (.make_tree .empty 1 "left" .empty) 3 "root" .empty := rfl
theorem descending_insert_goes_right : tree_insert descending 1 "right" root =
    .make_tree .empty 3 "root" (.make_tree .empty 1 "right" .empty) := rfl
theorem overwrite_payload : tree_insert ascending 3 "new" root =
    .make_tree .empty 3 "new" .empty := rfl
theorem delete_root : tree_delete ascending 3 root = .empty := rfl
theorem recursive_node_order :
    BinTree.t_rect ascending (fun _ => Nat) 0 (fun _ _ nl _ nr => 1 + nl + nr)
      (.make_tree root 5 "second" .empty) = 2 := rfl
theorem case_payload :
    BinTree.t_case descending (fun _ => String) "empty" (fun n _ _ => n.2) root =
      "root" := rfl

end BstPureTests

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let base := `SimpleC.SL.PredModule.BstPredWithStoreSig
  let defs := #[`key, `value, `tree, `mapping, `Node.t, `BinTree.t,
    `BinTree.empty, `BinTree.make_tree, `BinTree.t_rect, `BinTree.t_rec,
    `BinTree.t_ind, `BinTree.t_case, `BinTree.t_caset,
    `Key.t, `Key.eq, `Key.lt, `Key.le, `Key.compare, `Key.compare_spec,
    `Key.eq_dec, `Key.of_node, `Value.t, `Value.of_node, `Value.eq_dec,
    `SearchTree, `Abs, `tree_insert, `tree_pre_merge, `tree_delete,
    `map_insert, `map_delete, `half_tree, `partial_tree, `combine_tree,
    `empty_partial_tree, `get_right_most.result, `find_pre, `tree_delete',
    `Key.dec, `key_set, `tree_kv, `Map.t, `Map.equiv, `Map.empty, `Map.singleton,
    `Map.merge, `Map.filter_lt, `Map.filter_gt, `Map.insert, `Map.delete, `Map.domain]
  let thms := #[`BinTree.t_rect_empty, `BinTree.t_rect_make_tree,
    `BinTree.t_rec_empty, `BinTree.t_rec_make_tree,
    `BinTree.t_case_empty, `BinTree.t_case_make_tree,
    `BinTree.t_caset_empty, `BinTree.t_caset_make_tree,
    `Key.lt_strorder, `Key.lt_compat, `Key.le_lteq, `Key.eq_equiv,
    `tree_insert_same_def, `tree_pre_merge_same_def, `tree_delete_same_def,
    `insert_SearchTree, `insert_Abs, `delete_SearchTree, `delete_Abs,
    `combine_tree_make_tree, `combine_tree_pt_assoc, `delete'_SearchTree, `delete'_Abs]
  for suffix in defs do
    match env.find? (base ++ suffix) with
    | some (.defnInfo _) => pure ()
    | _ => throwError "missing BST pure definition: {base ++ suffix}"
  for suffix in thms do
    match env.find? (base ++ suffix) with
    | some (.thmInfo _) => pure ()
    | _ => throwError "missing BST pure theorem: {base ++ suffix}"
  let behaviors := #[``BstPureTests.ascending_insert_goes_left,
    ``BstPureTests.descending_insert_goes_right, ``BstPureTests.overwrite_payload,
    ``BstPureTests.delete_root, ``BstPureTests.recursive_node_order, ``BstPureTests.case_payload]
  for name in behaviors do
    match env.find? name with
    | some (.thmInfo _) => pure ()
    | _ => throwError "missing BST pure behavior: {name}"
  unless behaviors.size = 6 && behaviors.toList.eraseDups.length = 6 do
    throwError "BST pure behavior manifest must retain six distinct roots"
  let mut count := 0
  for (name, info) in env.constants.toList do
    let n := privateToUserName name
    if base.isPrefixOf n || (`BstPureTests).isPrefixOf n then
      count := count + 1
      match info with
      | .axiomInfo _ => throwError "BST pure axiom: {name}"
      | _ => pure ()
      for ax in (← collectAxioms name) do
        unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "{name} depends on unexpected axiom {ax}"
  unless count ≥ 65 do throwError "incomplete BST pure audit: {count}"
  logInfo m!"BST pure: {defs.size + thms.size} source declarations, six signatures, six explicit behavior roots; {count} declarations audited"
