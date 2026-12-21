import SimpleC.SL.PredModule.BstFacts
import Lean.PrivateName
import Lean.Util.CollectAxioms

set_option autoImplicit false
namespace BstFactsTests
open AUXLib SimpleC.SL.PredModule
universe u v
variable (KV : BstKeyValueSig.{u,v})
local instance : LT KV.key := KV.ltInstance
local instance : DecidableEq KV.key := KV.key_eq_dec
local instance : DecidableSetoid KV.key := KV.decidableSetoid
local instance : DecidableLT KV.key := KV.decidableLT

-- Complete function equalities verify that no ordering-law parameter escapes
-- the KV facade and that every source name refers to its own proved helper.
theorem contract_keys_inclusion_lt1 :
    BstPredWithStoreSig.keys_inclusion_lt1 KV =
      AUXLib.BinaryTree.Paths.PredecessorFacts.keys_inclusion_lt1 (Key := KV.key) := rfl

theorem contract_keys_inclusion_lt2 :
    BstPredWithStoreSig.keys_inclusion_lt2 KV =
      AUXLib.BinaryTree.Paths.PredecessorFacts.keys_inclusion_lt2 (Key := KV.key) := rfl

theorem contract_make_tree_keys_include :
    BstPredWithStoreSig.make_tree_keys_include KV =
      AUXLib.BinaryTree.Paths.PredecessorFacts.make_tree_keys_include (Key := KV.key) (Value := KV.value) := rfl

theorem contract_key_set_combine_tree_app :
    BstPredWithStoreSig.key_set_combine_tree_app KV =
      AUXLib.BinaryTree.Paths.PredecessorFacts.key_set_combine_tree_app (Key := KV.key) (Value := KV.value) := rfl

theorem contract_key_set_combine_tree_find_pre :
    BstPredWithStoreSig.key_set_combine_tree_find_pre KV =
      AUXLib.BinaryTree.Paths.PredecessorFacts.key_set_combine_tree_find_pre (Key := KV.key) (Value := KV.value) := rfl

theorem contract_delete_keys_include :
    BstPredWithStoreSig.delete_keys_include KV =
      AUXLib.BinaryTree.Paths.PredecessorFacts.delete_keys_include (Key := KV.key) (Value := KV.value) := rfl

theorem contract_key_set_in_root :
    BstPredWithStoreSig.key_set_in_root KV =
      AUXLib.BinaryTree.Paths.PredecessorFacts.key_set_in_root (Key := KV.key) (Value := KV.value) := rfl

theorem contract_pre_key_subset_tree :
    BstPredWithStoreSig.pre_key_subset_tree KV =
      AUXLib.BinaryTree.Paths.PredecessorFacts.pre_key_subset_tree (Key := KV.key) (Value := KV.value) := rfl

theorem contract_pre_key_lt_root :
    BstPredWithStoreSig.pre_key_lt_root KV =
      AUXLib.BinaryTree.Paths.PredecessorFacts.pre_key_lt_root (Key := KV.key) (Value := KV.value) := rfl

theorem contract_pre_key_gt_root :
    BstPredWithStoreSig.pre_key_gt_root KV =
      AUXLib.BinaryTree.Paths.PredecessorFacts.pre_key_gt_root (Key := KV.key) (Value := KV.value) := rfl

theorem contract_rt_key_lt_combine_pre :
    BstPredWithStoreSig.rt_key_lt_combine_pre KV =
      AUXLib.BinaryTree.Paths.PredecessorFacts.rt_key_lt_combine_pre (Key := KV.key) (Value := KV.value) := rfl

theorem contract_searchtree_pre_combine :
    BstPredWithStoreSig.searchtree_pre_combine KV =
      AUXLib.BinaryTree.Paths.PredecessorFacts.searchtree_pre_combine (Key := KV.key) (Value := KV.value) := rfl

theorem contract_pre_key_gt_left_tr_key :
    BstPredWithStoreSig.pre_key_gt_left_tr_key KV =
      AUXLib.BinaryTree.Paths.PredecessorFacts.pre_key_gt_left_tr_key (Key := KV.key) (Value := KV.value) KV.key_lt_strorder.trans := rfl

theorem contract_tree_kv_make_tree_equiv :
    BstPredWithStoreSig.tree_kv_make_tree_equiv KV =
      AUXLib.BinaryTree.Paths.PredecessorFacts.tree_kv_make_tree_equiv (Key := KV.key) (Value := KV.value) := rfl

theorem contract_tree_kv_key_l :
    BstPredWithStoreSig.tree_kv_key_l KV =
      AUXLib.BinaryTree.Paths.PredecessorFacts.tree_kv_key_l (Key := KV.key) (Value := KV.value) := rfl

theorem contract_tree_kv_key_r :
    BstPredWithStoreSig.tree_kv_key_r KV =
      AUXLib.BinaryTree.Paths.PredecessorFacts.tree_kv_key_r (Key := KV.key) (Value := KV.value) := rfl

theorem contract_tree_kv_combine_tree_iff :
    BstPredWithStoreSig.tree_kv_combine_tree_iff KV =
      AUXLib.BinaryTree.Paths.PredecessorFacts.tree_kv_combine_tree_iff (Key := KV.key) (Value := KV.value) := rfl

theorem contract_tree_kv_key_combine_lt :
    BstPredWithStoreSig.tree_kv_key_combine_lt KV =
      AUXLib.BinaryTree.Paths.PredecessorFacts.tree_kv_key_combine_lt (Key := KV.key) (Value := KV.value) := rfl

theorem contract_tree_kv_key_combine_gt :
    BstPredWithStoreSig.tree_kv_key_combine_gt KV =
      AUXLib.BinaryTree.Paths.PredecessorFacts.tree_kv_key_combine_gt (Key := KV.key) (Value := KV.value) := rfl

theorem contract_tree_kv_pre :
    BstPredWithStoreSig.tree_kv_pre KV =
      AUXLib.BinaryTree.Paths.PredecessorFacts.tree_kv_pre (Key := KV.key) (Value := KV.value) := rfl

theorem contract_tree_kv_combine_make :
    BstPredWithStoreSig.tree_kv_combine_make KV =
      AUXLib.BinaryTree.Paths.PredecessorFacts.tree_kv_combine_make (Key := KV.key) (Value := KV.value) := rfl

theorem contract_tree_kv_lt_pre :
    BstPredWithStoreSig.tree_kv_lt_pre KV =
      AUXLib.BinaryTree.Paths.PredecessorFacts.tree_kv_lt_pre (Key := KV.key) (Value := KV.value) KV.key_lt_strorder.irrefl := rfl

theorem contract_tree_kv_pre_max :
    BstPredWithStoreSig.tree_kv_pre_max KV =
      AUXLib.BinaryTree.Paths.PredecessorFacts.tree_kv_pre_max (Key := KV.key) (Value := KV.value) KV.key_lt_strorder.trans KV.key_lt_strorder.irrefl := rfl

theorem contract_tree_kv_unique_in_pre :
    BstPredWithStoreSig.tree_kv_unique_in_pre KV =
      AUXLib.BinaryTree.Paths.PredecessorFacts.tree_kv_unique_in_pre (Key := KV.key) (Value := KV.value) KV.key_lt_strorder.trans KV.key_lt_strorder.irrefl := rfl

theorem contract_tree_kv_key_l_del :
    BstPredWithStoreSig.tree_kv_key_l_del KV =
      AUXLib.BinaryTree.Paths.PredecessorFacts.tree_kv_key_l_del (Key := KV.key) (Value := KV.value) KV.key_lt_strorder.trans KV.key_lt_strorder.irrefl KV.key_trichotomy := rfl

theorem contract_tree_kv_key_r_del :
    BstPredWithStoreSig.tree_kv_key_r_del KV =
      AUXLib.BinaryTree.Paths.PredecessorFacts.tree_kv_key_r_del (Key := KV.key) (Value := KV.value) KV.key_lt_strorder.trans KV.key_lt_strorder.irrefl KV.key_trichotomy := rfl

theorem contract_tree_kv_delete_neq :
    BstPredWithStoreSig.tree_kv_delete_neq KV =
      AUXLib.BinaryTree.Paths.PredecessorFacts.tree_kv_delete_neq (Key := KV.key) (Value := KV.value) KV.key_lt_strorder.trans KV.key_lt_strorder.irrefl KV.key_trichotomy := rfl

end BstFactsTests

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let source := `SimpleC.SL.PredModule.BstPredWithStoreSig
  let names := #[`keys_inclusion_lt1, `keys_inclusion_lt2, `make_tree_keys_include, `key_set_combine_tree_app, `key_set_combine_tree_find_pre, `delete_keys_include, `key_set_in_root, `pre_key_subset_tree, `pre_key_lt_root, `pre_key_gt_root, `rt_key_lt_combine_pre, `searchtree_pre_combine, `pre_key_gt_left_tr_key, `tree_kv_make_tree_equiv, `tree_kv_key_l, `tree_kv_key_r, `tree_kv_combine_tree_iff, `tree_kv_key_combine_lt, `tree_kv_key_combine_gt, `tree_kv_pre, `tree_kv_combine_make, `tree_kv_lt_pre, `tree_kv_pre_max, `tree_kv_unique_in_pre, `tree_kv_key_l_del, `tree_kv_key_r_del, `tree_kv_delete_neq]
  for suffix in names do
    match env.find? (source ++ suffix) with
    | some (.defnInfo _) => pure ()
    | _ => throwError "missing KV-instantiated BST helper: {suffix}"
    let test := Name.str `BstFactsTests ("contract_" ++ suffix.toString)
    match env.find? test with
    | some (.thmInfo _) => pure ()
    | _ => throwError "missing full KV helper contract: {test}"
  let mut count := 0
  for (name, info) in env.constants.toList do
    let n := privateToUserName name
    if source.isPrefixOf n || (`BstFactsTests).isPrefixOf n then
      count := count + 1
      match info with
      | .axiomInfo _ => throwError "BST helper facade axiom: {name}"
      | _ => pure ()
      for ax in (← collectAxioms name) do
        unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "{name} depends on unexpected axiom {ax}"
  unless count ≥ 100 do throwError "incomplete BST helper facade audit: {count}"
  logInfo m!"BST helper facade: 27 full-function KV contracts; {count} declarations audited"

