import SimpleC.SL.PredModule.BstPred
import BstPureContractTests
import BstMemoryTests
import Lean.PrivateName
import Lean.Util.CollectAxioms

set_option autoImplicit false

namespace BstPredTests
open SimpleC.SL.PredModule SimpleC.SL.CArch SimpleC.SL.Mem
open SimpleC.SL.CommonAssertion

variable (Arch : CArchSig) (Endian : CEndianSig)
variable (R : CStoreRulesSig Arch Endian) (Fields : BstFieldAddrSig)

theorem alias_Store : BstPredSig.Store Arch Endian R Fields = BstIntPtrNodeStore Arch Endian R Fields := rfl
theorem alias_tree : BstPredSig.tree = BstPredWithStoreSig.tree BstZKeyValue := rfl
theorem alias_mapping : BstPredSig.mapping = BstPredWithStoreSig.mapping BstZKeyValue := rfl
theorem alias_half_tree : BstPredSig.half_tree = BstPredWithStoreSig.half_tree BstZKeyValue := rfl
theorem alias_partial_tree : BstPredSig.partial_tree = BstPredWithStoreSig.partial_tree BstZKeyValue := rfl
theorem alias_combine_tree : BstPredSig.combine_tree = BstPredWithStoreSig.combine_tree BstZKeyValue := rfl
theorem alias_empty_partial_tree : BstPredSig.empty_partial_tree = BstPredWithStoreSig.empty_partial_tree BstZKeyValue := rfl
theorem alias_find_pre : BstPredSig.find_pre = BstPredWithStoreSig.find_pre BstZKeyValue := rfl
theorem alias_tree_insert : BstPredSig.tree_insert = BstPredWithStoreSig.tree_insert BstZKeyValue := rfl
theorem alias_tree_pre_merge : BstPredSig.tree_pre_merge = BstPredWithStoreSig.tree_pre_merge BstZKeyValue := rfl
theorem alias_tree_delete : BstPredSig.tree_delete = BstPredWithStoreSig.tree_delete BstZKeyValue := rfl
theorem alias_tree_delete_prime : BstPredSig.tree_delete' = BstPredWithStoreSig.tree_delete' BstZKeyValue := rfl
theorem alias_map_insert : BstPredSig.map_insert = BstPredWithStoreSig.map_insert BstZKeyValue := rfl
theorem alias_map_delete : BstPredSig.map_delete = BstPredWithStoreSig.map_delete BstZKeyValue := rfl
theorem alias_key_set : BstPredSig.key_set = BstPredWithStoreSig.key_set BstZKeyValue := rfl
theorem alias_tree_kv : BstPredSig.tree_kv = BstPredWithStoreSig.tree_kv BstZKeyValue := rfl
theorem alias_SearchTree : BstPredSig.SearchTree = BstPredWithStoreSig.SearchTree BstZKeyValue := rfl
theorem alias_Abs : BstPredSig.Abs = BstPredWithStoreSig.Abs BstZKeyValue := rfl
theorem alias_insert_SearchTree : BstPredSig.insert_SearchTree = BstPredWithStoreSig.insert_SearchTree BstZKeyValue := rfl
theorem alias_insert_Abs : BstPredSig.insert_Abs = BstPredWithStoreSig.insert_Abs BstZKeyValue := rfl
theorem alias_delete_SearchTree : BstPredSig.delete_SearchTree = BstPredWithStoreSig.delete_SearchTree BstZKeyValue := rfl
theorem alias_delete_Abs : BstPredSig.delete_Abs = BstPredWithStoreSig.delete_Abs BstZKeyValue := rfl
theorem alias_delete_prime_SearchTree : BstPredSig.delete'_SearchTree = BstPredWithStoreSig.delete'_SearchTree BstZKeyValue := rfl
theorem alias_delete_prime_Abs : BstPredSig.delete'_Abs = BstPredWithStoreSig.delete'_Abs BstZKeyValue := rfl
theorem alias_combine_tree_make_tree : BstPredSig.combine_tree_make_tree = BstPredWithStoreSig.combine_tree_make_tree BstZKeyValue := rfl
theorem alias_combine_tree_pt_assoc : BstPredSig.combine_tree_pt_assoc = BstPredWithStoreSig.combine_tree_pt_assoc BstZKeyValue := rfl
theorem alias_store_tree : BstPredSig.store_tree Arch Endian R Fields =
    BstPredWithStoreSig.store_tree Arch Endian R BstZKeyValue (BstIntPtrNodeStore Arch Endian R Fields) := rfl
theorem alias_store_pt : BstPredSig.store_pt Arch Endian R Fields =
    BstPredWithStoreSig.store_pt Arch Endian R BstZKeyValue (BstIntPtrNodeStore Arch Endian R Fields) := rfl
theorem alias_store_ptb : BstPredSig.store_ptb Arch Endian R Fields =
    BstPredWithStoreSig.store_ptb Arch Endian R BstZKeyValue (BstIntPtrNodeStore Arch Endian R Fields) := rfl
theorem alias_store_tree_zero : BstPredSig.store_tree_zero Arch Endian R Fields =
    BstPredWithStoreSig.store_tree_zero Arch Endian R BstZKeyValue (BstIntPtrNodeStore Arch Endian R Fields) := rfl
theorem alias_store_tree_not_zero : BstPredSig.store_tree_not_zero Arch Endian R Fields =
    BstPredWithStoreSig.store_tree_not_zero Arch Endian R BstZKeyValue (BstIntPtrNodeStore Arch Endian R Fields) := rfl
theorem alias_store_tree_size_1 : BstPredSig.store_tree_size_1 Arch Endian R Fields =
    BstPredWithStoreSig.store_tree_size_1 Arch Endian R BstZKeyValue (BstIntPtrNodeStore Arch Endian R Fields) := rfl
theorem alias_store_tree_make_tree : BstPredSig.store_tree_make_tree Arch Endian R Fields =
    BstPredWithStoreSig.store_tree_make_tree Arch Endian R BstZKeyValue (BstIntPtrNodeStore Arch Endian R Fields) := rfl
theorem alias_store_pt_LH : BstPredSig.store_pt_LH Arch Endian R Fields =
    BstPredWithStoreSig.store_pt_LH Arch Endian R BstZKeyValue (BstIntPtrNodeStore Arch Endian R Fields) := rfl
theorem alias_store_pt_RH : BstPredSig.store_pt_RH Arch Endian R Fields =
    BstPredWithStoreSig.store_pt_RH Arch Endian R BstZKeyValue (BstIntPtrNodeStore Arch Endian R Fields) := rfl
theorem alias_store_ptb_LH : BstPredSig.store_ptb_LH Arch Endian R Fields =
    BstPredWithStoreSig.store_ptb_LH Arch Endian R BstZKeyValue (BstIntPtrNodeStore Arch Endian R Fields) := rfl
theorem alias_store_ptb_RH : BstPredSig.store_ptb_RH Arch Endian R Fields =
    BstPredWithStoreSig.store_ptb_RH Arch Endian R BstZKeyValue (BstIntPtrNodeStore Arch Endian R Fields) := rfl
theorem alias_store_pt_app : BstPredSig.store_pt_app Arch Endian R Fields =
    BstPredWithStoreSig.store_pt_app Arch Endian R BstZKeyValue (BstIntPtrNodeStore Arch Endian R Fields) := rfl
theorem alias_store_ptb_app : BstPredSig.store_ptb_app Arch Endian R Fields =
    BstPredWithStoreSig.store_ptb_app Arch Endian R BstZKeyValue (BstIntPtrNodeStore Arch Endian R Fields) := rfl
theorem alias_store_combine : BstPredSig.store_combine Arch Endian R Fields =
    BstPredWithStoreSig.store_combine Arch Endian R BstZKeyValue (BstIntPtrNodeStore Arch Endian R Fields) := rfl
theorem alias_store_ptb_store_tree : BstPredSig.store_ptb_store_tree Arch Endian R Fields =
    BstPredWithStoreSig.store_ptb_store_tree Arch Endian R BstZKeyValue (BstIntPtrNodeStore Arch Endian R Fields) := rfl
theorem alias_store_map : BstPredSig.Bst.store_map Arch Endian R Fields =
    BstPredWithStoreSig.Bst.store_map Arch Endian R BstZKeyValue (BstIntPtrNodeStore Arch Endian R Fields) := rfl

private def shiftedFields : BstFieldAddrSig where
  key_addr := fun p => p + 12
  value_addr := fun p => p + 20
  left_addr := fun p => p + 32
  right_addr := fun p => p + 48

theorem shifted_key_store (Rules : CStoreRulesSig Arch64 LittleEndian) (p : addr) (k : Int) :
    (BstPredSig.Store Arch64 LittleEndian Rules shiftedFields).store_key p k =
      DerivedPredSig.store_int Arch64 LittleEndian Rules (p + 12) k := rfl
theorem shifted_left_store (Rules : CStoreRulesSig Arch64 LittleEndian) (p q : addr) :
    (BstPredSig.Store Arch64 LittleEndian Rules shiftedFields).store_left p q =
      DerivedPredSig.store_ptr Arch64 LittleEndian Rules (p + 32) q := rfl
theorem shifted_right_store (Rules : CStoreRulesSig Arch64 LittleEndian) (p q : addr) :
    (BstPredSig.Store Arch64 LittleEndian Rules shiftedFields).store_right p q =
      DerivedPredSig.store_ptr Arch64 LittleEndian Rules (p + 48) q := rfl
theorem pure_insert_without_memory_parameters :
    BstPredSig.tree_insert 3 17 .empty = .make_tree .empty 3 17 .empty := rfl
theorem pure_path_without_memory_parameters :
    BstPredSig.combine_tree [.LH 3 7 .empty, .RH 5 11 .empty] .empty =
      .make_tree .empty 5 11 (.make_tree .empty 3 7 .empty) := rfl

theorem alias_keys_inclusion_lt1 : BstPredSig.keys_inclusion_lt1 = BstPredWithStoreSig.keys_inclusion_lt1 BstZKeyValue := rfl
theorem alias_keys_inclusion_lt2 : BstPredSig.keys_inclusion_lt2 = BstPredWithStoreSig.keys_inclusion_lt2 BstZKeyValue := rfl
theorem alias_make_tree_keys_include : BstPredSig.make_tree_keys_include = BstPredWithStoreSig.make_tree_keys_include BstZKeyValue := rfl
theorem alias_key_set_combine_tree_app : BstPredSig.key_set_combine_tree_app = BstPredWithStoreSig.key_set_combine_tree_app BstZKeyValue := rfl
theorem alias_key_set_combine_tree_find_pre : BstPredSig.key_set_combine_tree_find_pre = BstPredWithStoreSig.key_set_combine_tree_find_pre BstZKeyValue := rfl
theorem alias_delete_keys_include : BstPredSig.delete_keys_include = BstPredWithStoreSig.delete_keys_include BstZKeyValue := rfl
theorem alias_key_set_in_root : BstPredSig.key_set_in_root = BstPredWithStoreSig.key_set_in_root BstZKeyValue := rfl
theorem alias_pre_key_subset_tree : BstPredSig.pre_key_subset_tree = BstPredWithStoreSig.pre_key_subset_tree BstZKeyValue := rfl
theorem alias_pre_key_lt_root : BstPredSig.pre_key_lt_root = BstPredWithStoreSig.pre_key_lt_root BstZKeyValue := rfl
theorem alias_pre_key_gt_root : BstPredSig.pre_key_gt_root = BstPredWithStoreSig.pre_key_gt_root BstZKeyValue := rfl
theorem alias_rt_key_lt_combine_pre : BstPredSig.rt_key_lt_combine_pre = BstPredWithStoreSig.rt_key_lt_combine_pre BstZKeyValue := rfl
theorem alias_searchtree_pre_combine : BstPredSig.searchtree_pre_combine = BstPredWithStoreSig.searchtree_pre_combine BstZKeyValue := rfl
theorem alias_pre_key_gt_left_tr_key : BstPredSig.pre_key_gt_left_tr_key = BstPredWithStoreSig.pre_key_gt_left_tr_key BstZKeyValue := rfl
theorem alias_tree_kv_make_tree_equiv : BstPredSig.tree_kv_make_tree_equiv = BstPredWithStoreSig.tree_kv_make_tree_equiv BstZKeyValue := rfl
theorem alias_tree_kv_key_l : BstPredSig.tree_kv_key_l = BstPredWithStoreSig.tree_kv_key_l BstZKeyValue := rfl
theorem alias_tree_kv_key_r : BstPredSig.tree_kv_key_r = BstPredWithStoreSig.tree_kv_key_r BstZKeyValue := rfl
theorem alias_tree_kv_combine_tree_iff : BstPredSig.tree_kv_combine_tree_iff = BstPredWithStoreSig.tree_kv_combine_tree_iff BstZKeyValue := rfl
theorem alias_tree_kv_key_combine_lt : BstPredSig.tree_kv_key_combine_lt = BstPredWithStoreSig.tree_kv_key_combine_lt BstZKeyValue := rfl
theorem alias_tree_kv_key_combine_gt : BstPredSig.tree_kv_key_combine_gt = BstPredWithStoreSig.tree_kv_key_combine_gt BstZKeyValue := rfl
theorem alias_tree_kv_pre : BstPredSig.tree_kv_pre = BstPredWithStoreSig.tree_kv_pre BstZKeyValue := rfl
theorem alias_tree_kv_combine_make : BstPredSig.tree_kv_combine_make = BstPredWithStoreSig.tree_kv_combine_make BstZKeyValue := rfl
theorem alias_tree_kv_lt_pre : BstPredSig.tree_kv_lt_pre = BstPredWithStoreSig.tree_kv_lt_pre BstZKeyValue := rfl
theorem alias_tree_kv_pre_max : BstPredSig.tree_kv_pre_max = BstPredWithStoreSig.tree_kv_pre_max BstZKeyValue := rfl
theorem alias_tree_kv_unique_in_pre : BstPredSig.tree_kv_unique_in_pre = BstPredWithStoreSig.tree_kv_unique_in_pre BstZKeyValue := rfl
theorem alias_tree_kv_key_l_del : BstPredSig.tree_kv_key_l_del = BstPredWithStoreSig.tree_kv_key_l_del BstZKeyValue := rfl
theorem alias_tree_kv_key_r_del : BstPredSig.tree_kv_key_r_del = BstPredWithStoreSig.tree_kv_key_r_del BstZKeyValue := rfl
theorem alias_tree_kv_delete_neq : BstPredSig.tree_kv_delete_neq = BstPredWithStoreSig.tree_kv_delete_neq BstZKeyValue := rfl

end BstPredTests

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let base := `SimpleC.SL.PredModule.BstPredSig
  let sourceNames := #[`Store, `tree, `mapping, `half_tree, `partial_tree, `combine_tree, `empty_partial_tree, `find_pre, `tree_insert, `tree_pre_merge, `tree_delete, `tree_delete', `map_insert, `map_delete, `key_set, `tree_kv, `SearchTree, `Abs, `insert_SearchTree, `insert_Abs, `delete_SearchTree, `delete_Abs, `delete'_SearchTree, `delete'_Abs, `combine_tree_make_tree, `combine_tree_pt_assoc, `store_tree, `store_pt, `store_ptb, `store_tree_zero, `store_tree_not_zero, `store_tree_size_1, `store_tree_make_tree, `store_pt_LH, `store_pt_RH, `store_ptb_LH, `store_ptb_RH, `store_pt_app, `store_ptb_app, `store_combine, `store_ptb_store_tree, `Bst.store_map]
  let testNames := #[`alias_Store, `alias_tree, `alias_mapping, `alias_half_tree, `alias_partial_tree, `alias_combine_tree, `alias_empty_partial_tree, `alias_find_pre, `alias_tree_insert, `alias_tree_pre_merge, `alias_tree_delete, `alias_tree_delete_prime, `alias_map_insert, `alias_map_delete, `alias_key_set, `alias_tree_kv, `alias_SearchTree, `alias_Abs, `alias_insert_SearchTree, `alias_insert_Abs, `alias_delete_SearchTree, `alias_delete_Abs, `alias_delete_prime_SearchTree, `alias_delete_prime_Abs, `alias_combine_tree_make_tree, `alias_combine_tree_pt_assoc, `alias_store_tree, `alias_store_pt, `alias_store_ptb, `alias_store_tree_zero, `alias_store_tree_not_zero, `alias_store_tree_size_1, `alias_store_tree_make_tree, `alias_store_pt_LH, `alias_store_pt_RH, `alias_store_ptb_LH, `alias_store_ptb_RH, `alias_store_pt_app, `alias_store_ptb_app, `alias_store_combine, `alias_store_ptb_store_tree, `alias_store_map]
  let behaviors := #[`shifted_key_store, `shifted_left_store, `shifted_right_store,
    `pure_insert_without_memory_parameters, `pure_path_without_memory_parameters]
  let extraNames := #[`keys_inclusion_lt1, `keys_inclusion_lt2, `make_tree_keys_include, `key_set_combine_tree_app, `key_set_combine_tree_find_pre, `delete_keys_include, `key_set_in_root, `pre_key_subset_tree, `pre_key_lt_root, `pre_key_gt_root, `rt_key_lt_combine_pre, `searchtree_pre_combine, `pre_key_gt_left_tr_key, `tree_kv_make_tree_equiv, `tree_kv_key_l, `tree_kv_key_r, `tree_kv_combine_tree_iff, `tree_kv_key_combine_lt, `tree_kv_key_combine_gt, `tree_kv_pre, `tree_kv_combine_make, `tree_kv_lt_pre, `tree_kv_pre_max, `tree_kv_unique_in_pre, `tree_kv_key_l_del, `tree_kv_key_r_del, `tree_kv_delete_neq]
  let sourceNames := sourceNames ++ extraNames
  let testNames := testNames ++ extraNames.map (fun n => Name.mkSimple ("alias_" ++ n.toString))
  unless sourceNames.size = 69 && sourceNames.toList.eraseDups.length = 69 &&
      testNames.size = 69 && testNames.toList.eraseDups.length = 69 &&
      behaviors.size = 5 && behaviors.toList.eraseDups.length = 5 do
    throwError "incomplete BST integer/pointer specialization manifest"
  for suffix in sourceNames do
    match env.find? (base ++ suffix) with
    | some (.defnInfo _) => pure ()
    | _ => throwError "missing BST specialization alias: {suffix}"
  for suffix in testNames ++ behaviors do
    match env.find? (`BstPredTests ++ suffix) with
    | some (.thmInfo _) => pure ()
    | _ => throwError "missing BST specialization semantic contract: {suffix}"
  let mut sourceCount := 0
  let mut testCount := 0
  for (name, info) in env.constants.toList do
    let n := privateToUserName name
    let isSource := base.isPrefixOf n
    let isTest := (`BstPredTests).isPrefixOf n
    if isSource || isTest then
      if isSource then sourceCount := sourceCount + 1
      if isTest then testCount := testCount + 1
      match info with
      | .axiomInfo _ => throwError "BST specialization source/test axiom: {name}"
      | _ => pure ()
      for ax in (← collectAxioms name) do
        unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "{name} depends on unexpected axiom {ax}"
  unless sourceCount ≥ 69 && testCount ≥ 74 do
    throwError "incomplete BST specialization audit"
  logInfo m!"BST specialization: 69 full semantic alias contracts and five shifted-store/pure behaviors; {sourceCount} source and {testCount} test/private declarations audited"
