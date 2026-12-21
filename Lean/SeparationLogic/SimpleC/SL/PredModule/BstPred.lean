import SimpleC.SL.PredModule.BstMemory
import SimpleC.SL.PredModule.BstFacts

/-! Concrete integer/pointer specialization of the generic BST predicate family.
Only the payload stores are specialized: Arch, Endian, Rules and field addresses
remain explicit. Pure mathematics does not acquire irrelevant memory parameters. -/
namespace SimpleC.SL.PredModule.BstPredSig

open SimpleC.SL.CArch

variable (Arch : CArchSig) (Endian : CEndianSig)
variable (R : CStoreRulesSig Arch Endian) (Fields : BstFieldAddrSig)

abbrev Store := BstIntPtrNodeStore Arch Endian R Fields

abbrev tree := BstPredWithStoreSig.tree BstZKeyValue
abbrev mapping := BstPredWithStoreSig.mapping BstZKeyValue
abbrev half_tree := BstPredWithStoreSig.half_tree BstZKeyValue
abbrev partial_tree := BstPredWithStoreSig.partial_tree BstZKeyValue
abbrev combine_tree := BstPredWithStoreSig.combine_tree BstZKeyValue
abbrev empty_partial_tree := BstPredWithStoreSig.empty_partial_tree BstZKeyValue
abbrev find_pre := BstPredWithStoreSig.find_pre BstZKeyValue
abbrev tree_insert := BstPredWithStoreSig.tree_insert BstZKeyValue
abbrev tree_pre_merge := BstPredWithStoreSig.tree_pre_merge BstZKeyValue
abbrev tree_delete := BstPredWithStoreSig.tree_delete BstZKeyValue
abbrev tree_delete' := BstPredWithStoreSig.tree_delete' BstZKeyValue
abbrev map_insert := BstPredWithStoreSig.map_insert BstZKeyValue
abbrev map_delete := BstPredWithStoreSig.map_delete BstZKeyValue
abbrev key_set := BstPredWithStoreSig.key_set BstZKeyValue
abbrev tree_kv := BstPredWithStoreSig.tree_kv BstZKeyValue
abbrev SearchTree := BstPredWithStoreSig.SearchTree BstZKeyValue
abbrev Abs := BstPredWithStoreSig.Abs BstZKeyValue
abbrev insert_SearchTree := BstPredWithStoreSig.insert_SearchTree BstZKeyValue
abbrev insert_Abs := BstPredWithStoreSig.insert_Abs BstZKeyValue
abbrev delete_SearchTree := BstPredWithStoreSig.delete_SearchTree BstZKeyValue
abbrev delete_Abs := BstPredWithStoreSig.delete_Abs BstZKeyValue
abbrev delete'_SearchTree := BstPredWithStoreSig.delete'_SearchTree BstZKeyValue
abbrev delete'_Abs := BstPredWithStoreSig.delete'_Abs BstZKeyValue
abbrev combine_tree_make_tree := BstPredWithStoreSig.combine_tree_make_tree BstZKeyValue
abbrev combine_tree_pt_assoc := BstPredWithStoreSig.combine_tree_pt_assoc BstZKeyValue

abbrev store_tree := BstPredWithStoreSig.store_tree Arch Endian R BstZKeyValue (Store Arch Endian R Fields)
abbrev store_pt := BstPredWithStoreSig.store_pt Arch Endian R BstZKeyValue (Store Arch Endian R Fields)
abbrev store_ptb := BstPredWithStoreSig.store_ptb Arch Endian R BstZKeyValue (Store Arch Endian R Fields)
abbrev store_tree_zero := BstPredWithStoreSig.store_tree_zero Arch Endian R BstZKeyValue (Store Arch Endian R Fields)
abbrev store_tree_not_zero := BstPredWithStoreSig.store_tree_not_zero Arch Endian R BstZKeyValue (Store Arch Endian R Fields)
abbrev store_tree_size_1 := BstPredWithStoreSig.store_tree_size_1 Arch Endian R BstZKeyValue (Store Arch Endian R Fields)
abbrev store_tree_make_tree := BstPredWithStoreSig.store_tree_make_tree Arch Endian R BstZKeyValue (Store Arch Endian R Fields)
abbrev store_pt_LH := BstPredWithStoreSig.store_pt_LH Arch Endian R BstZKeyValue (Store Arch Endian R Fields)
abbrev store_pt_RH := BstPredWithStoreSig.store_pt_RH Arch Endian R BstZKeyValue (Store Arch Endian R Fields)
abbrev store_ptb_LH := BstPredWithStoreSig.store_ptb_LH Arch Endian R BstZKeyValue (Store Arch Endian R Fields)
abbrev store_ptb_RH := BstPredWithStoreSig.store_ptb_RH Arch Endian R BstZKeyValue (Store Arch Endian R Fields)
abbrev store_pt_app := BstPredWithStoreSig.store_pt_app Arch Endian R BstZKeyValue (Store Arch Endian R Fields)
abbrev store_ptb_app := BstPredWithStoreSig.store_ptb_app Arch Endian R BstZKeyValue (Store Arch Endian R Fields)
abbrev store_combine := BstPredWithStoreSig.store_combine Arch Endian R BstZKeyValue (Store Arch Endian R Fields)
abbrev store_ptb_store_tree := BstPredWithStoreSig.store_ptb_store_tree Arch Endian R BstZKeyValue (Store Arch Endian R Fields)

namespace Bst
abbrev store_map := BstPredWithStoreSig.Bst.store_map Arch Endian R BstZKeyValue (Store Arch Endian R Fields)
end Bst

abbrev keys_inclusion_lt1 := BstPredWithStoreSig.keys_inclusion_lt1 BstZKeyValue
abbrev keys_inclusion_lt2 := BstPredWithStoreSig.keys_inclusion_lt2 BstZKeyValue
abbrev make_tree_keys_include := BstPredWithStoreSig.make_tree_keys_include BstZKeyValue
abbrev key_set_combine_tree_app := BstPredWithStoreSig.key_set_combine_tree_app BstZKeyValue
abbrev key_set_combine_tree_find_pre := BstPredWithStoreSig.key_set_combine_tree_find_pre BstZKeyValue
abbrev delete_keys_include := BstPredWithStoreSig.delete_keys_include BstZKeyValue
abbrev key_set_in_root := BstPredWithStoreSig.key_set_in_root BstZKeyValue
abbrev pre_key_subset_tree := BstPredWithStoreSig.pre_key_subset_tree BstZKeyValue
abbrev pre_key_lt_root := BstPredWithStoreSig.pre_key_lt_root BstZKeyValue
abbrev pre_key_gt_root := BstPredWithStoreSig.pre_key_gt_root BstZKeyValue
abbrev rt_key_lt_combine_pre := BstPredWithStoreSig.rt_key_lt_combine_pre BstZKeyValue
abbrev searchtree_pre_combine := BstPredWithStoreSig.searchtree_pre_combine BstZKeyValue
abbrev pre_key_gt_left_tr_key := BstPredWithStoreSig.pre_key_gt_left_tr_key BstZKeyValue
abbrev tree_kv_make_tree_equiv := BstPredWithStoreSig.tree_kv_make_tree_equiv BstZKeyValue
abbrev tree_kv_key_l := BstPredWithStoreSig.tree_kv_key_l BstZKeyValue
abbrev tree_kv_key_r := BstPredWithStoreSig.tree_kv_key_r BstZKeyValue
abbrev tree_kv_combine_tree_iff := BstPredWithStoreSig.tree_kv_combine_tree_iff BstZKeyValue
abbrev tree_kv_key_combine_lt := BstPredWithStoreSig.tree_kv_key_combine_lt BstZKeyValue
abbrev tree_kv_key_combine_gt := BstPredWithStoreSig.tree_kv_key_combine_gt BstZKeyValue
abbrev tree_kv_pre := BstPredWithStoreSig.tree_kv_pre BstZKeyValue
abbrev tree_kv_combine_make := BstPredWithStoreSig.tree_kv_combine_make BstZKeyValue
abbrev tree_kv_lt_pre := BstPredWithStoreSig.tree_kv_lt_pre BstZKeyValue
abbrev tree_kv_pre_max := BstPredWithStoreSig.tree_kv_pre_max BstZKeyValue
abbrev tree_kv_unique_in_pre := BstPredWithStoreSig.tree_kv_unique_in_pre BstZKeyValue
abbrev tree_kv_key_l_del := BstPredWithStoreSig.tree_kv_key_l_del BstZKeyValue
abbrev tree_kv_key_r_del := BstPredWithStoreSig.tree_kv_key_r_del BstZKeyValue
abbrev tree_kv_delete_neq := BstPredWithStoreSig.tree_kv_delete_neq BstZKeyValue

end SimpleC.SL.PredModule.BstPredSig
