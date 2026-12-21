import SimpleC.SL.PredModule.BstPure
import AUXLib.BinaryTreePredecessorSetFacts
import AUXLib.BinaryTreePredecessorValueFacts

/-! The 27 source predecessor helper names, instantiated with the selected KV.
All required ordering laws are supplied here; callers retain only the original
tree/membership/SearchTree hypotheses. No CEnv or memory layout enters this layer. -/
namespace SimpleC.SL.PredModule.BstPredWithStoreSig

open AUXLib
universe u v
variable (KV : BstKeyValueSig.{u,v})
local instance : LT KV.key := KV.ltInstance
local instance : DecidableEq KV.key := KV.key_eq_dec
local instance : DecidableSetoid KV.key := KV.decidableSetoid
local instance : DecidableLT KV.key := KV.decidableLT

abbrev keys_inclusion_lt1 :=
  AUXLib.BinaryTree.Paths.PredecessorFacts.keys_inclusion_lt1 (Key := KV.key)

abbrev keys_inclusion_lt2 :=
  AUXLib.BinaryTree.Paths.PredecessorFacts.keys_inclusion_lt2 (Key := KV.key)

abbrev make_tree_keys_include :=
  AUXLib.BinaryTree.Paths.PredecessorFacts.make_tree_keys_include (Key := KV.key) (Value := KV.value)

abbrev key_set_combine_tree_app :=
  AUXLib.BinaryTree.Paths.PredecessorFacts.key_set_combine_tree_app (Key := KV.key) (Value := KV.value)

abbrev key_set_combine_tree_find_pre :=
  AUXLib.BinaryTree.Paths.PredecessorFacts.key_set_combine_tree_find_pre (Key := KV.key) (Value := KV.value)

abbrev delete_keys_include :=
  AUXLib.BinaryTree.Paths.PredecessorFacts.delete_keys_include (Key := KV.key) (Value := KV.value)

abbrev key_set_in_root :=
  AUXLib.BinaryTree.Paths.PredecessorFacts.key_set_in_root (Key := KV.key) (Value := KV.value)

abbrev pre_key_subset_tree :=
  AUXLib.BinaryTree.Paths.PredecessorFacts.pre_key_subset_tree (Key := KV.key) (Value := KV.value)

abbrev pre_key_lt_root :=
  AUXLib.BinaryTree.Paths.PredecessorFacts.pre_key_lt_root (Key := KV.key) (Value := KV.value)

abbrev pre_key_gt_root :=
  AUXLib.BinaryTree.Paths.PredecessorFacts.pre_key_gt_root (Key := KV.key) (Value := KV.value)

abbrev rt_key_lt_combine_pre :=
  AUXLib.BinaryTree.Paths.PredecessorFacts.rt_key_lt_combine_pre (Key := KV.key) (Value := KV.value)

abbrev searchtree_pre_combine :=
  AUXLib.BinaryTree.Paths.PredecessorFacts.searchtree_pre_combine (Key := KV.key) (Value := KV.value)

abbrev pre_key_gt_left_tr_key :=
  AUXLib.BinaryTree.Paths.PredecessorFacts.pre_key_gt_left_tr_key (Key := KV.key) (Value := KV.value) KV.key_lt_strorder.trans

abbrev tree_kv_make_tree_equiv :=
  AUXLib.BinaryTree.Paths.PredecessorFacts.tree_kv_make_tree_equiv (Key := KV.key) (Value := KV.value)

abbrev tree_kv_key_l :=
  AUXLib.BinaryTree.Paths.PredecessorFacts.tree_kv_key_l (Key := KV.key) (Value := KV.value)

abbrev tree_kv_key_r :=
  AUXLib.BinaryTree.Paths.PredecessorFacts.tree_kv_key_r (Key := KV.key) (Value := KV.value)

abbrev tree_kv_combine_tree_iff :=
  AUXLib.BinaryTree.Paths.PredecessorFacts.tree_kv_combine_tree_iff (Key := KV.key) (Value := KV.value)

abbrev tree_kv_key_combine_lt :=
  AUXLib.BinaryTree.Paths.PredecessorFacts.tree_kv_key_combine_lt (Key := KV.key) (Value := KV.value)

abbrev tree_kv_key_combine_gt :=
  AUXLib.BinaryTree.Paths.PredecessorFacts.tree_kv_key_combine_gt (Key := KV.key) (Value := KV.value)

abbrev tree_kv_pre :=
  AUXLib.BinaryTree.Paths.PredecessorFacts.tree_kv_pre (Key := KV.key) (Value := KV.value)

abbrev tree_kv_combine_make :=
  AUXLib.BinaryTree.Paths.PredecessorFacts.tree_kv_combine_make (Key := KV.key) (Value := KV.value)

abbrev tree_kv_lt_pre :=
  AUXLib.BinaryTree.Paths.PredecessorFacts.tree_kv_lt_pre (Key := KV.key) (Value := KV.value) KV.key_lt_strorder.irrefl

abbrev tree_kv_pre_max :=
  AUXLib.BinaryTree.Paths.PredecessorFacts.tree_kv_pre_max (Key := KV.key) (Value := KV.value) KV.key_lt_strorder.trans KV.key_lt_strorder.irrefl

abbrev tree_kv_unique_in_pre :=
  AUXLib.BinaryTree.Paths.PredecessorFacts.tree_kv_unique_in_pre (Key := KV.key) (Value := KV.value) KV.key_lt_strorder.trans KV.key_lt_strorder.irrefl

abbrev tree_kv_key_l_del :=
  AUXLib.BinaryTree.Paths.PredecessorFacts.tree_kv_key_l_del (Key := KV.key) (Value := KV.value) KV.key_lt_strorder.trans KV.key_lt_strorder.irrefl KV.key_trichotomy

abbrev tree_kv_key_r_del :=
  AUXLib.BinaryTree.Paths.PredecessorFacts.tree_kv_key_r_del (Key := KV.key) (Value := KV.value) KV.key_lt_strorder.trans KV.key_lt_strorder.irrefl KV.key_trichotomy

abbrev tree_kv_delete_neq :=
  AUXLib.BinaryTree.Paths.PredecessorFacts.tree_kv_delete_neq (Key := KV.key) (Value := KV.value) KV.key_lt_strorder.trans KV.key_lt_strorder.irrefl KV.key_trichotomy

end SimpleC.SL.PredModule.BstPredWithStoreSig

