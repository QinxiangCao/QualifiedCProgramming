import SimpleC.SL.PredModule.BstKeyValue
import AUXLib.BinaryTreeOrderedInsert
import AUXLib.BinaryTreeOrderedDelete
import Lean.PrivateName
import Lean.Util.CollectAxioms

set_option autoImplicit false
namespace BstOrderedIntegrationTests

open AUXLib AUXLib.BinaryTree
open SimpleC.SL.PredModule

variable (KV : BstKeyValueSig)

local instance : LT KV.key := KV.ltInstance
local instance : DecidableEq KV.key := KV.key_eq_dec
local instance : DecidableSetoid KV.key := KV.decidableSetoid
local instance : DecidableLT KV.key := KV.decidableLT

-- No order-law hypothesis is supplied by the caller of these tests. All three
-- laws used by the generic mathematics follow from the source KV interface.
theorem insert_search_tree (tr : Tree KV.key KV.value) (k : KV.key) (v : KV.value)
    (h : SearchTree tr) : SearchTree (insert k v tr) :=
  OrderedFacts.insert_SearchTree KV.key_lt_strorder.irrefl
    KV.key_lt_strorder.trans KV.key_trichotomy tr k v h

theorem insert_map (tr : Tree KV.key KV.value) (m : Mapping KV.key KV.value)
    (k : KV.key) (v : KV.value) (hs : SearchTree tr) (hm : Abs tr m) :
    Abs (insert k v tr) (Map.insert k v m) :=
  OrderedFacts.insert_Abs KV.key_lt_strorder.irrefl
    KV.key_lt_strorder.trans KV.key_trichotomy tr m k v hs hm

theorem delete_search_tree (tr : Tree KV.key KV.value) (k : KV.key)
    (h : SearchTree tr) : SearchTree (delete k tr) :=
  OrderedFacts.delete_SearchTree KV.key_lt_strorder.irrefl
    KV.key_lt_strorder.trans KV.key_trichotomy tr k h

theorem delete_map (tr : Tree KV.key KV.value) (m : Mapping KV.key KV.value)
    (k : KV.key) (hs : SearchTree tr) (hm : Abs tr m) :
    Abs (delete k tr) (Map.delete k m) :=
  OrderedFacts.delete_Abs KV.key_lt_strorder.irrefl
    KV.key_lt_strorder.trans KV.key_trichotomy tr m k hs hm

end BstOrderedIntegrationTests

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for name in #[`BstOrderedIntegrationTests.insert_search_tree,
      `BstOrderedIntegrationTests.insert_map,
      `BstOrderedIntegrationTests.delete_search_tree,
      `BstOrderedIntegrationTests.delete_map] do
    match env.find? name with
    | some (.thmInfo _) => pure ()
    | _ => throwError "missing BST KV/order integration theorem: {name}"
  let mut count := 0
  for (name, info) in env.constants.toList do
    if (`BstOrderedIntegrationTests).isPrefixOf (privateToUserName name) then
      count := count + 1
      match info with
      | .axiomInfo _ => throwError "BST KV/order integration axiom: {name}"
      | _ => pure ()
      for ax in (← collectAxioms name) do
        unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "{name} depends on unexpected axiom {ax}"
  unless count ≥ 8 do throwError "incomplete BST KV/order integration audit: {count}"
  logInfo m!"BST KV/ordered mathematics integration: four theorems, {count} declarations audited"
