import SimpleC.EE.avl_strategy_goal

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

namespace SimpleC.EE

open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.SeparationLogic
open scoped SimpleC.SL.SAC

local instance avl_strategy_proofSacContext : SacContext := ⟨naive_C_Rules⟩

variable [CEnv]

theorem avl_strategy0_correctness : avl_strategy0 := by
  pre_process_default
  entailer!
  subst_vars
  entailer!

theorem avl_strategy9_correctness : avl_strategy9 := by
  pre_process_default

theorem avl_strategy12_correctness : avl_strategy12 := by
  pre_process_default

theorem avl_strategy7_correctness : avl_strategy7 := by
  pre_process_default
  unfold single_tree_node
  entailer!

theorem avl_strategy8_correctness : avl_strategy8 := by
  pre_process_default
  unfold single_tree_node
  entailer!

theorem avl_strategy1_correctness : avl_strategy1 := by
  pre_process_default
  rw [store_tree.eq_def]
  cases tr with
  | empty => entailer!
  | make_tree tr1 tr2 =>
      Intros pl pr k v h
      Exists k v h pl pr tr1 tr2
      unfold single_tree_node
      entailer!
      wand_elim
      entailer!

theorem avl_strategy2_correctness : avl_strategy2 := by
  pre_process
  entailer!
  Intros_r tr
  Intros_r tr1
  Intros_r tr2
  Intros_r l
  Intros_r v
  Intros_r h
  Intros_r k
  Intros_r r
  wand_elim
  entailer!
  subst tr
  rw [store_tree.eq_def]
  Exists l r k v h
  try unfold single_tree_node
  entailer!
  rw [← store_tree.eq_def]
  exact SacContext.rules.toContext.derivable1_refl _

theorem avl_strategy3_correctness : avl_strategy3 := by
  pre_process_default
  subst p
  unfold store_tree
  cases tr with
  | empty => entailer!
  | make_tree tr1 tr2 =>
      Intros pl pr k v h
      contradiction

theorem avl_strategy4_correctness : avl_strategy4 := by
  pre_process_default
  entailer!
  Intros_r tr
  wand_elim
  entailer!
  subst tr
  unfold store_tree
  entailer!

theorem avl_strategy10_correctness : avl_strategy10 := by
  pre_process_default
  unfold store_tree_shape
  Intros tr
  Exists tr
  entailer!
  wand_elim
  entailer!

theorem avl_strategy11_correctness : avl_strategy11 := by
  pre_process_default

theorem avl_strategy13_correctness : avl_strategy13 := by
  pre_process_default

theorem avl_strategy15_correctness : avl_strategy15 := by
  pre_process_default
  entailer!
  wand_elim
  unfold store_non_empty_tree
  entailer!

theorem avl_strategy16_correctness : avl_strategy16 := by
  pre_process_default
  entailer!
  Intros_r tr
  Intros_r tr1
  Intros_r tr2
  Intros_r l
  Intros_r v
  Intros_r h
  Intros_r k
  Intros_r r
  wand_elim
  entailer!
  subst tr
  rw [store_tree.eq_def]
  Exists l r k v h
  try unfold single_tree_node
  entailer!
  rw [← store_tree.eq_def]
  exact SacContext.rules.toContext.derivable1_refl _

theorem avl_strategy17_correctness : avl_strategy17 := by
  pre_process
  entailer!
  subst_vars
  unfold store_tree
  entailer!

theorem avl_strategy5_correctness : avl_strategy5 := by
  pre_process_default
  unfold single_tree_node
  entailer!

theorem avl_strategy6_correctness : avl_strategy6 := by
  pre_process_default
  unfold single_tree_node
  entailer!

theorem avl_strategy25_correctness : avl_strategy25 := by
  pre_process_default
  have h : valid_object naive_C_Rules.Arch p (Int.ofNat 1) 1 ∧ valid_unsigned_value 1 x := by assumption
  have hv : (0 : Int) ≤ x ∧ x < 256 := h.2
  entailer!

theorem avl_strategy26_correctness : avl_strategy26 := by
  pre_process_default
  have h : valid_object naive_C_Rules.Arch p (Int.ofNat 1) 1 ∧ valid_unsigned_value 1 x := by assumption
  have hv : (0 : Int) ≤ x ∧ x < 256 := h.2
  entailer!

end SimpleC.EE
