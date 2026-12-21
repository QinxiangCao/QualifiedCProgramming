import SimpleC.Verification.VCPrelude
import SimpleC.EE.eval_goal

set_option maxHeartbeats 2000000
set_option maxRecDepth 8000
set_option linter.unusedVariables false

namespace SimpleC.EE.eval_proof_manual

open AUXLib
open SimpleC.EE
open SimpleC.EE.eval_goal
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open scoped SimpleC.SL.SAC

local instance eval_proof_manualSacContext : SacContext := ⟨naive_C_Rules⟩

variable [SimpleC.SL.CNotation.CEnv]

theorem proof_of_eval_return_wit_28 : eval_return_wit_28 := by
  pre_process
  subst_vars
  simp only [expr_eval, store_expr]
  entailer!

theorem proof_of_eval_return_wit_27 : eval_return_wit_27 := by
  pre_process
  subst_vars
  simp only [expr_eval, store_expr]
  entailer!

theorem proof_of_eval_return_wit_26 : eval_return_wit_26 := by
  pre_process
  subst_vars
  simp only [store_expr]
  Exists v_2 v_3
  entailer!
  get_bin_op_from_id op
  entailer!
  all_goals
    try simp only [expr_eval]
    first | rfl | omega | (split <;> omega) | (split <;> split <;> omega)

theorem proof_of_eval_return_wit_25 : eval_return_wit_25 := by
  pre_process
  subst_vars
  simp only [store_expr]
  Exists v_2 v_3
  entailer!
  get_bin_op_from_id op
  entailer!
  all_goals
    try simp only [expr_eval]
    first | rfl | omega | (split <;> omega) | (split <;> split <;> omega)

theorem proof_of_eval_return_wit_24 : eval_return_wit_24 := by
  pre_process
  subst_vars
  simp only [store_expr]
  Exists v_2 v_3
  entailer!
  get_bin_op_from_id op
  entailer!
  all_goals
    try simp only [expr_eval]
    first | rfl | omega | (split <;> omega) | (split <;> split <;> omega)

theorem proof_of_eval_return_wit_23 : eval_return_wit_23 := by
  pre_process
  subst_vars
  simp only [store_expr]
  Exists v_2 v_3
  entailer!
  get_bin_op_from_id op
  entailer!
  all_goals
    try simp only [expr_eval]
    first | rfl | omega | (split <;> omega) | (split <;> split <;> omega)

theorem proof_of_eval_return_wit_22 : eval_return_wit_22 := by
  pre_process
  subst_vars
  simp only [store_expr]
  Exists v_2 v_3
  entailer!
  get_bin_op_from_id op
  entailer!
  all_goals
    try simp only [expr_eval]
    first | rfl | omega | (split <;> omega) | (split <;> split <;> omega)

theorem proof_of_eval_return_wit_21 : eval_return_wit_21 := by
  pre_process
  subst_vars
  simp only [store_expr]
  Exists v_2 v_3
  entailer!
  get_bin_op_from_id op
  entailer!
  all_goals
    try simp only [expr_eval]
    first | rfl | omega | (split <;> omega) | (split <;> split <;> omega)

theorem proof_of_eval_return_wit_20 : eval_return_wit_20 := by
  pre_process
  subst_vars
  simp only [store_expr]
  Exists v_2 v_3
  entailer!
  get_bin_op_from_id op
  entailer!
  all_goals
    try simp only [expr_eval]
    first | rfl | omega | (split <;> omega) | (split <;> split <;> omega)

theorem proof_of_eval_return_wit_19 : eval_return_wit_19 := by
  pre_process
  subst_vars
  simp only [store_expr]
  Exists v_2 v_3
  entailer!
  get_bin_op_from_id op
  entailer!
  all_goals
    try simp only [expr_eval]
    first | rfl | omega | (split <;> omega) | (split <;> split <;> omega)

theorem proof_of_eval_return_wit_18 : eval_return_wit_18 := by
  pre_process
  subst_vars
  simp only [store_expr]
  Exists v_2 v_3
  entailer!
  get_bin_op_from_id op
  entailer!
  all_goals
    try simp only [expr_eval]
    first | rfl | omega | (split <;> omega) | (split <;> split <;> omega)

theorem proof_of_eval_return_wit_17 : eval_return_wit_17 := by
  pre_process
  subst_vars
  simp only [store_expr]
  Exists v_2 v_3
  entailer!
  get_bin_op_from_id op
  entailer!
  all_goals
    try simp only [expr_eval]
    first | rfl | omega | (split <;> omega) | (split <;> split <;> omega)

theorem proof_of_eval_return_wit_16 : eval_return_wit_16 := by
  pre_process
  subst_vars
  simp only [store_expr]
  Exists v_2 v_3
  entailer!
  get_bin_op_from_id op
  entailer!
  all_goals
    try simp only [expr_eval]
    first | rfl | omega | (split <;> omega) | (split <;> split <;> omega)

theorem proof_of_eval_return_wit_15 : eval_return_wit_15 := by
  pre_process
  subst_vars
  simp only [store_expr]
  Exists v_2 v_3
  entailer!
  get_bin_op_from_id op
  entailer!
  all_goals
    try simp only [expr_eval]
    first | rfl | omega | (split <;> omega) | (split <;> split <;> omega)

theorem proof_of_eval_return_wit_14 : eval_return_wit_14 := by
  pre_process
  subst_vars
  simp only [store_expr]
  Exists v_2 v_3
  entailer!
  get_bin_op_from_id op
  entailer!
  all_goals
    try simp only [expr_eval]
    first | rfl | omega | (split <;> omega) | (split <;> split <;> omega)

theorem proof_of_eval_return_wit_13 : eval_return_wit_13 := by
  pre_process
  subst_vars
  simp only [store_expr]
  Exists v_2 v_3
  entailer!
  get_bin_op_from_id op
  entailer!
  all_goals
    try simp only [expr_eval]
    first | rfl | omega | (split <;> omega) | (split <;> split <;> omega)

theorem proof_of_eval_return_wit_12 : eval_return_wit_12 := by
  pre_process
  subst_vars
  simp only [store_expr]
  Exists v_2 v_3
  entailer!
  get_bin_op_from_id op
  entailer!
  all_goals
    try simp only [expr_eval]
    first | rfl | omega | (split <;> omega) | (split <;> split <;> omega)

theorem proof_of_eval_return_wit_11 : eval_return_wit_11 := by
  pre_process
  subst_vars
  simp only [store_expr]
  Exists v_2 v_3
  entailer!
  get_bin_op_from_id op
  entailer!
  all_goals
    try simp only [expr_eval]
    first | rfl | omega | (split <;> omega) | (split <;> split <;> omega)

theorem proof_of_eval_return_wit_10 : eval_return_wit_10 := by
  pre_process
  subst_vars
  simp only [store_expr]
  Exists v_2 v_3
  entailer!
  get_bin_op_from_id op
  entailer!
  all_goals
    try simp only [expr_eval]
    first | rfl | omega | (split <;> omega) | (split <;> split <;> omega)

theorem proof_of_eval_return_wit_9 : eval_return_wit_9 := by
  pre_process
  subst_vars
  simp only [store_expr]
  Exists v_2 v_3
  entailer!
  get_bin_op_from_id op
  entailer!
  all_goals
    try simp only [expr_eval]
    first | rfl | omega | (split <;> omega) | (split <;> split <;> omega)

theorem proof_of_eval_return_wit_8 : eval_return_wit_8 := by
  pre_process
  subst_vars
  simp only [store_expr]
  Exists v_2 v_3
  entailer!
  get_bin_op_from_id op
  entailer!
  all_goals
    try simp only [expr_eval]
    first | rfl | omega | (split <;> omega) | (split <;> split <;> omega)

theorem proof_of_eval_return_wit_7 : eval_return_wit_7 := by
  pre_process
  subst_vars
  simp only [store_expr]
  Exists v_2 v_3
  entailer!
  get_bin_op_from_id op
  entailer!
  all_goals
    try simp only [expr_eval]
    first | rfl | omega | (split <;> omega) | (split <;> split <;> omega)

theorem proof_of_eval_return_wit_6 : eval_return_wit_6 := by
  pre_process
  subst_vars
  simp only [store_expr]
  Exists v_2 v_3
  entailer!
  get_bin_op_from_id op
  entailer!
  all_goals
    try simp only [expr_eval]
    first | rfl | omega | (split <;> omega) | (split <;> split <;> omega)

theorem proof_of_eval_return_wit_5 : eval_return_wit_5 := by
  pre_process
  subst_vars
  simp only [store_expr]
  Exists v_2 v_3
  entailer!
  get_bin_op_from_id op
  entailer!
  all_goals
    try simp only [expr_eval]
    first | rfl | omega | (split <;> omega) | (split <;> split <;> omega)

theorem proof_of_eval_return_wit_4 : eval_return_wit_4 := by
  pre_process
  subst_vars
  simp only [store_expr]
  Exists v_2 v_3
  entailer!
  get_bin_op_from_id op
  entailer!
  all_goals
    try simp only [expr_eval]
    first | rfl | omega | (split <;> omega) | (split <;> split <;> omega)

theorem proof_of_eval_return_wit_3 : eval_return_wit_3 := by
  pre_process
  subst_vars
  get_un_op_from_id op
  simp only [store_expr]
  Exists v_2
  entailer!
  simp only [expr_eval] <;> split <;> omega

theorem proof_of_eval_return_wit_2 : eval_return_wit_2 := by
  pre_process
  subst_vars
  get_un_op_from_id op
  simp only [store_expr]
  Exists v_2
  entailer!
  simp only [expr_eval] <;> split <;> omega

theorem proof_of_eval_return_wit_1 : eval_return_wit_1 := by
  pre_process
  subst_vars
  cases op with
  | T_not => simp only [UnOpID] at PreH2; contradiction
  | T_uminus =>
      simp only [store_expr]
      Exists v_2
      entailer!

theorem proof_of_eval_partial_solve_wit_2_pure : eval_partial_solve_wit_2_pure := by
  pre_process
  subst_vars
  have hs := safe_eval_bin_left _ _ _ _ (by assumption : safe_eval (.EBinop op e1 e2) l)
  entailer!

theorem proof_of_eval_partial_solve_wit_3_pure : eval_partial_solve_wit_3_pure := by
  pre_process
  subst_vars
  have hs := safe_eval_bin_right _ _ _ _ (by assumption : safe_eval (.EBinop op e1 e2) l)
  entailer!

theorem proof_of_eval_partial_solve_wit_4_pure : eval_partial_solve_wit_4_pure := by
  pre_process
  subst_vars
  have hs := safe_eval_bin_left _ _ _ _ (by assumption : safe_eval (.EBinop op e1 e2) l)
  entailer!

theorem proof_of_eval_partial_solve_wit_5_pure : eval_partial_solve_wit_5_pure := by
  pre_process
  subst_vars
  have hs := safe_eval_bin_right _ _ _ _ (by assumption : safe_eval (.EBinop op e1 e2) l)
  entailer!

theorem proof_of_eval_partial_solve_wit_6_pure : eval_partial_solve_wit_6_pure := by
  pre_process
  subst_vars
  have hs := safe_eval_bin_left _ _ _ _ (by assumption : safe_eval (.EBinop op e1 e2) l)
  entailer!

theorem proof_of_eval_partial_solve_wit_7_pure : eval_partial_solve_wit_7_pure := by
  pre_process
  subst_vars
  have hs := safe_eval_bin_right _ _ _ _ (by assumption : safe_eval (.EBinop op e1 e2) l)
  entailer!

theorem proof_of_eval_partial_solve_wit_8_pure : eval_partial_solve_wit_8_pure := by
  pre_process
  subst_vars
  have hs := safe_eval_un_arg _ _ _ (by assumption : safe_eval (.EUnop op e1) l)
  entailer!

theorem proof_of_eval_partial_solve_wit_9_pure : eval_partial_solve_wit_9_pure := by
  pre_process
  subst_vars
  have hs := safe_eval_un_arg _ _ _ (by assumption : safe_eval (.EUnop op e1) l)
  entailer!

theorem proof_of_eval_entail_wit_1 : eval_entail_wit_1 := by
  pre_process
  cases e0 with
  | EConst value =>
      Exists 0
      simp only [store_expr, store_expr_aux]
      entailer!
  | EVar name =>
      Exists 1
      simp only [store_expr, store_expr_aux]
      entailer!
  | EUnop op arg =>
      Exists 3
      simp only [store_expr, store_expr_aux]
      Intros p
      Exists p
      entailer!
  | EBinop op left right =>
      Exists 2
      simp only [store_expr, store_expr_aux]
      Intros p1 p2
      Exists p1 p2
      entailer!

theorem proof_of_eval_entail_wit_2 : eval_entail_wit_2 := by
  pre_process
  subst_vars
  simp only [store_expr_aux]
  cases e0 with
  | EConst value =>
      Exists value 0
      entailer!
  | EVar name => Intros; entailer!
  | EUnop op arg => Intros p; entailer!
  | EBinop op left right => Intros p1 p2; entailer!

theorem proof_of_eval_entail_wit_3 : eval_entail_wit_3 := by
  pre_process
  prop_apply naive_C_Rules.IntArray.full_length
  subst_vars
  simp only [store_expr_aux]
  cases e0 with
  | EConst value => Intros; entailer!
  | EVar name =>
      have hsafe := PreH1
      cases hsafe
      Exists 1 name
      entailer!
  | EUnop op arg => Intros p; entailer!
  | EBinop op left right => Intros p1 p2; entailer!

theorem proof_of_eval_entail_wit_4 : eval_entail_wit_4 := by
  pre_process
  subst_vars
  simp only [store_expr_aux]
  cases e0 with
  | EConst value => Intros; entailer!
  | EVar name => Intros; entailer!
  | EUnop op arg => Intros p; entailer!
  | EBinop op left right =>
      Intros p1 p2
      Exists p2 p1 (BinOpID op) op
      Exists left right 2
      entailer!

theorem proof_of_eval_entail_wit_5 : eval_entail_wit_5 := by
  pre_process
  subst_vars
  simp only [store_expr_aux]
  cases e0 with
  | EConst value => Intros; entailer!
  | EVar name => Intros; entailer!
  | EUnop op arg =>
      Intros p
      Exists p (UnOpID op) op
      Exists arg 3
      entailer!
  | EBinop op left right => Intros p1 p2; entailer!

theorem proof_of_eval_safety_wit_13 : eval_safety_wit_13 := by
  pre_process
  subst_vars
  get_bin_op_from_id op
  cases (show safe_eval _ l from by assumption)
  case safe_eval_bin leftSafe rightSafe operationSafe =>
    simp only [bin_safe_cond] at operationSafe
    entailer! <;> omega

theorem proof_of_eval_safety_wit_15 : eval_safety_wit_15 := by
  pre_process
  subst_vars
  get_bin_op_from_id op
  cases (show safe_eval _ l from by assumption)
  case safe_eval_bin leftSafe rightSafe operationSafe =>
    simp only [bin_safe_cond] at operationSafe
    entailer! <;> omega

theorem proof_of_eval_safety_wit_17 : eval_safety_wit_17 := by
  pre_process
  subst_vars
  get_bin_op_from_id op
  cases (show safe_eval _ l from by assumption)
  case safe_eval_bin leftSafe rightSafe operationSafe =>
    simp only [bin_safe_cond] at operationSafe
    entailer!

theorem proof_of_eval_safety_wit_19 : eval_safety_wit_19 := by
  pre_process
  subst_vars
  get_bin_op_from_id op
  cases (show safe_eval _ l from by assumption)
  case safe_eval_bin leftSafe rightSafe operationSafe =>
    simp only [bin_safe_cond] at operationSafe
    entailer!

theorem proof_of_eval_safety_wit_21 : eval_safety_wit_21 := by
  pre_process
  subst_vars
  get_bin_op_from_id op
  cases (show safe_eval _ l from by assumption)
  case safe_eval_bin leftSafe rightSafe operationSafe =>
    simp only [bin_safe_cond] at operationSafe
    entailer!

theorem proof_of_eval_safety_wit_28 : eval_safety_wit_28 := by
  pre_process
  get_bin_op_from_id op

theorem proof_of_eval_safety_wit_31 : eval_safety_wit_31 := by
  pre_process
  cases op <;> simp only [UnOpID] at *
  · omega
  · subst_vars
    cases PreH3
    case safe_eval_un argSafe operationSafe => entailer!

theorem proof_of_eval_safety_wit_32 : eval_safety_wit_32 := by
  pre_process
  cases e0 <;> simp only [store_expr_aux] at *
  all_goals
    Intro_any
    first | omega | (Intro_any; omega)

end SimpleC.EE.eval_proof_manual
