import SimpleC.EE.QCP_demos_human.eval_goal

set_option linter.unusedVariables false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
namespace SimpleC.EE.QCP_demos_human.eval_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩

open SimpleC.EE.QCP_demos_LLM


theorem proof_of_eval_safety_wit_13 : SimpleC.EE.QCP_demos_human.eval_goal.eval_safety_wit_13 := by
  left
  pre_process
  subst_vars
  cases op <;> simp only [BinOpID] at * <;> try (exfalso; omega)
  all_goals
    cases PreH7
    simp only [bin_safe_cond] at *
    entailer_with (omega)

theorem proof_of_eval_safety_wit_15 : SimpleC.EE.QCP_demos_human.eval_goal.eval_safety_wit_15 := by
  left
  pre_process
  subst_vars
  cases op <;> simp only [BinOpID] at * <;> try (exfalso; omega)
  all_goals
    cases PreH7
    simp only [bin_safe_cond] at *
    entailer_with (omega)

theorem proof_of_eval_safety_wit_17 : SimpleC.EE.QCP_demos_human.eval_goal.eval_safety_wit_17 := by
  left
  pre_process
  subst_vars
  cases op <;> simp only [BinOpID] at * <;> try (exfalso; omega)
  all_goals
    cases PreH7
    simp only [bin_safe_cond] at *
    entailer_with (omega)

theorem proof_of_eval_safety_wit_19 : SimpleC.EE.QCP_demos_human.eval_goal.eval_safety_wit_19 := by
  left
  pre_process
  subst_vars
  cases op <;> simp only [BinOpID] at * <;> try (exfalso; omega)
  all_goals
    cases PreH7
    simp only [bin_safe_cond] at *
    entailer_with (omega)

theorem proof_of_eval_safety_wit_21 : SimpleC.EE.QCP_demos_human.eval_goal.eval_safety_wit_21 := by
  left
  pre_process
  subst_vars
  cases op <;> simp only [BinOpID] at * <;> try (exfalso; omega)
  all_goals
    cases PreH7
    simp only [bin_safe_cond] at *
    entailer_with (omega)

theorem proof_of_eval_safety_wit_28 : SimpleC.EE.QCP_demos_human.eval_goal.eval_safety_wit_28 := by
  left
  pre_process
  cases op <;> simp only [BinOpID] at * <;> try (exfalso; omega)

theorem proof_of_eval_safety_wit_31 : SimpleC.EE.QCP_demos_human.eval_goal.eval_safety_wit_31 := by
  left
  pre_process
  cases op <;> simp only [UnOpID] at *
  · omega
  · subst_vars
    cases PreH5
    case safe_eval_un argSafe operationSafe => entailer!

theorem proof_of_eval_safety_wit_32 : SimpleC.EE.QCP_demos_human.eval_goal.eval_safety_wit_32 := by
  left
  pre_process
  cases e0 <;> simp only [store_expr_aux] at *
  all_goals
    Intro_any
    first | omega | (Intro_any; omega)

theorem proof_of_eval_return_wit_1 : SimpleC.EE.QCP_demos_human.eval_goal.eval_return_wit_1 := by
  left
  pre_process
  subst_vars
  cases op with
  | T_not => simp only [UnOpID] at PreH2; contradiction
  | T_uminus =>
      simp only [store_expr]
      Exists v_2
      entailer!

theorem proof_of_eval_return_wit_2 : SimpleC.EE.QCP_demos_human.eval_goal.eval_return_wit_2 := by
  left
  pre_process
  subst_vars
  cases op <;> simp only [UnOpID] at * <;> try (exfalso; omega)
  simp only [store_expr]
  Exists v_2
  entailer!
  simp only [expr_eval] <;> split <;> omega

theorem proof_of_eval_return_wit_3 : SimpleC.EE.QCP_demos_human.eval_goal.eval_return_wit_3 := by
  left
  pre_process
  subst_vars
  cases op <;> simp only [UnOpID] at * <;> try (exfalso; omega)
  simp only [store_expr]
  Exists v_2
  entailer!
  simp only [expr_eval] <;> split <;> omega

theorem proof_of_eval_return_wit_4 : SimpleC.EE.QCP_demos_human.eval_goal.eval_return_wit_4 := by
  left
  pre_process
  subst_vars
  simp only [store_expr]
  Exists v_2 v_3
  entailer!
  all_goals
    cases op <;> simp only [BinOpID, expr_eval] at * <;> try (exfalso; omega)
    all_goals first | exact fun _ h => h | rfl | omega | (repeat' split <;> omega)

theorem proof_of_eval_return_wit_5 : SimpleC.EE.QCP_demos_human.eval_goal.eval_return_wit_5 := by
  left
  pre_process
  subst_vars
  simp only [store_expr]
  Exists v_2 v_3
  entailer!
  all_goals
    cases op <;> simp only [BinOpID, expr_eval] at * <;> try (exfalso; omega)
    all_goals first | exact fun _ h => h | rfl | omega | (repeat' split <;> omega)

theorem proof_of_eval_return_wit_6 : SimpleC.EE.QCP_demos_human.eval_goal.eval_return_wit_6 := by
  left
  pre_process
  subst_vars
  simp only [store_expr]
  Exists v_2 v_3
  entailer!
  all_goals
    cases op <;> simp only [BinOpID, expr_eval] at * <;> try (exfalso; omega)
    all_goals first | exact fun _ h => h | rfl | omega | (repeat' split <;> omega)

theorem proof_of_eval_return_wit_7 : SimpleC.EE.QCP_demos_human.eval_goal.eval_return_wit_7 := by
  left
  pre_process
  subst_vars
  simp only [store_expr]
  Exists v_2 v_3
  entailer!
  all_goals
    cases op <;> simp only [BinOpID, expr_eval] at * <;> try (exfalso; omega)
    all_goals first | exact fun _ h => h | rfl | omega | (repeat' split <;> omega)

theorem proof_of_eval_return_wit_8 : SimpleC.EE.QCP_demos_human.eval_goal.eval_return_wit_8 := by
  left
  pre_process
  subst_vars
  simp only [store_expr]
  Exists v_2 v_3
  entailer!
  all_goals
    cases op <;> simp only [BinOpID, expr_eval] at * <;> try (exfalso; omega)
    all_goals first | exact fun _ h => h | rfl | omega | (repeat' split <;> omega)

theorem proof_of_eval_return_wit_9 : SimpleC.EE.QCP_demos_human.eval_goal.eval_return_wit_9 := by
  left
  pre_process
  subst_vars
  simp only [store_expr]
  Exists v_2 v_3
  entailer!
  all_goals
    cases op <;> simp only [BinOpID, expr_eval] at * <;> try (exfalso; omega)
    all_goals first | exact fun _ h => h | rfl | omega | (repeat' split <;> omega)

theorem proof_of_eval_return_wit_10 : SimpleC.EE.QCP_demos_human.eval_goal.eval_return_wit_10 := by
  left
  pre_process
  subst_vars
  simp only [store_expr]
  Exists v_2 v_3
  entailer!
  all_goals
    cases op <;> simp only [BinOpID, expr_eval] at * <;> try (exfalso; omega)
    all_goals first | exact fun _ h => h | rfl | omega | (repeat' split <;> omega)

theorem proof_of_eval_return_wit_11 : SimpleC.EE.QCP_demos_human.eval_goal.eval_return_wit_11 := by
  left
  pre_process
  subst_vars
  simp only [store_expr]
  Exists v_2 v_3
  entailer!
  all_goals
    cases op <;> simp only [BinOpID, expr_eval] at * <;> try (exfalso; omega)
    all_goals first | exact fun _ h => h | rfl | omega | (repeat' split <;> omega)

theorem proof_of_eval_return_wit_12 : SimpleC.EE.QCP_demos_human.eval_goal.eval_return_wit_12 := by
  left
  pre_process
  subst_vars
  simp only [store_expr]
  Exists v_2 v_3
  entailer!
  all_goals
    cases op <;> simp only [BinOpID, expr_eval] at * <;> try (exfalso; omega)
    all_goals first | exact fun _ h => h | rfl | omega | (repeat' split <;> omega)

theorem proof_of_eval_return_wit_13 : SimpleC.EE.QCP_demos_human.eval_goal.eval_return_wit_13 := by
  left
  pre_process
  subst_vars
  simp only [store_expr]
  Exists v_2 v_3
  entailer!
  all_goals
    cases op <;> simp only [BinOpID, expr_eval] at * <;> try (exfalso; omega)
    all_goals first | exact fun _ h => h | rfl | omega | (repeat' split <;> omega)

theorem proof_of_eval_return_wit_14 : SimpleC.EE.QCP_demos_human.eval_goal.eval_return_wit_14 := by
  left
  pre_process
  subst_vars
  simp only [store_expr]
  Exists v_2 v_3
  entailer!
  all_goals
    cases op <;> simp only [BinOpID, expr_eval] at * <;> try (exfalso; omega)
    all_goals first | exact fun _ h => h | rfl | omega | (repeat' split <;> omega)

theorem proof_of_eval_return_wit_15 : SimpleC.EE.QCP_demos_human.eval_goal.eval_return_wit_15 := by
  left
  pre_process
  subst_vars
  simp only [store_expr]
  Exists v_2 v_3
  entailer!
  all_goals
    cases op <;> simp only [BinOpID, expr_eval] at * <;> try (exfalso; omega)
    all_goals first | exact fun _ h => h | rfl | omega | (repeat' split <;> omega)

theorem proof_of_eval_return_wit_16 : SimpleC.EE.QCP_demos_human.eval_goal.eval_return_wit_16 := by
  left
  pre_process
  subst_vars
  simp only [store_expr]
  Exists v_2 v_3
  entailer!
  all_goals
    cases op <;> simp only [BinOpID, expr_eval] at * <;> try (exfalso; omega)
    all_goals first | exact fun _ h => h | rfl | omega | (repeat' split <;> omega)

theorem proof_of_eval_return_wit_17 : SimpleC.EE.QCP_demos_human.eval_goal.eval_return_wit_17 := by
  left
  pre_process
  subst_vars
  simp only [store_expr]
  Exists v_2 v_3
  entailer!
  all_goals
    cases op <;> simp only [BinOpID, expr_eval] at * <;> try (exfalso; omega)
    all_goals first | exact fun _ h => h | rfl | omega | (repeat' split <;> omega)

theorem proof_of_eval_return_wit_18 : SimpleC.EE.QCP_demos_human.eval_goal.eval_return_wit_18 := by
  left
  pre_process
  subst_vars
  simp only [store_expr]
  Exists v_2 v_3
  entailer!
  all_goals
    cases op <;> simp only [BinOpID, expr_eval] at * <;> try (exfalso; omega)
    all_goals first | exact fun _ h => h | rfl | omega | (repeat' split <;> omega)

theorem proof_of_eval_return_wit_19 : SimpleC.EE.QCP_demos_human.eval_goal.eval_return_wit_19 := by
  left
  pre_process
  subst_vars
  simp only [store_expr]
  Exists v_2 v_3
  entailer!
  all_goals
    cases op <;> simp only [BinOpID, expr_eval] at * <;> try (exfalso; omega)
    all_goals first | exact fun _ h => h | rfl | omega | (repeat' split <;> omega)

theorem proof_of_eval_return_wit_20 : SimpleC.EE.QCP_demos_human.eval_goal.eval_return_wit_20 := by
  left
  pre_process
  subst_vars
  simp only [store_expr]
  Exists v_2 v_3
  entailer!
  all_goals
    cases op <;> simp only [BinOpID, expr_eval] at * <;> try (exfalso; omega)
    all_goals first | exact fun _ h => h | rfl | omega | (repeat' split <;> omega)

theorem proof_of_eval_return_wit_21 : SimpleC.EE.QCP_demos_human.eval_goal.eval_return_wit_21 := by
  left
  pre_process
  subst_vars
  simp only [store_expr]
  Exists v_2 v_3
  entailer!
  all_goals
    cases op <;> simp only [BinOpID, expr_eval] at * <;> try (exfalso; omega)
    all_goals first | exact fun _ h => h | rfl | omega | (repeat' split <;> omega)

theorem proof_of_eval_return_wit_22 : SimpleC.EE.QCP_demos_human.eval_goal.eval_return_wit_22 := by
  left
  pre_process
  subst_vars
  simp only [store_expr]
  Exists v_2 v_3
  entailer!
  all_goals
    cases op <;> simp only [BinOpID, expr_eval] at * <;> try (exfalso; omega)
    all_goals first | exact fun _ h => h | rfl | omega | (repeat' split <;> omega)

theorem proof_of_eval_return_wit_23 : SimpleC.EE.QCP_demos_human.eval_goal.eval_return_wit_23 := by
  left
  pre_process
  subst_vars
  simp only [store_expr]
  Exists v_2 v_3
  entailer!
  all_goals
    cases op <;> simp only [BinOpID, expr_eval] at * <;> try (exfalso; omega)
    all_goals first | exact fun _ h => h | rfl | omega | (repeat' split <;> omega)

theorem proof_of_eval_return_wit_24 : SimpleC.EE.QCP_demos_human.eval_goal.eval_return_wit_24 := by
  left
  pre_process
  subst_vars
  simp only [store_expr]
  Exists v_2 v_3
  entailer!
  all_goals
    cases op <;> simp only [BinOpID, expr_eval] at * <;> try (exfalso; omega)
    all_goals first | exact fun _ h => h | rfl | omega | (repeat' split <;> omega)

theorem proof_of_eval_return_wit_25 : SimpleC.EE.QCP_demos_human.eval_goal.eval_return_wit_25 := by
  left
  pre_process
  subst_vars
  simp only [store_expr]
  Exists v_2 v_3
  entailer!
  all_goals
    cases op <;> simp only [BinOpID, expr_eval] at * <;> try (exfalso; omega)
    all_goals first | exact fun _ h => h | rfl | omega | (repeat' split <;> omega)

theorem proof_of_eval_return_wit_26 : SimpleC.EE.QCP_demos_human.eval_goal.eval_return_wit_26 := by
  left
  pre_process
  subst_vars
  simp only [store_expr]
  Exists v_2 v_3
  entailer!
  all_goals
    cases op <;> simp only [BinOpID, expr_eval] at * <;> try (exfalso; omega)
    all_goals first | exact fun _ h => h | rfl | omega | (repeat' split <;> omega)

theorem proof_of_eval_return_wit_27 : SimpleC.EE.QCP_demos_human.eval_goal.eval_return_wit_27 := by
  left
  pre_process
  subst_vars
  simp only [expr_eval, store_expr]
  entailer!

theorem proof_of_eval_return_wit_28 : SimpleC.EE.QCP_demos_human.eval_goal.eval_return_wit_28 := by
  left
  pre_process
  subst_vars
  simp only [expr_eval, store_expr]
  entailer!




theorem proof_of_eval_partial_solve_wit_6_pure : SimpleC.EE.QCP_demos_human.eval_goal.eval_partial_solve_wit_6_pure := by
  left
  pre_process
  subst_vars
  cases PreH5
  entailer!

theorem proof_of_eval_partial_solve_wit_7_pure : SimpleC.EE.QCP_demos_human.eval_goal.eval_partial_solve_wit_7_pure := by
  left
  pre_process
  subst_vars
  cases PreH5
  entailer!

theorem proof_of_eval_partial_solve_wit_8_pure : SimpleC.EE.QCP_demos_human.eval_goal.eval_partial_solve_wit_8_pure := by
  left
  pre_process
  subst_vars
  cases PreH6
  entailer!

theorem proof_of_eval_partial_solve_wit_9_pure : SimpleC.EE.QCP_demos_human.eval_goal.eval_partial_solve_wit_9_pure := by
  left
  pre_process
  subst_vars
  cases PreH6
  entailer!

theorem proof_of_eval_partial_solve_wit_10_pure : SimpleC.EE.QCP_demos_human.eval_goal.eval_partial_solve_wit_10_pure := by
  pre_process
  subst_vars
  cases PreH6
  entailer!

theorem proof_of_eval_partial_solve_wit_11_pure : SimpleC.EE.QCP_demos_human.eval_goal.eval_partial_solve_wit_11_pure := by
  pre_process
  subst_vars
  cases PreH6
  entailer!

theorem proof_of_eval_partial_solve_wit_13_pure : SimpleC.EE.QCP_demos_human.eval_goal.eval_partial_solve_wit_13_pure := by
  pre_process
  subst_vars
  cases PreH5
  entailer!

theorem proof_of_eval_partial_solve_wit_14_pure : SimpleC.EE.QCP_demos_human.eval_goal.eval_partial_solve_wit_14_pure := by
  pre_process
  subst_vars
  cases PreH5
  entailer!

theorem proof_of_eval_which_implies_wit_1 : SimpleC.EE.QCP_demos_human.eval_goal.eval_which_implies_wit_1 := by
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

theorem proof_of_eval_which_implies_wit_2 : SimpleC.EE.QCP_demos_human.eval_goal.eval_which_implies_wit_2 := by
  pre_process
  subst_vars
  simp only [store_expr_aux]
  cases e0 with
  | EConst value =>
      Exists value
      entailer!
  | EVar name => Intros; entailer!
  | EUnop op arg => Intros p; entailer!
  | EBinop op left right => Intros p1 p2; entailer!

theorem proof_of_eval_which_implies_wit_3 : SimpleC.EE.QCP_demos_human.eval_goal.eval_which_implies_wit_3 := by
  pre_process
  prop_apply naive_C_Rules.IntArray.full_length
  subst_vars
  simp only [store_expr_aux]
  cases e0 with
  | EConst value => Intros; entailer!
  | EVar name =>
      cases PreH2
      Exists name
      entailer!
  | EUnop op arg => Intros p; entailer!
  | EBinop op left right => Intros p1 p2; entailer!

theorem proof_of_eval_which_implies_wit_4 : SimpleC.EE.QCP_demos_human.eval_goal.eval_which_implies_wit_4 := by
  pre_process
  subst_vars
  simp only [store_expr_aux]
  cases e0 with
  | EConst value => Intros; entailer!
  | EVar name => Intros; entailer!
  | EUnop op arg => Intros p; entailer!
  | EBinop op left right =>
      Intros p1 p2
      Exists left right op (BinOpID op) p1 p2
      entailer!

theorem proof_of_eval_which_implies_wit_5 : SimpleC.EE.QCP_demos_human.eval_goal.eval_which_implies_wit_5 := by
  pre_process
  subst_vars
  simp only [store_expr_aux]
  cases e0 with
  | EConst value => Intros; entailer!
  | EVar name => Intros; entailer!
  | EUnop op arg =>
      Intros p
      Exists op arg (UnOpID op) p
      entailer!
  | EBinop op left right => Intros p1 p2; entailer!

end SimpleC.EE.QCP_demos_human.eval_proof_manual
