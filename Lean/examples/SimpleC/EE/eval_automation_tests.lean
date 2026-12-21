import SimpleC.EE.eval_strategy_proof
import SimpleC.EE.eval_proof_manual

set_option maxHeartbeats 2000000
set_option maxRecDepth 8000
set_option linter.unusedVariables false

namespace SimpleC.EE.eval_automation_tests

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

local instance eval_automation_testsSacContext : SacContext := ⟨naive_C_Rules⟩

variable [SimpleC.SL.CNotation.CEnv]

-- Every source ID branch is selected, while the tactic still fails when the
-- source Ltac pattern `?id = BinOpID ?op`/`UnOpID` is absent.
example (op : binop) (h : 0 = BinOpID op) : op = T_plus := by
  get_bin_op_from_id op

example (op : binop) (h : 1 = BinOpID op) : op = T_minus := by
  get_bin_op_from_id op

example (op : binop) (h : 2 = BinOpID op) : op = T_mul := by
  get_bin_op_from_id op

example (op : binop) (h : 3 = BinOpID op) : op = T_div := by
  get_bin_op_from_id op

example (op : binop) (h : 4 = BinOpID op) : op = T_mod := by
  get_bin_op_from_id op

example (op : binop) (h : 5 = BinOpID op) : op = T_lt := by
  get_bin_op_from_id op

example (op : binop) (h : 6 = BinOpID op) : op = T_gt := by
  get_bin_op_from_id op

example (op : binop) (h : 7 = BinOpID op) : op = T_le := by
  get_bin_op_from_id op

example (op : binop) (h : 8 = BinOpID op) : op = T_ge := by
  get_bin_op_from_id op

example (op : binop) (h : 9 = BinOpID op) : op = T_eq := by
  get_bin_op_from_id op

example (op : binop) (h : 10 = BinOpID op) : op = T_ne := by
  get_bin_op_from_id op

example (op : binop) (h : 11 = BinOpID op) : op = T_and := by
  get_bin_op_from_id op

example (op : binop) (h : 12 = BinOpID op) : op = T_or := by
  get_bin_op_from_id op

example (op : unop) (h : 0 = UnOpID op) : op = T_uminus := by
  get_un_op_from_id op

example (op : unop) (h : 1 = UnOpID op) : op = T_not := by
  get_un_op_from_id op

-- One invocation processes every active goal, as Coq's semicolon-driven uses
-- do after a constructor or case split.
example :
    (forall op : binop, 0 = BinOpID op -> op = T_plus) /\
      (forall op : binop, 1 = BinOpID op -> op = T_minus) := by
  constructor <;> intro op h
  get_bin_op_from_id op

example :
    (forall op : unop, 0 = UnOpID op -> op = T_uminus) /\
      (forall op : unop, 1 = UnOpID op -> op = T_not) := by
  constructor <;> intro op h
  get_un_op_from_id op

example (op : binop) : True := by
  fail_if_success get_bin_op_from_id op
  trivial

example (op : unop) (h : UnOpID op = 0) : True := by
  fail_if_success get_un_op_from_id op
  trivial

example (op : binop) (h : BinOpID op = 0) : True := by
  fail_if_success get_bin_op_from_id op
  trivial

-- Coq ignores the syntactic tactic argument and destructs the operator found
-- in the newest matching hypothesis.
example (matched ignored : binop) (h : 0 = BinOpID matched) :
    matched = T_plus := by
  get_bin_op_from_id ignored

example (matched ignored : unop) (h : 0 = UnOpID matched) :
    matched = T_uminus := by
  get_un_op_from_id ignored

example (older newer ignored : binop)
    (hOlder : 1 = BinOpID older) (hNewer : 0 = BinOpID newer) :
    newer = T_plus := by
  get_bin_op_from_id ignored

example (older newer ignored : unop)
    (hOlder : 1 = UnOpID older) (hNewer : 0 = UnOpID newer) :
    newer = T_uminus := by
  get_un_op_from_id ignored

-- Coq's metavariable pattern also accepts non-variable operator expressions.
example (choose : Bool) (left right ignored : binop)
    (h : 0 = BinOpID (if choose then left else right)) :
    (if choose then left else right) = T_plus := by
  get_bin_op_from_id ignored

example (choose : Bool) (left right ignored : unop)
    (h : 0 = UnOpID (if choose then left else right)) :
    (if choose then left else right) = T_uminus := by
  get_un_op_from_id ignored

-- The source tactic is used in goals where the operator also indexes a large
-- dependent safety proposition. This guards against recursor residue.
example (op : binop) (left right : expr) (values : List Int)
    (h : 11 = BinOpID op) (safe : safe_eval (EBinop op left right) values) :
    op = T_and := by
  get_bin_op_from_id op

example (address value : Int) (P : Int -> Assertion) :
    store_4byte SacContext.rules address value ** (EX p : Int, P p) |--
      EX p : Int, store_4byte SacContext.rules address value ** P p := by
  Intros p
  Exists p
  entailer!

-- Coq `Z.quot` truncates toward zero and `Z.rem` follows the dividend sign.
#guard expr_eval (EBinop T_div (EConst (-7)) (EConst 3)) [] = -2
#guard expr_eval (EBinop T_mod (EConst (-7)) (EConst 3)) [] = -1
#guard expr_eval (EBinop T_div (EConst 7) (EConst (-3))) [] = -2
#guard expr_eval (EBinop T_mod (EConst 7) (EConst (-3))) [] = 1
#guard expr_eval (EBinop T_div (EConst (-7)) (EConst (-3))) [] = 2
#guard expr_eval (EBinop T_mod (EConst (-7)) (EConst (-3))) [] = -1
#guard expr_eval (EBinop T_div (EConst 7) (EConst 0)) [] = 0
#guard expr_eval (EBinop T_mod (EConst 7) (EConst 0)) [] = 7
#guard expr_eval (EBinop T_div (EConst (-7)) (EConst 0)) [] = 0
#guard expr_eval (EBinop T_mod (EConst (-7)) (EConst 0)) [] = -7

#guard expr_eval (EUnop T_not (EConst 0)) [] = 1
#guard expr_eval (EUnop T_not (EConst 9)) [] = 0
#guard expr_eval (EBinop T_lt (EConst 2) (EConst 3)) [] = 1
#guard expr_eval (EBinop T_le (EConst 3) (EConst 3)) [] = 1
#guard expr_eval (EBinop T_ge (EConst 2) (EConst 3)) [] = 0
#guard expr_eval (EBinop T_gt (EConst 4) (EConst 3)) [] = 1
#guard expr_eval (EBinop T_eq (EConst 4) (EConst 4)) [] = 1
#guard expr_eval (EBinop T_ne (EConst 4) (EConst 4)) [] = 0
#guard expr_eval (EBinop T_and (EConst 4) (EConst (-1))) [] = 1
#guard expr_eval (EBinop T_and (EConst 4) (EConst 0)) [] = 0
#guard expr_eval (EBinop T_or (EConst 0) (EConst (-1))) [] = 1
#guard expr_eval (EBinop T_or (EConst 0) (EConst 0)) [] = 0

example : un_safe_cond T_not 0 := by
  trivial

example : ¬ un_safe_cond T_uminus INT_MIN := by
  simp [un_safe_cond]

example : bin_safe_cond T_div 7 2 := by
  simp [bin_safe_cond]

example : ¬ bin_safe_cond T_div 7 0 := by
  simp [bin_safe_cond]

example : ¬ bin_safe_cond T_div INT_MIN (-1) := by
  simp [bin_safe_cond]

-- These are source-shaped integration regressions for the shared tactic
-- pipeline, independent of the production theorem declarations.
example : eval_return_wit_26 := by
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

example : eval_entail_wit_2 := by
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

example : eval_entail_wit_3 := by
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

example : eval_entail_wit_4 := by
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

example : eval_entail_wit_5 := by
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

#check eval_strategy0_correctness
#check eval_strategy1_correctness
#check eval_Strategy_Correctness

end SimpleC.EE.eval_automation_tests
