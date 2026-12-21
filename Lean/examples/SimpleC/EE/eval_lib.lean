import AUXLib.ListLib
import SimpleC.SL.SeparationLogic
import Lean.Elab.Tactic

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

namespace SimpleC.EE

open Lean Elab Tactic
open AUXLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open scoped SimpleC.SL.SAC

local instance evalLibSacContext : SacContext := ⟨naive_C_Rules⟩

inductive unop : Type where
  | T_not
  | T_uminus

export unop (T_not T_uminus)

inductive binop : Type where
  | T_plus
  | T_minus
  | T_mul
  | T_div
  | T_mod
  | T_lt
  | T_le
  | T_ge
  | T_gt
  | T_eq
  | T_ne
  | T_and
  | T_or

export binop
  (T_plus T_minus T_mul T_div T_mod T_lt T_le T_ge T_gt T_eq T_ne T_and T_or)

inductive expr : Type where
  | EConst (value : Int)
  | EVar (name : Int)
  | EUnop (op : unop) (arg : expr)
  | EBinop (op : binop) (left right : expr)

export expr (EConst EVar EUnop EBinop)

def expr_eval : expr -> List Int -> Int
  | .EConst value, _ => value
  | .EVar name, values => Znth name values 0
  | .EUnop op arg, values =>
      let value := expr_eval arg values
      match op with
      | .T_not => if value = 0 then 1 else 0
      | .T_uminus => -value
  | .EBinop op left right, values =>
      let leftValue := expr_eval left values
      let rightValue := expr_eval right values
      match op with
      | .T_plus => leftValue + rightValue
      | .T_minus => leftValue - rightValue
      | .T_mul => leftValue * rightValue
      | .T_div => Z.quot leftValue rightValue
      | .T_mod => Z.rem leftValue rightValue
      | .T_lt => if leftValue < rightValue then 1 else 0
      | .T_le => if leftValue <= rightValue then 1 else 0
      | .T_ge => if leftValue >= rightValue then 1 else 0
      | .T_gt => if leftValue > rightValue then 1 else 0
      | .T_eq => if leftValue = rightValue then 1 else 0
      | .T_ne => if leftValue = rightValue then 0 else 1
      | .T_and =>
          if leftValue = 0 then 0 else if rightValue = 0 then 0 else 1
      | .T_or =>
          if leftValue = 0 then (if rightValue = 0 then 0 else 1) else 1

def un_safe_cond (op : unop) (value : Int) : Prop :=
  match op with
  | .T_not => True
  | .T_uminus => value ≠ INT_MIN

def bin_safe_cond (op : binop) (leftValue rightValue : Int) : Prop :=
  match op with
  | .T_plus => INT_MIN <= leftValue + rightValue /\ leftValue + rightValue <= INT_MAX
  | .T_minus => INT_MIN <= leftValue - rightValue /\ leftValue - rightValue <= INT_MAX
  | .T_mul => INT_MIN <= leftValue * rightValue /\ leftValue * rightValue <= INT_MAX
  | .T_div => rightValue ≠ 0 /\ (leftValue ≠ INT_MIN \/ rightValue ≠ -1)
  | .T_mod => rightValue ≠ 0 /\ (leftValue ≠ INT_MIN \/ rightValue ≠ -1)
  | .T_lt | .T_le | .T_ge | .T_gt | .T_eq | .T_ne | .T_and | .T_or => True

inductive safe_eval : expr -> List Int -> Prop where
  | safe_eval_const (i : Int) (values : List Int)
      (safe : INT_MIN <= i /\ i <= INT_MAX) :
      safe_eval (.EConst i) values
  | safe_eval_var (name : Int) (values : List Int)
      (inRange : 0 <= name /\ name < Int.ofNat values.length)
      (safe : INT_MIN <= Znth name values 0 /\ Znth name values 0 <= INT_MAX) :
      safe_eval (.EVar name) values
  | safe_eval_un (op : unop) (arg : expr) (values : List Int)
      (argSafe : safe_eval arg values)
      (operationSafe : un_safe_cond op (expr_eval arg values)) :
      safe_eval (.EUnop op arg) values
  | safe_eval_bin (op : binop) (left right : expr) (values : List Int)
      (leftSafe : safe_eval left values)
      (rightSafe : safe_eval right values)
      (operationSafe : bin_safe_cond op (expr_eval left values) (expr_eval right values)) :
      safe_eval (.EBinop op left right) values

theorem safe_eval_un_cond (op : unop) (e : expr) (vs : List Int)
    (h : safe_eval (.EUnop op e) vs) : un_safe_cond op (expr_eval e vs) := by
  cases h <;> assumption

theorem safe_eval_bin_left (op : binop) (e1 e2 : expr) (vs : List Int)
    (h : safe_eval (.EBinop op e1 e2) vs) : safe_eval e1 vs := by
  cases h <;> assumption

theorem safe_eval_bin_right (op : binop) (e1 e2 : expr) (vs : List Int)
    (h : safe_eval (.EBinop op e1 e2) vs) : safe_eval e2 vs := by
  cases h <;> assumption

theorem safe_eval_un_arg (op : unop) (e : expr) (vs : List Int)
    (h : safe_eval (.EUnop op e) vs) : safe_eval e vs := by
  cases h <;> assumption

def UnOpID : unop -> Int
  | .T_uminus => 0
  | .T_not => 1

def BinOpID : binop -> Int
  | .T_plus => 0
  | .T_minus => 1
  | .T_mul => 2
  | .T_div => 3
  | .T_mod => 4
  | .T_lt => 5
  | .T_gt => 6
  | .T_le => 7
  | .T_ge => 8
  | .T_eq => 9
  | .T_ne => 10
  | .T_and => 11
  | .T_or => 12

private theorem unOpId_cases {id : Int} {op : unop}
    (h : id = UnOpID op) :
    (id = 1 /\ op = T_not) \/ (id = 0 /\ op = T_uminus) := by
  cases op <;> simp_all [UnOpID]

private theorem binOpId_cases {id : Int} {op : binop}
    (h : id = BinOpID op) :
    (id = 0 /\ op = T_plus) \/
    (id = 1 /\ op = T_minus) \/
    (id = 2 /\ op = T_mul) \/
    (id = 3 /\ op = T_div) \/
    (id = 4 /\ op = T_mod) \/
    (id = 5 /\ op = T_lt) \/
    (id = 7 /\ op = T_le) \/
    (id = 8 /\ op = T_ge) \/
    (id = 6 /\ op = T_gt) \/
    (id = 9 /\ op = T_eq) \/
    (id = 10 /\ op = T_ne) \/
    (id = 11 /\ op = T_and) \/
    (id = 12 /\ op = T_or) := by
  cases op <;> simp_all [BinOpID]

variable [CEnv] [SacArchContext]

noncomputable def store_expr (p : addr) : expr -> Assertion
  | .EConst value =>
      ((&((p # struct "expr") ->ₛ "t")) # INT |-> (0)) **
      ((&((((p # struct "expr") ->ₛ "d") .ₛ "CONST") .ₛ "value")) # INT |-> (value))
  | .EVar name =>
      ((&((p # struct "expr") ->ₛ "t")) # INT |-> (1)) **
      ((&((((p # struct "expr") ->ₛ "d") .ₛ "VAR") .ₛ "name")) # INT |-> (name))
  | .EBinop op left right =>
      EX leftPtr : addr, EX rightPtr : addr,
        ((&((p # struct "expr") ->ₛ "t")) # INT |-> (2)) **
        ((&((((p # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # INT |-> ((BinOpID op))) **
        ((&((((p # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # PTR |-> (leftPtr)) **
        ((&((((p # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # PTR |-> (rightPtr)) **
        store_expr leftPtr left ** store_expr rightPtr right
  | .EUnop op arg =>
      EX argPtr : addr,
        ((&((p # struct "expr") ->ₛ "t")) # INT |-> (3)) **
        ((&((((p # struct "expr") ->ₛ "d") .ₛ "UNOP") .ₛ "op")) # INT |-> ((UnOpID op))) **
        ((&((((p # struct "expr") ->ₛ "d") .ₛ "UNOP") .ₛ "arg")) # PTR |-> (argPtr)) **
        store_expr argPtr arg

theorem store_expr_binop_intro (p : addr) (op : binop) (left right : expr) (leftPtr rightPtr : addr) :
    ((&((p # struct "expr") ->ₛ "t")) # INT |-> (2)) **
        ((&((((p # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # INT |-> ((BinOpID op))) **
        ((&((((p # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # PTR |-> (leftPtr)) **
        ((&((((p # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # PTR |-> (rightPtr)) **
        store_expr leftPtr left ** store_expr rightPtr right |-- store_expr p (.EBinop op left right) := by
  exact fun _ hs => ⟨leftPtr, rightPtr, hs⟩

noncomputable def store_expr_aux (p : addr) (tag : Int) : expr -> Assertion
  | .EConst value =>
      “ tag = 0 ” && ((&((((p # struct "expr") ->ₛ "d") .ₛ "CONST") .ₛ "value")) # INT |-> (value))
  | .EVar name =>
      “ tag = 1 ” && ((&((((p # struct "expr") ->ₛ "d") .ₛ "VAR") .ₛ "name")) # INT |-> (name))
  | .EBinop op left right =>
      EX leftPtr : addr, EX rightPtr : addr,
        “ tag = 2 ” &&
        ((&((((p # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # INT |-> ((BinOpID op))) **
        ((&((((p # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # PTR |-> (leftPtr)) **
        ((&((((p # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # PTR |-> (rightPtr)) **
        store_expr leftPtr left ** store_expr rightPtr right
  | .EUnop op arg =>
      EX argPtr : addr,
        “ tag = 3 ” &&
        ((&((((p # struct "expr") ->ₛ "d") .ₛ "UNOP") .ₛ "op")) # INT |-> ((UnOpID op))) **
        ((&((((p # struct "expr") ->ₛ "d") .ₛ "UNOP") .ₛ "arg")) # PTR |-> (argPtr)) **
        store_expr argPtr arg

syntax "get_bin_op_from_id " ident : tactic
syntax "get_un_op_from_id " ident : tactic

private def simplifyOperatorIdBranches (idName : Name) : TacticM Unit := do
  let branches <- getGoals
  let mut remaining : List MVarId := []
  for branch in branches do
    setGoals [branch]
    withMainContext do
      let found : Option (LocalDecl × Expr) ←
        (← getLCtx).findDeclRevM? fun localDecl => do
          if localDecl.isImplementationDetail then
            return none
          let type := (← instantiateMVars localDecl.type).consumeMData
          let arguments := type.getAppArgs
          if type.getAppFn.isConstOf ``Eq then
            if arguments.size == 3 then
              if arguments[2]!.getAppFn.isConstOf idName then
                let operatorArgs := arguments[2]!.getAppArgs
                if operatorArgs.size == 1 then
                  return some (localDecl, operatorArgs[0]!)
          return none
      let some (localDecl, operatorExpr) := found
        | throwError "no operator-ID hypothesis found"
      let hypothesis := mkIdent localDecl.userName
      if idName == ``BinOpID then
        evalTactic (← `(tactic|
          rcases binOpId_cases $hypothesis with
            ⟨idEq, opEq⟩ | ⟨idEq, opEq⟩ | ⟨idEq, opEq⟩ |
            ⟨idEq, opEq⟩ | ⟨idEq, opEq⟩ | ⟨idEq, opEq⟩ |
            ⟨idEq, opEq⟩ | ⟨idEq, opEq⟩ | ⟨idEq, opEq⟩ |
            ⟨idEq, opEq⟩ | ⟨idEq, opEq⟩ | ⟨idEq, opEq⟩ |
            ⟨idEq, opEq⟩))
      else
        evalTactic (← `(tactic|
          rcases unOpId_cases $hypothesis with
            ⟨idEq, opEq⟩ | ⟨idEq, opEq⟩))
      match operatorExpr with
      | .fvar _ =>
          let operatorDecl ← Lean.Meta.getFVarLocalDecl operatorExpr
          let operator := mkIdent operatorDecl.userName
          evalTactic (← `(tactic| all_goals subst $operator))
      | _ =>
          evalTactic (← `(tactic| all_goals simp_all only [opEq]))
      unless (← getGoals).isEmpty do
        evalTactic (← `(tactic| all_goals try omega))
      unless (← getGoals).isEmpty do
        evalTactic (← `(tactic| all_goals try rfl))
    remaining := remaining ++ (← getGoals)
  setGoals remaining

elab_rules : tactic
  | `(tactic|get_bin_op_from_id $_op:ident) => do
      simplifyOperatorIdBranches ``BinOpID
  | `(tactic|get_un_op_from_id $_op:ident) => do
      simplifyOperatorIdBranches ``UnOpID

end SimpleC.EE
