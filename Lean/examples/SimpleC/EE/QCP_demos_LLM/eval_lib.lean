import SimpleC.EE.QCP_demos_LLM.eval_c_program
import SimpleC.EE.QCP_demos_human.eval_c_program
import AUXLib.ListLib
import SimpleC.SL.SeparationLogic

namespace SimpleC.EE.QCP_demos_LLM
open SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.SeparationLogic
open scoped SimpleC.SL.SAC
local instance eval_libSacContext : SacContext := ⟨naive_C_Rules⟩

inductive unop where
  | T_not | T_uminus
inductive binop where
  | T_plus | T_minus | T_mul | T_div | T_mod | T_lt | T_le
  | T_ge | T_gt | T_eq | T_ne | T_and | T_or
inductive expr where
  | EConst : Int → expr
  | EVar : Int → expr
  | EUnop : unop → expr → expr
  | EBinop : binop → expr → expr → expr
export expr (EConst EVar EUnop EBinop)

open AUXLib SimpleC.SL.IntLib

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

def UnOpID : unop → Int
  | .T_uminus => 0 | .T_not => 1
def BinOpID : binop → Int
  | .T_plus => 0 | .T_minus => 1 | .T_mul => 2 | .T_div => 3
  | .T_mod => 4 | .T_lt => 5 | .T_gt => 6 | .T_le => 7
  | .T_ge => 8 | .T_eq => 9 | .T_ne => 10 | .T_and => 11 | .T_or => 12

variable [CEnv] [SacArchContext]

noncomputable def store_expr (p : Int) : expr → Assertion
  | .EConst v => (&(p # struct "expr" ->ₛ "t") # INT |-> 0) **
      (&(((p # struct "expr" ->ₛ "d") .ₛ "CONST") .ₛ "value") # INT |-> v)
  | .EVar name => (&(p # struct "expr" ->ₛ "t") # INT |-> 1) **
      (&(((p # struct "expr" ->ₛ "d") .ₛ "VAR") .ₛ "name") # INT |-> name)
  | .EBinop op e1 e2 => EX p1 : Int, EX p2 : Int,
      (&(p # struct "expr" ->ₛ "t") # INT |-> 2) **
      (&(((p # struct "expr" ->ₛ "d") .ₛ "BINOP") .ₛ "op") # INT |-> BinOpID op) **
      (&(((p # struct "expr" ->ₛ "d") .ₛ "BINOP") .ₛ "left") # PTR |-> p1) **
      (&(((p # struct "expr" ->ₛ "d") .ₛ "BINOP") .ₛ "right") # PTR |-> p2) **
      store_expr p1 e1 ** store_expr p2 e2
  | .EUnop op e => EX p1 : Int,
      (&(p # struct "expr" ->ₛ "t") # INT |-> 3) **
      (&(((p # struct "expr" ->ₛ "d") .ₛ "UNOP") .ₛ "op") # INT |-> UnOpID op) **
      (&(((p # struct "expr" ->ₛ "d") .ₛ "UNOP") .ₛ "arg") # PTR |-> p1) ** store_expr p1 e

noncomputable def store_expr_aux (p t : Int) : expr → Assertion
  | .EConst v => “ t = 0 ” &&
      (&(((p # struct "expr" ->ₛ "d") .ₛ "CONST") .ₛ "value") # INT |-> v)
  | .EVar name => “ t = 1 ” &&
      (&(((p # struct "expr" ->ₛ "d") .ₛ "VAR") .ₛ "name") # INT |-> name)
  | .EBinop op e1 e2 => EX p1 : Int, EX p2 : Int,
      “ t = 2 ” &&
      (&(((p # struct "expr" ->ₛ "d") .ₛ "BINOP") .ₛ "op") # INT |-> BinOpID op) **
      (&(((p # struct "expr" ->ₛ "d") .ₛ "BINOP") .ₛ "left") # PTR |-> p1) **
      (&(((p # struct "expr" ->ₛ "d") .ₛ "BINOP") .ₛ "right") # PTR |-> p2) **
      store_expr p1 e1 ** store_expr p2 e2
  | .EUnop op e => EX p1 : Int,
      “ t = 3 ” &&
      (&(((p # struct "expr" ->ₛ "d") .ₛ "UNOP") .ₛ "op") # INT |-> UnOpID op) **
      (&(((p # struct "expr" ->ₛ "d") .ₛ "UNOP") .ₛ "arg") # PTR |-> p1) ** store_expr p1 e
end SimpleC.EE.QCP_demos_LLM
