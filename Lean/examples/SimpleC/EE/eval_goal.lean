import SimpleC.Verification.VCPrelude
import SimpleC.EE.eval_lib
import SimpleC.EE.eval_strategy_goal

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
set_option linter.unusedVariables false

namespace SimpleC.EE.eval_goal

open AUXLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open scoped SimpleC.SL.SAC

local instance eval_goalSacContext : SacContext := ⟨naive_C_Rules⟩

variable [SimpleC.SL.CNotation.CEnv]

noncomputable def eval_safety_wit_13 : Prop :=
(
forall (l: List Int) (e0: expr) (e_pre: Int) (var_value_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (retval_2: Int) (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v ≠ 12)) (PreH4 : (v ≠ 11)) (PreH5 : (safe_eval e0 l )) (PreH6 : (e_t = 2)) (PreH7 : (e0 = (EBinop (op) (e1) (e2)))) (PreH8 : (v = (BinOpID (op)))) (PreH9 : (0 = v)),
  (store_expr v_3 e2 )
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
  **  ((( &( "right_val" ) )) # INT  |-> retval_2)
  **  (store_expr v_2 e1 )
  **  ((( &( "left_val" ) )) # INT  |-> retval)
  **  ((( &( "e" ) )) # PTR  |-> e_pre)
  **  ((( &( "var_value" ) )) # PTR  |-> var_value_pre)
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
|--
  “ ((retval + retval_2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (retval + retval_2 )) ”
) ∨
(
forall (l: List Int) (e0: expr) (e_pre: Int) (var_value_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (retval_2: Int) (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v ≠ 12)) (PreH4 : (v ≠ 11)) (PreH5 : (safe_eval e0 l )) (PreH6 : (e_t = 2)) (PreH7 : (e0 = (EBinop (op) (e1) (e2)))) (PreH8 : (v = (BinOpID (op)))) (PreH9 : (0 = v)),
  (store_expr v_3 e2 )
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
  **  ((( &( "right_val" ) )) # INT  |-> retval_2)
  **  (store_expr v_2 e1 )
  **  ((( &( "left_val" ) )) # INT  |-> retval)
  **  ((( &( "e" ) )) # PTR  |-> e_pre)
  **  ((( &( "var_value" ) )) # PTR  |-> var_value_pre)
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
|--
  “ ((retval + retval_2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (retval + retval_2 )) ”
)

noncomputable def eval_safety_wit_15 : Prop :=
(
forall (l: List Int) (e0: expr) (e_pre: Int) (var_value_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (retval_2: Int) (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v ≠ 12)) (PreH4 : (v ≠ 11)) (PreH5 : (safe_eval e0 l )) (PreH6 : (e_t = 2)) (PreH7 : (e0 = (EBinop (op) (e1) (e2)))) (PreH8 : (v = (BinOpID (op)))) (PreH9 : (0 ≠ v)) (PreH10 : (1 = v)),
  (store_expr v_3 e2 )
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
  **  ((( &( "right_val" ) )) # INT  |-> retval_2)
  **  (store_expr v_2 e1 )
  **  ((( &( "left_val" ) )) # INT  |-> retval)
  **  ((( &( "e" ) )) # PTR  |-> e_pre)
  **  ((( &( "var_value" ) )) # PTR  |-> var_value_pre)
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
|--
  “ ((retval - retval_2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (retval - retval_2 )) ”
) ∨
(
forall (l: List Int) (e0: expr) (e_pre: Int) (var_value_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (retval_2: Int) (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v ≠ 12)) (PreH4 : (v ≠ 11)) (PreH5 : (safe_eval e0 l )) (PreH6 : (e_t = 2)) (PreH7 : (e0 = (EBinop (op) (e1) (e2)))) (PreH8 : (v = (BinOpID (op)))) (PreH9 : (0 ≠ v)) (PreH10 : (1 = v)),
  (store_expr v_3 e2 )
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
  **  ((( &( "right_val" ) )) # INT  |-> retval_2)
  **  (store_expr v_2 e1 )
  **  ((( &( "left_val" ) )) # INT  |-> retval)
  **  ((( &( "e" ) )) # PTR  |-> e_pre)
  **  ((( &( "var_value" ) )) # PTR  |-> var_value_pre)
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
|--
  “ ((retval - retval_2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (retval - retval_2 )) ”
)

noncomputable def eval_safety_wit_17 : Prop :=
(
forall (l: List Int) (e0: expr) (e_pre: Int) (var_value_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (retval_2: Int) (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v ≠ 12)) (PreH4 : (v ≠ 11)) (PreH5 : (safe_eval e0 l )) (PreH6 : (e_t = 2)) (PreH7 : (e0 = (EBinop (op) (e1) (e2)))) (PreH8 : (v = (BinOpID (op)))) (PreH9 : (0 ≠ v)) (PreH10 : (1 ≠ v)) (PreH11 : (2 = v)),
  (store_expr v_3 e2 )
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
  **  ((( &( "right_val" ) )) # INT  |-> retval_2)
  **  (store_expr v_2 e1 )
  **  ((( &( "left_val" ) )) # INT  |-> retval)
  **  ((( &( "e" ) )) # PTR  |-> e_pre)
  **  ((( &( "var_value" ) )) # PTR  |-> var_value_pre)
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
|--
  “ ((retval * retval_2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (retval * retval_2 )) ”
) ∨
(
forall (l: List Int) (e0: expr) (e_pre: Int) (var_value_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (retval_2: Int) (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v ≠ 12)) (PreH4 : (v ≠ 11)) (PreH5 : (safe_eval e0 l )) (PreH6 : (e_t = 2)) (PreH7 : (e0 = (EBinop (op) (e1) (e2)))) (PreH8 : (v = (BinOpID (op)))) (PreH9 : (0 ≠ v)) (PreH10 : (1 ≠ v)) (PreH11 : (2 = v)),
  (store_expr v_3 e2 )
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
  **  ((( &( "right_val" ) )) # INT  |-> retval_2)
  **  (store_expr v_2 e1 )
  **  ((( &( "left_val" ) )) # INT  |-> retval)
  **  ((( &( "e" ) )) # PTR  |-> e_pre)
  **  ((( &( "var_value" ) )) # PTR  |-> var_value_pre)
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
|--
  “ ((retval * retval_2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (retval * retval_2 )) ”
)

noncomputable def eval_safety_wit_19 : Prop :=
(
forall (l: List Int) (e0: expr) (e_pre: Int) (var_value_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (retval_2: Int) (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v ≠ 12)) (PreH4 : (v ≠ 11)) (PreH5 : (safe_eval e0 l )) (PreH6 : (e_t = 2)) (PreH7 : (e0 = (EBinop (op) (e1) (e2)))) (PreH8 : (v = (BinOpID (op)))) (PreH9 : (0 ≠ v)) (PreH10 : (1 ≠ v)) (PreH11 : (2 ≠ v)) (PreH12 : (3 = v)),
  (store_expr v_3 e2 )
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
  **  ((( &( "right_val" ) )) # INT  |-> retval_2)
  **  (store_expr v_2 e1 )
  **  ((( &( "left_val" ) )) # INT  |-> retval)
  **  ((( &( "e" ) )) # PTR  |-> e_pre)
  **  ((( &( "var_value" ) )) # PTR  |-> var_value_pre)
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
|--
  “ ((retval ≠ (INT_MIN)) ∨ (retval_2 ≠ (-1))) ”
  &&  “ (retval_2 ≠ 0) ”
) ∨
(
forall (l: List Int) (e0: expr) (e_pre: Int) (var_value_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (retval_2: Int) (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v ≠ 12)) (PreH4 : (v ≠ 11)) (PreH5 : (safe_eval e0 l )) (PreH6 : (e_t = 2)) (PreH7 : (e0 = (EBinop (op) (e1) (e2)))) (PreH8 : (v = (BinOpID (op)))) (PreH9 : (0 ≠ v)) (PreH10 : (1 ≠ v)) (PreH11 : (2 ≠ v)) (PreH12 : (3 = v)),
  (store_expr v_3 e2 )
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
  **  ((( &( "right_val" ) )) # INT  |-> retval_2)
  **  (store_expr v_2 e1 )
  **  ((( &( "left_val" ) )) # INT  |-> retval)
  **  ((( &( "e" ) )) # PTR  |-> e_pre)
  **  ((( &( "var_value" ) )) # PTR  |-> var_value_pre)
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
|--
  “ ((retval ≠ (INT_MIN)) ∨ (retval_2 ≠ (-1))) ”
  &&  “ (retval_2 ≠ 0) ”
)

noncomputable def eval_safety_wit_21 : Prop :=
(
forall (l: List Int) (e0: expr) (e_pre: Int) (var_value_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (retval_2: Int) (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v ≠ 12)) (PreH4 : (v ≠ 11)) (PreH5 : (safe_eval e0 l )) (PreH6 : (e_t = 2)) (PreH7 : (e0 = (EBinop (op) (e1) (e2)))) (PreH8 : (v = (BinOpID (op)))) (PreH9 : (0 ≠ v)) (PreH10 : (1 ≠ v)) (PreH11 : (2 ≠ v)) (PreH12 : (3 ≠ v)) (PreH13 : (4 = v)),
  (store_expr v_3 e2 )
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
  **  ((( &( "right_val" ) )) # INT  |-> retval_2)
  **  (store_expr v_2 e1 )
  **  ((( &( "left_val" ) )) # INT  |-> retval)
  **  ((( &( "e" ) )) # PTR  |-> e_pre)
  **  ((( &( "var_value" ) )) # PTR  |-> var_value_pre)
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
|--
  “ ((retval ≠ (INT_MIN)) ∨ (retval_2 ≠ (-1))) ”
  &&  “ (retval_2 ≠ 0) ”
) ∨
(
forall (l: List Int) (e0: expr) (e_pre: Int) (var_value_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (retval_2: Int) (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v ≠ 12)) (PreH4 : (v ≠ 11)) (PreH5 : (safe_eval e0 l )) (PreH6 : (e_t = 2)) (PreH7 : (e0 = (EBinop (op) (e1) (e2)))) (PreH8 : (v = (BinOpID (op)))) (PreH9 : (0 ≠ v)) (PreH10 : (1 ≠ v)) (PreH11 : (2 ≠ v)) (PreH12 : (3 ≠ v)) (PreH13 : (4 = v)),
  (store_expr v_3 e2 )
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
  **  ((( &( "right_val" ) )) # INT  |-> retval_2)
  **  (store_expr v_2 e1 )
  **  ((( &( "left_val" ) )) # INT  |-> retval)
  **  ((( &( "e" ) )) # PTR  |-> e_pre)
  **  ((( &( "var_value" ) )) # PTR  |-> var_value_pre)
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
|--
  “ ((retval ≠ (INT_MIN)) ∨ (retval_2 ≠ (-1))) ”
  &&  “ (retval_2 ≠ 0) ”
)

noncomputable def eval_safety_wit_28 : Prop :=
(
forall (l: List Int) (e0: expr) (e_pre: Int) (var_value_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (retval_2: Int) (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v ≠ 12)) (PreH4 : (v ≠ 11)) (PreH5 : (safe_eval e0 l )) (PreH6 : (e_t = 2)) (PreH7 : (e0 = (EBinop (op) (e1) (e2)))) (PreH8 : (v = (BinOpID (op)))) (PreH9 : (0 ≠ v)) (PreH10 : (1 ≠ v)) (PreH11 : (2 ≠ v)) (PreH12 : (3 ≠ v)) (PreH13 : (4 ≠ v)) (PreH14 : (5 ≠ v)) (PreH15 : (6 ≠ v)) (PreH16 : (7 ≠ v)) (PreH17 : (8 ≠ v)) (PreH18 : (9 ≠ v)) (PreH19 : (10 ≠ v)),
  (store_expr v_3 e2 )
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
  **  ((( &( "right_val" ) )) # INT  |-> retval_2)
  **  (store_expr v_2 e1 )
  **  ((( &( "left_val" ) )) # INT  |-> retval)
  **  ((( &( "e" ) )) # PTR  |-> e_pre)
  **  ((( &( "var_value" ) )) # PTR  |-> var_value_pre)
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
|--
  “ False ”
) ∨
(
forall (l: List Int) (e0: expr) (e_pre: Int) (var_value_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (retval_2: Int) (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v ≠ 12)) (PreH4 : (v ≠ 11)) (PreH5 : (safe_eval e0 l )) (PreH6 : (e_t = 2)) (PreH7 : (e0 = (EBinop (op) (e1) (e2)))) (PreH8 : (v = (BinOpID (op)))) (PreH9 : (0 ≠ v)) (PreH10 : (1 ≠ v)) (PreH11 : (2 ≠ v)) (PreH12 : (3 ≠ v)) (PreH13 : (4 ≠ v)) (PreH14 : (5 ≠ v)) (PreH15 : (6 ≠ v)) (PreH16 : (7 ≠ v)) (PreH17 : (8 ≠ v)) (PreH18 : (9 ≠ v)) (PreH19 : (10 ≠ v)),
  (store_expr v_3 e2 )
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
  **  ((( &( "right_val" ) )) # INT  |-> retval_2)
  **  (store_expr v_2 e1 )
  **  ((( &( "left_val" ) )) # INT  |-> retval)
  **  ((( &( "e" ) )) # PTR  |-> e_pre)
  **  ((( &( "var_value" ) )) # PTR  |-> var_value_pre)
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
|--
  “ False ”
)

noncomputable def eval_safety_wit_31 : Prop :=
(
forall (l: List Int) (e0: expr) (e_pre: Int) (var_value_pre: Int) (op: unop) (e1: expr) (e_t: Int) (v: Int) (v_2: Int) (retval: Int) (PreH1 : (retval = (expr_eval (e1) (l)))) (PreH2 : (v ≠ 1)) (PreH3 : (safe_eval e0 l )) (PreH4 : (e_t = 3)) (PreH5 : (e0 = (EUnop (op) (e1)))) (PreH6 : (v = (UnOpID (op)))),
  (store_expr v_2 e1 )
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
  **  ((( &( "e" ) )) # PTR  |-> e_pre)
  **  ((( &( "var_value" ) )) # PTR  |-> var_value_pre)
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "UNOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "UNOP") .ₛ "arg"))) # PTR  |-> v_2)
|--
  “ (retval ≠ (INT_MIN)) ”
) ∨
(
forall (l: List Int) (e0: expr) (e_pre: Int) (var_value_pre: Int) (op: unop) (e1: expr) (e_t: Int) (v: Int) (v_2: Int) (retval: Int) (PreH1 : (retval = (expr_eval (e1) (l)))) (PreH2 : (v ≠ 1)) (PreH3 : (safe_eval e0 l )) (PreH4 : (e_t = 3)) (PreH5 : (e0 = (EUnop (op) (e1)))) (PreH6 : (v = (UnOpID (op)))),
  (store_expr v_2 e1 )
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
  **  ((( &( "e" ) )) # PTR  |-> e_pre)
  **  ((( &( "var_value" ) )) # PTR  |-> var_value_pre)
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "UNOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "UNOP") .ₛ "arg"))) # PTR  |-> v_2)
|--
  “ (retval ≠ (INT_MIN)) ”
)

noncomputable def eval_safety_wit_32 : Prop :=
(
forall (l: List Int) (e0: expr) (e_pre: Int) (var_value_pre: Int) (e_t: Int) (PreH1 : (safe_eval e0 l )) (PreH2 : (0 ≠ e_t)) (PreH3 : (1 ≠ e_t)) (PreH4 : (2 ≠ e_t)) (PreH5 : (3 ≠ e_t)),
  ((( &( "e" ) )) # PTR  |-> e_pre)
  **  ((( &( "var_value" ) )) # PTR  |-> var_value_pre)
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  (store_expr_aux e_pre e_t e0 )
|--
  “ False ”
) ∨
(
forall (l: List Int) (e0: expr) (e_pre: Int) (var_value_pre: Int) (e_t: Int) (PreH1 : (safe_eval e0 l )) (PreH2 : (0 ≠ e_t)) (PreH3 : (1 ≠ e_t)) (PreH4 : (2 ≠ e_t)) (PreH5 : (3 ≠ e_t)),
  ((( &( "e" ) )) # PTR  |-> e_pre)
  **  ((( &( "var_value" ) )) # PTR  |-> var_value_pre)
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  (store_expr_aux e_pre e_t e0 )
|--
  “ False ”
)

noncomputable def eval_entail_wit_1 : Prop :=
(
forall (l: List Int) (e0: expr) (e_pre: Int) (var_value_pre: Int) (PreH1 : (safe_eval e0 l )),
  (store_expr e_pre e0 )
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
|--
  EX e_t : Int,
  “ (safe_eval e0 l ) ”
  &&  (naive_C_Rules.IntArray.full var_value_pre 100 l )
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  (store_expr_aux e_pre e_t e0 )
) ∨
(
forall (l: List Int) (e0: expr) (e_pre: Int) (PreH1 : (safe_eval e0 l )),
  (store_expr e_pre e0 )
|--
  EX e_t : Int,
  “ (safe_eval e0 l ) ”
  &&  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  (store_expr_aux e_pre e_t e0 )
)

noncomputable def eval_entail_wit_2 : Prop :=
(
forall (l: List Int) (e0: expr) (e_pre: Int) (var_value_pre: Int) (e_t_2: Int) (PreH1 : (safe_eval e0 l )) (PreH2 : (0 = e_t_2)),
  (naive_C_Rules.IntArray.full var_value_pre 100 l )
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t_2)
  **  (store_expr_aux e_pre e_t_2 e0 )
|--
  EX n : Int, EX e_t : Int,
  “ (safe_eval e0 l ) ”
  &&  “ (e_t = 0) ”
  &&  “ (e0 = (EConst (n))) ”
  &&  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "CONST") .ₛ "value"))) # INT  |-> n)
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
) ∨
(
forall (l: List Int) (e0: expr) (e_pre: Int) (e_t_2: Int) (PreH1 : (safe_eval e0 l )) (PreH2 : (0 = e_t_2)),
  (store_expr_aux e_pre e_t_2 e0 )
|--
  EX n : Int,
  “ (e_t_2 = 0) ”
  &&  “ (e_t_2 = 0) ”
  &&  “ (safe_eval e0 l ) ”
  &&  “ (e0 = (EConst (n))) ”
  &&  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "CONST") .ₛ "value"))) # INT  |-> n)
)

noncomputable def eval_entail_wit_3 : Prop :=
(
forall (l: List Int) (e0: expr) (e_pre: Int) (var_value_pre: Int) (e_t_2: Int) (PreH1 : (safe_eval e0 l )) (PreH2 : (0 ≠ e_t_2)) (PreH3 : (1 = e_t_2)),
  (naive_C_Rules.IntArray.full var_value_pre 100 l )
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t_2)
  **  (store_expr_aux e_pre e_t_2 e0 )
|--
  EX e_t : Int, EX n : Int,
  “ (safe_eval e0 l ) ”
  &&  “ (0 <= n) ”
  &&  “ (n < 100) ”
  &&  “ (e_t = 1) ”
  &&  “ (e0 = (EVar (n))) ”
  &&  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "VAR") .ₛ "name"))) # INT  |-> n)
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
) ∨
(
forall (l: List Int) (e0: expr) (e_pre: Int) (e_t_2: Int) (PreH1 : (safe_eval e0 l )) (PreH2 : (0 ≠ e_t_2)) (PreH3 : (1 = e_t_2)),
  (store_expr_aux e_pre e_t_2 e0 )
|--
  EX n : Int,
  “ (e_t_2 = 1) ”
  &&  “ (e_t_2 = 1) ”
  &&  “ (safe_eval e0 l ) ”
  &&  “ (0 <= n) ”
  &&  “ (n < 100) ”
  &&  “ (e0 = (EVar (n))) ”
  &&  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "VAR") .ₛ "name"))) # INT  |-> n)
)

noncomputable def eval_entail_wit_4 : Prop :=
(
forall (l: List Int) (e0: expr) (e_pre: Int) (var_value_pre: Int) (e_t_2: Int) (PreH1 : (safe_eval e0 l )) (PreH2 : (0 ≠ e_t_2)) (PreH3 : (1 ≠ e_t_2)) (PreH4 : (2 = e_t_2)),
  (naive_C_Rules.IntArray.full var_value_pre 100 l )
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t_2)
  **  (store_expr_aux e_pre e_t_2 e0 )
|--
  EX v_3 : Int, EX v_2 : Int, EX v : Int, EX op : binop, EX e1 : expr, EX e2 : expr, EX e_t : Int,
  “ (safe_eval e0 l ) ”
  &&  “ (e_t = 2) ”
  &&  “ (e0 = (EBinop (op) (e1) (e2))) ”
  &&  “ (v = (BinOpID (op))) ”
  &&  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  (store_expr v_2 e1 )
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
  **  (store_expr v_3 e2 )
) ∨
(
forall (l: List Int) (e0: expr) (e_pre: Int) (e_t_2: Int) (PreH1 : (safe_eval e0 l )) (PreH2 : (0 ≠ e_t_2)) (PreH3 : (1 ≠ e_t_2)) (PreH4 : (2 = e_t_2)),
  (store_expr_aux e_pre e_t_2 e0 )
|--
  EX v_3 : Int, EX v_2 : Int, EX op : binop, EX e1 : expr, EX e2 : expr,
  “ (e_t_2 = 2) ”
  &&  “ (e_t_2 = 2) ”
  &&  “ (safe_eval e0 l ) ”
  &&  “ (e0 = (EBinop (op) (e1) (e2))) ”
  &&  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> (BinOpID (op)))
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  (store_expr v_2 e1 )
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
  **  (store_expr v_3 e2 )
)

noncomputable def eval_entail_wit_5 : Prop :=
(
forall (l: List Int) (e0: expr) (e_pre: Int) (var_value_pre: Int) (e_t_2: Int) (PreH1 : (safe_eval e0 l )) (PreH2 : (0 ≠ e_t_2)) (PreH3 : (1 ≠ e_t_2)) (PreH4 : (2 ≠ e_t_2)) (PreH5 : (3 = e_t_2)),
  (naive_C_Rules.IntArray.full var_value_pre 100 l )
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t_2)
  **  (store_expr_aux e_pre e_t_2 e0 )
|--
  EX v_2 : Int, EX v : Int, EX op : unop, EX e1 : expr, EX e_t : Int,
  “ (safe_eval e0 l ) ”
  &&  “ (e_t = 3) ”
  &&  “ (e0 = (EUnop (op) (e1))) ”
  &&  “ (v = (UnOpID (op))) ”
  &&  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "UNOP") .ₛ "op"))) # INT  |-> v)
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "UNOP") .ₛ "arg"))) # PTR  |-> v_2)
  **  (store_expr v_2 e1 )
) ∨
(
forall (l: List Int) (e0: expr) (e_pre: Int) (e_t_2: Int) (PreH1 : (safe_eval e0 l )) (PreH2 : (0 ≠ e_t_2)) (PreH3 : (1 ≠ e_t_2)) (PreH4 : (2 ≠ e_t_2)) (PreH5 : (3 = e_t_2)),
  (store_expr_aux e_pre e_t_2 e0 )
|--
  EX v_2 : Int, EX op : unop, EX e1 : expr,
  “ (e_t_2 = 3) ”
  &&  “ (e_t_2 = 3) ”
  &&  “ (safe_eval e0 l ) ”
  &&  “ (e0 = (EUnop (op) (e1))) ”
  &&  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "UNOP") .ₛ "op"))) # INT  |-> (UnOpID (op)))
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "UNOP") .ₛ "arg"))) # PTR  |-> v_2)
  **  (store_expr v_2 e1 )
)

noncomputable def eval_return_wit_1 : Prop :=
(
forall (l: List Int) (e0: expr) (e_pre: Int) (var_value_pre: Int) (op: unop) (e1: expr) (e_t: Int) (v: Int) (v_2: Int) (retval: Int) (PreH1 : (retval = (expr_eval (e1) (l)))) (PreH2 : (v ≠ 1)) (PreH3 : (safe_eval e0 l )) (PreH4 : (e_t = 3)) (PreH5 : (e0 = (EUnop (op) (e1)))) (PreH6 : (v = (UnOpID (op)))),
  (store_expr v_2 e1 )
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "UNOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "UNOP") .ₛ "arg"))) # PTR  |-> v_2)
|--
  “ ((-retval) = (expr_eval (e0) (l))) ”
  &&  (store_expr e_pre e0 )
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
) ∨
(
forall (l: List Int) (e0: expr) (e_pre: Int) (op: unop) (e1: expr) (e_t: Int) (v: Int) (v_2: Int) (retval: Int) (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval = (expr_eval (e1) (l)))) (PreH6 : (v ≠ 1)) (PreH7 : (safe_eval e0 l )) (PreH8 : (e_t = 3)) (PreH9 : (e0 = (EUnop (op) (e1)))) (PreH10 : (v = (UnOpID (op)))),
  (store_expr v_2 e1 )
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "UNOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "UNOP") .ₛ "arg"))) # PTR  |-> v_2)
|--
  “ ((-retval) = (expr_eval (e0) (l))) ”
  &&  (store_expr e_pre e0 )
)

noncomputable def eval_return_wit_2 : Prop :=
(
forall (l: List Int) (e0: expr) (e_pre: Int) (var_value_pre: Int) (op: unop) (e1: expr) (e_t: Int) (v: Int) (v_2: Int) (retval: Int) (PreH1 : (retval ≠ 0)) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v = 1)) (PreH4 : (safe_eval e0 l )) (PreH5 : (e_t = 3)) (PreH6 : (e0 = (EUnop (op) (e1)))) (PreH7 : (v = (UnOpID (op)))),
  (store_expr v_2 e1 )
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "UNOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "UNOP") .ₛ "arg"))) # PTR  |-> v_2)
|--
  “ (0 = (expr_eval (e0) (l))) ”
  &&  (store_expr e_pre e0 )
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
) ∨
(
forall (l: List Int) (e0: expr) (e_pre: Int) (op: unop) (e1: expr) (e_t: Int) (v: Int) (v_2: Int) (retval: Int) (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval ≠ 0)) (PreH6 : (retval = (expr_eval (e1) (l)))) (PreH7 : (v = 1)) (PreH8 : (safe_eval e0 l )) (PreH9 : (e_t = 3)) (PreH10 : (e0 = (EUnop (op) (e1)))) (PreH11 : (v = (UnOpID (op)))),
  (store_expr v_2 e1 )
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "UNOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "UNOP") .ₛ "arg"))) # PTR  |-> v_2)
|--
  “ (0 = (expr_eval (e0) (l))) ”
  &&  (store_expr e_pre e0 )
)

noncomputable def eval_return_wit_3 : Prop :=
(
forall (l: List Int) (e0: expr) (e_pre: Int) (var_value_pre: Int) (op: unop) (e1: expr) (e_t: Int) (v: Int) (v_2: Int) (retval: Int) (PreH1 : (retval = 0)) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v = 1)) (PreH4 : (safe_eval e0 l )) (PreH5 : (e_t = 3)) (PreH6 : (e0 = (EUnop (op) (e1)))) (PreH7 : (v = (UnOpID (op)))),
  (store_expr v_2 e1 )
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "UNOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "UNOP") .ₛ "arg"))) # PTR  |-> v_2)
|--
  “ (1 = (expr_eval (e0) (l))) ”
  &&  (store_expr e_pre e0 )
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
) ∨
(
forall (l: List Int) (e0: expr) (e_pre: Int) (op: unop) (e1: expr) (e_t: Int) (v: Int) (v_2: Int) (retval: Int) (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval = 0)) (PreH6 : (retval = (expr_eval (e1) (l)))) (PreH7 : (v = 1)) (PreH8 : (safe_eval e0 l )) (PreH9 : (e_t = 3)) (PreH10 : (e0 = (EUnop (op) (e1)))) (PreH11 : (v = (UnOpID (op)))),
  (store_expr v_2 e1 )
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "UNOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "UNOP") .ₛ "arg"))) # PTR  |-> v_2)
|--
  “ (1 = (expr_eval (e0) (l))) ”
  &&  (store_expr e_pre e0 )
)

noncomputable def eval_return_wit_4 : Prop :=
(
forall (l: List Int) (e0: expr) (e_pre: Int) (var_value_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (retval_2: Int) (PreH1 : (retval = retval_2)) (PreH2 : (retval_2 = (expr_eval (e2) (l)))) (PreH3 : (retval = (expr_eval (e1) (l)))) (PreH4 : (v ≠ 12)) (PreH5 : (v ≠ 11)) (PreH6 : (safe_eval e0 l )) (PreH7 : (e_t = 2)) (PreH8 : (e0 = (EBinop (op) (e1) (e2)))) (PreH9 : (v = (BinOpID (op)))) (PreH10 : (0 ≠ v)) (PreH11 : (1 ≠ v)) (PreH12 : (2 ≠ v)) (PreH13 : (3 ≠ v)) (PreH14 : (4 ≠ v)) (PreH15 : (5 ≠ v)) (PreH16 : (6 ≠ v)) (PreH17 : (7 ≠ v)) (PreH18 : (8 ≠ v)) (PreH19 : (9 ≠ v)) (PreH20 : (10 = v)),
  (store_expr v_3 e2 )
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
  **  (store_expr v_2 e1 )
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
|--
  “ (0 = (expr_eval (e0) (l))) ”
  &&  (store_expr e_pre e0 )
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
) ∨
(
forall (l: List Int) (e0: expr) (e_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (retval_2: Int) (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval = retval_2)) (PreH6 : (retval_2 = (expr_eval (e2) (l)))) (PreH7 : (retval = (expr_eval (e1) (l)))) (PreH8 : (v ≠ 12)) (PreH9 : (v ≠ 11)) (PreH10 : (safe_eval e0 l )) (PreH11 : (e_t = 2)) (PreH12 : (e0 = (EBinop (op) (e1) (e2)))) (PreH13 : (v = (BinOpID (op)))) (PreH14 : (0 ≠ v)) (PreH15 : (1 ≠ v)) (PreH16 : (2 ≠ v)) (PreH17 : (3 ≠ v)) (PreH18 : (4 ≠ v)) (PreH19 : (5 ≠ v)) (PreH20 : (6 ≠ v)) (PreH21 : (7 ≠ v)) (PreH22 : (8 ≠ v)) (PreH23 : (9 ≠ v)) (PreH24 : (10 = v)),
  (store_expr v_3 e2 )
  **  (store_expr v_2 e1 )
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
|--
  “ (0 = (expr_eval (e0) (l))) ”
  &&  (store_expr e_pre e0 )
)

noncomputable def eval_return_wit_5 : Prop :=
(
forall (l: List Int) (e0: expr) (e_pre: Int) (var_value_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (retval_2: Int) (PreH1 : (retval ≠ retval_2)) (PreH2 : (retval_2 = (expr_eval (e2) (l)))) (PreH3 : (retval = (expr_eval (e1) (l)))) (PreH4 : (v ≠ 12)) (PreH5 : (v ≠ 11)) (PreH6 : (safe_eval e0 l )) (PreH7 : (e_t = 2)) (PreH8 : (e0 = (EBinop (op) (e1) (e2)))) (PreH9 : (v = (BinOpID (op)))) (PreH10 : (0 ≠ v)) (PreH11 : (1 ≠ v)) (PreH12 : (2 ≠ v)) (PreH13 : (3 ≠ v)) (PreH14 : (4 ≠ v)) (PreH15 : (5 ≠ v)) (PreH16 : (6 ≠ v)) (PreH17 : (7 ≠ v)) (PreH18 : (8 ≠ v)) (PreH19 : (9 ≠ v)) (PreH20 : (10 = v)),
  (store_expr v_3 e2 )
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
  **  (store_expr v_2 e1 )
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
|--
  “ (1 = (expr_eval (e0) (l))) ”
  &&  (store_expr e_pre e0 )
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
) ∨
(
forall (l: List Int) (e0: expr) (e_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (retval_2: Int) (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval ≠ retval_2)) (PreH6 : (retval_2 = (expr_eval (e2) (l)))) (PreH7 : (retval = (expr_eval (e1) (l)))) (PreH8 : (v ≠ 12)) (PreH9 : (v ≠ 11)) (PreH10 : (safe_eval e0 l )) (PreH11 : (e_t = 2)) (PreH12 : (e0 = (EBinop (op) (e1) (e2)))) (PreH13 : (v = (BinOpID (op)))) (PreH14 : (0 ≠ v)) (PreH15 : (1 ≠ v)) (PreH16 : (2 ≠ v)) (PreH17 : (3 ≠ v)) (PreH18 : (4 ≠ v)) (PreH19 : (5 ≠ v)) (PreH20 : (6 ≠ v)) (PreH21 : (7 ≠ v)) (PreH22 : (8 ≠ v)) (PreH23 : (9 ≠ v)) (PreH24 : (10 = v)),
  (store_expr v_3 e2 )
  **  (store_expr v_2 e1 )
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
|--
  “ (1 = (expr_eval (e0) (l))) ”
  &&  (store_expr e_pre e0 )
)

noncomputable def eval_return_wit_6 : Prop :=
(
forall (l: List Int) (e0: expr) (e_pre: Int) (var_value_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (retval_2: Int) (PreH1 : (retval ≠ retval_2)) (PreH2 : (retval_2 = (expr_eval (e2) (l)))) (PreH3 : (retval = (expr_eval (e1) (l)))) (PreH4 : (v ≠ 12)) (PreH5 : (v ≠ 11)) (PreH6 : (safe_eval e0 l )) (PreH7 : (e_t = 2)) (PreH8 : (e0 = (EBinop (op) (e1) (e2)))) (PreH9 : (v = (BinOpID (op)))) (PreH10 : (0 ≠ v)) (PreH11 : (1 ≠ v)) (PreH12 : (2 ≠ v)) (PreH13 : (3 ≠ v)) (PreH14 : (4 ≠ v)) (PreH15 : (5 ≠ v)) (PreH16 : (6 ≠ v)) (PreH17 : (7 ≠ v)) (PreH18 : (8 ≠ v)) (PreH19 : (9 = v)),
  (store_expr v_3 e2 )
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
  **  (store_expr v_2 e1 )
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
|--
  “ (0 = (expr_eval (e0) (l))) ”
  &&  (store_expr e_pre e0 )
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
) ∨
(
forall (l: List Int) (e0: expr) (e_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (retval_2: Int) (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval ≠ retval_2)) (PreH6 : (retval_2 = (expr_eval (e2) (l)))) (PreH7 : (retval = (expr_eval (e1) (l)))) (PreH8 : (v ≠ 12)) (PreH9 : (v ≠ 11)) (PreH10 : (safe_eval e0 l )) (PreH11 : (e_t = 2)) (PreH12 : (e0 = (EBinop (op) (e1) (e2)))) (PreH13 : (v = (BinOpID (op)))) (PreH14 : (0 ≠ v)) (PreH15 : (1 ≠ v)) (PreH16 : (2 ≠ v)) (PreH17 : (3 ≠ v)) (PreH18 : (4 ≠ v)) (PreH19 : (5 ≠ v)) (PreH20 : (6 ≠ v)) (PreH21 : (7 ≠ v)) (PreH22 : (8 ≠ v)) (PreH23 : (9 = v)),
  (store_expr v_3 e2 )
  **  (store_expr v_2 e1 )
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
|--
  “ (0 = (expr_eval (e0) (l))) ”
  &&  (store_expr e_pre e0 )
)

noncomputable def eval_return_wit_7 : Prop :=
(
forall (l: List Int) (e0: expr) (e_pre: Int) (var_value_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (retval_2: Int) (PreH1 : (retval = retval_2)) (PreH2 : (retval_2 = (expr_eval (e2) (l)))) (PreH3 : (retval = (expr_eval (e1) (l)))) (PreH4 : (v ≠ 12)) (PreH5 : (v ≠ 11)) (PreH6 : (safe_eval e0 l )) (PreH7 : (e_t = 2)) (PreH8 : (e0 = (EBinop (op) (e1) (e2)))) (PreH9 : (v = (BinOpID (op)))) (PreH10 : (0 ≠ v)) (PreH11 : (1 ≠ v)) (PreH12 : (2 ≠ v)) (PreH13 : (3 ≠ v)) (PreH14 : (4 ≠ v)) (PreH15 : (5 ≠ v)) (PreH16 : (6 ≠ v)) (PreH17 : (7 ≠ v)) (PreH18 : (8 ≠ v)) (PreH19 : (9 = v)),
  (store_expr v_3 e2 )
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
  **  (store_expr v_2 e1 )
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
|--
  “ (1 = (expr_eval (e0) (l))) ”
  &&  (store_expr e_pre e0 )
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
) ∨
(
forall (l: List Int) (e0: expr) (e_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (retval_2: Int) (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval = retval_2)) (PreH6 : (retval_2 = (expr_eval (e2) (l)))) (PreH7 : (retval = (expr_eval (e1) (l)))) (PreH8 : (v ≠ 12)) (PreH9 : (v ≠ 11)) (PreH10 : (safe_eval e0 l )) (PreH11 : (e_t = 2)) (PreH12 : (e0 = (EBinop (op) (e1) (e2)))) (PreH13 : (v = (BinOpID (op)))) (PreH14 : (0 ≠ v)) (PreH15 : (1 ≠ v)) (PreH16 : (2 ≠ v)) (PreH17 : (3 ≠ v)) (PreH18 : (4 ≠ v)) (PreH19 : (5 ≠ v)) (PreH20 : (6 ≠ v)) (PreH21 : (7 ≠ v)) (PreH22 : (8 ≠ v)) (PreH23 : (9 = v)),
  (store_expr v_3 e2 )
  **  (store_expr v_2 e1 )
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
|--
  “ (1 = (expr_eval (e0) (l))) ”
  &&  (store_expr e_pre e0 )
)

noncomputable def eval_return_wit_8 : Prop :=
(
forall (l: List Int) (e0: expr) (e_pre: Int) (var_value_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (retval_2: Int) (PreH1 : (retval < retval_2)) (PreH2 : (retval_2 = (expr_eval (e2) (l)))) (PreH3 : (retval = (expr_eval (e1) (l)))) (PreH4 : (v ≠ 12)) (PreH5 : (v ≠ 11)) (PreH6 : (safe_eval e0 l )) (PreH7 : (e_t = 2)) (PreH8 : (e0 = (EBinop (op) (e1) (e2)))) (PreH9 : (v = (BinOpID (op)))) (PreH10 : (0 ≠ v)) (PreH11 : (1 ≠ v)) (PreH12 : (2 ≠ v)) (PreH13 : (3 ≠ v)) (PreH14 : (4 ≠ v)) (PreH15 : (5 ≠ v)) (PreH16 : (6 ≠ v)) (PreH17 : (7 ≠ v)) (PreH18 : (8 = v)),
  (store_expr v_3 e2 )
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
  **  (store_expr v_2 e1 )
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
|--
  “ (0 = (expr_eval (e0) (l))) ”
  &&  (store_expr e_pre e0 )
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
) ∨
(
forall (l: List Int) (e0: expr) (e_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (retval_2: Int) (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval < retval_2)) (PreH6 : (retval_2 = (expr_eval (e2) (l)))) (PreH7 : (retval = (expr_eval (e1) (l)))) (PreH8 : (v ≠ 12)) (PreH9 : (v ≠ 11)) (PreH10 : (safe_eval e0 l )) (PreH11 : (e_t = 2)) (PreH12 : (e0 = (EBinop (op) (e1) (e2)))) (PreH13 : (v = (BinOpID (op)))) (PreH14 : (0 ≠ v)) (PreH15 : (1 ≠ v)) (PreH16 : (2 ≠ v)) (PreH17 : (3 ≠ v)) (PreH18 : (4 ≠ v)) (PreH19 : (5 ≠ v)) (PreH20 : (6 ≠ v)) (PreH21 : (7 ≠ v)) (PreH22 : (8 = v)),
  (store_expr v_3 e2 )
  **  (store_expr v_2 e1 )
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
|--
  “ (0 = (expr_eval (e0) (l))) ”
  &&  (store_expr e_pre e0 )
)

noncomputable def eval_return_wit_9 : Prop :=
(
forall (l: List Int) (e0: expr) (e_pre: Int) (var_value_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (retval_2: Int) (PreH1 : (retval >= retval_2)) (PreH2 : (retval_2 = (expr_eval (e2) (l)))) (PreH3 : (retval = (expr_eval (e1) (l)))) (PreH4 : (v ≠ 12)) (PreH5 : (v ≠ 11)) (PreH6 : (safe_eval e0 l )) (PreH7 : (e_t = 2)) (PreH8 : (e0 = (EBinop (op) (e1) (e2)))) (PreH9 : (v = (BinOpID (op)))) (PreH10 : (0 ≠ v)) (PreH11 : (1 ≠ v)) (PreH12 : (2 ≠ v)) (PreH13 : (3 ≠ v)) (PreH14 : (4 ≠ v)) (PreH15 : (5 ≠ v)) (PreH16 : (6 ≠ v)) (PreH17 : (7 ≠ v)) (PreH18 : (8 = v)),
  (store_expr v_3 e2 )
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
  **  (store_expr v_2 e1 )
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
|--
  “ (1 = (expr_eval (e0) (l))) ”
  &&  (store_expr e_pre e0 )
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
) ∨
(
forall (l: List Int) (e0: expr) (e_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (retval_2: Int) (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval >= retval_2)) (PreH6 : (retval_2 = (expr_eval (e2) (l)))) (PreH7 : (retval = (expr_eval (e1) (l)))) (PreH8 : (v ≠ 12)) (PreH9 : (v ≠ 11)) (PreH10 : (safe_eval e0 l )) (PreH11 : (e_t = 2)) (PreH12 : (e0 = (EBinop (op) (e1) (e2)))) (PreH13 : (v = (BinOpID (op)))) (PreH14 : (0 ≠ v)) (PreH15 : (1 ≠ v)) (PreH16 : (2 ≠ v)) (PreH17 : (3 ≠ v)) (PreH18 : (4 ≠ v)) (PreH19 : (5 ≠ v)) (PreH20 : (6 ≠ v)) (PreH21 : (7 ≠ v)) (PreH22 : (8 = v)),
  (store_expr v_3 e2 )
  **  (store_expr v_2 e1 )
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
|--
  “ (1 = (expr_eval (e0) (l))) ”
  &&  (store_expr e_pre e0 )
)

noncomputable def eval_return_wit_10 : Prop :=
(
forall (l: List Int) (e0: expr) (e_pre: Int) (var_value_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (retval_2: Int) (PreH1 : (retval > retval_2)) (PreH2 : (retval_2 = (expr_eval (e2) (l)))) (PreH3 : (retval = (expr_eval (e1) (l)))) (PreH4 : (v ≠ 12)) (PreH5 : (v ≠ 11)) (PreH6 : (safe_eval e0 l )) (PreH7 : (e_t = 2)) (PreH8 : (e0 = (EBinop (op) (e1) (e2)))) (PreH9 : (v = (BinOpID (op)))) (PreH10 : (0 ≠ v)) (PreH11 : (1 ≠ v)) (PreH12 : (2 ≠ v)) (PreH13 : (3 ≠ v)) (PreH14 : (4 ≠ v)) (PreH15 : (5 ≠ v)) (PreH16 : (6 ≠ v)) (PreH17 : (7 = v)),
  (store_expr v_3 e2 )
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
  **  (store_expr v_2 e1 )
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
|--
  “ (0 = (expr_eval (e0) (l))) ”
  &&  (store_expr e_pre e0 )
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
) ∨
(
forall (l: List Int) (e0: expr) (e_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (retval_2: Int) (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval > retval_2)) (PreH6 : (retval_2 = (expr_eval (e2) (l)))) (PreH7 : (retval = (expr_eval (e1) (l)))) (PreH8 : (v ≠ 12)) (PreH9 : (v ≠ 11)) (PreH10 : (safe_eval e0 l )) (PreH11 : (e_t = 2)) (PreH12 : (e0 = (EBinop (op) (e1) (e2)))) (PreH13 : (v = (BinOpID (op)))) (PreH14 : (0 ≠ v)) (PreH15 : (1 ≠ v)) (PreH16 : (2 ≠ v)) (PreH17 : (3 ≠ v)) (PreH18 : (4 ≠ v)) (PreH19 : (5 ≠ v)) (PreH20 : (6 ≠ v)) (PreH21 : (7 = v)),
  (store_expr v_3 e2 )
  **  (store_expr v_2 e1 )
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
|--
  “ (0 = (expr_eval (e0) (l))) ”
  &&  (store_expr e_pre e0 )
)

noncomputable def eval_return_wit_11 : Prop :=
(
forall (l: List Int) (e0: expr) (e_pre: Int) (var_value_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (retval_2: Int) (PreH1 : (retval <= retval_2)) (PreH2 : (retval_2 = (expr_eval (e2) (l)))) (PreH3 : (retval = (expr_eval (e1) (l)))) (PreH4 : (v ≠ 12)) (PreH5 : (v ≠ 11)) (PreH6 : (safe_eval e0 l )) (PreH7 : (e_t = 2)) (PreH8 : (e0 = (EBinop (op) (e1) (e2)))) (PreH9 : (v = (BinOpID (op)))) (PreH10 : (0 ≠ v)) (PreH11 : (1 ≠ v)) (PreH12 : (2 ≠ v)) (PreH13 : (3 ≠ v)) (PreH14 : (4 ≠ v)) (PreH15 : (5 ≠ v)) (PreH16 : (6 ≠ v)) (PreH17 : (7 = v)),
  (store_expr v_3 e2 )
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
  **  (store_expr v_2 e1 )
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
|--
  “ (1 = (expr_eval (e0) (l))) ”
  &&  (store_expr e_pre e0 )
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
) ∨
(
forall (l: List Int) (e0: expr) (e_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (retval_2: Int) (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval <= retval_2)) (PreH6 : (retval_2 = (expr_eval (e2) (l)))) (PreH7 : (retval = (expr_eval (e1) (l)))) (PreH8 : (v ≠ 12)) (PreH9 : (v ≠ 11)) (PreH10 : (safe_eval e0 l )) (PreH11 : (e_t = 2)) (PreH12 : (e0 = (EBinop (op) (e1) (e2)))) (PreH13 : (v = (BinOpID (op)))) (PreH14 : (0 ≠ v)) (PreH15 : (1 ≠ v)) (PreH16 : (2 ≠ v)) (PreH17 : (3 ≠ v)) (PreH18 : (4 ≠ v)) (PreH19 : (5 ≠ v)) (PreH20 : (6 ≠ v)) (PreH21 : (7 = v)),
  (store_expr v_3 e2 )
  **  (store_expr v_2 e1 )
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
|--
  “ (1 = (expr_eval (e0) (l))) ”
  &&  (store_expr e_pre e0 )
)

noncomputable def eval_return_wit_12 : Prop :=
(
forall (l: List Int) (e0: expr) (e_pre: Int) (var_value_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (retval_2: Int) (PreH1 : (retval <= retval_2)) (PreH2 : (retval_2 = (expr_eval (e2) (l)))) (PreH3 : (retval = (expr_eval (e1) (l)))) (PreH4 : (v ≠ 12)) (PreH5 : (v ≠ 11)) (PreH6 : (safe_eval e0 l )) (PreH7 : (e_t = 2)) (PreH8 : (e0 = (EBinop (op) (e1) (e2)))) (PreH9 : (v = (BinOpID (op)))) (PreH10 : (0 ≠ v)) (PreH11 : (1 ≠ v)) (PreH12 : (2 ≠ v)) (PreH13 : (3 ≠ v)) (PreH14 : (4 ≠ v)) (PreH15 : (5 ≠ v)) (PreH16 : (6 = v)),
  (store_expr v_3 e2 )
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
  **  (store_expr v_2 e1 )
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
|--
  “ (0 = (expr_eval (e0) (l))) ”
  &&  (store_expr e_pre e0 )
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
) ∨
(
forall (l: List Int) (e0: expr) (e_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (retval_2: Int) (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval <= retval_2)) (PreH6 : (retval_2 = (expr_eval (e2) (l)))) (PreH7 : (retval = (expr_eval (e1) (l)))) (PreH8 : (v ≠ 12)) (PreH9 : (v ≠ 11)) (PreH10 : (safe_eval e0 l )) (PreH11 : (e_t = 2)) (PreH12 : (e0 = (EBinop (op) (e1) (e2)))) (PreH13 : (v = (BinOpID (op)))) (PreH14 : (0 ≠ v)) (PreH15 : (1 ≠ v)) (PreH16 : (2 ≠ v)) (PreH17 : (3 ≠ v)) (PreH18 : (4 ≠ v)) (PreH19 : (5 ≠ v)) (PreH20 : (6 = v)),
  (store_expr v_3 e2 )
  **  (store_expr v_2 e1 )
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
|--
  “ (0 = (expr_eval (e0) (l))) ”
  &&  (store_expr e_pre e0 )
)

noncomputable def eval_return_wit_13 : Prop :=
(
forall (l: List Int) (e0: expr) (e_pre: Int) (var_value_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (retval_2: Int) (PreH1 : (retval > retval_2)) (PreH2 : (retval_2 = (expr_eval (e2) (l)))) (PreH3 : (retval = (expr_eval (e1) (l)))) (PreH4 : (v ≠ 12)) (PreH5 : (v ≠ 11)) (PreH6 : (safe_eval e0 l )) (PreH7 : (e_t = 2)) (PreH8 : (e0 = (EBinop (op) (e1) (e2)))) (PreH9 : (v = (BinOpID (op)))) (PreH10 : (0 ≠ v)) (PreH11 : (1 ≠ v)) (PreH12 : (2 ≠ v)) (PreH13 : (3 ≠ v)) (PreH14 : (4 ≠ v)) (PreH15 : (5 ≠ v)) (PreH16 : (6 = v)),
  (store_expr v_3 e2 )
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
  **  (store_expr v_2 e1 )
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
|--
  “ (1 = (expr_eval (e0) (l))) ”
  &&  (store_expr e_pre e0 )
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
) ∨
(
forall (l: List Int) (e0: expr) (e_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (retval_2: Int) (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval > retval_2)) (PreH6 : (retval_2 = (expr_eval (e2) (l)))) (PreH7 : (retval = (expr_eval (e1) (l)))) (PreH8 : (v ≠ 12)) (PreH9 : (v ≠ 11)) (PreH10 : (safe_eval e0 l )) (PreH11 : (e_t = 2)) (PreH12 : (e0 = (EBinop (op) (e1) (e2)))) (PreH13 : (v = (BinOpID (op)))) (PreH14 : (0 ≠ v)) (PreH15 : (1 ≠ v)) (PreH16 : (2 ≠ v)) (PreH17 : (3 ≠ v)) (PreH18 : (4 ≠ v)) (PreH19 : (5 ≠ v)) (PreH20 : (6 = v)),
  (store_expr v_3 e2 )
  **  (store_expr v_2 e1 )
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
|--
  “ (1 = (expr_eval (e0) (l))) ”
  &&  (store_expr e_pre e0 )
)

noncomputable def eval_return_wit_14 : Prop :=
(
forall (l: List Int) (e0: expr) (e_pre: Int) (var_value_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (retval_2: Int) (PreH1 : (retval >= retval_2)) (PreH2 : (retval_2 = (expr_eval (e2) (l)))) (PreH3 : (retval = (expr_eval (e1) (l)))) (PreH4 : (v ≠ 12)) (PreH5 : (v ≠ 11)) (PreH6 : (safe_eval e0 l )) (PreH7 : (e_t = 2)) (PreH8 : (e0 = (EBinop (op) (e1) (e2)))) (PreH9 : (v = (BinOpID (op)))) (PreH10 : (0 ≠ v)) (PreH11 : (1 ≠ v)) (PreH12 : (2 ≠ v)) (PreH13 : (3 ≠ v)) (PreH14 : (4 ≠ v)) (PreH15 : (5 = v)),
  (store_expr v_3 e2 )
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
  **  (store_expr v_2 e1 )
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
|--
  “ (0 = (expr_eval (e0) (l))) ”
  &&  (store_expr e_pre e0 )
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
) ∨
(
forall (l: List Int) (e0: expr) (e_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (retval_2: Int) (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval >= retval_2)) (PreH6 : (retval_2 = (expr_eval (e2) (l)))) (PreH7 : (retval = (expr_eval (e1) (l)))) (PreH8 : (v ≠ 12)) (PreH9 : (v ≠ 11)) (PreH10 : (safe_eval e0 l )) (PreH11 : (e_t = 2)) (PreH12 : (e0 = (EBinop (op) (e1) (e2)))) (PreH13 : (v = (BinOpID (op)))) (PreH14 : (0 ≠ v)) (PreH15 : (1 ≠ v)) (PreH16 : (2 ≠ v)) (PreH17 : (3 ≠ v)) (PreH18 : (4 ≠ v)) (PreH19 : (5 = v)),
  (store_expr v_3 e2 )
  **  (store_expr v_2 e1 )
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
|--
  “ (0 = (expr_eval (e0) (l))) ”
  &&  (store_expr e_pre e0 )
)

noncomputable def eval_return_wit_15 : Prop :=
(
forall (l: List Int) (e0: expr) (e_pre: Int) (var_value_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (retval_2: Int) (PreH1 : (retval < retval_2)) (PreH2 : (retval_2 = (expr_eval (e2) (l)))) (PreH3 : (retval = (expr_eval (e1) (l)))) (PreH4 : (v ≠ 12)) (PreH5 : (v ≠ 11)) (PreH6 : (safe_eval e0 l )) (PreH7 : (e_t = 2)) (PreH8 : (e0 = (EBinop (op) (e1) (e2)))) (PreH9 : (v = (BinOpID (op)))) (PreH10 : (0 ≠ v)) (PreH11 : (1 ≠ v)) (PreH12 : (2 ≠ v)) (PreH13 : (3 ≠ v)) (PreH14 : (4 ≠ v)) (PreH15 : (5 = v)),
  (store_expr v_3 e2 )
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
  **  (store_expr v_2 e1 )
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
|--
  “ (1 = (expr_eval (e0) (l))) ”
  &&  (store_expr e_pre e0 )
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
) ∨
(
forall (l: List Int) (e0: expr) (e_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (retval_2: Int) (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval < retval_2)) (PreH6 : (retval_2 = (expr_eval (e2) (l)))) (PreH7 : (retval = (expr_eval (e1) (l)))) (PreH8 : (v ≠ 12)) (PreH9 : (v ≠ 11)) (PreH10 : (safe_eval e0 l )) (PreH11 : (e_t = 2)) (PreH12 : (e0 = (EBinop (op) (e1) (e2)))) (PreH13 : (v = (BinOpID (op)))) (PreH14 : (0 ≠ v)) (PreH15 : (1 ≠ v)) (PreH16 : (2 ≠ v)) (PreH17 : (3 ≠ v)) (PreH18 : (4 ≠ v)) (PreH19 : (5 = v)),
  (store_expr v_3 e2 )
  **  (store_expr v_2 e1 )
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
|--
  “ (1 = (expr_eval (e0) (l))) ”
  &&  (store_expr e_pre e0 )
)

noncomputable def eval_return_wit_16 : Prop :=
(
forall (l: List Int) (e0: expr) (e_pre: Int) (var_value_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (retval_2: Int) (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v ≠ 12)) (PreH4 : (v ≠ 11)) (PreH5 : (safe_eval e0 l )) (PreH6 : (e_t = 2)) (PreH7 : (e0 = (EBinop (op) (e1) (e2)))) (PreH8 : (v = (BinOpID (op)))) (PreH9 : (0 ≠ v)) (PreH10 : (1 ≠ v)) (PreH11 : (2 ≠ v)) (PreH12 : (3 ≠ v)) (PreH13 : (4 = v)),
  (store_expr v_3 e2 )
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
  **  (store_expr v_2 e1 )
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
|--
  “ ((Z.rem retval retval_2 ) = (expr_eval (e0) (l))) ”
  &&  (store_expr e_pre e0 )
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
) ∨
(
forall (l: List Int) (e0: expr) (e_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (retval_2: Int) (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval_2 = (expr_eval (e2) (l)))) (PreH6 : (retval = (expr_eval (e1) (l)))) (PreH7 : (v ≠ 12)) (PreH8 : (v ≠ 11)) (PreH9 : (safe_eval e0 l )) (PreH10 : (e_t = 2)) (PreH11 : (e0 = (EBinop (op) (e1) (e2)))) (PreH12 : (v = (BinOpID (op)))) (PreH13 : (0 ≠ v)) (PreH14 : (1 ≠ v)) (PreH15 : (2 ≠ v)) (PreH16 : (3 ≠ v)) (PreH17 : (4 = v)),
  (store_expr v_3 e2 )
  **  (store_expr v_2 e1 )
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
|--
  “ ((Z.rem retval retval_2 ) = (expr_eval (e0) (l))) ”
  &&  (store_expr e_pre e0 )
)

noncomputable def eval_return_wit_17 : Prop :=
(
forall (l: List Int) (e0: expr) (e_pre: Int) (var_value_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (retval_2: Int) (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v ≠ 12)) (PreH4 : (v ≠ 11)) (PreH5 : (safe_eval e0 l )) (PreH6 : (e_t = 2)) (PreH7 : (e0 = (EBinop (op) (e1) (e2)))) (PreH8 : (v = (BinOpID (op)))) (PreH9 : (0 ≠ v)) (PreH10 : (1 ≠ v)) (PreH11 : (2 ≠ v)) (PreH12 : (3 = v)),
  (store_expr v_3 e2 )
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
  **  (store_expr v_2 e1 )
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
|--
  “ ((Z.quot retval retval_2 ) = (expr_eval (e0) (l))) ”
  &&  (store_expr e_pre e0 )
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
) ∨
(
forall (l: List Int) (e0: expr) (e_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (retval_2: Int) (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval_2 = (expr_eval (e2) (l)))) (PreH6 : (retval = (expr_eval (e1) (l)))) (PreH7 : (v ≠ 12)) (PreH8 : (v ≠ 11)) (PreH9 : (safe_eval e0 l )) (PreH10 : (e_t = 2)) (PreH11 : (e0 = (EBinop (op) (e1) (e2)))) (PreH12 : (v = (BinOpID (op)))) (PreH13 : (0 ≠ v)) (PreH14 : (1 ≠ v)) (PreH15 : (2 ≠ v)) (PreH16 : (3 = v)),
  (store_expr v_3 e2 )
  **  (store_expr v_2 e1 )
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
|--
  “ ((Z.quot retval retval_2 ) = (expr_eval (e0) (l))) ”
  &&  (store_expr e_pre e0 )
)

noncomputable def eval_return_wit_18 : Prop :=
(
forall (l: List Int) (e0: expr) (e_pre: Int) (var_value_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (retval_2: Int) (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v ≠ 12)) (PreH4 : (v ≠ 11)) (PreH5 : (safe_eval e0 l )) (PreH6 : (e_t = 2)) (PreH7 : (e0 = (EBinop (op) (e1) (e2)))) (PreH8 : (v = (BinOpID (op)))) (PreH9 : (0 ≠ v)) (PreH10 : (1 ≠ v)) (PreH11 : (2 = v)),
  (store_expr v_3 e2 )
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
  **  (store_expr v_2 e1 )
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
|--
  “ ((retval * retval_2 ) = (expr_eval (e0) (l))) ”
  &&  (store_expr e_pre e0 )
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
) ∨
(
forall (l: List Int) (e0: expr) (e_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (retval_2: Int) (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval_2 = (expr_eval (e2) (l)))) (PreH6 : (retval = (expr_eval (e1) (l)))) (PreH7 : (v ≠ 12)) (PreH8 : (v ≠ 11)) (PreH9 : (safe_eval e0 l )) (PreH10 : (e_t = 2)) (PreH11 : (e0 = (EBinop (op) (e1) (e2)))) (PreH12 : (v = (BinOpID (op)))) (PreH13 : (0 ≠ v)) (PreH14 : (1 ≠ v)) (PreH15 : (2 = v)),
  (store_expr v_3 e2 )
  **  (store_expr v_2 e1 )
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
|--
  “ ((retval * retval_2 ) = (expr_eval (e0) (l))) ”
  &&  (store_expr e_pre e0 )
)

noncomputable def eval_return_wit_19 : Prop :=
(
forall (l: List Int) (e0: expr) (e_pre: Int) (var_value_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (retval_2: Int) (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v ≠ 12)) (PreH4 : (v ≠ 11)) (PreH5 : (safe_eval e0 l )) (PreH6 : (e_t = 2)) (PreH7 : (e0 = (EBinop (op) (e1) (e2)))) (PreH8 : (v = (BinOpID (op)))) (PreH9 : (0 ≠ v)) (PreH10 : (1 = v)),
  (store_expr v_3 e2 )
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
  **  (store_expr v_2 e1 )
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
|--
  “ ((retval - retval_2 ) = (expr_eval (e0) (l))) ”
  &&  (store_expr e_pre e0 )
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
) ∨
(
forall (l: List Int) (e0: expr) (e_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (retval_2: Int) (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval_2 = (expr_eval (e2) (l)))) (PreH6 : (retval = (expr_eval (e1) (l)))) (PreH7 : (v ≠ 12)) (PreH8 : (v ≠ 11)) (PreH9 : (safe_eval e0 l )) (PreH10 : (e_t = 2)) (PreH11 : (e0 = (EBinop (op) (e1) (e2)))) (PreH12 : (v = (BinOpID (op)))) (PreH13 : (0 ≠ v)) (PreH14 : (1 = v)),
  (store_expr v_3 e2 )
  **  (store_expr v_2 e1 )
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
|--
  “ ((retval - retval_2 ) = (expr_eval (e0) (l))) ”
  &&  (store_expr e_pre e0 )
)

noncomputable def eval_return_wit_20 : Prop :=
(
forall (l: List Int) (e0: expr) (e_pre: Int) (var_value_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (retval_2: Int) (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v ≠ 12)) (PreH4 : (v ≠ 11)) (PreH5 : (safe_eval e0 l )) (PreH6 : (e_t = 2)) (PreH7 : (e0 = (EBinop (op) (e1) (e2)))) (PreH8 : (v = (BinOpID (op)))) (PreH9 : (0 = v)),
  (store_expr v_3 e2 )
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
  **  (store_expr v_2 e1 )
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
|--
  “ ((retval + retval_2 ) = (expr_eval (e0) (l))) ”
  &&  (store_expr e_pre e0 )
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
) ∨
(
forall (l: List Int) (e0: expr) (e_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (retval_2: Int) (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval_2 = (expr_eval (e2) (l)))) (PreH6 : (retval = (expr_eval (e1) (l)))) (PreH7 : (v ≠ 12)) (PreH8 : (v ≠ 11)) (PreH9 : (safe_eval e0 l )) (PreH10 : (e_t = 2)) (PreH11 : (e0 = (EBinop (op) (e1) (e2)))) (PreH12 : (v = (BinOpID (op)))) (PreH13 : (0 = v)),
  (store_expr v_3 e2 )
  **  (store_expr v_2 e1 )
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
|--
  “ ((retval + retval_2 ) = (expr_eval (e0) (l))) ”
  &&  (store_expr e_pre e0 )
)

noncomputable def eval_return_wit_21 : Prop :=
(
forall (l: List Int) (e0: expr) (e_pre: Int) (var_value_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (retval_2: Int) (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v = 12)) (PreH4 : (v ≠ 11)) (PreH5 : (safe_eval e0 l )) (PreH6 : (e_t = 2)) (PreH7 : (e0 = (EBinop (op) (e1) (e2)))) (PreH8 : (v = (BinOpID (op)))) (PreH9 : (retval = 0)) (PreH10 : (retval_2 = 0)),
  (store_expr v_3 e2 )
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
  **  (store_expr v_2 e1 )
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
|--
  “ (0 = (expr_eval (e0) (l))) ”
  &&  (store_expr e_pre e0 )
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
) ∨
(
forall (l: List Int) (e0: expr) (e_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (retval_2: Int) (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval_2 = (expr_eval (e2) (l)))) (PreH6 : (retval = (expr_eval (e1) (l)))) (PreH7 : (v = 12)) (PreH8 : (v ≠ 11)) (PreH9 : (safe_eval e0 l )) (PreH10 : (e_t = 2)) (PreH11 : (e0 = (EBinop (op) (e1) (e2)))) (PreH12 : (v = (BinOpID (op)))) (PreH13 : (retval = 0)) (PreH14 : (retval_2 = 0)),
  (store_expr v_3 e2 )
  **  (store_expr v_2 e1 )
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
|--
  “ (0 = (expr_eval (e0) (l))) ”
  &&  (store_expr e_pre e0 )
)

noncomputable def eval_return_wit_22 : Prop :=
(
forall (l: List Int) (e0: expr) (e_pre: Int) (var_value_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (retval_2: Int) (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v = 12)) (PreH4 : (v ≠ 11)) (PreH5 : (safe_eval e0 l )) (PreH6 : (e_t = 2)) (PreH7 : (e0 = (EBinop (op) (e1) (e2)))) (PreH8 : (v = (BinOpID (op)))) (PreH9 : (retval = 0)) (PreH10 : (retval_2 ≠ 0)),
  (store_expr v_3 e2 )
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
  **  (store_expr v_2 e1 )
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
|--
  “ (1 = (expr_eval (e0) (l))) ”
  &&  (store_expr e_pre e0 )
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
) ∨
(
forall (l: List Int) (e0: expr) (e_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (retval_2: Int) (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval_2 = (expr_eval (e2) (l)))) (PreH6 : (retval = (expr_eval (e1) (l)))) (PreH7 : (v = 12)) (PreH8 : (v ≠ 11)) (PreH9 : (safe_eval e0 l )) (PreH10 : (e_t = 2)) (PreH11 : (e0 = (EBinop (op) (e1) (e2)))) (PreH12 : (v = (BinOpID (op)))) (PreH13 : (retval = 0)) (PreH14 : (retval_2 ≠ 0)),
  (store_expr v_3 e2 )
  **  (store_expr v_2 e1 )
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
|--
  “ (1 = (expr_eval (e0) (l))) ”
  &&  (store_expr e_pre e0 )
)

noncomputable def eval_return_wit_23 : Prop :=
(
forall (l: List Int) (e0: expr) (e_pre: Int) (var_value_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (PreH1 : (retval = (expr_eval (e1) (l)))) (PreH2 : (v = 12)) (PreH3 : (v ≠ 11)) (PreH4 : (safe_eval e0 l )) (PreH5 : (e_t = 2)) (PreH6 : (e0 = (EBinop (op) (e1) (e2)))) (PreH7 : (v = (BinOpID (op)))) (PreH8 : (retval ≠ 0)),
  (store_expr v_2 e1 )
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
  **  (store_expr v_3 e2 )
|--
  “ (1 = (expr_eval (e0) (l))) ”
  &&  (store_expr e_pre e0 )
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
) ∨
(
forall (l: List Int) (e0: expr) (e_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval = (expr_eval (e1) (l)))) (PreH6 : (v = 12)) (PreH7 : (v ≠ 11)) (PreH8 : (safe_eval e0 l )) (PreH9 : (e_t = 2)) (PreH10 : (e0 = (EBinop (op) (e1) (e2)))) (PreH11 : (v = (BinOpID (op)))) (PreH12 : (retval ≠ 0)),
  (store_expr v_2 e1 )
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
  **  (store_expr v_3 e2 )
|--
  “ (1 = (expr_eval (e0) (l))) ”
  &&  (store_expr e_pre e0 )
)

noncomputable def eval_return_wit_24 : Prop :=
(
forall (l: List Int) (e0: expr) (e_pre: Int) (var_value_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (PreH1 : (retval = (expr_eval (e1) (l)))) (PreH2 : (v = 11)) (PreH3 : (safe_eval e0 l )) (PreH4 : (e_t = 2)) (PreH5 : (e0 = (EBinop (op) (e1) (e2)))) (PreH6 : (v = (BinOpID (op)))) (PreH7 : (retval = 0)),
  (store_expr v_2 e1 )
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
  **  (store_expr v_3 e2 )
|--
  “ (0 = (expr_eval (e0) (l))) ”
  &&  (store_expr e_pre e0 )
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
) ∨
(
forall (l: List Int) (e0: expr) (e_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval = (expr_eval (e1) (l)))) (PreH6 : (v = 11)) (PreH7 : (safe_eval e0 l )) (PreH8 : (e_t = 2)) (PreH9 : (e0 = (EBinop (op) (e1) (e2)))) (PreH10 : (v = (BinOpID (op)))) (PreH11 : (retval = 0)),
  (store_expr v_2 e1 )
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
  **  (store_expr v_3 e2 )
|--
  “ (0 = (expr_eval (e0) (l))) ”
  &&  (store_expr e_pre e0 )
)

noncomputable def eval_return_wit_25 : Prop :=
(
forall (l: List Int) (e0: expr) (e_pre: Int) (var_value_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (retval_2: Int) (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v = 11)) (PreH4 : (safe_eval e0 l )) (PreH5 : (e_t = 2)) (PreH6 : (e0 = (EBinop (op) (e1) (e2)))) (PreH7 : (v = (BinOpID (op)))) (PreH8 : (retval ≠ 0)) (PreH9 : (retval_2 = 0)),
  (store_expr v_3 e2 )
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
  **  (store_expr v_2 e1 )
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
|--
  “ (0 = (expr_eval (e0) (l))) ”
  &&  (store_expr e_pre e0 )
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
) ∨
(
forall (l: List Int) (e0: expr) (e_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (retval_2: Int) (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval_2 = (expr_eval (e2) (l)))) (PreH6 : (retval = (expr_eval (e1) (l)))) (PreH7 : (v = 11)) (PreH8 : (safe_eval e0 l )) (PreH9 : (e_t = 2)) (PreH10 : (e0 = (EBinop (op) (e1) (e2)))) (PreH11 : (v = (BinOpID (op)))) (PreH12 : (retval ≠ 0)) (PreH13 : (retval_2 = 0)),
  (store_expr v_3 e2 )
  **  (store_expr v_2 e1 )
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
|--
  “ (0 = (expr_eval (e0) (l))) ”
  &&  (store_expr e_pre e0 )
)

noncomputable def eval_return_wit_26 : Prop :=
(
forall (l: List Int) (e0: expr) (e_pre: Int) (var_value_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (retval_2: Int) (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v = 11)) (PreH4 : (safe_eval e0 l )) (PreH5 : (e_t = 2)) (PreH6 : (e0 = (EBinop (op) (e1) (e2)))) (PreH7 : (v = (BinOpID (op)))) (PreH8 : (retval ≠ 0)) (PreH9 : (retval_2 ≠ 0)),
  (store_expr v_3 e2 )
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
  **  (store_expr v_2 e1 )
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
|--
  “ (1 = (expr_eval (e0) (l))) ”
  &&  (store_expr e_pre e0 )
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
) ∨
(
forall (l: List Int) (e0: expr) (e_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (retval_2: Int) (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval_2 = (expr_eval (e2) (l)))) (PreH6 : (retval = (expr_eval (e1) (l)))) (PreH7 : (v = 11)) (PreH8 : (safe_eval e0 l )) (PreH9 : (e_t = 2)) (PreH10 : (e0 = (EBinop (op) (e1) (e2)))) (PreH11 : (v = (BinOpID (op)))) (PreH12 : (retval ≠ 0)) (PreH13 : (retval_2 ≠ 0)),
  (store_expr v_3 e2 )
  **  (store_expr v_2 e1 )
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
|--
  “ (1 = (expr_eval (e0) (l))) ”
  &&  (store_expr e_pre e0 )
)

noncomputable def eval_return_wit_27 : Prop :=
(
forall (l: List Int) (e0: expr) (e_pre: Int) (var_value_pre: Int) (n: Int) (e_t: Int) (PreH1 : (safe_eval e0 l )) (PreH2 : (0 <= n)) (PreH3 : (n < 100)) (PreH4 : (e_t = 1)) (PreH5 : (e0 = (EVar (n)))),
  (naive_C_Rules.IntArray.full var_value_pre 100 l )
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "VAR") .ₛ "name"))) # INT  |-> n)
|--
  “ ((Znth n l 0) = (expr_eval (e0) (l))) ”
  &&  (store_expr e_pre e0 )
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
) ∨
(
forall (l: List Int) (e0: expr) (e_pre: Int) (n: Int) (e_t: Int) (PreH1 : (n <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (n >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (safe_eval e0 l )) (PreH6 : (0 <= n)) (PreH7 : (n < 100)) (PreH8 : (e_t = 1)) (PreH9 : (e0 = (EVar (n)))),
  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "VAR") .ₛ "name"))) # INT  |-> n)
|--
  “ ((Znth n l 0) = (expr_eval (e0) (l))) ”
  &&  (store_expr e_pre e0 )
)

noncomputable def eval_return_wit_28 : Prop :=
(
forall (l: List Int) (e0: expr) (e_pre: Int) (var_value_pre: Int) (n: Int) (e_t: Int) (PreH1 : (safe_eval e0 l )) (PreH2 : (e_t = 0)) (PreH3 : (e0 = (EConst (n)))),
  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "CONST") .ₛ "value"))) # INT  |-> n)
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
|--
  “ (n = (expr_eval (e0) (l))) ”
  &&  (store_expr e_pre e0 )
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
) ∨
(
forall (l: List Int) (e0: expr) (e_pre: Int) (n: Int) (e_t: Int) (PreH1 : (n <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (n >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (safe_eval e0 l )) (PreH6 : (e_t = 0)) (PreH7 : (e0 = (EConst (n)))),
  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "CONST") .ₛ "value"))) # INT  |-> n)
|--
  “ (n = (expr_eval (e0) (l))) ”
  &&  (store_expr e_pre e0 )
)

noncomputable def eval_partial_solve_wit_2_pure : Prop :=
(
forall (l: List Int) (e0: expr) (e_pre: Int) (var_value_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (PreH1 : (v = 11)) (PreH2 : (safe_eval e0 l )) (PreH3 : (e_t = 2)) (PreH4 : (e0 = (EBinop (op) (e1) (e2)))) (PreH5 : (v = (BinOpID (op)))),
  ((( &( "e" ) )) # PTR  |-> e_pre)
  **  ((( &( "var_value" ) )) # PTR  |-> var_value_pre)
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  (store_expr v_2 e1 )
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
  **  (store_expr v_3 e2 )
|--
  “ (safe_eval e1 l ) ”
) ∨
(
forall (l: List Int) (e0: expr) (e_pre: Int) (var_value_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (v = 11)) (PreH6 : (safe_eval e0 l )) (PreH7 : (e_t = 2)) (PreH8 : (e0 = (EBinop (op) (e1) (e2)))) (PreH9 : (v = (BinOpID (op)))),
  ((( &( "e" ) )) # PTR  |-> e_pre)
  **  ((( &( "var_value" ) )) # PTR  |-> var_value_pre)
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  (store_expr v_2 e1 )
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
  **  (store_expr v_3 e2 )
|--
  “ (safe_eval e1 l ) ”
)

noncomputable def eval_partial_solve_wit_3_pure : Prop :=
(
forall (l: List Int) (e0: expr) (e_pre: Int) (var_value_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (PreH1 : (retval = (expr_eval (e1) (l)))) (PreH2 : (v = 11)) (PreH3 : (safe_eval e0 l )) (PreH4 : (e_t = 2)) (PreH5 : (e0 = (EBinop (op) (e1) (e2)))) (PreH6 : (v = (BinOpID (op)))) (PreH7 : (retval ≠ 0)),
  (store_expr v_2 e1 )
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
  **  ((( &( "e" ) )) # PTR  |-> e_pre)
  **  ((( &( "var_value" ) )) # PTR  |-> var_value_pre)
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
  **  (store_expr v_3 e2 )
|--
  “ (safe_eval e2 l ) ”
) ∨
(
forall (l: List Int) (e0: expr) (e_pre: Int) (var_value_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval = (expr_eval (e1) (l)))) (PreH6 : (v = 11)) (PreH7 : (safe_eval e0 l )) (PreH8 : (e_t = 2)) (PreH9 : (e0 = (EBinop (op) (e1) (e2)))) (PreH10 : (v = (BinOpID (op)))) (PreH11 : (retval ≠ 0)),
  (store_expr v_2 e1 )
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
  **  ((( &( "e" ) )) # PTR  |-> e_pre)
  **  ((( &( "var_value" ) )) # PTR  |-> var_value_pre)
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
  **  (store_expr v_3 e2 )
|--
  “ (safe_eval e2 l ) ”
)

noncomputable def eval_partial_solve_wit_4_pure : Prop :=
(
forall (l: List Int) (e0: expr) (e_pre: Int) (var_value_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (PreH1 : (v = 12)) (PreH2 : (v ≠ 11)) (PreH3 : (safe_eval e0 l )) (PreH4 : (e_t = 2)) (PreH5 : (e0 = (EBinop (op) (e1) (e2)))) (PreH6 : (v = (BinOpID (op)))),
  ((( &( "e" ) )) # PTR  |-> e_pre)
  **  ((( &( "var_value" ) )) # PTR  |-> var_value_pre)
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  (store_expr v_2 e1 )
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
  **  (store_expr v_3 e2 )
|--
  “ (safe_eval e1 l ) ”
) ∨
(
forall (l: List Int) (e0: expr) (e_pre: Int) (var_value_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (v = 12)) (PreH6 : (v ≠ 11)) (PreH7 : (safe_eval e0 l )) (PreH8 : (e_t = 2)) (PreH9 : (e0 = (EBinop (op) (e1) (e2)))) (PreH10 : (v = (BinOpID (op)))),
  ((( &( "e" ) )) # PTR  |-> e_pre)
  **  ((( &( "var_value" ) )) # PTR  |-> var_value_pre)
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  (store_expr v_2 e1 )
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
  **  (store_expr v_3 e2 )
|--
  “ (safe_eval e1 l ) ”
)

noncomputable def eval_partial_solve_wit_5_pure : Prop :=
(
forall (l: List Int) (e0: expr) (e_pre: Int) (var_value_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (PreH1 : (retval = (expr_eval (e1) (l)))) (PreH2 : (v = 12)) (PreH3 : (v ≠ 11)) (PreH4 : (safe_eval e0 l )) (PreH5 : (e_t = 2)) (PreH6 : (e0 = (EBinop (op) (e1) (e2)))) (PreH7 : (v = (BinOpID (op)))) (PreH8 : (retval = 0)),
  (store_expr v_2 e1 )
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
  **  ((( &( "e" ) )) # PTR  |-> e_pre)
  **  ((( &( "var_value" ) )) # PTR  |-> var_value_pre)
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
  **  (store_expr v_3 e2 )
|--
  “ (safe_eval e2 l ) ”
) ∨
(
forall (l: List Int) (e0: expr) (e_pre: Int) (var_value_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval = (expr_eval (e1) (l)))) (PreH6 : (v = 12)) (PreH7 : (v ≠ 11)) (PreH8 : (safe_eval e0 l )) (PreH9 : (e_t = 2)) (PreH10 : (e0 = (EBinop (op) (e1) (e2)))) (PreH11 : (v = (BinOpID (op)))) (PreH12 : (retval = 0)),
  (store_expr v_2 e1 )
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
  **  ((( &( "e" ) )) # PTR  |-> e_pre)
  **  ((( &( "var_value" ) )) # PTR  |-> var_value_pre)
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
  **  (store_expr v_3 e2 )
|--
  “ (safe_eval e2 l ) ”
)

noncomputable def eval_partial_solve_wit_6_pure : Prop :=
(
forall (l: List Int) (e0: expr) (e_pre: Int) (var_value_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (PreH1 : (v ≠ 12)) (PreH2 : (v ≠ 11)) (PreH3 : (safe_eval e0 l )) (PreH4 : (e_t = 2)) (PreH5 : (e0 = (EBinop (op) (e1) (e2)))) (PreH6 : (v = (BinOpID (op)))),
  ((( &( "left_val" ) )) # INT  |->_)
  **  ((( &( "e" ) )) # PTR  |-> e_pre)
  **  ((( &( "var_value" ) )) # PTR  |-> var_value_pre)
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  (store_expr v_2 e1 )
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
  **  (store_expr v_3 e2 )
|--
  “ (safe_eval e1 l ) ”
) ∨
(
forall (l: List Int) (e0: expr) (e_pre: Int) (var_value_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (v ≠ 12)) (PreH6 : (v ≠ 11)) (PreH7 : (safe_eval e0 l )) (PreH8 : (e_t = 2)) (PreH9 : (e0 = (EBinop (op) (e1) (e2)))) (PreH10 : (v = (BinOpID (op)))),
  ((( &( "left_val" ) )) # INT  |->_)
  **  ((( &( "e" ) )) # PTR  |-> e_pre)
  **  ((( &( "var_value" ) )) # PTR  |-> var_value_pre)
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  (store_expr v_2 e1 )
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
  **  (store_expr v_3 e2 )
|--
  “ (safe_eval e1 l ) ”
)

noncomputable def eval_partial_solve_wit_7_pure : Prop :=
(
forall (l: List Int) (e0: expr) (e_pre: Int) (var_value_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (PreH1 : (retval = (expr_eval (e1) (l)))) (PreH2 : (v ≠ 12)) (PreH3 : (v ≠ 11)) (PreH4 : (safe_eval e0 l )) (PreH5 : (e_t = 2)) (PreH6 : (e0 = (EBinop (op) (e1) (e2)))) (PreH7 : (v = (BinOpID (op)))),
  ((( &( "right_val" ) )) # INT  |->_)
  **  (store_expr v_2 e1 )
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
  **  ((( &( "left_val" ) )) # INT  |-> retval)
  **  ((( &( "e" ) )) # PTR  |-> e_pre)
  **  ((( &( "var_value" ) )) # PTR  |-> var_value_pre)
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
  **  (store_expr v_3 e2 )
|--
  “ (safe_eval e2 l ) ”
) ∨
(
forall (l: List Int) (e0: expr) (e_pre: Int) (var_value_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (retval <= INT_MAX)) (PreH4 : (v >= INT_MIN)) (PreH5 : (e_t >= INT_MIN)) (PreH6 : (retval >= INT_MIN)) (PreH7 : (retval = (expr_eval (e1) (l)))) (PreH8 : (v ≠ 12)) (PreH9 : (v ≠ 11)) (PreH10 : (safe_eval e0 l )) (PreH11 : (e_t = 2)) (PreH12 : (e0 = (EBinop (op) (e1) (e2)))) (PreH13 : (v = (BinOpID (op)))),
  ((( &( "right_val" ) )) # INT  |->_)
  **  (store_expr v_2 e1 )
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
  **  ((( &( "left_val" ) )) # INT  |-> retval)
  **  ((( &( "e" ) )) # PTR  |-> e_pre)
  **  ((( &( "var_value" ) )) # PTR  |-> var_value_pre)
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
  **  (store_expr v_3 e2 )
|--
  “ (safe_eval e2 l ) ”
)

noncomputable def eval_partial_solve_wit_8_pure : Prop :=
(
forall (l: List Int) (e0: expr) (e_pre: Int) (var_value_pre: Int) (op: unop) (e1: expr) (e_t: Int) (v: Int) (v_2: Int) (PreH1 : (v = 1)) (PreH2 : (safe_eval e0 l )) (PreH3 : (e_t = 3)) (PreH4 : (e0 = (EUnop (op) (e1)))) (PreH5 : (v = (UnOpID (op)))),
  ((( &( "e" ) )) # PTR  |-> e_pre)
  **  ((( &( "var_value" ) )) # PTR  |-> var_value_pre)
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "UNOP") .ₛ "op"))) # INT  |-> v)
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "UNOP") .ₛ "arg"))) # PTR  |-> v_2)
  **  (store_expr v_2 e1 )
|--
  “ (safe_eval e1 l ) ”
) ∨
(
forall (l: List Int) (e0: expr) (e_pre: Int) (var_value_pre: Int) (op: unop) (e1: expr) (e_t: Int) (v: Int) (v_2: Int) (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (v = 1)) (PreH6 : (safe_eval e0 l )) (PreH7 : (e_t = 3)) (PreH8 : (e0 = (EUnop (op) (e1)))) (PreH9 : (v = (UnOpID (op)))),
  ((( &( "e" ) )) # PTR  |-> e_pre)
  **  ((( &( "var_value" ) )) # PTR  |-> var_value_pre)
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "UNOP") .ₛ "op"))) # INT  |-> v)
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "UNOP") .ₛ "arg"))) # PTR  |-> v_2)
  **  (store_expr v_2 e1 )
|--
  “ (safe_eval e1 l ) ”
)

noncomputable def eval_partial_solve_wit_9_pure : Prop :=
(
forall (l: List Int) (e0: expr) (e_pre: Int) (var_value_pre: Int) (op: unop) (e1: expr) (e_t: Int) (v: Int) (v_2: Int) (PreH1 : (v ≠ 1)) (PreH2 : (safe_eval e0 l )) (PreH3 : (e_t = 3)) (PreH4 : (e0 = (EUnop (op) (e1)))) (PreH5 : (v = (UnOpID (op)))),
  ((( &( "e" ) )) # PTR  |-> e_pre)
  **  ((( &( "var_value" ) )) # PTR  |-> var_value_pre)
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "UNOP") .ₛ "op"))) # INT  |-> v)
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "UNOP") .ₛ "arg"))) # PTR  |-> v_2)
  **  (store_expr v_2 e1 )
|--
  “ (safe_eval e1 l ) ”
) ∨
(
forall (l: List Int) (e0: expr) (e_pre: Int) (var_value_pre: Int) (op: unop) (e1: expr) (e_t: Int) (v: Int) (v_2: Int) (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (v ≠ 1)) (PreH6 : (safe_eval e0 l )) (PreH7 : (e_t = 3)) (PreH8 : (e0 = (EUnop (op) (e1)))) (PreH9 : (v = (UnOpID (op)))),
  ((( &( "e" ) )) # PTR  |-> e_pre)
  **  ((( &( "var_value" ) )) # PTR  |-> var_value_pre)
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "UNOP") .ₛ "op"))) # INT  |-> v)
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "UNOP") .ₛ "arg"))) # PTR  |-> v_2)
  **  (store_expr v_2 e1 )
|--
  “ (safe_eval e1 l ) ”
)

noncomputable def eval_safety_wit_1 : Prop :=
forall (l: List Int) (e0: expr) (e_pre: Int) (var_value_pre: Int) (e_t: Int) (PreH1 : (safe_eval e0 l )),
  ((( &( "e" ) )) # PTR  |-> e_pre)
  **  ((( &( "var_value" ) )) # PTR  |-> var_value_pre)
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  (store_expr_aux e_pre e_t e0 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”

noncomputable def eval_safety_wit_2 : Prop :=
forall (l: List Int) (e0: expr) (e_pre: Int) (var_value_pre: Int) (e_t: Int) (PreH1 : (safe_eval e0 l )) (PreH2 : (0 ≠ e_t)),
  ((( &( "e" ) )) # PTR  |-> e_pre)
  **  ((( &( "var_value" ) )) # PTR  |-> var_value_pre)
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  (store_expr_aux e_pre e_t e0 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”

noncomputable def eval_safety_wit_3 : Prop :=
forall (l: List Int) (e0: expr) (e_pre: Int) (var_value_pre: Int) (e_t: Int) (PreH1 : (safe_eval e0 l )) (PreH2 : (0 ≠ e_t)) (PreH3 : (1 ≠ e_t)),
  ((( &( "e" ) )) # PTR  |-> e_pre)
  **  ((( &( "var_value" ) )) # PTR  |-> var_value_pre)
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  (store_expr_aux e_pre e_t e0 )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”

noncomputable def eval_safety_wit_4 : Prop :=
forall (l: List Int) (e0: expr) (e_pre: Int) (var_value_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (PreH1 : (safe_eval e0 l )) (PreH2 : (e_t = 2)) (PreH3 : (e0 = (EBinop (op) (e1) (e2)))) (PreH4 : (v = (BinOpID (op)))),
  ((( &( "e" ) )) # PTR  |-> e_pre)
  **  ((( &( "var_value" ) )) # PTR  |-> var_value_pre)
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  (store_expr v_2 e1 )
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
  **  (store_expr v_3 e2 )
|--
  “ (11 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 11) ”

noncomputable def eval_safety_wit_5 : Prop :=
forall (l: List Int) (e0: expr) (e_pre: Int) (var_value_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (retval_2: Int) (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v = 11)) (PreH4 : (safe_eval e0 l )) (PreH5 : (e_t = 2)) (PreH6 : (e0 = (EBinop (op) (e1) (e2)))) (PreH7 : (v = (BinOpID (op)))) (PreH8 : (retval ≠ 0)) (PreH9 : (retval_2 ≠ 0)),
  (store_expr v_3 e2 )
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
  **  (store_expr v_2 e1 )
  **  ((( &( "e" ) )) # PTR  |-> e_pre)
  **  ((( &( "var_value" ) )) # PTR  |-> var_value_pre)
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”

noncomputable def eval_safety_wit_6 : Prop :=
forall (l: List Int) (e0: expr) (e_pre: Int) (var_value_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (retval_2: Int) (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v = 11)) (PreH4 : (safe_eval e0 l )) (PreH5 : (e_t = 2)) (PreH6 : (e0 = (EBinop (op) (e1) (e2)))) (PreH7 : (v = (BinOpID (op)))) (PreH8 : (retval ≠ 0)) (PreH9 : (retval_2 = 0)),
  (store_expr v_3 e2 )
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
  **  (store_expr v_2 e1 )
  **  ((( &( "e" ) )) # PTR  |-> e_pre)
  **  ((( &( "var_value" ) )) # PTR  |-> var_value_pre)
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”

noncomputable def eval_safety_wit_7 : Prop :=
forall (l: List Int) (e0: expr) (e_pre: Int) (var_value_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (PreH1 : (retval = (expr_eval (e1) (l)))) (PreH2 : (v = 11)) (PreH3 : (safe_eval e0 l )) (PreH4 : (e_t = 2)) (PreH5 : (e0 = (EBinop (op) (e1) (e2)))) (PreH6 : (v = (BinOpID (op)))) (PreH7 : (retval = 0)),
  (store_expr v_2 e1 )
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
  **  ((( &( "e" ) )) # PTR  |-> e_pre)
  **  ((( &( "var_value" ) )) # PTR  |-> var_value_pre)
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
  **  (store_expr v_3 e2 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”

noncomputable def eval_safety_wit_8 : Prop :=
forall (l: List Int) (e0: expr) (e_pre: Int) (var_value_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (PreH1 : (v ≠ 11)) (PreH2 : (safe_eval e0 l )) (PreH3 : (e_t = 2)) (PreH4 : (e0 = (EBinop (op) (e1) (e2)))) (PreH5 : (v = (BinOpID (op)))),
  ((( &( "e" ) )) # PTR  |-> e_pre)
  **  ((( &( "var_value" ) )) # PTR  |-> var_value_pre)
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  (store_expr v_2 e1 )
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
  **  (store_expr v_3 e2 )
|--
  “ (12 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 12) ”

noncomputable def eval_safety_wit_9 : Prop :=
forall (l: List Int) (e0: expr) (e_pre: Int) (var_value_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (PreH1 : (retval = (expr_eval (e1) (l)))) (PreH2 : (v = 12)) (PreH3 : (v ≠ 11)) (PreH4 : (safe_eval e0 l )) (PreH5 : (e_t = 2)) (PreH6 : (e0 = (EBinop (op) (e1) (e2)))) (PreH7 : (v = (BinOpID (op)))) (PreH8 : (retval ≠ 0)),
  (store_expr v_2 e1 )
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
  **  ((( &( "e" ) )) # PTR  |-> e_pre)
  **  ((( &( "var_value" ) )) # PTR  |-> var_value_pre)
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
  **  (store_expr v_3 e2 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”

noncomputable def eval_safety_wit_10 : Prop :=
forall (l: List Int) (e0: expr) (e_pre: Int) (var_value_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (retval_2: Int) (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v = 12)) (PreH4 : (v ≠ 11)) (PreH5 : (safe_eval e0 l )) (PreH6 : (e_t = 2)) (PreH7 : (e0 = (EBinop (op) (e1) (e2)))) (PreH8 : (v = (BinOpID (op)))) (PreH9 : (retval = 0)) (PreH10 : (retval_2 ≠ 0)),
  (store_expr v_3 e2 )
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
  **  (store_expr v_2 e1 )
  **  ((( &( "e" ) )) # PTR  |-> e_pre)
  **  ((( &( "var_value" ) )) # PTR  |-> var_value_pre)
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”

noncomputable def eval_safety_wit_11 : Prop :=
forall (l: List Int) (e0: expr) (e_pre: Int) (var_value_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (retval_2: Int) (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v = 12)) (PreH4 : (v ≠ 11)) (PreH5 : (safe_eval e0 l )) (PreH6 : (e_t = 2)) (PreH7 : (e0 = (EBinop (op) (e1) (e2)))) (PreH8 : (v = (BinOpID (op)))) (PreH9 : (retval = 0)) (PreH10 : (retval_2 = 0)),
  (store_expr v_3 e2 )
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
  **  (store_expr v_2 e1 )
  **  ((( &( "e" ) )) # PTR  |-> e_pre)
  **  ((( &( "var_value" ) )) # PTR  |-> var_value_pre)
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”

noncomputable def eval_safety_wit_12 : Prop :=
forall (l: List Int) (e0: expr) (e_pre: Int) (var_value_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (retval_2: Int) (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v ≠ 12)) (PreH4 : (v ≠ 11)) (PreH5 : (safe_eval e0 l )) (PreH6 : (e_t = 2)) (PreH7 : (e0 = (EBinop (op) (e1) (e2)))) (PreH8 : (v = (BinOpID (op)))),
  (store_expr v_3 e2 )
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
  **  ((( &( "right_val" ) )) # INT  |-> retval_2)
  **  (store_expr v_2 e1 )
  **  ((( &( "left_val" ) )) # INT  |-> retval)
  **  ((( &( "e" ) )) # PTR  |-> e_pre)
  **  ((( &( "var_value" ) )) # PTR  |-> var_value_pre)
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”

noncomputable def eval_safety_wit_13_split_goal_1 : Prop :=
forall (l: List Int) (e0: expr) (e_pre: Int) (var_value_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (retval_2: Int) (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v ≠ 12)) (PreH4 : (v ≠ 11)) (PreH5 : (safe_eval e0 l )) (PreH6 : (e_t = 2)) (PreH7 : (e0 = (EBinop (op) (e1) (e2)))) (PreH8 : (v = (BinOpID (op)))) (PreH9 : (0 = v)),
  (store_expr v_3 e2 )
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
  **  ((( &( "right_val" ) )) # INT  |-> retval_2)
  **  (store_expr v_2 e1 )
  **  ((( &( "left_val" ) )) # INT  |-> retval)
  **  ((( &( "e" ) )) # PTR  |-> e_pre)
  **  ((( &( "var_value" ) )) # PTR  |-> var_value_pre)
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
|--
  “ ((retval + retval_2 ) <= INT_MAX) ”

noncomputable def eval_safety_wit_13_split_goal_2 : Prop :=
forall (l: List Int) (e0: expr) (e_pre: Int) (var_value_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (retval_2: Int) (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v ≠ 12)) (PreH4 : (v ≠ 11)) (PreH5 : (safe_eval e0 l )) (PreH6 : (e_t = 2)) (PreH7 : (e0 = (EBinop (op) (e1) (e2)))) (PreH8 : (v = (BinOpID (op)))) (PreH9 : (0 = v)),
  (store_expr v_3 e2 )
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
  **  ((( &( "right_val" ) )) # INT  |-> retval_2)
  **  (store_expr v_2 e1 )
  **  ((( &( "left_val" ) )) # INT  |-> retval)
  **  ((( &( "e" ) )) # PTR  |-> e_pre)
  **  ((( &( "var_value" ) )) # PTR  |-> var_value_pre)
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
|--
  “ ((INT_MIN) <= (retval + retval_2 )) ”

noncomputable def eval_safety_wit_14 : Prop :=
forall (l: List Int) (e0: expr) (e_pre: Int) (var_value_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (retval_2: Int) (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v ≠ 12)) (PreH4 : (v ≠ 11)) (PreH5 : (safe_eval e0 l )) (PreH6 : (e_t = 2)) (PreH7 : (e0 = (EBinop (op) (e1) (e2)))) (PreH8 : (v = (BinOpID (op)))) (PreH9 : (0 ≠ v)),
  (store_expr v_3 e2 )
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
  **  ((( &( "right_val" ) )) # INT  |-> retval_2)
  **  (store_expr v_2 e1 )
  **  ((( &( "left_val" ) )) # INT  |-> retval)
  **  ((( &( "e" ) )) # PTR  |-> e_pre)
  **  ((( &( "var_value" ) )) # PTR  |-> var_value_pre)
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”

noncomputable def eval_safety_wit_15_split_goal_1 : Prop :=
forall (l: List Int) (e0: expr) (e_pre: Int) (var_value_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (retval_2: Int) (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v ≠ 12)) (PreH4 : (v ≠ 11)) (PreH5 : (safe_eval e0 l )) (PreH6 : (e_t = 2)) (PreH7 : (e0 = (EBinop (op) (e1) (e2)))) (PreH8 : (v = (BinOpID (op)))) (PreH9 : (0 ≠ v)) (PreH10 : (1 = v)),
  (store_expr v_3 e2 )
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
  **  ((( &( "right_val" ) )) # INT  |-> retval_2)
  **  (store_expr v_2 e1 )
  **  ((( &( "left_val" ) )) # INT  |-> retval)
  **  ((( &( "e" ) )) # PTR  |-> e_pre)
  **  ((( &( "var_value" ) )) # PTR  |-> var_value_pre)
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
|--
  “ ((retval - retval_2 ) <= INT_MAX) ”

noncomputable def eval_safety_wit_15_split_goal_2 : Prop :=
forall (l: List Int) (e0: expr) (e_pre: Int) (var_value_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (retval_2: Int) (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v ≠ 12)) (PreH4 : (v ≠ 11)) (PreH5 : (safe_eval e0 l )) (PreH6 : (e_t = 2)) (PreH7 : (e0 = (EBinop (op) (e1) (e2)))) (PreH8 : (v = (BinOpID (op)))) (PreH9 : (0 ≠ v)) (PreH10 : (1 = v)),
  (store_expr v_3 e2 )
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
  **  ((( &( "right_val" ) )) # INT  |-> retval_2)
  **  (store_expr v_2 e1 )
  **  ((( &( "left_val" ) )) # INT  |-> retval)
  **  ((( &( "e" ) )) # PTR  |-> e_pre)
  **  ((( &( "var_value" ) )) # PTR  |-> var_value_pre)
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
|--
  “ ((INT_MIN) <= (retval - retval_2 )) ”

noncomputable def eval_safety_wit_16 : Prop :=
forall (l: List Int) (e0: expr) (e_pre: Int) (var_value_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (retval_2: Int) (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v ≠ 12)) (PreH4 : (v ≠ 11)) (PreH5 : (safe_eval e0 l )) (PreH6 : (e_t = 2)) (PreH7 : (e0 = (EBinop (op) (e1) (e2)))) (PreH8 : (v = (BinOpID (op)))) (PreH9 : (0 ≠ v)) (PreH10 : (1 ≠ v)),
  (store_expr v_3 e2 )
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
  **  ((( &( "right_val" ) )) # INT  |-> retval_2)
  **  (store_expr v_2 e1 )
  **  ((( &( "left_val" ) )) # INT  |-> retval)
  **  ((( &( "e" ) )) # PTR  |-> e_pre)
  **  ((( &( "var_value" ) )) # PTR  |-> var_value_pre)
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”

noncomputable def eval_safety_wit_17_split_goal_1 : Prop :=
forall (l: List Int) (e0: expr) (e_pre: Int) (var_value_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (retval_2: Int) (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v ≠ 12)) (PreH4 : (v ≠ 11)) (PreH5 : (safe_eval e0 l )) (PreH6 : (e_t = 2)) (PreH7 : (e0 = (EBinop (op) (e1) (e2)))) (PreH8 : (v = (BinOpID (op)))) (PreH9 : (0 ≠ v)) (PreH10 : (1 ≠ v)) (PreH11 : (2 = v)),
  (store_expr v_3 e2 )
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
  **  ((( &( "right_val" ) )) # INT  |-> retval_2)
  **  (store_expr v_2 e1 )
  **  ((( &( "left_val" ) )) # INT  |-> retval)
  **  ((( &( "e" ) )) # PTR  |-> e_pre)
  **  ((( &( "var_value" ) )) # PTR  |-> var_value_pre)
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
|--
  “ ((retval * retval_2 ) <= INT_MAX) ”

noncomputable def eval_safety_wit_17_split_goal_2 : Prop :=
forall (l: List Int) (e0: expr) (e_pre: Int) (var_value_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (retval_2: Int) (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v ≠ 12)) (PreH4 : (v ≠ 11)) (PreH5 : (safe_eval e0 l )) (PreH6 : (e_t = 2)) (PreH7 : (e0 = (EBinop (op) (e1) (e2)))) (PreH8 : (v = (BinOpID (op)))) (PreH9 : (0 ≠ v)) (PreH10 : (1 ≠ v)) (PreH11 : (2 = v)),
  (store_expr v_3 e2 )
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
  **  ((( &( "right_val" ) )) # INT  |-> retval_2)
  **  (store_expr v_2 e1 )
  **  ((( &( "left_val" ) )) # INT  |-> retval)
  **  ((( &( "e" ) )) # PTR  |-> e_pre)
  **  ((( &( "var_value" ) )) # PTR  |-> var_value_pre)
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
|--
  “ ((INT_MIN) <= (retval * retval_2 )) ”

noncomputable def eval_safety_wit_18 : Prop :=
forall (l: List Int) (e0: expr) (e_pre: Int) (var_value_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (retval_2: Int) (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v ≠ 12)) (PreH4 : (v ≠ 11)) (PreH5 : (safe_eval e0 l )) (PreH6 : (e_t = 2)) (PreH7 : (e0 = (EBinop (op) (e1) (e2)))) (PreH8 : (v = (BinOpID (op)))) (PreH9 : (0 ≠ v)) (PreH10 : (1 ≠ v)) (PreH11 : (2 ≠ v)),
  (store_expr v_3 e2 )
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
  **  ((( &( "right_val" ) )) # INT  |-> retval_2)
  **  (store_expr v_2 e1 )
  **  ((( &( "left_val" ) )) # INT  |-> retval)
  **  ((( &( "e" ) )) # PTR  |-> e_pre)
  **  ((( &( "var_value" ) )) # PTR  |-> var_value_pre)
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
|--
  “ (3 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 3) ”

noncomputable def eval_safety_wit_19_split_goal_1 : Prop :=
forall (l: List Int) (e0: expr) (e_pre: Int) (var_value_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (retval_2: Int) (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v ≠ 12)) (PreH4 : (v ≠ 11)) (PreH5 : (safe_eval e0 l )) (PreH6 : (e_t = 2)) (PreH7 : (e0 = (EBinop (op) (e1) (e2)))) (PreH8 : (v = (BinOpID (op)))) (PreH9 : (0 ≠ v)) (PreH10 : (1 ≠ v)) (PreH11 : (2 ≠ v)) (PreH12 : (3 = v)),
  (store_expr v_3 e2 )
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
  **  ((( &( "right_val" ) )) # INT  |-> retval_2)
  **  (store_expr v_2 e1 )
  **  ((( &( "left_val" ) )) # INT  |-> retval)
  **  ((( &( "e" ) )) # PTR  |-> e_pre)
  **  ((( &( "var_value" ) )) # PTR  |-> var_value_pre)
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
|--
  “ ((retval ≠ (INT_MIN)) ∨ (retval_2 ≠ (-1))) ”

noncomputable def eval_safety_wit_19_split_goal_2 : Prop :=
forall (l: List Int) (e0: expr) (e_pre: Int) (var_value_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (retval_2: Int) (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v ≠ 12)) (PreH4 : (v ≠ 11)) (PreH5 : (safe_eval e0 l )) (PreH6 : (e_t = 2)) (PreH7 : (e0 = (EBinop (op) (e1) (e2)))) (PreH8 : (v = (BinOpID (op)))) (PreH9 : (0 ≠ v)) (PreH10 : (1 ≠ v)) (PreH11 : (2 ≠ v)) (PreH12 : (3 = v)),
  (store_expr v_3 e2 )
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
  **  ((( &( "right_val" ) )) # INT  |-> retval_2)
  **  (store_expr v_2 e1 )
  **  ((( &( "left_val" ) )) # INT  |-> retval)
  **  ((( &( "e" ) )) # PTR  |-> e_pre)
  **  ((( &( "var_value" ) )) # PTR  |-> var_value_pre)
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
|--
  “ (retval_2 ≠ 0) ”

noncomputable def eval_safety_wit_20 : Prop :=
forall (l: List Int) (e0: expr) (e_pre: Int) (var_value_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (retval_2: Int) (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v ≠ 12)) (PreH4 : (v ≠ 11)) (PreH5 : (safe_eval e0 l )) (PreH6 : (e_t = 2)) (PreH7 : (e0 = (EBinop (op) (e1) (e2)))) (PreH8 : (v = (BinOpID (op)))) (PreH9 : (0 ≠ v)) (PreH10 : (1 ≠ v)) (PreH11 : (2 ≠ v)) (PreH12 : (3 ≠ v)),
  (store_expr v_3 e2 )
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
  **  ((( &( "right_val" ) )) # INT  |-> retval_2)
  **  (store_expr v_2 e1 )
  **  ((( &( "left_val" ) )) # INT  |-> retval)
  **  ((( &( "e" ) )) # PTR  |-> e_pre)
  **  ((( &( "var_value" ) )) # PTR  |-> var_value_pre)
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
|--
  “ (4 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 4) ”

noncomputable def eval_safety_wit_21_split_goal_1 : Prop :=
forall (l: List Int) (e0: expr) (e_pre: Int) (var_value_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (retval_2: Int) (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v ≠ 12)) (PreH4 : (v ≠ 11)) (PreH5 : (safe_eval e0 l )) (PreH6 : (e_t = 2)) (PreH7 : (e0 = (EBinop (op) (e1) (e2)))) (PreH8 : (v = (BinOpID (op)))) (PreH9 : (0 ≠ v)) (PreH10 : (1 ≠ v)) (PreH11 : (2 ≠ v)) (PreH12 : (3 ≠ v)) (PreH13 : (4 = v)),
  (store_expr v_3 e2 )
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
  **  ((( &( "right_val" ) )) # INT  |-> retval_2)
  **  (store_expr v_2 e1 )
  **  ((( &( "left_val" ) )) # INT  |-> retval)
  **  ((( &( "e" ) )) # PTR  |-> e_pre)
  **  ((( &( "var_value" ) )) # PTR  |-> var_value_pre)
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
|--
  “ ((retval ≠ (INT_MIN)) ∨ (retval_2 ≠ (-1))) ”

noncomputable def eval_safety_wit_21_split_goal_2 : Prop :=
forall (l: List Int) (e0: expr) (e_pre: Int) (var_value_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (retval_2: Int) (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v ≠ 12)) (PreH4 : (v ≠ 11)) (PreH5 : (safe_eval e0 l )) (PreH6 : (e_t = 2)) (PreH7 : (e0 = (EBinop (op) (e1) (e2)))) (PreH8 : (v = (BinOpID (op)))) (PreH9 : (0 ≠ v)) (PreH10 : (1 ≠ v)) (PreH11 : (2 ≠ v)) (PreH12 : (3 ≠ v)) (PreH13 : (4 = v)),
  (store_expr v_3 e2 )
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
  **  ((( &( "right_val" ) )) # INT  |-> retval_2)
  **  (store_expr v_2 e1 )
  **  ((( &( "left_val" ) )) # INT  |-> retval)
  **  ((( &( "e" ) )) # PTR  |-> e_pre)
  **  ((( &( "var_value" ) )) # PTR  |-> var_value_pre)
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
|--
  “ (retval_2 ≠ 0) ”

noncomputable def eval_safety_wit_22 : Prop :=
forall (l: List Int) (e0: expr) (e_pre: Int) (var_value_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (retval_2: Int) (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v ≠ 12)) (PreH4 : (v ≠ 11)) (PreH5 : (safe_eval e0 l )) (PreH6 : (e_t = 2)) (PreH7 : (e0 = (EBinop (op) (e1) (e2)))) (PreH8 : (v = (BinOpID (op)))) (PreH9 : (0 ≠ v)) (PreH10 : (1 ≠ v)) (PreH11 : (2 ≠ v)) (PreH12 : (3 ≠ v)) (PreH13 : (4 ≠ v)),
  (store_expr v_3 e2 )
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
  **  ((( &( "right_val" ) )) # INT  |-> retval_2)
  **  (store_expr v_2 e1 )
  **  ((( &( "left_val" ) )) # INT  |-> retval)
  **  ((( &( "e" ) )) # PTR  |-> e_pre)
  **  ((( &( "var_value" ) )) # PTR  |-> var_value_pre)
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
|--
  “ (5 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 5) ”

noncomputable def eval_safety_wit_23 : Prop :=
forall (l: List Int) (e0: expr) (e_pre: Int) (var_value_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (retval_2: Int) (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v ≠ 12)) (PreH4 : (v ≠ 11)) (PreH5 : (safe_eval e0 l )) (PreH6 : (e_t = 2)) (PreH7 : (e0 = (EBinop (op) (e1) (e2)))) (PreH8 : (v = (BinOpID (op)))) (PreH9 : (0 ≠ v)) (PreH10 : (1 ≠ v)) (PreH11 : (2 ≠ v)) (PreH12 : (3 ≠ v)) (PreH13 : (4 ≠ v)) (PreH14 : (5 ≠ v)),
  (store_expr v_3 e2 )
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
  **  ((( &( "right_val" ) )) # INT  |-> retval_2)
  **  (store_expr v_2 e1 )
  **  ((( &( "left_val" ) )) # INT  |-> retval)
  **  ((( &( "e" ) )) # PTR  |-> e_pre)
  **  ((( &( "var_value" ) )) # PTR  |-> var_value_pre)
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
|--
  “ (6 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 6) ”

noncomputable def eval_safety_wit_24 : Prop :=
forall (l: List Int) (e0: expr) (e_pre: Int) (var_value_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (retval_2: Int) (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v ≠ 12)) (PreH4 : (v ≠ 11)) (PreH5 : (safe_eval e0 l )) (PreH6 : (e_t = 2)) (PreH7 : (e0 = (EBinop (op) (e1) (e2)))) (PreH8 : (v = (BinOpID (op)))) (PreH9 : (0 ≠ v)) (PreH10 : (1 ≠ v)) (PreH11 : (2 ≠ v)) (PreH12 : (3 ≠ v)) (PreH13 : (4 ≠ v)) (PreH14 : (5 ≠ v)) (PreH15 : (6 ≠ v)),
  (store_expr v_3 e2 )
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
  **  ((( &( "right_val" ) )) # INT  |-> retval_2)
  **  (store_expr v_2 e1 )
  **  ((( &( "left_val" ) )) # INT  |-> retval)
  **  ((( &( "e" ) )) # PTR  |-> e_pre)
  **  ((( &( "var_value" ) )) # PTR  |-> var_value_pre)
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
|--
  “ (7 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 7) ”

noncomputable def eval_safety_wit_25 : Prop :=
forall (l: List Int) (e0: expr) (e_pre: Int) (var_value_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (retval_2: Int) (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v ≠ 12)) (PreH4 : (v ≠ 11)) (PreH5 : (safe_eval e0 l )) (PreH6 : (e_t = 2)) (PreH7 : (e0 = (EBinop (op) (e1) (e2)))) (PreH8 : (v = (BinOpID (op)))) (PreH9 : (0 ≠ v)) (PreH10 : (1 ≠ v)) (PreH11 : (2 ≠ v)) (PreH12 : (3 ≠ v)) (PreH13 : (4 ≠ v)) (PreH14 : (5 ≠ v)) (PreH15 : (6 ≠ v)) (PreH16 : (7 ≠ v)),
  (store_expr v_3 e2 )
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
  **  ((( &( "right_val" ) )) # INT  |-> retval_2)
  **  (store_expr v_2 e1 )
  **  ((( &( "left_val" ) )) # INT  |-> retval)
  **  ((( &( "e" ) )) # PTR  |-> e_pre)
  **  ((( &( "var_value" ) )) # PTR  |-> var_value_pre)
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
|--
  “ (8 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 8) ”

noncomputable def eval_safety_wit_26 : Prop :=
forall (l: List Int) (e0: expr) (e_pre: Int) (var_value_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (retval_2: Int) (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v ≠ 12)) (PreH4 : (v ≠ 11)) (PreH5 : (safe_eval e0 l )) (PreH6 : (e_t = 2)) (PreH7 : (e0 = (EBinop (op) (e1) (e2)))) (PreH8 : (v = (BinOpID (op)))) (PreH9 : (0 ≠ v)) (PreH10 : (1 ≠ v)) (PreH11 : (2 ≠ v)) (PreH12 : (3 ≠ v)) (PreH13 : (4 ≠ v)) (PreH14 : (5 ≠ v)) (PreH15 : (6 ≠ v)) (PreH16 : (7 ≠ v)) (PreH17 : (8 ≠ v)),
  (store_expr v_3 e2 )
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
  **  ((( &( "right_val" ) )) # INT  |-> retval_2)
  **  (store_expr v_2 e1 )
  **  ((( &( "left_val" ) )) # INT  |-> retval)
  **  ((( &( "e" ) )) # PTR  |-> e_pre)
  **  ((( &( "var_value" ) )) # PTR  |-> var_value_pre)
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
|--
  “ (9 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 9) ”

noncomputable def eval_safety_wit_27 : Prop :=
forall (l: List Int) (e0: expr) (e_pre: Int) (var_value_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (retval_2: Int) (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v ≠ 12)) (PreH4 : (v ≠ 11)) (PreH5 : (safe_eval e0 l )) (PreH6 : (e_t = 2)) (PreH7 : (e0 = (EBinop (op) (e1) (e2)))) (PreH8 : (v = (BinOpID (op)))) (PreH9 : (0 ≠ v)) (PreH10 : (1 ≠ v)) (PreH11 : (2 ≠ v)) (PreH12 : (3 ≠ v)) (PreH13 : (4 ≠ v)) (PreH14 : (5 ≠ v)) (PreH15 : (6 ≠ v)) (PreH16 : (7 ≠ v)) (PreH17 : (8 ≠ v)) (PreH18 : (9 ≠ v)),
  (store_expr v_3 e2 )
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
  **  ((( &( "right_val" ) )) # INT  |-> retval_2)
  **  (store_expr v_2 e1 )
  **  ((( &( "left_val" ) )) # INT  |-> retval)
  **  ((( &( "e" ) )) # PTR  |-> e_pre)
  **  ((( &( "var_value" ) )) # PTR  |-> var_value_pre)
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
|--
  “ (10 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 10) ”

noncomputable def eval_safety_wit_28_split_goal_1 : Prop :=
forall (l: List Int) (e0: expr) (e_pre: Int) (var_value_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (retval_2: Int) (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v ≠ 12)) (PreH4 : (v ≠ 11)) (PreH5 : (safe_eval e0 l )) (PreH6 : (e_t = 2)) (PreH7 : (e0 = (EBinop (op) (e1) (e2)))) (PreH8 : (v = (BinOpID (op)))) (PreH9 : (0 ≠ v)) (PreH10 : (1 ≠ v)) (PreH11 : (2 ≠ v)) (PreH12 : (3 ≠ v)) (PreH13 : (4 ≠ v)) (PreH14 : (5 ≠ v)) (PreH15 : (6 ≠ v)) (PreH16 : (7 ≠ v)) (PreH17 : (8 ≠ v)) (PreH18 : (9 ≠ v)) (PreH19 : (10 ≠ v)),
  (store_expr v_3 e2 )
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
  **  ((( &( "right_val" ) )) # INT  |-> retval_2)
  **  (store_expr v_2 e1 )
  **  ((( &( "left_val" ) )) # INT  |-> retval)
  **  ((( &( "e" ) )) # PTR  |-> e_pre)
  **  ((( &( "var_value" ) )) # PTR  |-> var_value_pre)
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
|--
  “ False ”

noncomputable def eval_safety_wit_29 : Prop :=
forall (l: List Int) (e0: expr) (e_pre: Int) (var_value_pre: Int) (e_t: Int) (PreH1 : (safe_eval e0 l )) (PreH2 : (0 ≠ e_t)) (PreH3 : (1 ≠ e_t)) (PreH4 : (2 ≠ e_t)),
  ((( &( "e" ) )) # PTR  |-> e_pre)
  **  ((( &( "var_value" ) )) # PTR  |-> var_value_pre)
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  (store_expr_aux e_pre e_t e0 )
|--
  “ (3 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 3) ”

noncomputable def eval_safety_wit_30 : Prop :=
forall (l: List Int) (e0: expr) (e_pre: Int) (var_value_pre: Int) (op: unop) (e1: expr) (e_t: Int) (v: Int) (v_2: Int) (PreH1 : (safe_eval e0 l )) (PreH2 : (e_t = 3)) (PreH3 : (e0 = (EUnop (op) (e1)))) (PreH4 : (v = (UnOpID (op)))),
  ((( &( "e" ) )) # PTR  |-> e_pre)
  **  ((( &( "var_value" ) )) # PTR  |-> var_value_pre)
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "UNOP") .ₛ "op"))) # INT  |-> v)
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "UNOP") .ₛ "arg"))) # PTR  |-> v_2)
  **  (store_expr v_2 e1 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”

noncomputable def eval_safety_wit_31_split_goal_1 : Prop :=
forall (l: List Int) (e0: expr) (e_pre: Int) (var_value_pre: Int) (op: unop) (e1: expr) (e_t: Int) (v: Int) (v_2: Int) (retval: Int) (PreH1 : (retval = (expr_eval (e1) (l)))) (PreH2 : (v ≠ 1)) (PreH3 : (safe_eval e0 l )) (PreH4 : (e_t = 3)) (PreH5 : (e0 = (EUnop (op) (e1)))) (PreH6 : (v = (UnOpID (op)))),
  (store_expr v_2 e1 )
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
  **  ((( &( "e" ) )) # PTR  |-> e_pre)
  **  ((( &( "var_value" ) )) # PTR  |-> var_value_pre)
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "UNOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "UNOP") .ₛ "arg"))) # PTR  |-> v_2)
|--
  “ (retval ≠ (INT_MIN)) ”

noncomputable def eval_safety_wit_32_split_goal_1 : Prop :=
forall (l: List Int) (e0: expr) (e_pre: Int) (var_value_pre: Int) (e_t: Int) (PreH1 : (safe_eval e0 l )) (PreH2 : (0 ≠ e_t)) (PreH3 : (1 ≠ e_t)) (PreH4 : (2 ≠ e_t)) (PreH5 : (3 ≠ e_t)),
  ((( &( "e" ) )) # PTR  |-> e_pre)
  **  ((( &( "var_value" ) )) # PTR  |-> var_value_pre)
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  (store_expr_aux e_pre e_t e0 )
|--
  “ False ”

noncomputable def eval_return_wit_1_split_goal_1 : Prop :=
forall (l: List Int) (e0: expr) (e_pre: Int) (op: unop) (e1: expr) (e_t: Int) (v: Int) (v_2: Int) (retval: Int) (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval = (expr_eval (e1) (l)))) (PreH6 : (v ≠ 1)) (PreH7 : (safe_eval e0 l )) (PreH8 : (e_t = 3)) (PreH9 : (e0 = (EUnop (op) (e1)))) (PreH10 : (v = (UnOpID (op)))),
  (store_expr v_2 e1 )
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "UNOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "UNOP") .ₛ "arg"))) # PTR  |-> v_2)
|--
  “ ((-retval) = (expr_eval (e0) (l))) ”

noncomputable def eval_return_wit_1_split_goal_spatial : Prop :=
forall (l: List Int) (e0: expr) (e_pre: Int) (op: unop) (e1: expr) (e_t: Int) (v: Int) (v_2: Int) (retval: Int) (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval = (expr_eval (e1) (l)))) (PreH6 : (v ≠ 1)) (PreH7 : (safe_eval e0 l )) (PreH8 : (e_t = 3)) (PreH9 : (e0 = (EUnop (op) (e1)))) (PreH10 : (v = (UnOpID (op)))),
  (store_expr v_2 e1 )
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "UNOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "UNOP") .ₛ "arg"))) # PTR  |-> v_2)
|--
  (store_expr e_pre e0 )

noncomputable def eval_return_wit_2_split_goal_1 : Prop :=
forall (l: List Int) (e0: expr) (e_pre: Int) (op: unop) (e1: expr) (e_t: Int) (v: Int) (v_2: Int) (retval: Int) (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval ≠ 0)) (PreH6 : (retval = (expr_eval (e1) (l)))) (PreH7 : (v = 1)) (PreH8 : (safe_eval e0 l )) (PreH9 : (e_t = 3)) (PreH10 : (e0 = (EUnop (op) (e1)))) (PreH11 : (v = (UnOpID (op)))),
  (store_expr v_2 e1 )
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "UNOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "UNOP") .ₛ "arg"))) # PTR  |-> v_2)
|--
  “ (0 = (expr_eval (e0) (l))) ”

noncomputable def eval_return_wit_2_split_goal_spatial : Prop :=
forall (l: List Int) (e0: expr) (e_pre: Int) (op: unop) (e1: expr) (e_t: Int) (v: Int) (v_2: Int) (retval: Int) (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval ≠ 0)) (PreH6 : (retval = (expr_eval (e1) (l)))) (PreH7 : (v = 1)) (PreH8 : (safe_eval e0 l )) (PreH9 : (e_t = 3)) (PreH10 : (e0 = (EUnop (op) (e1)))) (PreH11 : (v = (UnOpID (op)))),
  (store_expr v_2 e1 )
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "UNOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "UNOP") .ₛ "arg"))) # PTR  |-> v_2)
|--
  (store_expr e_pre e0 )

noncomputable def eval_return_wit_3_split_goal_1 : Prop :=
forall (l: List Int) (e0: expr) (e_pre: Int) (op: unop) (e1: expr) (e_t: Int) (v: Int) (v_2: Int) (retval: Int) (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval = 0)) (PreH6 : (retval = (expr_eval (e1) (l)))) (PreH7 : (v = 1)) (PreH8 : (safe_eval e0 l )) (PreH9 : (e_t = 3)) (PreH10 : (e0 = (EUnop (op) (e1)))) (PreH11 : (v = (UnOpID (op)))),
  (store_expr v_2 e1 )
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "UNOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "UNOP") .ₛ "arg"))) # PTR  |-> v_2)
|--
  “ (1 = (expr_eval (e0) (l))) ”

noncomputable def eval_return_wit_3_split_goal_spatial : Prop :=
forall (l: List Int) (e0: expr) (e_pre: Int) (op: unop) (e1: expr) (e_t: Int) (v: Int) (v_2: Int) (retval: Int) (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval = 0)) (PreH6 : (retval = (expr_eval (e1) (l)))) (PreH7 : (v = 1)) (PreH8 : (safe_eval e0 l )) (PreH9 : (e_t = 3)) (PreH10 : (e0 = (EUnop (op) (e1)))) (PreH11 : (v = (UnOpID (op)))),
  (store_expr v_2 e1 )
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "UNOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "UNOP") .ₛ "arg"))) # PTR  |-> v_2)
|--
  (store_expr e_pre e0 )

noncomputable def eval_return_wit_4_split_goal_1 : Prop :=
forall (l: List Int) (e0: expr) (e_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (retval_2: Int) (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval = retval_2)) (PreH6 : (retval_2 = (expr_eval (e2) (l)))) (PreH7 : (retval = (expr_eval (e1) (l)))) (PreH8 : (v ≠ 12)) (PreH9 : (v ≠ 11)) (PreH10 : (safe_eval e0 l )) (PreH11 : (e_t = 2)) (PreH12 : (e0 = (EBinop (op) (e1) (e2)))) (PreH13 : (v = (BinOpID (op)))) (PreH14 : (0 ≠ v)) (PreH15 : (1 ≠ v)) (PreH16 : (2 ≠ v)) (PreH17 : (3 ≠ v)) (PreH18 : (4 ≠ v)) (PreH19 : (5 ≠ v)) (PreH20 : (6 ≠ v)) (PreH21 : (7 ≠ v)) (PreH22 : (8 ≠ v)) (PreH23 : (9 ≠ v)) (PreH24 : (10 = v)),
  (store_expr v_3 e2 )
  **  (store_expr v_2 e1 )
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
|--
  “ (0 = (expr_eval (e0) (l))) ”

noncomputable def eval_return_wit_4_split_goal_spatial : Prop :=
forall (l: List Int) (e0: expr) (e_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (retval_2: Int) (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval = retval_2)) (PreH6 : (retval_2 = (expr_eval (e2) (l)))) (PreH7 : (retval = (expr_eval (e1) (l)))) (PreH8 : (v ≠ 12)) (PreH9 : (v ≠ 11)) (PreH10 : (safe_eval e0 l )) (PreH11 : (e_t = 2)) (PreH12 : (e0 = (EBinop (op) (e1) (e2)))) (PreH13 : (v = (BinOpID (op)))) (PreH14 : (0 ≠ v)) (PreH15 : (1 ≠ v)) (PreH16 : (2 ≠ v)) (PreH17 : (3 ≠ v)) (PreH18 : (4 ≠ v)) (PreH19 : (5 ≠ v)) (PreH20 : (6 ≠ v)) (PreH21 : (7 ≠ v)) (PreH22 : (8 ≠ v)) (PreH23 : (9 ≠ v)) (PreH24 : (10 = v)),
  (store_expr v_3 e2 )
  **  (store_expr v_2 e1 )
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
|--
  (store_expr e_pre e0 )

noncomputable def eval_return_wit_5_split_goal_1 : Prop :=
forall (l: List Int) (e0: expr) (e_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (retval_2: Int) (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval ≠ retval_2)) (PreH6 : (retval_2 = (expr_eval (e2) (l)))) (PreH7 : (retval = (expr_eval (e1) (l)))) (PreH8 : (v ≠ 12)) (PreH9 : (v ≠ 11)) (PreH10 : (safe_eval e0 l )) (PreH11 : (e_t = 2)) (PreH12 : (e0 = (EBinop (op) (e1) (e2)))) (PreH13 : (v = (BinOpID (op)))) (PreH14 : (0 ≠ v)) (PreH15 : (1 ≠ v)) (PreH16 : (2 ≠ v)) (PreH17 : (3 ≠ v)) (PreH18 : (4 ≠ v)) (PreH19 : (5 ≠ v)) (PreH20 : (6 ≠ v)) (PreH21 : (7 ≠ v)) (PreH22 : (8 ≠ v)) (PreH23 : (9 ≠ v)) (PreH24 : (10 = v)),
  (store_expr v_3 e2 )
  **  (store_expr v_2 e1 )
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
|--
  “ (1 = (expr_eval (e0) (l))) ”

noncomputable def eval_return_wit_5_split_goal_spatial : Prop :=
forall (l: List Int) (e0: expr) (e_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (retval_2: Int) (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval ≠ retval_2)) (PreH6 : (retval_2 = (expr_eval (e2) (l)))) (PreH7 : (retval = (expr_eval (e1) (l)))) (PreH8 : (v ≠ 12)) (PreH9 : (v ≠ 11)) (PreH10 : (safe_eval e0 l )) (PreH11 : (e_t = 2)) (PreH12 : (e0 = (EBinop (op) (e1) (e2)))) (PreH13 : (v = (BinOpID (op)))) (PreH14 : (0 ≠ v)) (PreH15 : (1 ≠ v)) (PreH16 : (2 ≠ v)) (PreH17 : (3 ≠ v)) (PreH18 : (4 ≠ v)) (PreH19 : (5 ≠ v)) (PreH20 : (6 ≠ v)) (PreH21 : (7 ≠ v)) (PreH22 : (8 ≠ v)) (PreH23 : (9 ≠ v)) (PreH24 : (10 = v)),
  (store_expr v_3 e2 )
  **  (store_expr v_2 e1 )
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
|--
  (store_expr e_pre e0 )

noncomputable def eval_return_wit_6_split_goal_1 : Prop :=
forall (l: List Int) (e0: expr) (e_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (retval_2: Int) (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval ≠ retval_2)) (PreH6 : (retval_2 = (expr_eval (e2) (l)))) (PreH7 : (retval = (expr_eval (e1) (l)))) (PreH8 : (v ≠ 12)) (PreH9 : (v ≠ 11)) (PreH10 : (safe_eval e0 l )) (PreH11 : (e_t = 2)) (PreH12 : (e0 = (EBinop (op) (e1) (e2)))) (PreH13 : (v = (BinOpID (op)))) (PreH14 : (0 ≠ v)) (PreH15 : (1 ≠ v)) (PreH16 : (2 ≠ v)) (PreH17 : (3 ≠ v)) (PreH18 : (4 ≠ v)) (PreH19 : (5 ≠ v)) (PreH20 : (6 ≠ v)) (PreH21 : (7 ≠ v)) (PreH22 : (8 ≠ v)) (PreH23 : (9 = v)),
  (store_expr v_3 e2 )
  **  (store_expr v_2 e1 )
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
|--
  “ (0 = (expr_eval (e0) (l))) ”

noncomputable def eval_return_wit_6_split_goal_spatial : Prop :=
forall (l: List Int) (e0: expr) (e_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (retval_2: Int) (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval ≠ retval_2)) (PreH6 : (retval_2 = (expr_eval (e2) (l)))) (PreH7 : (retval = (expr_eval (e1) (l)))) (PreH8 : (v ≠ 12)) (PreH9 : (v ≠ 11)) (PreH10 : (safe_eval e0 l )) (PreH11 : (e_t = 2)) (PreH12 : (e0 = (EBinop (op) (e1) (e2)))) (PreH13 : (v = (BinOpID (op)))) (PreH14 : (0 ≠ v)) (PreH15 : (1 ≠ v)) (PreH16 : (2 ≠ v)) (PreH17 : (3 ≠ v)) (PreH18 : (4 ≠ v)) (PreH19 : (5 ≠ v)) (PreH20 : (6 ≠ v)) (PreH21 : (7 ≠ v)) (PreH22 : (8 ≠ v)) (PreH23 : (9 = v)),
  (store_expr v_3 e2 )
  **  (store_expr v_2 e1 )
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
|--
  (store_expr e_pre e0 )

noncomputable def eval_return_wit_7_split_goal_1 : Prop :=
forall (l: List Int) (e0: expr) (e_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (retval_2: Int) (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval = retval_2)) (PreH6 : (retval_2 = (expr_eval (e2) (l)))) (PreH7 : (retval = (expr_eval (e1) (l)))) (PreH8 : (v ≠ 12)) (PreH9 : (v ≠ 11)) (PreH10 : (safe_eval e0 l )) (PreH11 : (e_t = 2)) (PreH12 : (e0 = (EBinop (op) (e1) (e2)))) (PreH13 : (v = (BinOpID (op)))) (PreH14 : (0 ≠ v)) (PreH15 : (1 ≠ v)) (PreH16 : (2 ≠ v)) (PreH17 : (3 ≠ v)) (PreH18 : (4 ≠ v)) (PreH19 : (5 ≠ v)) (PreH20 : (6 ≠ v)) (PreH21 : (7 ≠ v)) (PreH22 : (8 ≠ v)) (PreH23 : (9 = v)),
  (store_expr v_3 e2 )
  **  (store_expr v_2 e1 )
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
|--
  “ (1 = (expr_eval (e0) (l))) ”

noncomputable def eval_return_wit_7_split_goal_spatial : Prop :=
forall (l: List Int) (e0: expr) (e_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (retval_2: Int) (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval = retval_2)) (PreH6 : (retval_2 = (expr_eval (e2) (l)))) (PreH7 : (retval = (expr_eval (e1) (l)))) (PreH8 : (v ≠ 12)) (PreH9 : (v ≠ 11)) (PreH10 : (safe_eval e0 l )) (PreH11 : (e_t = 2)) (PreH12 : (e0 = (EBinop (op) (e1) (e2)))) (PreH13 : (v = (BinOpID (op)))) (PreH14 : (0 ≠ v)) (PreH15 : (1 ≠ v)) (PreH16 : (2 ≠ v)) (PreH17 : (3 ≠ v)) (PreH18 : (4 ≠ v)) (PreH19 : (5 ≠ v)) (PreH20 : (6 ≠ v)) (PreH21 : (7 ≠ v)) (PreH22 : (8 ≠ v)) (PreH23 : (9 = v)),
  (store_expr v_3 e2 )
  **  (store_expr v_2 e1 )
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
|--
  (store_expr e_pre e0 )

noncomputable def eval_return_wit_8_split_goal_1 : Prop :=
forall (l: List Int) (e0: expr) (e_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (retval_2: Int) (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval < retval_2)) (PreH6 : (retval_2 = (expr_eval (e2) (l)))) (PreH7 : (retval = (expr_eval (e1) (l)))) (PreH8 : (v ≠ 12)) (PreH9 : (v ≠ 11)) (PreH10 : (safe_eval e0 l )) (PreH11 : (e_t = 2)) (PreH12 : (e0 = (EBinop (op) (e1) (e2)))) (PreH13 : (v = (BinOpID (op)))) (PreH14 : (0 ≠ v)) (PreH15 : (1 ≠ v)) (PreH16 : (2 ≠ v)) (PreH17 : (3 ≠ v)) (PreH18 : (4 ≠ v)) (PreH19 : (5 ≠ v)) (PreH20 : (6 ≠ v)) (PreH21 : (7 ≠ v)) (PreH22 : (8 = v)),
  (store_expr v_3 e2 )
  **  (store_expr v_2 e1 )
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
|--
  “ (0 = (expr_eval (e0) (l))) ”

noncomputable def eval_return_wit_8_split_goal_spatial : Prop :=
forall (l: List Int) (e0: expr) (e_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (retval_2: Int) (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval < retval_2)) (PreH6 : (retval_2 = (expr_eval (e2) (l)))) (PreH7 : (retval = (expr_eval (e1) (l)))) (PreH8 : (v ≠ 12)) (PreH9 : (v ≠ 11)) (PreH10 : (safe_eval e0 l )) (PreH11 : (e_t = 2)) (PreH12 : (e0 = (EBinop (op) (e1) (e2)))) (PreH13 : (v = (BinOpID (op)))) (PreH14 : (0 ≠ v)) (PreH15 : (1 ≠ v)) (PreH16 : (2 ≠ v)) (PreH17 : (3 ≠ v)) (PreH18 : (4 ≠ v)) (PreH19 : (5 ≠ v)) (PreH20 : (6 ≠ v)) (PreH21 : (7 ≠ v)) (PreH22 : (8 = v)),
  (store_expr v_3 e2 )
  **  (store_expr v_2 e1 )
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
|--
  (store_expr e_pre e0 )

noncomputable def eval_return_wit_9_split_goal_1 : Prop :=
forall (l: List Int) (e0: expr) (e_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (retval_2: Int) (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval >= retval_2)) (PreH6 : (retval_2 = (expr_eval (e2) (l)))) (PreH7 : (retval = (expr_eval (e1) (l)))) (PreH8 : (v ≠ 12)) (PreH9 : (v ≠ 11)) (PreH10 : (safe_eval e0 l )) (PreH11 : (e_t = 2)) (PreH12 : (e0 = (EBinop (op) (e1) (e2)))) (PreH13 : (v = (BinOpID (op)))) (PreH14 : (0 ≠ v)) (PreH15 : (1 ≠ v)) (PreH16 : (2 ≠ v)) (PreH17 : (3 ≠ v)) (PreH18 : (4 ≠ v)) (PreH19 : (5 ≠ v)) (PreH20 : (6 ≠ v)) (PreH21 : (7 ≠ v)) (PreH22 : (8 = v)),
  (store_expr v_3 e2 )
  **  (store_expr v_2 e1 )
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
|--
  “ (1 = (expr_eval (e0) (l))) ”

noncomputable def eval_return_wit_9_split_goal_spatial : Prop :=
forall (l: List Int) (e0: expr) (e_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (retval_2: Int) (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval >= retval_2)) (PreH6 : (retval_2 = (expr_eval (e2) (l)))) (PreH7 : (retval = (expr_eval (e1) (l)))) (PreH8 : (v ≠ 12)) (PreH9 : (v ≠ 11)) (PreH10 : (safe_eval e0 l )) (PreH11 : (e_t = 2)) (PreH12 : (e0 = (EBinop (op) (e1) (e2)))) (PreH13 : (v = (BinOpID (op)))) (PreH14 : (0 ≠ v)) (PreH15 : (1 ≠ v)) (PreH16 : (2 ≠ v)) (PreH17 : (3 ≠ v)) (PreH18 : (4 ≠ v)) (PreH19 : (5 ≠ v)) (PreH20 : (6 ≠ v)) (PreH21 : (7 ≠ v)) (PreH22 : (8 = v)),
  (store_expr v_3 e2 )
  **  (store_expr v_2 e1 )
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
|--
  (store_expr e_pre e0 )

noncomputable def eval_return_wit_10_split_goal_1 : Prop :=
forall (l: List Int) (e0: expr) (e_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (retval_2: Int) (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval > retval_2)) (PreH6 : (retval_2 = (expr_eval (e2) (l)))) (PreH7 : (retval = (expr_eval (e1) (l)))) (PreH8 : (v ≠ 12)) (PreH9 : (v ≠ 11)) (PreH10 : (safe_eval e0 l )) (PreH11 : (e_t = 2)) (PreH12 : (e0 = (EBinop (op) (e1) (e2)))) (PreH13 : (v = (BinOpID (op)))) (PreH14 : (0 ≠ v)) (PreH15 : (1 ≠ v)) (PreH16 : (2 ≠ v)) (PreH17 : (3 ≠ v)) (PreH18 : (4 ≠ v)) (PreH19 : (5 ≠ v)) (PreH20 : (6 ≠ v)) (PreH21 : (7 = v)),
  (store_expr v_3 e2 )
  **  (store_expr v_2 e1 )
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
|--
  “ (0 = (expr_eval (e0) (l))) ”

noncomputable def eval_return_wit_10_split_goal_spatial : Prop :=
forall (l: List Int) (e0: expr) (e_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (retval_2: Int) (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval > retval_2)) (PreH6 : (retval_2 = (expr_eval (e2) (l)))) (PreH7 : (retval = (expr_eval (e1) (l)))) (PreH8 : (v ≠ 12)) (PreH9 : (v ≠ 11)) (PreH10 : (safe_eval e0 l )) (PreH11 : (e_t = 2)) (PreH12 : (e0 = (EBinop (op) (e1) (e2)))) (PreH13 : (v = (BinOpID (op)))) (PreH14 : (0 ≠ v)) (PreH15 : (1 ≠ v)) (PreH16 : (2 ≠ v)) (PreH17 : (3 ≠ v)) (PreH18 : (4 ≠ v)) (PreH19 : (5 ≠ v)) (PreH20 : (6 ≠ v)) (PreH21 : (7 = v)),
  (store_expr v_3 e2 )
  **  (store_expr v_2 e1 )
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
|--
  (store_expr e_pre e0 )

noncomputable def eval_return_wit_11_split_goal_1 : Prop :=
forall (l: List Int) (e0: expr) (e_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (retval_2: Int) (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval <= retval_2)) (PreH6 : (retval_2 = (expr_eval (e2) (l)))) (PreH7 : (retval = (expr_eval (e1) (l)))) (PreH8 : (v ≠ 12)) (PreH9 : (v ≠ 11)) (PreH10 : (safe_eval e0 l )) (PreH11 : (e_t = 2)) (PreH12 : (e0 = (EBinop (op) (e1) (e2)))) (PreH13 : (v = (BinOpID (op)))) (PreH14 : (0 ≠ v)) (PreH15 : (1 ≠ v)) (PreH16 : (2 ≠ v)) (PreH17 : (3 ≠ v)) (PreH18 : (4 ≠ v)) (PreH19 : (5 ≠ v)) (PreH20 : (6 ≠ v)) (PreH21 : (7 = v)),
  (store_expr v_3 e2 )
  **  (store_expr v_2 e1 )
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
|--
  “ (1 = (expr_eval (e0) (l))) ”

noncomputable def eval_return_wit_11_split_goal_spatial : Prop :=
forall (l: List Int) (e0: expr) (e_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (retval_2: Int) (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval <= retval_2)) (PreH6 : (retval_2 = (expr_eval (e2) (l)))) (PreH7 : (retval = (expr_eval (e1) (l)))) (PreH8 : (v ≠ 12)) (PreH9 : (v ≠ 11)) (PreH10 : (safe_eval e0 l )) (PreH11 : (e_t = 2)) (PreH12 : (e0 = (EBinop (op) (e1) (e2)))) (PreH13 : (v = (BinOpID (op)))) (PreH14 : (0 ≠ v)) (PreH15 : (1 ≠ v)) (PreH16 : (2 ≠ v)) (PreH17 : (3 ≠ v)) (PreH18 : (4 ≠ v)) (PreH19 : (5 ≠ v)) (PreH20 : (6 ≠ v)) (PreH21 : (7 = v)),
  (store_expr v_3 e2 )
  **  (store_expr v_2 e1 )
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
|--
  (store_expr e_pre e0 )

noncomputable def eval_return_wit_12_split_goal_1 : Prop :=
forall (l: List Int) (e0: expr) (e_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (retval_2: Int) (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval <= retval_2)) (PreH6 : (retval_2 = (expr_eval (e2) (l)))) (PreH7 : (retval = (expr_eval (e1) (l)))) (PreH8 : (v ≠ 12)) (PreH9 : (v ≠ 11)) (PreH10 : (safe_eval e0 l )) (PreH11 : (e_t = 2)) (PreH12 : (e0 = (EBinop (op) (e1) (e2)))) (PreH13 : (v = (BinOpID (op)))) (PreH14 : (0 ≠ v)) (PreH15 : (1 ≠ v)) (PreH16 : (2 ≠ v)) (PreH17 : (3 ≠ v)) (PreH18 : (4 ≠ v)) (PreH19 : (5 ≠ v)) (PreH20 : (6 = v)),
  (store_expr v_3 e2 )
  **  (store_expr v_2 e1 )
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
|--
  “ (0 = (expr_eval (e0) (l))) ”

noncomputable def eval_return_wit_12_split_goal_spatial : Prop :=
forall (l: List Int) (e0: expr) (e_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (retval_2: Int) (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval <= retval_2)) (PreH6 : (retval_2 = (expr_eval (e2) (l)))) (PreH7 : (retval = (expr_eval (e1) (l)))) (PreH8 : (v ≠ 12)) (PreH9 : (v ≠ 11)) (PreH10 : (safe_eval e0 l )) (PreH11 : (e_t = 2)) (PreH12 : (e0 = (EBinop (op) (e1) (e2)))) (PreH13 : (v = (BinOpID (op)))) (PreH14 : (0 ≠ v)) (PreH15 : (1 ≠ v)) (PreH16 : (2 ≠ v)) (PreH17 : (3 ≠ v)) (PreH18 : (4 ≠ v)) (PreH19 : (5 ≠ v)) (PreH20 : (6 = v)),
  (store_expr v_3 e2 )
  **  (store_expr v_2 e1 )
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
|--
  (store_expr e_pre e0 )

noncomputable def eval_return_wit_13_split_goal_1 : Prop :=
forall (l: List Int) (e0: expr) (e_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (retval_2: Int) (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval > retval_2)) (PreH6 : (retval_2 = (expr_eval (e2) (l)))) (PreH7 : (retval = (expr_eval (e1) (l)))) (PreH8 : (v ≠ 12)) (PreH9 : (v ≠ 11)) (PreH10 : (safe_eval e0 l )) (PreH11 : (e_t = 2)) (PreH12 : (e0 = (EBinop (op) (e1) (e2)))) (PreH13 : (v = (BinOpID (op)))) (PreH14 : (0 ≠ v)) (PreH15 : (1 ≠ v)) (PreH16 : (2 ≠ v)) (PreH17 : (3 ≠ v)) (PreH18 : (4 ≠ v)) (PreH19 : (5 ≠ v)) (PreH20 : (6 = v)),
  (store_expr v_3 e2 )
  **  (store_expr v_2 e1 )
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
|--
  “ (1 = (expr_eval (e0) (l))) ”

noncomputable def eval_return_wit_13_split_goal_spatial : Prop :=
forall (l: List Int) (e0: expr) (e_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (retval_2: Int) (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval > retval_2)) (PreH6 : (retval_2 = (expr_eval (e2) (l)))) (PreH7 : (retval = (expr_eval (e1) (l)))) (PreH8 : (v ≠ 12)) (PreH9 : (v ≠ 11)) (PreH10 : (safe_eval e0 l )) (PreH11 : (e_t = 2)) (PreH12 : (e0 = (EBinop (op) (e1) (e2)))) (PreH13 : (v = (BinOpID (op)))) (PreH14 : (0 ≠ v)) (PreH15 : (1 ≠ v)) (PreH16 : (2 ≠ v)) (PreH17 : (3 ≠ v)) (PreH18 : (4 ≠ v)) (PreH19 : (5 ≠ v)) (PreH20 : (6 = v)),
  (store_expr v_3 e2 )
  **  (store_expr v_2 e1 )
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
|--
  (store_expr e_pre e0 )

noncomputable def eval_return_wit_14_split_goal_1 : Prop :=
forall (l: List Int) (e0: expr) (e_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (retval_2: Int) (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval >= retval_2)) (PreH6 : (retval_2 = (expr_eval (e2) (l)))) (PreH7 : (retval = (expr_eval (e1) (l)))) (PreH8 : (v ≠ 12)) (PreH9 : (v ≠ 11)) (PreH10 : (safe_eval e0 l )) (PreH11 : (e_t = 2)) (PreH12 : (e0 = (EBinop (op) (e1) (e2)))) (PreH13 : (v = (BinOpID (op)))) (PreH14 : (0 ≠ v)) (PreH15 : (1 ≠ v)) (PreH16 : (2 ≠ v)) (PreH17 : (3 ≠ v)) (PreH18 : (4 ≠ v)) (PreH19 : (5 = v)),
  (store_expr v_3 e2 )
  **  (store_expr v_2 e1 )
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
|--
  “ (0 = (expr_eval (e0) (l))) ”

noncomputable def eval_return_wit_14_split_goal_spatial : Prop :=
forall (l: List Int) (e0: expr) (e_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (retval_2: Int) (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval >= retval_2)) (PreH6 : (retval_2 = (expr_eval (e2) (l)))) (PreH7 : (retval = (expr_eval (e1) (l)))) (PreH8 : (v ≠ 12)) (PreH9 : (v ≠ 11)) (PreH10 : (safe_eval e0 l )) (PreH11 : (e_t = 2)) (PreH12 : (e0 = (EBinop (op) (e1) (e2)))) (PreH13 : (v = (BinOpID (op)))) (PreH14 : (0 ≠ v)) (PreH15 : (1 ≠ v)) (PreH16 : (2 ≠ v)) (PreH17 : (3 ≠ v)) (PreH18 : (4 ≠ v)) (PreH19 : (5 = v)),
  (store_expr v_3 e2 )
  **  (store_expr v_2 e1 )
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
|--
  (store_expr e_pre e0 )

noncomputable def eval_return_wit_15_split_goal_1 : Prop :=
forall (l: List Int) (e0: expr) (e_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (retval_2: Int) (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval < retval_2)) (PreH6 : (retval_2 = (expr_eval (e2) (l)))) (PreH7 : (retval = (expr_eval (e1) (l)))) (PreH8 : (v ≠ 12)) (PreH9 : (v ≠ 11)) (PreH10 : (safe_eval e0 l )) (PreH11 : (e_t = 2)) (PreH12 : (e0 = (EBinop (op) (e1) (e2)))) (PreH13 : (v = (BinOpID (op)))) (PreH14 : (0 ≠ v)) (PreH15 : (1 ≠ v)) (PreH16 : (2 ≠ v)) (PreH17 : (3 ≠ v)) (PreH18 : (4 ≠ v)) (PreH19 : (5 = v)),
  (store_expr v_3 e2 )
  **  (store_expr v_2 e1 )
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
|--
  “ (1 = (expr_eval (e0) (l))) ”

noncomputable def eval_return_wit_15_split_goal_spatial : Prop :=
forall (l: List Int) (e0: expr) (e_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (retval_2: Int) (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval < retval_2)) (PreH6 : (retval_2 = (expr_eval (e2) (l)))) (PreH7 : (retval = (expr_eval (e1) (l)))) (PreH8 : (v ≠ 12)) (PreH9 : (v ≠ 11)) (PreH10 : (safe_eval e0 l )) (PreH11 : (e_t = 2)) (PreH12 : (e0 = (EBinop (op) (e1) (e2)))) (PreH13 : (v = (BinOpID (op)))) (PreH14 : (0 ≠ v)) (PreH15 : (1 ≠ v)) (PreH16 : (2 ≠ v)) (PreH17 : (3 ≠ v)) (PreH18 : (4 ≠ v)) (PreH19 : (5 = v)),
  (store_expr v_3 e2 )
  **  (store_expr v_2 e1 )
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
|--
  (store_expr e_pre e0 )

noncomputable def eval_return_wit_16_split_goal_1 : Prop :=
forall (l: List Int) (e0: expr) (e_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (retval_2: Int) (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval_2 = (expr_eval (e2) (l)))) (PreH6 : (retval = (expr_eval (e1) (l)))) (PreH7 : (v ≠ 12)) (PreH8 : (v ≠ 11)) (PreH9 : (safe_eval e0 l )) (PreH10 : (e_t = 2)) (PreH11 : (e0 = (EBinop (op) (e1) (e2)))) (PreH12 : (v = (BinOpID (op)))) (PreH13 : (0 ≠ v)) (PreH14 : (1 ≠ v)) (PreH15 : (2 ≠ v)) (PreH16 : (3 ≠ v)) (PreH17 : (4 = v)),
  (store_expr v_3 e2 )
  **  (store_expr v_2 e1 )
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
|--
  “ ((Z.rem retval retval_2 ) = (expr_eval (e0) (l))) ”

noncomputable def eval_return_wit_16_split_goal_spatial : Prop :=
forall (l: List Int) (e0: expr) (e_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (retval_2: Int) (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval_2 = (expr_eval (e2) (l)))) (PreH6 : (retval = (expr_eval (e1) (l)))) (PreH7 : (v ≠ 12)) (PreH8 : (v ≠ 11)) (PreH9 : (safe_eval e0 l )) (PreH10 : (e_t = 2)) (PreH11 : (e0 = (EBinop (op) (e1) (e2)))) (PreH12 : (v = (BinOpID (op)))) (PreH13 : (0 ≠ v)) (PreH14 : (1 ≠ v)) (PreH15 : (2 ≠ v)) (PreH16 : (3 ≠ v)) (PreH17 : (4 = v)),
  (store_expr v_3 e2 )
  **  (store_expr v_2 e1 )
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
|--
  (store_expr e_pre e0 )

noncomputable def eval_return_wit_17_split_goal_1 : Prop :=
forall (l: List Int) (e0: expr) (e_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (retval_2: Int) (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval_2 = (expr_eval (e2) (l)))) (PreH6 : (retval = (expr_eval (e1) (l)))) (PreH7 : (v ≠ 12)) (PreH8 : (v ≠ 11)) (PreH9 : (safe_eval e0 l )) (PreH10 : (e_t = 2)) (PreH11 : (e0 = (EBinop (op) (e1) (e2)))) (PreH12 : (v = (BinOpID (op)))) (PreH13 : (0 ≠ v)) (PreH14 : (1 ≠ v)) (PreH15 : (2 ≠ v)) (PreH16 : (3 = v)),
  (store_expr v_3 e2 )
  **  (store_expr v_2 e1 )
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
|--
  “ ((Z.quot retval retval_2 ) = (expr_eval (e0) (l))) ”

noncomputable def eval_return_wit_17_split_goal_spatial : Prop :=
forall (l: List Int) (e0: expr) (e_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (retval_2: Int) (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval_2 = (expr_eval (e2) (l)))) (PreH6 : (retval = (expr_eval (e1) (l)))) (PreH7 : (v ≠ 12)) (PreH8 : (v ≠ 11)) (PreH9 : (safe_eval e0 l )) (PreH10 : (e_t = 2)) (PreH11 : (e0 = (EBinop (op) (e1) (e2)))) (PreH12 : (v = (BinOpID (op)))) (PreH13 : (0 ≠ v)) (PreH14 : (1 ≠ v)) (PreH15 : (2 ≠ v)) (PreH16 : (3 = v)),
  (store_expr v_3 e2 )
  **  (store_expr v_2 e1 )
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
|--
  (store_expr e_pre e0 )

noncomputable def eval_return_wit_18_split_goal_1 : Prop :=
forall (l: List Int) (e0: expr) (e_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (retval_2: Int) (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval_2 = (expr_eval (e2) (l)))) (PreH6 : (retval = (expr_eval (e1) (l)))) (PreH7 : (v ≠ 12)) (PreH8 : (v ≠ 11)) (PreH9 : (safe_eval e0 l )) (PreH10 : (e_t = 2)) (PreH11 : (e0 = (EBinop (op) (e1) (e2)))) (PreH12 : (v = (BinOpID (op)))) (PreH13 : (0 ≠ v)) (PreH14 : (1 ≠ v)) (PreH15 : (2 = v)),
  (store_expr v_3 e2 )
  **  (store_expr v_2 e1 )
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
|--
  “ ((retval * retval_2 ) = (expr_eval (e0) (l))) ”

noncomputable def eval_return_wit_18_split_goal_spatial : Prop :=
forall (l: List Int) (e0: expr) (e_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (retval_2: Int) (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval_2 = (expr_eval (e2) (l)))) (PreH6 : (retval = (expr_eval (e1) (l)))) (PreH7 : (v ≠ 12)) (PreH8 : (v ≠ 11)) (PreH9 : (safe_eval e0 l )) (PreH10 : (e_t = 2)) (PreH11 : (e0 = (EBinop (op) (e1) (e2)))) (PreH12 : (v = (BinOpID (op)))) (PreH13 : (0 ≠ v)) (PreH14 : (1 ≠ v)) (PreH15 : (2 = v)),
  (store_expr v_3 e2 )
  **  (store_expr v_2 e1 )
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
|--
  (store_expr e_pre e0 )

noncomputable def eval_return_wit_19_split_goal_1 : Prop :=
forall (l: List Int) (e0: expr) (e_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (retval_2: Int) (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval_2 = (expr_eval (e2) (l)))) (PreH6 : (retval = (expr_eval (e1) (l)))) (PreH7 : (v ≠ 12)) (PreH8 : (v ≠ 11)) (PreH9 : (safe_eval e0 l )) (PreH10 : (e_t = 2)) (PreH11 : (e0 = (EBinop (op) (e1) (e2)))) (PreH12 : (v = (BinOpID (op)))) (PreH13 : (0 ≠ v)) (PreH14 : (1 = v)),
  (store_expr v_3 e2 )
  **  (store_expr v_2 e1 )
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
|--
  “ ((retval - retval_2 ) = (expr_eval (e0) (l))) ”

noncomputable def eval_return_wit_19_split_goal_spatial : Prop :=
forall (l: List Int) (e0: expr) (e_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (retval_2: Int) (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval_2 = (expr_eval (e2) (l)))) (PreH6 : (retval = (expr_eval (e1) (l)))) (PreH7 : (v ≠ 12)) (PreH8 : (v ≠ 11)) (PreH9 : (safe_eval e0 l )) (PreH10 : (e_t = 2)) (PreH11 : (e0 = (EBinop (op) (e1) (e2)))) (PreH12 : (v = (BinOpID (op)))) (PreH13 : (0 ≠ v)) (PreH14 : (1 = v)),
  (store_expr v_3 e2 )
  **  (store_expr v_2 e1 )
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
|--
  (store_expr e_pre e0 )

noncomputable def eval_return_wit_20_split_goal_1 : Prop :=
forall (l: List Int) (e0: expr) (e_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (retval_2: Int) (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval_2 = (expr_eval (e2) (l)))) (PreH6 : (retval = (expr_eval (e1) (l)))) (PreH7 : (v ≠ 12)) (PreH8 : (v ≠ 11)) (PreH9 : (safe_eval e0 l )) (PreH10 : (e_t = 2)) (PreH11 : (e0 = (EBinop (op) (e1) (e2)))) (PreH12 : (v = (BinOpID (op)))) (PreH13 : (0 = v)),
  (store_expr v_3 e2 )
  **  (store_expr v_2 e1 )
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
|--
  “ ((retval + retval_2 ) = (expr_eval (e0) (l))) ”

noncomputable def eval_return_wit_20_split_goal_spatial : Prop :=
forall (l: List Int) (e0: expr) (e_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (retval_2: Int) (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval_2 = (expr_eval (e2) (l)))) (PreH6 : (retval = (expr_eval (e1) (l)))) (PreH7 : (v ≠ 12)) (PreH8 : (v ≠ 11)) (PreH9 : (safe_eval e0 l )) (PreH10 : (e_t = 2)) (PreH11 : (e0 = (EBinop (op) (e1) (e2)))) (PreH12 : (v = (BinOpID (op)))) (PreH13 : (0 = v)),
  (store_expr v_3 e2 )
  **  (store_expr v_2 e1 )
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
|--
  (store_expr e_pre e0 )

noncomputable def eval_return_wit_21_split_goal_1 : Prop :=
forall (l: List Int) (e0: expr) (e_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (retval_2: Int) (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval_2 = (expr_eval (e2) (l)))) (PreH6 : (retval = (expr_eval (e1) (l)))) (PreH7 : (v = 12)) (PreH8 : (v ≠ 11)) (PreH9 : (safe_eval e0 l )) (PreH10 : (e_t = 2)) (PreH11 : (e0 = (EBinop (op) (e1) (e2)))) (PreH12 : (v = (BinOpID (op)))) (PreH13 : (retval = 0)) (PreH14 : (retval_2 = 0)),
  (store_expr v_3 e2 )
  **  (store_expr v_2 e1 )
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
|--
  “ (0 = (expr_eval (e0) (l))) ”

noncomputable def eval_return_wit_21_split_goal_spatial : Prop :=
forall (l: List Int) (e0: expr) (e_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (retval_2: Int) (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval_2 = (expr_eval (e2) (l)))) (PreH6 : (retval = (expr_eval (e1) (l)))) (PreH7 : (v = 12)) (PreH8 : (v ≠ 11)) (PreH9 : (safe_eval e0 l )) (PreH10 : (e_t = 2)) (PreH11 : (e0 = (EBinop (op) (e1) (e2)))) (PreH12 : (v = (BinOpID (op)))) (PreH13 : (retval = 0)) (PreH14 : (retval_2 = 0)),
  (store_expr v_3 e2 )
  **  (store_expr v_2 e1 )
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
|--
  (store_expr e_pre e0 )

noncomputable def eval_return_wit_22_split_goal_1 : Prop :=
forall (l: List Int) (e0: expr) (e_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (retval_2: Int) (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval_2 = (expr_eval (e2) (l)))) (PreH6 : (retval = (expr_eval (e1) (l)))) (PreH7 : (v = 12)) (PreH8 : (v ≠ 11)) (PreH9 : (safe_eval e0 l )) (PreH10 : (e_t = 2)) (PreH11 : (e0 = (EBinop (op) (e1) (e2)))) (PreH12 : (v = (BinOpID (op)))) (PreH13 : (retval = 0)) (PreH14 : (retval_2 ≠ 0)),
  (store_expr v_3 e2 )
  **  (store_expr v_2 e1 )
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
|--
  “ (1 = (expr_eval (e0) (l))) ”

noncomputable def eval_return_wit_22_split_goal_spatial : Prop :=
forall (l: List Int) (e0: expr) (e_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (retval_2: Int) (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval_2 = (expr_eval (e2) (l)))) (PreH6 : (retval = (expr_eval (e1) (l)))) (PreH7 : (v = 12)) (PreH8 : (v ≠ 11)) (PreH9 : (safe_eval e0 l )) (PreH10 : (e_t = 2)) (PreH11 : (e0 = (EBinop (op) (e1) (e2)))) (PreH12 : (v = (BinOpID (op)))) (PreH13 : (retval = 0)) (PreH14 : (retval_2 ≠ 0)),
  (store_expr v_3 e2 )
  **  (store_expr v_2 e1 )
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
|--
  (store_expr e_pre e0 )

noncomputable def eval_return_wit_23_split_goal_1 : Prop :=
forall (l: List Int) (e0: expr) (e_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval = (expr_eval (e1) (l)))) (PreH6 : (v = 12)) (PreH7 : (v ≠ 11)) (PreH8 : (safe_eval e0 l )) (PreH9 : (e_t = 2)) (PreH10 : (e0 = (EBinop (op) (e1) (e2)))) (PreH11 : (v = (BinOpID (op)))) (PreH12 : (retval ≠ 0)),
  (store_expr v_2 e1 )
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
  **  (store_expr v_3 e2 )
|--
  “ (1 = (expr_eval (e0) (l))) ”

noncomputable def eval_return_wit_23_split_goal_spatial : Prop :=
forall (l: List Int) (e0: expr) (e_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval = (expr_eval (e1) (l)))) (PreH6 : (v = 12)) (PreH7 : (v ≠ 11)) (PreH8 : (safe_eval e0 l )) (PreH9 : (e_t = 2)) (PreH10 : (e0 = (EBinop (op) (e1) (e2)))) (PreH11 : (v = (BinOpID (op)))) (PreH12 : (retval ≠ 0)),
  (store_expr v_2 e1 )
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
  **  (store_expr v_3 e2 )
|--
  (store_expr e_pre e0 )

noncomputable def eval_return_wit_24_split_goal_1 : Prop :=
forall (l: List Int) (e0: expr) (e_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval = (expr_eval (e1) (l)))) (PreH6 : (v = 11)) (PreH7 : (safe_eval e0 l )) (PreH8 : (e_t = 2)) (PreH9 : (e0 = (EBinop (op) (e1) (e2)))) (PreH10 : (v = (BinOpID (op)))) (PreH11 : (retval = 0)),
  (store_expr v_2 e1 )
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
  **  (store_expr v_3 e2 )
|--
  “ (0 = (expr_eval (e0) (l))) ”

noncomputable def eval_return_wit_24_split_goal_spatial : Prop :=
forall (l: List Int) (e0: expr) (e_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval = (expr_eval (e1) (l)))) (PreH6 : (v = 11)) (PreH7 : (safe_eval e0 l )) (PreH8 : (e_t = 2)) (PreH9 : (e0 = (EBinop (op) (e1) (e2)))) (PreH10 : (v = (BinOpID (op)))) (PreH11 : (retval = 0)),
  (store_expr v_2 e1 )
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
  **  (store_expr v_3 e2 )
|--
  (store_expr e_pre e0 )

noncomputable def eval_return_wit_25_split_goal_1 : Prop :=
forall (l: List Int) (e0: expr) (e_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (retval_2: Int) (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval_2 = (expr_eval (e2) (l)))) (PreH6 : (retval = (expr_eval (e1) (l)))) (PreH7 : (v = 11)) (PreH8 : (safe_eval e0 l )) (PreH9 : (e_t = 2)) (PreH10 : (e0 = (EBinop (op) (e1) (e2)))) (PreH11 : (v = (BinOpID (op)))) (PreH12 : (retval ≠ 0)) (PreH13 : (retval_2 = 0)),
  (store_expr v_3 e2 )
  **  (store_expr v_2 e1 )
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
|--
  “ (0 = (expr_eval (e0) (l))) ”

noncomputable def eval_return_wit_25_split_goal_spatial : Prop :=
forall (l: List Int) (e0: expr) (e_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (retval_2: Int) (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval_2 = (expr_eval (e2) (l)))) (PreH6 : (retval = (expr_eval (e1) (l)))) (PreH7 : (v = 11)) (PreH8 : (safe_eval e0 l )) (PreH9 : (e_t = 2)) (PreH10 : (e0 = (EBinop (op) (e1) (e2)))) (PreH11 : (v = (BinOpID (op)))) (PreH12 : (retval ≠ 0)) (PreH13 : (retval_2 = 0)),
  (store_expr v_3 e2 )
  **  (store_expr v_2 e1 )
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
|--
  (store_expr e_pre e0 )

noncomputable def eval_return_wit_26_split_goal_1 : Prop :=
forall (l: List Int) (e0: expr) (e_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (retval_2: Int) (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval_2 = (expr_eval (e2) (l)))) (PreH6 : (retval = (expr_eval (e1) (l)))) (PreH7 : (v = 11)) (PreH8 : (safe_eval e0 l )) (PreH9 : (e_t = 2)) (PreH10 : (e0 = (EBinop (op) (e1) (e2)))) (PreH11 : (v = (BinOpID (op)))) (PreH12 : (retval ≠ 0)) (PreH13 : (retval_2 ≠ 0)),
  (store_expr v_3 e2 )
  **  (store_expr v_2 e1 )
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
|--
  “ (1 = (expr_eval (e0) (l))) ”

noncomputable def eval_return_wit_26_split_goal_spatial : Prop :=
forall (l: List Int) (e0: expr) (e_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (retval_2: Int) (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval_2 = (expr_eval (e2) (l)))) (PreH6 : (retval = (expr_eval (e1) (l)))) (PreH7 : (v = 11)) (PreH8 : (safe_eval e0 l )) (PreH9 : (e_t = 2)) (PreH10 : (e0 = (EBinop (op) (e1) (e2)))) (PreH11 : (v = (BinOpID (op)))) (PreH12 : (retval ≠ 0)) (PreH13 : (retval_2 ≠ 0)),
  (store_expr v_3 e2 )
  **  (store_expr v_2 e1 )
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
|--
  (store_expr e_pre e0 )

noncomputable def eval_return_wit_27_split_goal_1 : Prop :=
forall (l: List Int) (e0: expr) (e_pre: Int) (n: Int) (e_t: Int) (PreH1 : (n <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (n >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (safe_eval e0 l )) (PreH6 : (0 <= n)) (PreH7 : (n < 100)) (PreH8 : (e_t = 1)) (PreH9 : (e0 = (EVar (n)))),
  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "VAR") .ₛ "name"))) # INT  |-> n)
|--
  “ ((Znth n l 0) = (expr_eval (e0) (l))) ”

noncomputable def eval_return_wit_27_split_goal_spatial : Prop :=
forall (l: List Int) (e0: expr) (e_pre: Int) (n: Int) (e_t: Int) (PreH1 : (n <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (n >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (safe_eval e0 l )) (PreH6 : (0 <= n)) (PreH7 : (n < 100)) (PreH8 : (e_t = 1)) (PreH9 : (e0 = (EVar (n)))),
  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "VAR") .ₛ "name"))) # INT  |-> n)
|--
  (store_expr e_pre e0 )

noncomputable def eval_return_wit_28_split_goal_1 : Prop :=
forall (l: List Int) (e0: expr) (e_pre: Int) (n: Int) (e_t: Int) (PreH1 : (n <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (n >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (safe_eval e0 l )) (PreH6 : (e_t = 0)) (PreH7 : (e0 = (EConst (n)))),
  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "CONST") .ₛ "value"))) # INT  |-> n)
|--
  “ (n = (expr_eval (e0) (l))) ”

noncomputable def eval_return_wit_28_split_goal_spatial : Prop :=
forall (l: List Int) (e0: expr) (e_pre: Int) (n: Int) (e_t: Int) (PreH1 : (n <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (n >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (safe_eval e0 l )) (PreH6 : (e_t = 0)) (PreH7 : (e0 = (EConst (n)))),
  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "CONST") .ₛ "value"))) # INT  |-> n)
|--
  (store_expr e_pre e0 )

noncomputable def eval_partial_solve_wit_1 : Prop :=
forall (l: List Int) (e0: expr) (e_pre: Int) (var_value_pre: Int) (n: Int) (e_t: Int) (PreH1 : (safe_eval e0 l )) (PreH2 : (0 <= n)) (PreH3 : (n < 100)) (PreH4 : (e_t = 1)) (PreH5 : (e0 = (EVar (n)))),
  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "VAR") .ₛ "name"))) # INT  |-> n)
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
|--
  “ (safe_eval e0 l ) ”
  &&  “ (0 <= n) ”
  &&  “ (n < 100) ”
  &&  “ (e_t = 1) ”
  &&  “ (e0 = (EVar (n))) ”
  &&  (((var_value_pre + (n * sizeof(INT)))) # INT  |-> (Znth n l 0))
  **  (naive_C_Rules.IntArray.missing_i var_value_pre n 0 100 l )
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "VAR") .ₛ "name"))) # INT  |-> n)

noncomputable def eval_partial_solve_wit_2_pure_split_goal_1 : Prop :=
forall (l: List Int) (e0: expr) (e_pre: Int) (var_value_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (v = 11)) (PreH6 : (safe_eval e0 l )) (PreH7 : (e_t = 2)) (PreH8 : (e0 = (EBinop (op) (e1) (e2)))) (PreH9 : (v = (BinOpID (op)))),
  ((( &( "e" ) )) # PTR  |-> e_pre)
  **  ((( &( "var_value" ) )) # PTR  |-> var_value_pre)
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  (store_expr v_2 e1 )
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
  **  (store_expr v_3 e2 )
|--
  “ (safe_eval e1 l ) ”

noncomputable def eval_partial_solve_wit_2_aux : Prop :=
forall (l: List Int) (e0: expr) (e_pre: Int) (var_value_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (PreH1 : (v = 11)) (PreH2 : (safe_eval e0 l )) (PreH3 : (e_t = 2)) (PreH4 : (e0 = (EBinop (op) (e1) (e2)))) (PreH5 : (v = (BinOpID (op)))),
  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  (store_expr v_2 e1 )
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
  **  (store_expr v_3 e2 )
|--
  “ (safe_eval e1 l ) ”
  &&  “ (v = 11) ”
  &&  “ (safe_eval e0 l ) ”
  &&  “ (e_t = 2) ”
  &&  “ (e0 = (EBinop (op) (e1) (e2))) ”
  &&  “ (v = (BinOpID (op))) ”
  &&  (store_expr v_2 e1 )
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
  **  (store_expr v_3 e2 )

noncomputable def eval_partial_solve_wit_2 : Prop :=
eval_partial_solve_wit_2_pure → eval_partial_solve_wit_2_aux

noncomputable def eval_partial_solve_wit_3_pure_split_goal_1 : Prop :=
forall (l: List Int) (e0: expr) (e_pre: Int) (var_value_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval = (expr_eval (e1) (l)))) (PreH6 : (v = 11)) (PreH7 : (safe_eval e0 l )) (PreH8 : (e_t = 2)) (PreH9 : (e0 = (EBinop (op) (e1) (e2)))) (PreH10 : (v = (BinOpID (op)))) (PreH11 : (retval ≠ 0)),
  (store_expr v_2 e1 )
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
  **  ((( &( "e" ) )) # PTR  |-> e_pre)
  **  ((( &( "var_value" ) )) # PTR  |-> var_value_pre)
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
  **  (store_expr v_3 e2 )
|--
  “ (safe_eval e2 l ) ”

noncomputable def eval_partial_solve_wit_3_aux : Prop :=
forall (l: List Int) (e0: expr) (e_pre: Int) (var_value_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (PreH1 : (retval = (expr_eval (e1) (l)))) (PreH2 : (v = 11)) (PreH3 : (safe_eval e0 l )) (PreH4 : (e_t = 2)) (PreH5 : (e0 = (EBinop (op) (e1) (e2)))) (PreH6 : (v = (BinOpID (op)))) (PreH7 : (retval ≠ 0)),
  (store_expr v_2 e1 )
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
  **  (store_expr v_3 e2 )
|--
  “ (safe_eval e2 l ) ”
  &&  “ (retval = (expr_eval (e1) (l))) ”
  &&  “ (v = 11) ”
  &&  “ (safe_eval e0 l ) ”
  &&  “ (e_t = 2) ”
  &&  “ (e0 = (EBinop (op) (e1) (e2))) ”
  &&  “ (v = (BinOpID (op))) ”
  &&  “ (retval ≠ 0) ”
  &&  (store_expr v_3 e2 )
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
  **  (store_expr v_2 e1 )
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)

noncomputable def eval_partial_solve_wit_3 : Prop :=
eval_partial_solve_wit_3_pure → eval_partial_solve_wit_3_aux

noncomputable def eval_partial_solve_wit_4_pure_split_goal_1 : Prop :=
forall (l: List Int) (e0: expr) (e_pre: Int) (var_value_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (v = 12)) (PreH6 : (v ≠ 11)) (PreH7 : (safe_eval e0 l )) (PreH8 : (e_t = 2)) (PreH9 : (e0 = (EBinop (op) (e1) (e2)))) (PreH10 : (v = (BinOpID (op)))),
  ((( &( "e" ) )) # PTR  |-> e_pre)
  **  ((( &( "var_value" ) )) # PTR  |-> var_value_pre)
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  (store_expr v_2 e1 )
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
  **  (store_expr v_3 e2 )
|--
  “ (safe_eval e1 l ) ”

noncomputable def eval_partial_solve_wit_4_aux : Prop :=
forall (l: List Int) (e0: expr) (e_pre: Int) (var_value_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (PreH1 : (v = 12)) (PreH2 : (v ≠ 11)) (PreH3 : (safe_eval e0 l )) (PreH4 : (e_t = 2)) (PreH5 : (e0 = (EBinop (op) (e1) (e2)))) (PreH6 : (v = (BinOpID (op)))),
  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  (store_expr v_2 e1 )
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
  **  (store_expr v_3 e2 )
|--
  “ (safe_eval e1 l ) ”
  &&  “ (v = 12) ”
  &&  “ (v ≠ 11) ”
  &&  “ (safe_eval e0 l ) ”
  &&  “ (e_t = 2) ”
  &&  “ (e0 = (EBinop (op) (e1) (e2))) ”
  &&  “ (v = (BinOpID (op))) ”
  &&  (store_expr v_2 e1 )
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
  **  (store_expr v_3 e2 )

noncomputable def eval_partial_solve_wit_4 : Prop :=
eval_partial_solve_wit_4_pure → eval_partial_solve_wit_4_aux

noncomputable def eval_partial_solve_wit_5_pure_split_goal_1 : Prop :=
forall (l: List Int) (e0: expr) (e_pre: Int) (var_value_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval = (expr_eval (e1) (l)))) (PreH6 : (v = 12)) (PreH7 : (v ≠ 11)) (PreH8 : (safe_eval e0 l )) (PreH9 : (e_t = 2)) (PreH10 : (e0 = (EBinop (op) (e1) (e2)))) (PreH11 : (v = (BinOpID (op)))) (PreH12 : (retval = 0)),
  (store_expr v_2 e1 )
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
  **  ((( &( "e" ) )) # PTR  |-> e_pre)
  **  ((( &( "var_value" ) )) # PTR  |-> var_value_pre)
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
  **  (store_expr v_3 e2 )
|--
  “ (safe_eval e2 l ) ”

noncomputable def eval_partial_solve_wit_5_aux : Prop :=
forall (l: List Int) (e0: expr) (e_pre: Int) (var_value_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (PreH1 : (retval = (expr_eval (e1) (l)))) (PreH2 : (v = 12)) (PreH3 : (v ≠ 11)) (PreH4 : (safe_eval e0 l )) (PreH5 : (e_t = 2)) (PreH6 : (e0 = (EBinop (op) (e1) (e2)))) (PreH7 : (v = (BinOpID (op)))) (PreH8 : (retval = 0)),
  (store_expr v_2 e1 )
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
  **  (store_expr v_3 e2 )
|--
  “ (safe_eval e2 l ) ”
  &&  “ (retval = (expr_eval (e1) (l))) ”
  &&  “ (v = 12) ”
  &&  “ (v ≠ 11) ”
  &&  “ (safe_eval e0 l ) ”
  &&  “ (e_t = 2) ”
  &&  “ (e0 = (EBinop (op) (e1) (e2))) ”
  &&  “ (v = (BinOpID (op))) ”
  &&  “ (retval = 0) ”
  &&  (store_expr v_3 e2 )
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
  **  (store_expr v_2 e1 )
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)

noncomputable def eval_partial_solve_wit_5 : Prop :=
eval_partial_solve_wit_5_pure → eval_partial_solve_wit_5_aux

noncomputable def eval_partial_solve_wit_6_pure_split_goal_1 : Prop :=
forall (l: List Int) (e0: expr) (e_pre: Int) (var_value_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (v ≠ 12)) (PreH6 : (v ≠ 11)) (PreH7 : (safe_eval e0 l )) (PreH8 : (e_t = 2)) (PreH9 : (e0 = (EBinop (op) (e1) (e2)))) (PreH10 : (v = (BinOpID (op)))),
  ((( &( "left_val" ) )) # INT  |->_)
  **  ((( &( "e" ) )) # PTR  |-> e_pre)
  **  ((( &( "var_value" ) )) # PTR  |-> var_value_pre)
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  (store_expr v_2 e1 )
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
  **  (store_expr v_3 e2 )
|--
  “ (safe_eval e1 l ) ”

noncomputable def eval_partial_solve_wit_6_aux : Prop :=
forall (l: List Int) (e0: expr) (e_pre: Int) (var_value_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (PreH1 : (v ≠ 12)) (PreH2 : (v ≠ 11)) (PreH3 : (safe_eval e0 l )) (PreH4 : (e_t = 2)) (PreH5 : (e0 = (EBinop (op) (e1) (e2)))) (PreH6 : (v = (BinOpID (op)))),
  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  (store_expr v_2 e1 )
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
  **  (store_expr v_3 e2 )
|--
  “ (safe_eval e1 l ) ”
  &&  “ (v ≠ 12) ”
  &&  “ (v ≠ 11) ”
  &&  “ (safe_eval e0 l ) ”
  &&  “ (e_t = 2) ”
  &&  “ (e0 = (EBinop (op) (e1) (e2))) ”
  &&  “ (v = (BinOpID (op))) ”
  &&  (store_expr v_2 e1 )
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
  **  (store_expr v_3 e2 )

noncomputable def eval_partial_solve_wit_6 : Prop :=
eval_partial_solve_wit_6_pure → eval_partial_solve_wit_6_aux

noncomputable def eval_partial_solve_wit_7_pure_split_goal_1 : Prop :=
forall (l: List Int) (e0: expr) (e_pre: Int) (var_value_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (retval <= INT_MAX)) (PreH4 : (v >= INT_MIN)) (PreH5 : (e_t >= INT_MIN)) (PreH6 : (retval >= INT_MIN)) (PreH7 : (retval = (expr_eval (e1) (l)))) (PreH8 : (v ≠ 12)) (PreH9 : (v ≠ 11)) (PreH10 : (safe_eval e0 l )) (PreH11 : (e_t = 2)) (PreH12 : (e0 = (EBinop (op) (e1) (e2)))) (PreH13 : (v = (BinOpID (op)))),
  ((( &( "right_val" ) )) # INT  |->_)
  **  (store_expr v_2 e1 )
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
  **  ((( &( "left_val" ) )) # INT  |-> retval)
  **  ((( &( "e" ) )) # PTR  |-> e_pre)
  **  ((( &( "var_value" ) )) # PTR  |-> var_value_pre)
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
  **  (store_expr v_3 e2 )
|--
  “ (safe_eval e2 l ) ”

noncomputable def eval_partial_solve_wit_7_aux : Prop :=
forall (l: List Int) (e0: expr) (e_pre: Int) (var_value_pre: Int) (e1: expr) (e2: expr) (op: binop) (e_t: Int) (v: Int) (v_2: Int) (v_3: Int) (retval: Int) (PreH1 : (retval = (expr_eval (e1) (l)))) (PreH2 : (v ≠ 12)) (PreH3 : (v ≠ 11)) (PreH4 : (safe_eval e0 l )) (PreH5 : (e_t = 2)) (PreH6 : (e0 = (EBinop (op) (e1) (e2)))) (PreH7 : (v = (BinOpID (op)))),
  (store_expr v_2 e1 )
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)
  **  (store_expr v_3 e2 )
|--
  “ (safe_eval e2 l ) ”
  &&  “ (retval = (expr_eval (e1) (l))) ”
  &&  “ (v ≠ 12) ”
  &&  “ (v ≠ 11) ”
  &&  “ (safe_eval e0 l ) ”
  &&  “ (e_t = 2) ”
  &&  “ (e0 = (EBinop (op) (e1) (e2))) ”
  &&  “ (v = (BinOpID (op))) ”
  &&  (store_expr v_3 e2 )
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
  **  (store_expr v_2 e1 )
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "left"))) # PTR  |-> v_2)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "BINOP") .ₛ "right"))) # PTR  |-> v_3)

noncomputable def eval_partial_solve_wit_7 : Prop :=
eval_partial_solve_wit_7_pure → eval_partial_solve_wit_7_aux

noncomputable def eval_partial_solve_wit_8_pure_split_goal_1 : Prop :=
forall (l: List Int) (e0: expr) (e_pre: Int) (var_value_pre: Int) (op: unop) (e1: expr) (e_t: Int) (v: Int) (v_2: Int) (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (v = 1)) (PreH6 : (safe_eval e0 l )) (PreH7 : (e_t = 3)) (PreH8 : (e0 = (EUnop (op) (e1)))) (PreH9 : (v = (UnOpID (op)))),
  ((( &( "e" ) )) # PTR  |-> e_pre)
  **  ((( &( "var_value" ) )) # PTR  |-> var_value_pre)
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "UNOP") .ₛ "op"))) # INT  |-> v)
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "UNOP") .ₛ "arg"))) # PTR  |-> v_2)
  **  (store_expr v_2 e1 )
|--
  “ (safe_eval e1 l ) ”

noncomputable def eval_partial_solve_wit_8_aux : Prop :=
forall (l: List Int) (e0: expr) (e_pre: Int) (var_value_pre: Int) (op: unop) (e1: expr) (e_t: Int) (v: Int) (v_2: Int) (PreH1 : (v = 1)) (PreH2 : (safe_eval e0 l )) (PreH3 : (e_t = 3)) (PreH4 : (e0 = (EUnop (op) (e1)))) (PreH5 : (v = (UnOpID (op)))),
  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "UNOP") .ₛ "op"))) # INT  |-> v)
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "UNOP") .ₛ "arg"))) # PTR  |-> v_2)
  **  (store_expr v_2 e1 )
|--
  “ (safe_eval e1 l ) ”
  &&  “ (v = 1) ”
  &&  “ (safe_eval e0 l ) ”
  &&  “ (e_t = 3) ”
  &&  “ (e0 = (EUnop (op) (e1))) ”
  &&  “ (v = (UnOpID (op))) ”
  &&  (store_expr v_2 e1 )
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "UNOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "UNOP") .ₛ "arg"))) # PTR  |-> v_2)

noncomputable def eval_partial_solve_wit_8 : Prop :=
eval_partial_solve_wit_8_pure → eval_partial_solve_wit_8_aux

noncomputable def eval_partial_solve_wit_9_pure_split_goal_1 : Prop :=
forall (l: List Int) (e0: expr) (e_pre: Int) (var_value_pre: Int) (op: unop) (e1: expr) (e_t: Int) (v: Int) (v_2: Int) (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (v ≠ 1)) (PreH6 : (safe_eval e0 l )) (PreH7 : (e_t = 3)) (PreH8 : (e0 = (EUnop (op) (e1)))) (PreH9 : (v = (UnOpID (op)))),
  ((( &( "e" ) )) # PTR  |-> e_pre)
  **  ((( &( "var_value" ) )) # PTR  |-> var_value_pre)
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "UNOP") .ₛ "op"))) # INT  |-> v)
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "UNOP") .ₛ "arg"))) # PTR  |-> v_2)
  **  (store_expr v_2 e1 )
|--
  “ (safe_eval e1 l ) ”

noncomputable def eval_partial_solve_wit_9_aux : Prop :=
forall (l: List Int) (e0: expr) (e_pre: Int) (var_value_pre: Int) (op: unop) (e1: expr) (e_t: Int) (v: Int) (v_2: Int) (PreH1 : (v ≠ 1)) (PreH2 : (safe_eval e0 l )) (PreH3 : (e_t = 3)) (PreH4 : (e0 = (EUnop (op) (e1)))) (PreH5 : (v = (UnOpID (op)))),
  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "UNOP") .ₛ "op"))) # INT  |-> v)
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "UNOP") .ₛ "arg"))) # PTR  |-> v_2)
  **  (store_expr v_2 e1 )
|--
  “ (safe_eval e1 l ) ”
  &&  “ (v ≠ 1) ”
  &&  “ (safe_eval e0 l ) ”
  &&  “ (e_t = 3) ”
  &&  “ (e0 = (EUnop (op) (e1))) ”
  &&  “ (v = (UnOpID (op))) ”
  &&  (store_expr v_2 e1 )
  **  (naive_C_Rules.IntArray.full var_value_pre 100 l )
  **  ((&(((e_pre # struct "expr") ->ₛ "t"))) # INT  |-> e_t)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "UNOP") .ₛ "op"))) # INT  |-> v)
  **  ((&(((((e_pre # struct "expr") ->ₛ "d") .ₛ "UNOP") .ₛ "arg"))) # PTR  |-> v_2)

noncomputable def eval_partial_solve_wit_9 : Prop :=
eval_partial_solve_wit_9_pure → eval_partial_solve_wit_9_aux

structure VC_Correct extends eval_Strategy_Correct where
  proof_of_eval_safety_wit_1 : eval_safety_wit_1
  proof_of_eval_safety_wit_2 : eval_safety_wit_2
  proof_of_eval_safety_wit_3 : eval_safety_wit_3
  proof_of_eval_safety_wit_4 : eval_safety_wit_4
  proof_of_eval_safety_wit_5 : eval_safety_wit_5
  proof_of_eval_safety_wit_6 : eval_safety_wit_6
  proof_of_eval_safety_wit_7 : eval_safety_wit_7
  proof_of_eval_safety_wit_8 : eval_safety_wit_8
  proof_of_eval_safety_wit_9 : eval_safety_wit_9
  proof_of_eval_safety_wit_10 : eval_safety_wit_10
  proof_of_eval_safety_wit_11 : eval_safety_wit_11
  proof_of_eval_safety_wit_12 : eval_safety_wit_12
  proof_of_eval_safety_wit_13 : eval_safety_wit_13
  proof_of_eval_safety_wit_14 : eval_safety_wit_14
  proof_of_eval_safety_wit_15 : eval_safety_wit_15
  proof_of_eval_safety_wit_16 : eval_safety_wit_16
  proof_of_eval_safety_wit_17 : eval_safety_wit_17
  proof_of_eval_safety_wit_18 : eval_safety_wit_18
  proof_of_eval_safety_wit_19 : eval_safety_wit_19
  proof_of_eval_safety_wit_20 : eval_safety_wit_20
  proof_of_eval_safety_wit_21 : eval_safety_wit_21
  proof_of_eval_safety_wit_22 : eval_safety_wit_22
  proof_of_eval_safety_wit_23 : eval_safety_wit_23
  proof_of_eval_safety_wit_24 : eval_safety_wit_24
  proof_of_eval_safety_wit_25 : eval_safety_wit_25
  proof_of_eval_safety_wit_26 : eval_safety_wit_26
  proof_of_eval_safety_wit_27 : eval_safety_wit_27
  proof_of_eval_safety_wit_28 : eval_safety_wit_28
  proof_of_eval_safety_wit_29 : eval_safety_wit_29
  proof_of_eval_safety_wit_30 : eval_safety_wit_30
  proof_of_eval_safety_wit_31 : eval_safety_wit_31
  proof_of_eval_safety_wit_32 : eval_safety_wit_32
  proof_of_eval_entail_wit_1 : eval_entail_wit_1
  proof_of_eval_entail_wit_2 : eval_entail_wit_2
  proof_of_eval_entail_wit_3 : eval_entail_wit_3
  proof_of_eval_entail_wit_4 : eval_entail_wit_4
  proof_of_eval_entail_wit_5 : eval_entail_wit_5
  proof_of_eval_return_wit_1 : eval_return_wit_1
  proof_of_eval_return_wit_2 : eval_return_wit_2
  proof_of_eval_return_wit_3 : eval_return_wit_3
  proof_of_eval_return_wit_4 : eval_return_wit_4
  proof_of_eval_return_wit_5 : eval_return_wit_5
  proof_of_eval_return_wit_6 : eval_return_wit_6
  proof_of_eval_return_wit_7 : eval_return_wit_7
  proof_of_eval_return_wit_8 : eval_return_wit_8
  proof_of_eval_return_wit_9 : eval_return_wit_9
  proof_of_eval_return_wit_10 : eval_return_wit_10
  proof_of_eval_return_wit_11 : eval_return_wit_11
  proof_of_eval_return_wit_12 : eval_return_wit_12
  proof_of_eval_return_wit_13 : eval_return_wit_13
  proof_of_eval_return_wit_14 : eval_return_wit_14
  proof_of_eval_return_wit_15 : eval_return_wit_15
  proof_of_eval_return_wit_16 : eval_return_wit_16
  proof_of_eval_return_wit_17 : eval_return_wit_17
  proof_of_eval_return_wit_18 : eval_return_wit_18
  proof_of_eval_return_wit_19 : eval_return_wit_19
  proof_of_eval_return_wit_20 : eval_return_wit_20
  proof_of_eval_return_wit_21 : eval_return_wit_21
  proof_of_eval_return_wit_22 : eval_return_wit_22
  proof_of_eval_return_wit_23 : eval_return_wit_23
  proof_of_eval_return_wit_24 : eval_return_wit_24
  proof_of_eval_return_wit_25 : eval_return_wit_25
  proof_of_eval_return_wit_26 : eval_return_wit_26
  proof_of_eval_return_wit_27 : eval_return_wit_27
  proof_of_eval_return_wit_28 : eval_return_wit_28
  proof_of_eval_partial_solve_wit_1 : eval_partial_solve_wit_1
  proof_of_eval_partial_solve_wit_2_pure : eval_partial_solve_wit_2_pure
  proof_of_eval_partial_solve_wit_2 : eval_partial_solve_wit_2
  proof_of_eval_partial_solve_wit_3_pure : eval_partial_solve_wit_3_pure
  proof_of_eval_partial_solve_wit_3 : eval_partial_solve_wit_3
  proof_of_eval_partial_solve_wit_4_pure : eval_partial_solve_wit_4_pure
  proof_of_eval_partial_solve_wit_4 : eval_partial_solve_wit_4
  proof_of_eval_partial_solve_wit_5_pure : eval_partial_solve_wit_5_pure
  proof_of_eval_partial_solve_wit_5 : eval_partial_solve_wit_5
  proof_of_eval_partial_solve_wit_6_pure : eval_partial_solve_wit_6_pure
  proof_of_eval_partial_solve_wit_6 : eval_partial_solve_wit_6
  proof_of_eval_partial_solve_wit_7_pure : eval_partial_solve_wit_7_pure
  proof_of_eval_partial_solve_wit_7 : eval_partial_solve_wit_7
  proof_of_eval_partial_solve_wit_8_pure : eval_partial_solve_wit_8_pure
  proof_of_eval_partial_solve_wit_8 : eval_partial_solve_wit_8
  proof_of_eval_partial_solve_wit_9_pure : eval_partial_solve_wit_9_pure
  proof_of_eval_partial_solve_wit_9 : eval_partial_solve_wit_9

end SimpleC.EE.eval_goal
