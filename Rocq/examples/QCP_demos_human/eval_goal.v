From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.QCP_demos_human Require Import eval_c_program.
From SimpleC.EE.QCP_demos_human Require Import eval_strategy_goal.
From SimpleC.EE.QCP_demos_human Require Import eval_strategy_proof.
From SimpleC.EE.QCP_demos_human Require Import eval_c_program_spec.
Import eval_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_human.eval_lib.
Local Open Scope sac_scope.

(*----- Function eval -----*)

Definition eval_safety_wit_1 :=
forall (e0: expr) (l: (@list Z)) (e: Z) (var_value: Z) (e_t: Z)  (PreH1 : (safe_eval e0 l )),
  ((( &( "e" ) )) # Ptr  |-> e)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> e_t)
  **  (store_expr_aux e e_t e0 )
  **  ((( &( "var_value" ) )) # Ptr  |-> var_value)
  **  (IntArray.full var_value 100 l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition eval_safety_wit_2 :=
forall (e0: expr) (l: (@list Z)) (e: Z) (var_value: Z) (e_t: Z)  (PreH1 : (safe_eval e0 l )) (PreH2 : (0 <> e_t)),
  ((( &( "e" ) )) # Ptr  |-> e)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> e_t)
  **  (store_expr_aux e e_t e0 )
  **  ((( &( "var_value" ) )) # Ptr  |-> var_value)
  **  (IntArray.full var_value 100 l )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition eval_safety_wit_3 :=
forall (e0: expr) (l: (@list Z)) (e: Z) (var_value: Z) (e_t: Z)  (PreH1 : (safe_eval e0 l )) (PreH2 : (0 <> e_t)) (PreH3 : (1 <> e_t)),
  ((( &( "e" ) )) # Ptr  |-> e)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> e_t)
  **  (store_expr_aux e e_t e0 )
  **  ((( &( "var_value" ) )) # Ptr  |-> var_value)
  **  (IntArray.full var_value 100 l )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition eval_safety_wit_4 :=
forall (e0: expr) (l: (@list Z)) (e: Z) (var_value: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z)  (PreH1 : (2 = 2)) (PreH2 : (e0 = (EBinop (op) (e1) (e2)))) (PreH3 : (v = (BinOpID (op)))) (PreH4 : (safe_eval e0 l )) (PreH5 : (0 <> e_t)) (PreH6 : (1 <> e_t)) (PreH7 : (2 = e_t)),
  ((( &( "e" ) )) # Ptr  |-> e)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  (store_expr v_2 e1 )
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
  **  (store_expr v_3 e2 )
  **  ((( &( "var_value" ) )) # Ptr  |-> var_value)
  **  (IntArray.full var_value 100 l )
|--
  “ (11 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 11) ”
.

Definition eval_safety_wit_5 :=
forall (e0: expr) (l: (@list Z)) (e: Z) (var_value: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v = 11)) (PreH4 : (e0 = (EBinop (op) (e1) (e2)))) (PreH5 : (v = (BinOpID (op)))) (PreH6 : (safe_eval e0 l )) (PreH7 : (0 <> e_t)) (PreH8 : (1 <> e_t)) (PreH9 : (2 = e_t)) (PreH10 : (retval <> 0)) (PreH11 : (retval_2 <> 0)),
  (store_expr v_3 e2 )
  **  (IntArray.full var_value 100 l )
  **  (store_expr v_2 e1 )
  **  ((( &( "e" ) )) # Ptr  |-> e)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
  **  ((( &( "var_value" ) )) # Ptr  |-> var_value)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition eval_safety_wit_6 :=
forall (e0: expr) (l: (@list Z)) (e: Z) (var_value: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v = 11)) (PreH4 : (e0 = (EBinop (op) (e1) (e2)))) (PreH5 : (v = (BinOpID (op)))) (PreH6 : (safe_eval e0 l )) (PreH7 : (0 <> e_t)) (PreH8 : (1 <> e_t)) (PreH9 : (2 = e_t)) (PreH10 : (retval <> 0)) (PreH11 : (retval_2 = 0)),
  (store_expr v_3 e2 )
  **  (IntArray.full var_value 100 l )
  **  (store_expr v_2 e1 )
  **  ((( &( "e" ) )) # Ptr  |-> e)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
  **  ((( &( "var_value" ) )) # Ptr  |-> var_value)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition eval_safety_wit_7 :=
forall (e0: expr) (l: (@list Z)) (e: Z) (var_value: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z)  (PreH1 : (retval = (expr_eval (e1) (l)))) (PreH2 : (v = 11)) (PreH3 : (e0 = (EBinop (op) (e1) (e2)))) (PreH4 : (v = (BinOpID (op)))) (PreH5 : (safe_eval e0 l )) (PreH6 : (0 <> e_t)) (PreH7 : (1 <> e_t)) (PreH8 : (2 = e_t)) (PreH9 : (retval = 0)),
  (store_expr v_2 e1 )
  **  (IntArray.full var_value 100 l )
  **  ((( &( "e" ) )) # Ptr  |-> e)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
  **  (store_expr v_3 e2 )
  **  ((( &( "var_value" ) )) # Ptr  |-> var_value)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition eval_safety_wit_8 :=
forall (e0: expr) (l: (@list Z)) (e: Z) (var_value: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z)  (PreH1 : (v <> 11)) (PreH2 : (2 = 2)) (PreH3 : (e0 = (EBinop (op) (e1) (e2)))) (PreH4 : (v = (BinOpID (op)))) (PreH5 : (safe_eval e0 l )) (PreH6 : (0 <> e_t)) (PreH7 : (1 <> e_t)) (PreH8 : (2 = e_t)),
  ((( &( "e" ) )) # Ptr  |-> e)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  (store_expr v_2 e1 )
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
  **  (store_expr v_3 e2 )
  **  ((( &( "var_value" ) )) # Ptr  |-> var_value)
  **  (IntArray.full var_value 100 l )
|--
  “ (12 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 12) ”
.

Definition eval_safety_wit_9 :=
forall (e0: expr) (l: (@list Z)) (e: Z) (var_value: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z)  (PreH1 : (retval = (expr_eval (e1) (l)))) (PreH2 : (v = 12)) (PreH3 : (v <> 11)) (PreH4 : (e0 = (EBinop (op) (e1) (e2)))) (PreH5 : (v = (BinOpID (op)))) (PreH6 : (safe_eval e0 l )) (PreH7 : (0 <> e_t)) (PreH8 : (1 <> e_t)) (PreH9 : (2 = e_t)) (PreH10 : (retval <> 0)),
  (store_expr v_2 e1 )
  **  (IntArray.full var_value 100 l )
  **  ((( &( "e" ) )) # Ptr  |-> e)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
  **  (store_expr v_3 e2 )
  **  ((( &( "var_value" ) )) # Ptr  |-> var_value)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition eval_safety_wit_10 :=
forall (e0: expr) (l: (@list Z)) (e: Z) (var_value: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v = 12)) (PreH4 : (v <> 11)) (PreH5 : (e0 = (EBinop (op) (e1) (e2)))) (PreH6 : (v = (BinOpID (op)))) (PreH7 : (safe_eval e0 l )) (PreH8 : (0 <> e_t)) (PreH9 : (1 <> e_t)) (PreH10 : (2 = e_t)) (PreH11 : (retval = 0)) (PreH12 : (retval_2 <> 0)),
  (store_expr v_3 e2 )
  **  (IntArray.full var_value 100 l )
  **  (store_expr v_2 e1 )
  **  ((( &( "e" ) )) # Ptr  |-> e)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
  **  ((( &( "var_value" ) )) # Ptr  |-> var_value)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition eval_safety_wit_11 :=
forall (e0: expr) (l: (@list Z)) (e: Z) (var_value: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v = 12)) (PreH4 : (v <> 11)) (PreH5 : (e0 = (EBinop (op) (e1) (e2)))) (PreH6 : (v = (BinOpID (op)))) (PreH7 : (safe_eval e0 l )) (PreH8 : (0 <> e_t)) (PreH9 : (1 <> e_t)) (PreH10 : (2 = e_t)) (PreH11 : (retval = 0)) (PreH12 : (retval_2 = 0)),
  (store_expr v_3 e2 )
  **  (IntArray.full var_value 100 l )
  **  (store_expr v_2 e1 )
  **  ((( &( "e" ) )) # Ptr  |-> e)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
  **  ((( &( "var_value" ) )) # Ptr  |-> var_value)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition eval_safety_wit_12 :=
forall (e0: expr) (l: (@list Z)) (e: Z) (var_value: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v <> 12)) (PreH4 : (v <> 11)) (PreH5 : (e0 = (EBinop (op) (e1) (e2)))) (PreH6 : (v = (BinOpID (op)))) (PreH7 : (safe_eval e0 l )) (PreH8 : (0 <> e_t)) (PreH9 : (1 <> e_t)) (PreH10 : (2 = e_t)),
  (store_expr v_3 e2 )
  **  (IntArray.full var_value 100 l )
  **  ((( &( "right_val" ) )) # Int  |-> retval_2)
  **  (store_expr v_2 e1 )
  **  ((( &( "left_val" ) )) # Int  |-> retval)
  **  ((( &( "e" ) )) # Ptr  |-> e)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
  **  ((( &( "var_value" ) )) # Ptr  |-> var_value)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition eval_safety_wit_13 :=
(
forall (e0: expr) (l: (@list Z)) (e: Z) (var_value: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v <> 12)) (PreH4 : (v <> 11)) (PreH5 : (e0 = (EBinop (op) (e1) (e2)))) (PreH6 : (v = (BinOpID (op)))) (PreH7 : (safe_eval e0 l )) (PreH8 : (0 <> e_t)) (PreH9 : (1 <> e_t)) (PreH10 : (2 = e_t)) (PreH11 : (0 = v)),
  (store_expr v_3 e2 )
  **  (IntArray.full var_value 100 l )
  **  ((( &( "right_val" ) )) # Int  |-> retval_2)
  **  (store_expr v_2 e1 )
  **  ((( &( "left_val" ) )) # Int  |-> retval)
  **  ((( &( "e" ) )) # Ptr  |-> e)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
  **  ((( &( "var_value" ) )) # Ptr  |-> var_value)
|--
  “ ((retval + retval_2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (retval + retval_2 )) ”
) \/
(
forall (e0: expr) (l: (@list Z)) (e: Z) (var_value: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v <> 12)) (PreH4 : (v <> 11)) (PreH5 : (e0 = (EBinop (op) (e1) (e2)))) (PreH6 : (v = (BinOpID (op)))) (PreH7 : (safe_eval e0 l )) (PreH8 : (0 <> e_t)) (PreH9 : (1 <> e_t)) (PreH10 : (2 = e_t)) (PreH11 : (0 = v)),
  (store_expr v_3 e2 )
  **  (IntArray.full var_value 100 l )
  **  ((( &( "right_val" ) )) # Int  |-> retval_2)
  **  (store_expr v_2 e1 )
  **  ((( &( "left_val" ) )) # Int  |-> retval)
  **  ((( &( "e" ) )) # Ptr  |-> e)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
  **  ((( &( "var_value" ) )) # Ptr  |-> var_value)
|--
  “ ((retval + retval_2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (retval + retval_2 )) ”
).

Definition eval_safety_wit_13_split_goal_1 :=
forall (e0: expr) (l: (@list Z)) (e: Z) (var_value: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v <> 12)) (PreH4 : (v <> 11)) (PreH5 : (e0 = (EBinop (op) (e1) (e2)))) (PreH6 : (v = (BinOpID (op)))) (PreH7 : (safe_eval e0 l )) (PreH8 : (0 <> e_t)) (PreH9 : (1 <> e_t)) (PreH10 : (2 = e_t)) (PreH11 : (0 = v)),
  (store_expr v_3 e2 )
  **  (IntArray.full var_value 100 l )
  **  ((( &( "right_val" ) )) # Int  |-> retval_2)
  **  (store_expr v_2 e1 )
  **  ((( &( "left_val" ) )) # Int  |-> retval)
  **  ((( &( "e" ) )) # Ptr  |-> e)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
  **  ((( &( "var_value" ) )) # Ptr  |-> var_value)
|--
  “ ((retval + retval_2 ) <= INT_MAX) ”
.

Definition eval_safety_wit_13_split_goal_2 :=
forall (e0: expr) (l: (@list Z)) (e: Z) (var_value: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v <> 12)) (PreH4 : (v <> 11)) (PreH5 : (e0 = (EBinop (op) (e1) (e2)))) (PreH6 : (v = (BinOpID (op)))) (PreH7 : (safe_eval e0 l )) (PreH8 : (0 <> e_t)) (PreH9 : (1 <> e_t)) (PreH10 : (2 = e_t)) (PreH11 : (0 = v)),
  (store_expr v_3 e2 )
  **  (IntArray.full var_value 100 l )
  **  ((( &( "right_val" ) )) # Int  |-> retval_2)
  **  (store_expr v_2 e1 )
  **  ((( &( "left_val" ) )) # Int  |-> retval)
  **  ((( &( "e" ) )) # Ptr  |-> e)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
  **  ((( &( "var_value" ) )) # Ptr  |-> var_value)
|--
  “ ((INT_MIN) <= (retval + retval_2 )) ”
.

Definition eval_safety_wit_14 :=
forall (e0: expr) (l: (@list Z)) (e: Z) (var_value: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v <> 12)) (PreH4 : (v <> 11)) (PreH5 : (e0 = (EBinop (op) (e1) (e2)))) (PreH6 : (v = (BinOpID (op)))) (PreH7 : (safe_eval e0 l )) (PreH8 : (0 <> e_t)) (PreH9 : (1 <> e_t)) (PreH10 : (2 = e_t)) (PreH11 : (0 <> v)),
  (store_expr v_3 e2 )
  **  (IntArray.full var_value 100 l )
  **  ((( &( "right_val" ) )) # Int  |-> retval_2)
  **  (store_expr v_2 e1 )
  **  ((( &( "left_val" ) )) # Int  |-> retval)
  **  ((( &( "e" ) )) # Ptr  |-> e)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
  **  ((( &( "var_value" ) )) # Ptr  |-> var_value)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition eval_safety_wit_15 :=
(
forall (e0: expr) (l: (@list Z)) (e: Z) (var_value: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v <> 12)) (PreH4 : (v <> 11)) (PreH5 : (e0 = (EBinop (op) (e1) (e2)))) (PreH6 : (v = (BinOpID (op)))) (PreH7 : (safe_eval e0 l )) (PreH8 : (0 <> e_t)) (PreH9 : (1 <> e_t)) (PreH10 : (2 = e_t)) (PreH11 : (0 <> v)) (PreH12 : (1 = v)),
  (store_expr v_3 e2 )
  **  (IntArray.full var_value 100 l )
  **  ((( &( "right_val" ) )) # Int  |-> retval_2)
  **  (store_expr v_2 e1 )
  **  ((( &( "left_val" ) )) # Int  |-> retval)
  **  ((( &( "e" ) )) # Ptr  |-> e)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
  **  ((( &( "var_value" ) )) # Ptr  |-> var_value)
|--
  “ ((retval - retval_2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (retval - retval_2 )) ”
) \/
(
forall (e0: expr) (l: (@list Z)) (e: Z) (var_value: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v <> 12)) (PreH4 : (v <> 11)) (PreH5 : (e0 = (EBinop (op) (e1) (e2)))) (PreH6 : (v = (BinOpID (op)))) (PreH7 : (safe_eval e0 l )) (PreH8 : (0 <> e_t)) (PreH9 : (1 <> e_t)) (PreH10 : (2 = e_t)) (PreH11 : (0 <> v)) (PreH12 : (1 = v)),
  (store_expr v_3 e2 )
  **  (IntArray.full var_value 100 l )
  **  ((( &( "right_val" ) )) # Int  |-> retval_2)
  **  (store_expr v_2 e1 )
  **  ((( &( "left_val" ) )) # Int  |-> retval)
  **  ((( &( "e" ) )) # Ptr  |-> e)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
  **  ((( &( "var_value" ) )) # Ptr  |-> var_value)
|--
  “ ((retval - retval_2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (retval - retval_2 )) ”
).

Definition eval_safety_wit_15_split_goal_1 :=
forall (e0: expr) (l: (@list Z)) (e: Z) (var_value: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v <> 12)) (PreH4 : (v <> 11)) (PreH5 : (e0 = (EBinop (op) (e1) (e2)))) (PreH6 : (v = (BinOpID (op)))) (PreH7 : (safe_eval e0 l )) (PreH8 : (0 <> e_t)) (PreH9 : (1 <> e_t)) (PreH10 : (2 = e_t)) (PreH11 : (0 <> v)) (PreH12 : (1 = v)),
  (store_expr v_3 e2 )
  **  (IntArray.full var_value 100 l )
  **  ((( &( "right_val" ) )) # Int  |-> retval_2)
  **  (store_expr v_2 e1 )
  **  ((( &( "left_val" ) )) # Int  |-> retval)
  **  ((( &( "e" ) )) # Ptr  |-> e)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
  **  ((( &( "var_value" ) )) # Ptr  |-> var_value)
|--
  “ ((retval - retval_2 ) <= INT_MAX) ”
.

Definition eval_safety_wit_15_split_goal_2 :=
forall (e0: expr) (l: (@list Z)) (e: Z) (var_value: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v <> 12)) (PreH4 : (v <> 11)) (PreH5 : (e0 = (EBinop (op) (e1) (e2)))) (PreH6 : (v = (BinOpID (op)))) (PreH7 : (safe_eval e0 l )) (PreH8 : (0 <> e_t)) (PreH9 : (1 <> e_t)) (PreH10 : (2 = e_t)) (PreH11 : (0 <> v)) (PreH12 : (1 = v)),
  (store_expr v_3 e2 )
  **  (IntArray.full var_value 100 l )
  **  ((( &( "right_val" ) )) # Int  |-> retval_2)
  **  (store_expr v_2 e1 )
  **  ((( &( "left_val" ) )) # Int  |-> retval)
  **  ((( &( "e" ) )) # Ptr  |-> e)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
  **  ((( &( "var_value" ) )) # Ptr  |-> var_value)
|--
  “ ((INT_MIN) <= (retval - retval_2 )) ”
.

Definition eval_safety_wit_16 :=
forall (e0: expr) (l: (@list Z)) (e: Z) (var_value: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v <> 12)) (PreH4 : (v <> 11)) (PreH5 : (e0 = (EBinop (op) (e1) (e2)))) (PreH6 : (v = (BinOpID (op)))) (PreH7 : (safe_eval e0 l )) (PreH8 : (0 <> e_t)) (PreH9 : (1 <> e_t)) (PreH10 : (2 = e_t)) (PreH11 : (0 <> v)) (PreH12 : (1 <> v)),
  (store_expr v_3 e2 )
  **  (IntArray.full var_value 100 l )
  **  ((( &( "right_val" ) )) # Int  |-> retval_2)
  **  (store_expr v_2 e1 )
  **  ((( &( "left_val" ) )) # Int  |-> retval)
  **  ((( &( "e" ) )) # Ptr  |-> e)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
  **  ((( &( "var_value" ) )) # Ptr  |-> var_value)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition eval_safety_wit_17 :=
(
forall (e0: expr) (l: (@list Z)) (e: Z) (var_value: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v <> 12)) (PreH4 : (v <> 11)) (PreH5 : (e0 = (EBinop (op) (e1) (e2)))) (PreH6 : (v = (BinOpID (op)))) (PreH7 : (safe_eval e0 l )) (PreH8 : (0 <> e_t)) (PreH9 : (1 <> e_t)) (PreH10 : (2 = e_t)) (PreH11 : (0 <> v)) (PreH12 : (1 <> v)) (PreH13 : (2 = v)),
  (store_expr v_3 e2 )
  **  (IntArray.full var_value 100 l )
  **  ((( &( "right_val" ) )) # Int  |-> retval_2)
  **  (store_expr v_2 e1 )
  **  ((( &( "left_val" ) )) # Int  |-> retval)
  **  ((( &( "e" ) )) # Ptr  |-> e)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
  **  ((( &( "var_value" ) )) # Ptr  |-> var_value)
|--
  “ ((retval * retval_2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (retval * retval_2 )) ”
) \/
(
forall (e0: expr) (l: (@list Z)) (e: Z) (var_value: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v <> 12)) (PreH4 : (v <> 11)) (PreH5 : (e0 = (EBinop (op) (e1) (e2)))) (PreH6 : (v = (BinOpID (op)))) (PreH7 : (safe_eval e0 l )) (PreH8 : (0 <> e_t)) (PreH9 : (1 <> e_t)) (PreH10 : (2 = e_t)) (PreH11 : (0 <> v)) (PreH12 : (1 <> v)) (PreH13 : (2 = v)),
  (store_expr v_3 e2 )
  **  (IntArray.full var_value 100 l )
  **  ((( &( "right_val" ) )) # Int  |-> retval_2)
  **  (store_expr v_2 e1 )
  **  ((( &( "left_val" ) )) # Int  |-> retval)
  **  ((( &( "e" ) )) # Ptr  |-> e)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
  **  ((( &( "var_value" ) )) # Ptr  |-> var_value)
|--
  “ ((retval * retval_2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (retval * retval_2 )) ”
).

Definition eval_safety_wit_17_split_goal_1 :=
forall (e0: expr) (l: (@list Z)) (e: Z) (var_value: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v <> 12)) (PreH4 : (v <> 11)) (PreH5 : (e0 = (EBinop (op) (e1) (e2)))) (PreH6 : (v = (BinOpID (op)))) (PreH7 : (safe_eval e0 l )) (PreH8 : (0 <> e_t)) (PreH9 : (1 <> e_t)) (PreH10 : (2 = e_t)) (PreH11 : (0 <> v)) (PreH12 : (1 <> v)) (PreH13 : (2 = v)),
  (store_expr v_3 e2 )
  **  (IntArray.full var_value 100 l )
  **  ((( &( "right_val" ) )) # Int  |-> retval_2)
  **  (store_expr v_2 e1 )
  **  ((( &( "left_val" ) )) # Int  |-> retval)
  **  ((( &( "e" ) )) # Ptr  |-> e)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
  **  ((( &( "var_value" ) )) # Ptr  |-> var_value)
|--
  “ ((retval * retval_2 ) <= INT_MAX) ”
.

Definition eval_safety_wit_17_split_goal_2 :=
forall (e0: expr) (l: (@list Z)) (e: Z) (var_value: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v <> 12)) (PreH4 : (v <> 11)) (PreH5 : (e0 = (EBinop (op) (e1) (e2)))) (PreH6 : (v = (BinOpID (op)))) (PreH7 : (safe_eval e0 l )) (PreH8 : (0 <> e_t)) (PreH9 : (1 <> e_t)) (PreH10 : (2 = e_t)) (PreH11 : (0 <> v)) (PreH12 : (1 <> v)) (PreH13 : (2 = v)),
  (store_expr v_3 e2 )
  **  (IntArray.full var_value 100 l )
  **  ((( &( "right_val" ) )) # Int  |-> retval_2)
  **  (store_expr v_2 e1 )
  **  ((( &( "left_val" ) )) # Int  |-> retval)
  **  ((( &( "e" ) )) # Ptr  |-> e)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
  **  ((( &( "var_value" ) )) # Ptr  |-> var_value)
|--
  “ ((INT_MIN) <= (retval * retval_2 )) ”
.

Definition eval_safety_wit_18 :=
forall (e0: expr) (l: (@list Z)) (e: Z) (var_value: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v <> 12)) (PreH4 : (v <> 11)) (PreH5 : (e0 = (EBinop (op) (e1) (e2)))) (PreH6 : (v = (BinOpID (op)))) (PreH7 : (safe_eval e0 l )) (PreH8 : (0 <> e_t)) (PreH9 : (1 <> e_t)) (PreH10 : (2 = e_t)) (PreH11 : (0 <> v)) (PreH12 : (1 <> v)) (PreH13 : (2 <> v)),
  (store_expr v_3 e2 )
  **  (IntArray.full var_value 100 l )
  **  ((( &( "right_val" ) )) # Int  |-> retval_2)
  **  (store_expr v_2 e1 )
  **  ((( &( "left_val" ) )) # Int  |-> retval)
  **  ((( &( "e" ) )) # Ptr  |-> e)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
  **  ((( &( "var_value" ) )) # Ptr  |-> var_value)
|--
  “ (3 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 3) ”
.

Definition eval_safety_wit_19 :=
(
forall (e0: expr) (l: (@list Z)) (e: Z) (var_value: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v <> 12)) (PreH4 : (v <> 11)) (PreH5 : (e0 = (EBinop (op) (e1) (e2)))) (PreH6 : (v = (BinOpID (op)))) (PreH7 : (safe_eval e0 l )) (PreH8 : (0 <> e_t)) (PreH9 : (1 <> e_t)) (PreH10 : (2 = e_t)) (PreH11 : (0 <> v)) (PreH12 : (1 <> v)) (PreH13 : (2 <> v)) (PreH14 : (3 = v)),
  (store_expr v_3 e2 )
  **  (IntArray.full var_value 100 l )
  **  ((( &( "right_val" ) )) # Int  |-> retval_2)
  **  (store_expr v_2 e1 )
  **  ((( &( "left_val" ) )) # Int  |-> retval)
  **  ((( &( "e" ) )) # Ptr  |-> e)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
  **  ((( &( "var_value" ) )) # Ptr  |-> var_value)
|--
  “ ((retval <> (INT_MIN)) \/ (retval_2 <> (-1))) ”
  &&  “ (retval_2 <> 0) ”
) \/
(
forall (e0: expr) (l: (@list Z)) (e: Z) (var_value: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v <> 12)) (PreH4 : (v <> 11)) (PreH5 : (e0 = (EBinop (op) (e1) (e2)))) (PreH6 : (v = (BinOpID (op)))) (PreH7 : (safe_eval e0 l )) (PreH8 : (0 <> e_t)) (PreH9 : (1 <> e_t)) (PreH10 : (2 = e_t)) (PreH11 : (0 <> v)) (PreH12 : (1 <> v)) (PreH13 : (2 <> v)) (PreH14 : (3 = v)),
  (store_expr v_3 e2 )
  **  (IntArray.full var_value 100 l )
  **  ((( &( "right_val" ) )) # Int  |-> retval_2)
  **  (store_expr v_2 e1 )
  **  ((( &( "left_val" ) )) # Int  |-> retval)
  **  ((( &( "e" ) )) # Ptr  |-> e)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
  **  ((( &( "var_value" ) )) # Ptr  |-> var_value)
|--
  “ ((retval <> (INT_MIN)) \/ (retval_2 <> (-1))) ”
  &&  “ (retval_2 <> 0) ”
).

Definition eval_safety_wit_19_split_goal_1 :=
forall (e0: expr) (l: (@list Z)) (e: Z) (var_value: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v <> 12)) (PreH4 : (v <> 11)) (PreH5 : (e0 = (EBinop (op) (e1) (e2)))) (PreH6 : (v = (BinOpID (op)))) (PreH7 : (safe_eval e0 l )) (PreH8 : (0 <> e_t)) (PreH9 : (1 <> e_t)) (PreH10 : (2 = e_t)) (PreH11 : (0 <> v)) (PreH12 : (1 <> v)) (PreH13 : (2 <> v)) (PreH14 : (3 = v)),
  (store_expr v_3 e2 )
  **  (IntArray.full var_value 100 l )
  **  ((( &( "right_val" ) )) # Int  |-> retval_2)
  **  (store_expr v_2 e1 )
  **  ((( &( "left_val" ) )) # Int  |-> retval)
  **  ((( &( "e" ) )) # Ptr  |-> e)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
  **  ((( &( "var_value" ) )) # Ptr  |-> var_value)
|--
  “ ((retval <> (INT_MIN)) \/ (retval_2 <> (-1))) ”
.

Definition eval_safety_wit_19_split_goal_2 :=
forall (e0: expr) (l: (@list Z)) (e: Z) (var_value: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v <> 12)) (PreH4 : (v <> 11)) (PreH5 : (e0 = (EBinop (op) (e1) (e2)))) (PreH6 : (v = (BinOpID (op)))) (PreH7 : (safe_eval e0 l )) (PreH8 : (0 <> e_t)) (PreH9 : (1 <> e_t)) (PreH10 : (2 = e_t)) (PreH11 : (0 <> v)) (PreH12 : (1 <> v)) (PreH13 : (2 <> v)) (PreH14 : (3 = v)),
  (store_expr v_3 e2 )
  **  (IntArray.full var_value 100 l )
  **  ((( &( "right_val" ) )) # Int  |-> retval_2)
  **  (store_expr v_2 e1 )
  **  ((( &( "left_val" ) )) # Int  |-> retval)
  **  ((( &( "e" ) )) # Ptr  |-> e)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
  **  ((( &( "var_value" ) )) # Ptr  |-> var_value)
|--
  “ (retval_2 <> 0) ”
.

Definition eval_safety_wit_20 :=
forall (e0: expr) (l: (@list Z)) (e: Z) (var_value: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v <> 12)) (PreH4 : (v <> 11)) (PreH5 : (e0 = (EBinop (op) (e1) (e2)))) (PreH6 : (v = (BinOpID (op)))) (PreH7 : (safe_eval e0 l )) (PreH8 : (0 <> e_t)) (PreH9 : (1 <> e_t)) (PreH10 : (2 = e_t)) (PreH11 : (0 <> v)) (PreH12 : (1 <> v)) (PreH13 : (2 <> v)) (PreH14 : (3 <> v)),
  (store_expr v_3 e2 )
  **  (IntArray.full var_value 100 l )
  **  ((( &( "right_val" ) )) # Int  |-> retval_2)
  **  (store_expr v_2 e1 )
  **  ((( &( "left_val" ) )) # Int  |-> retval)
  **  ((( &( "e" ) )) # Ptr  |-> e)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
  **  ((( &( "var_value" ) )) # Ptr  |-> var_value)
|--
  “ (4 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 4) ”
.

Definition eval_safety_wit_21 :=
(
forall (e0: expr) (l: (@list Z)) (e: Z) (var_value: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v <> 12)) (PreH4 : (v <> 11)) (PreH5 : (e0 = (EBinop (op) (e1) (e2)))) (PreH6 : (v = (BinOpID (op)))) (PreH7 : (safe_eval e0 l )) (PreH8 : (0 <> e_t)) (PreH9 : (1 <> e_t)) (PreH10 : (2 = e_t)) (PreH11 : (0 <> v)) (PreH12 : (1 <> v)) (PreH13 : (2 <> v)) (PreH14 : (3 <> v)) (PreH15 : (4 = v)),
  (store_expr v_3 e2 )
  **  (IntArray.full var_value 100 l )
  **  ((( &( "right_val" ) )) # Int  |-> retval_2)
  **  (store_expr v_2 e1 )
  **  ((( &( "left_val" ) )) # Int  |-> retval)
  **  ((( &( "e" ) )) # Ptr  |-> e)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
  **  ((( &( "var_value" ) )) # Ptr  |-> var_value)
|--
  “ ((retval <> (INT_MIN)) \/ (retval_2 <> (-1))) ”
  &&  “ (retval_2 <> 0) ”
) \/
(
forall (e0: expr) (l: (@list Z)) (e: Z) (var_value: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v <> 12)) (PreH4 : (v <> 11)) (PreH5 : (e0 = (EBinop (op) (e1) (e2)))) (PreH6 : (v = (BinOpID (op)))) (PreH7 : (safe_eval e0 l )) (PreH8 : (0 <> e_t)) (PreH9 : (1 <> e_t)) (PreH10 : (2 = e_t)) (PreH11 : (0 <> v)) (PreH12 : (1 <> v)) (PreH13 : (2 <> v)) (PreH14 : (3 <> v)) (PreH15 : (4 = v)),
  (store_expr v_3 e2 )
  **  (IntArray.full var_value 100 l )
  **  ((( &( "right_val" ) )) # Int  |-> retval_2)
  **  (store_expr v_2 e1 )
  **  ((( &( "left_val" ) )) # Int  |-> retval)
  **  ((( &( "e" ) )) # Ptr  |-> e)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
  **  ((( &( "var_value" ) )) # Ptr  |-> var_value)
|--
  “ ((retval <> (INT_MIN)) \/ (retval_2 <> (-1))) ”
  &&  “ (retval_2 <> 0) ”
).

Definition eval_safety_wit_21_split_goal_1 :=
forall (e0: expr) (l: (@list Z)) (e: Z) (var_value: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v <> 12)) (PreH4 : (v <> 11)) (PreH5 : (e0 = (EBinop (op) (e1) (e2)))) (PreH6 : (v = (BinOpID (op)))) (PreH7 : (safe_eval e0 l )) (PreH8 : (0 <> e_t)) (PreH9 : (1 <> e_t)) (PreH10 : (2 = e_t)) (PreH11 : (0 <> v)) (PreH12 : (1 <> v)) (PreH13 : (2 <> v)) (PreH14 : (3 <> v)) (PreH15 : (4 = v)),
  (store_expr v_3 e2 )
  **  (IntArray.full var_value 100 l )
  **  ((( &( "right_val" ) )) # Int  |-> retval_2)
  **  (store_expr v_2 e1 )
  **  ((( &( "left_val" ) )) # Int  |-> retval)
  **  ((( &( "e" ) )) # Ptr  |-> e)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
  **  ((( &( "var_value" ) )) # Ptr  |-> var_value)
|--
  “ ((retval <> (INT_MIN)) \/ (retval_2 <> (-1))) ”
.

Definition eval_safety_wit_21_split_goal_2 :=
forall (e0: expr) (l: (@list Z)) (e: Z) (var_value: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v <> 12)) (PreH4 : (v <> 11)) (PreH5 : (e0 = (EBinop (op) (e1) (e2)))) (PreH6 : (v = (BinOpID (op)))) (PreH7 : (safe_eval e0 l )) (PreH8 : (0 <> e_t)) (PreH9 : (1 <> e_t)) (PreH10 : (2 = e_t)) (PreH11 : (0 <> v)) (PreH12 : (1 <> v)) (PreH13 : (2 <> v)) (PreH14 : (3 <> v)) (PreH15 : (4 = v)),
  (store_expr v_3 e2 )
  **  (IntArray.full var_value 100 l )
  **  ((( &( "right_val" ) )) # Int  |-> retval_2)
  **  (store_expr v_2 e1 )
  **  ((( &( "left_val" ) )) # Int  |-> retval)
  **  ((( &( "e" ) )) # Ptr  |-> e)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
  **  ((( &( "var_value" ) )) # Ptr  |-> var_value)
|--
  “ (retval_2 <> 0) ”
.

Definition eval_safety_wit_22 :=
forall (e0: expr) (l: (@list Z)) (e: Z) (var_value: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v <> 12)) (PreH4 : (v <> 11)) (PreH5 : (e0 = (EBinop (op) (e1) (e2)))) (PreH6 : (v = (BinOpID (op)))) (PreH7 : (safe_eval e0 l )) (PreH8 : (0 <> e_t)) (PreH9 : (1 <> e_t)) (PreH10 : (2 = e_t)) (PreH11 : (0 <> v)) (PreH12 : (1 <> v)) (PreH13 : (2 <> v)) (PreH14 : (3 <> v)) (PreH15 : (4 <> v)),
  (store_expr v_3 e2 )
  **  (IntArray.full var_value 100 l )
  **  ((( &( "right_val" ) )) # Int  |-> retval_2)
  **  (store_expr v_2 e1 )
  **  ((( &( "left_val" ) )) # Int  |-> retval)
  **  ((( &( "e" ) )) # Ptr  |-> e)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
  **  ((( &( "var_value" ) )) # Ptr  |-> var_value)
|--
  “ (5 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 5) ”
.

Definition eval_safety_wit_23 :=
forall (e0: expr) (l: (@list Z)) (e: Z) (var_value: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v <> 12)) (PreH4 : (v <> 11)) (PreH5 : (e0 = (EBinop (op) (e1) (e2)))) (PreH6 : (v = (BinOpID (op)))) (PreH7 : (safe_eval e0 l )) (PreH8 : (0 <> e_t)) (PreH9 : (1 <> e_t)) (PreH10 : (2 = e_t)) (PreH11 : (0 <> v)) (PreH12 : (1 <> v)) (PreH13 : (2 <> v)) (PreH14 : (3 <> v)) (PreH15 : (4 <> v)) (PreH16 : (5 <> v)),
  (store_expr v_3 e2 )
  **  (IntArray.full var_value 100 l )
  **  ((( &( "right_val" ) )) # Int  |-> retval_2)
  **  (store_expr v_2 e1 )
  **  ((( &( "left_val" ) )) # Int  |-> retval)
  **  ((( &( "e" ) )) # Ptr  |-> e)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
  **  ((( &( "var_value" ) )) # Ptr  |-> var_value)
|--
  “ (6 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 6) ”
.

Definition eval_safety_wit_24 :=
forall (e0: expr) (l: (@list Z)) (e: Z) (var_value: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v <> 12)) (PreH4 : (v <> 11)) (PreH5 : (e0 = (EBinop (op) (e1) (e2)))) (PreH6 : (v = (BinOpID (op)))) (PreH7 : (safe_eval e0 l )) (PreH8 : (0 <> e_t)) (PreH9 : (1 <> e_t)) (PreH10 : (2 = e_t)) (PreH11 : (0 <> v)) (PreH12 : (1 <> v)) (PreH13 : (2 <> v)) (PreH14 : (3 <> v)) (PreH15 : (4 <> v)) (PreH16 : (5 <> v)) (PreH17 : (6 <> v)),
  (store_expr v_3 e2 )
  **  (IntArray.full var_value 100 l )
  **  ((( &( "right_val" ) )) # Int  |-> retval_2)
  **  (store_expr v_2 e1 )
  **  ((( &( "left_val" ) )) # Int  |-> retval)
  **  ((( &( "e" ) )) # Ptr  |-> e)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
  **  ((( &( "var_value" ) )) # Ptr  |-> var_value)
|--
  “ (7 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 7) ”
.

Definition eval_safety_wit_25 :=
forall (e0: expr) (l: (@list Z)) (e: Z) (var_value: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v <> 12)) (PreH4 : (v <> 11)) (PreH5 : (e0 = (EBinop (op) (e1) (e2)))) (PreH6 : (v = (BinOpID (op)))) (PreH7 : (safe_eval e0 l )) (PreH8 : (0 <> e_t)) (PreH9 : (1 <> e_t)) (PreH10 : (2 = e_t)) (PreH11 : (0 <> v)) (PreH12 : (1 <> v)) (PreH13 : (2 <> v)) (PreH14 : (3 <> v)) (PreH15 : (4 <> v)) (PreH16 : (5 <> v)) (PreH17 : (6 <> v)) (PreH18 : (7 <> v)),
  (store_expr v_3 e2 )
  **  (IntArray.full var_value 100 l )
  **  ((( &( "right_val" ) )) # Int  |-> retval_2)
  **  (store_expr v_2 e1 )
  **  ((( &( "left_val" ) )) # Int  |-> retval)
  **  ((( &( "e" ) )) # Ptr  |-> e)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
  **  ((( &( "var_value" ) )) # Ptr  |-> var_value)
|--
  “ (8 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 8) ”
.

Definition eval_safety_wit_26 :=
forall (e0: expr) (l: (@list Z)) (e: Z) (var_value: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v <> 12)) (PreH4 : (v <> 11)) (PreH5 : (e0 = (EBinop (op) (e1) (e2)))) (PreH6 : (v = (BinOpID (op)))) (PreH7 : (safe_eval e0 l )) (PreH8 : (0 <> e_t)) (PreH9 : (1 <> e_t)) (PreH10 : (2 = e_t)) (PreH11 : (0 <> v)) (PreH12 : (1 <> v)) (PreH13 : (2 <> v)) (PreH14 : (3 <> v)) (PreH15 : (4 <> v)) (PreH16 : (5 <> v)) (PreH17 : (6 <> v)) (PreH18 : (7 <> v)) (PreH19 : (8 <> v)),
  (store_expr v_3 e2 )
  **  (IntArray.full var_value 100 l )
  **  ((( &( "right_val" ) )) # Int  |-> retval_2)
  **  (store_expr v_2 e1 )
  **  ((( &( "left_val" ) )) # Int  |-> retval)
  **  ((( &( "e" ) )) # Ptr  |-> e)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
  **  ((( &( "var_value" ) )) # Ptr  |-> var_value)
|--
  “ (9 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 9) ”
.

Definition eval_safety_wit_27 :=
forall (e0: expr) (l: (@list Z)) (e: Z) (var_value: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v <> 12)) (PreH4 : (v <> 11)) (PreH5 : (e0 = (EBinop (op) (e1) (e2)))) (PreH6 : (v = (BinOpID (op)))) (PreH7 : (safe_eval e0 l )) (PreH8 : (0 <> e_t)) (PreH9 : (1 <> e_t)) (PreH10 : (2 = e_t)) (PreH11 : (0 <> v)) (PreH12 : (1 <> v)) (PreH13 : (2 <> v)) (PreH14 : (3 <> v)) (PreH15 : (4 <> v)) (PreH16 : (5 <> v)) (PreH17 : (6 <> v)) (PreH18 : (7 <> v)) (PreH19 : (8 <> v)) (PreH20 : (9 <> v)),
  (store_expr v_3 e2 )
  **  (IntArray.full var_value 100 l )
  **  ((( &( "right_val" ) )) # Int  |-> retval_2)
  **  (store_expr v_2 e1 )
  **  ((( &( "left_val" ) )) # Int  |-> retval)
  **  ((( &( "e" ) )) # Ptr  |-> e)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
  **  ((( &( "var_value" ) )) # Ptr  |-> var_value)
|--
  “ (10 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 10) ”
.

Definition eval_safety_wit_28 :=
(
forall (e0: expr) (l: (@list Z)) (e: Z) (var_value: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v <> 12)) (PreH4 : (v <> 11)) (PreH5 : (e0 = (EBinop (op) (e1) (e2)))) (PreH6 : (v = (BinOpID (op)))) (PreH7 : (safe_eval e0 l )) (PreH8 : (0 <> e_t)) (PreH9 : (1 <> e_t)) (PreH10 : (2 = e_t)) (PreH11 : (0 <> v)) (PreH12 : (1 <> v)) (PreH13 : (2 <> v)) (PreH14 : (3 <> v)) (PreH15 : (4 <> v)) (PreH16 : (5 <> v)) (PreH17 : (6 <> v)) (PreH18 : (7 <> v)) (PreH19 : (8 <> v)) (PreH20 : (9 <> v)) (PreH21 : (10 <> v)),
  (store_expr v_3 e2 )
  **  (IntArray.full var_value 100 l )
  **  ((( &( "right_val" ) )) # Int  |-> retval_2)
  **  (store_expr v_2 e1 )
  **  ((( &( "left_val" ) )) # Int  |-> retval)
  **  ((( &( "e" ) )) # Ptr  |-> e)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
  **  ((( &( "var_value" ) )) # Ptr  |-> var_value)
|--
  “ False ”
) \/
(
forall (e0: expr) (l: (@list Z)) (e: Z) (var_value: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v <> 12)) (PreH4 : (v <> 11)) (PreH5 : (e0 = (EBinop (op) (e1) (e2)))) (PreH6 : (v = (BinOpID (op)))) (PreH7 : (safe_eval e0 l )) (PreH8 : (0 <> e_t)) (PreH9 : (1 <> e_t)) (PreH10 : (2 = e_t)) (PreH11 : (0 <> v)) (PreH12 : (1 <> v)) (PreH13 : (2 <> v)) (PreH14 : (3 <> v)) (PreH15 : (4 <> v)) (PreH16 : (5 <> v)) (PreH17 : (6 <> v)) (PreH18 : (7 <> v)) (PreH19 : (8 <> v)) (PreH20 : (9 <> v)) (PreH21 : (10 <> v)),
  (store_expr v_3 e2 )
  **  (IntArray.full var_value 100 l )
  **  ((( &( "right_val" ) )) # Int  |-> retval_2)
  **  (store_expr v_2 e1 )
  **  ((( &( "left_val" ) )) # Int  |-> retval)
  **  ((( &( "e" ) )) # Ptr  |-> e)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
  **  ((( &( "var_value" ) )) # Ptr  |-> var_value)
|--
  “ False ”
).

Definition eval_safety_wit_28_split_goal_1 :=
forall (e0: expr) (l: (@list Z)) (e: Z) (var_value: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v <> 12)) (PreH4 : (v <> 11)) (PreH5 : (e0 = (EBinop (op) (e1) (e2)))) (PreH6 : (v = (BinOpID (op)))) (PreH7 : (safe_eval e0 l )) (PreH8 : (0 <> e_t)) (PreH9 : (1 <> e_t)) (PreH10 : (2 = e_t)) (PreH11 : (0 <> v)) (PreH12 : (1 <> v)) (PreH13 : (2 <> v)) (PreH14 : (3 <> v)) (PreH15 : (4 <> v)) (PreH16 : (5 <> v)) (PreH17 : (6 <> v)) (PreH18 : (7 <> v)) (PreH19 : (8 <> v)) (PreH20 : (9 <> v)) (PreH21 : (10 <> v)),
  (store_expr v_3 e2 )
  **  (IntArray.full var_value 100 l )
  **  ((( &( "right_val" ) )) # Int  |-> retval_2)
  **  (store_expr v_2 e1 )
  **  ((( &( "left_val" ) )) # Int  |-> retval)
  **  ((( &( "e" ) )) # Ptr  |-> e)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
  **  ((( &( "var_value" ) )) # Ptr  |-> var_value)
|--
  “ False ”
.

Definition eval_safety_wit_29 :=
forall (e0: expr) (l: (@list Z)) (e: Z) (var_value: Z) (e_t: Z)  (PreH1 : (safe_eval e0 l )) (PreH2 : (0 <> e_t)) (PreH3 : (1 <> e_t)) (PreH4 : (2 <> e_t)),
  ((( &( "e" ) )) # Ptr  |-> e)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> e_t)
  **  (store_expr_aux e e_t e0 )
  **  ((( &( "var_value" ) )) # Ptr  |-> var_value)
  **  (IntArray.full var_value 100 l )
|--
  “ (3 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 3) ”
.

Definition eval_safety_wit_30 :=
forall (e0: expr) (l: (@list Z)) (e: Z) (var_value: Z) (e_t: Z) (op: unop) (e1: expr) (v: Z) (v_2: Z)  (PreH1 : (3 = 3)) (PreH2 : (e0 = (EUnop (op) (e1)))) (PreH3 : (v = (UnOpID (op)))) (PreH4 : (safe_eval e0 l )) (PreH5 : (0 <> e_t)) (PreH6 : (1 <> e_t)) (PreH7 : (2 <> e_t)) (PreH8 : (3 = e_t)),
  ((( &( "e" ) )) # Ptr  |-> e)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 3)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "UNOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "UNOP" .ₛ "arg")) # Ptr  |-> v_2)
  **  (store_expr v_2 e1 )
  **  ((( &( "var_value" ) )) # Ptr  |-> var_value)
  **  (IntArray.full var_value 100 l )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition eval_safety_wit_31 :=
(
forall (e0: expr) (l: (@list Z)) (e: Z) (var_value: Z) (e_t: Z) (op: unop) (e1: expr) (v: Z) (v_2: Z) (retval: Z)  (PreH1 : (retval = (expr_eval (e1) (l)))) (PreH2 : (v <> 1)) (PreH3 : (e0 = (EUnop (op) (e1)))) (PreH4 : (v = (UnOpID (op)))) (PreH5 : (safe_eval e0 l )) (PreH6 : (0 <> e_t)) (PreH7 : (1 <> e_t)) (PreH8 : (2 <> e_t)) (PreH9 : (3 = e_t)),
  (store_expr v_2 e1 )
  **  (IntArray.full var_value 100 l )
  **  ((( &( "e" ) )) # Ptr  |-> e)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 3)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "UNOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "UNOP" .ₛ "arg")) # Ptr  |-> v_2)
  **  ((( &( "var_value" ) )) # Ptr  |-> var_value)
|--
  “ (retval <> (INT_MIN)) ”
) \/
(
forall (e0: expr) (l: (@list Z)) (e: Z) (var_value: Z) (e_t: Z) (op: unop) (e1: expr) (v: Z) (v_2: Z) (retval: Z)  (PreH1 : (retval = (expr_eval (e1) (l)))) (PreH2 : (v <> 1)) (PreH3 : (e0 = (EUnop (op) (e1)))) (PreH4 : (v = (UnOpID (op)))) (PreH5 : (safe_eval e0 l )) (PreH6 : (0 <> e_t)) (PreH7 : (1 <> e_t)) (PreH8 : (2 <> e_t)) (PreH9 : (3 = e_t)),
  (store_expr v_2 e1 )
  **  (IntArray.full var_value 100 l )
  **  ((( &( "e" ) )) # Ptr  |-> e)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 3)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "UNOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "UNOP" .ₛ "arg")) # Ptr  |-> v_2)
  **  ((( &( "var_value" ) )) # Ptr  |-> var_value)
|--
  “ (retval <> (INT_MIN)) ”
).

Definition eval_safety_wit_31_split_goal_1 :=
forall (e0: expr) (l: (@list Z)) (e: Z) (var_value: Z) (e_t: Z) (op: unop) (e1: expr) (v: Z) (v_2: Z) (retval: Z)  (PreH1 : (retval = (expr_eval (e1) (l)))) (PreH2 : (v <> 1)) (PreH3 : (e0 = (EUnop (op) (e1)))) (PreH4 : (v = (UnOpID (op)))) (PreH5 : (safe_eval e0 l )) (PreH6 : (0 <> e_t)) (PreH7 : (1 <> e_t)) (PreH8 : (2 <> e_t)) (PreH9 : (3 = e_t)),
  (store_expr v_2 e1 )
  **  (IntArray.full var_value 100 l )
  **  ((( &( "e" ) )) # Ptr  |-> e)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 3)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "UNOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "UNOP" .ₛ "arg")) # Ptr  |-> v_2)
  **  ((( &( "var_value" ) )) # Ptr  |-> var_value)
|--
  “ (retval <> (INT_MIN)) ”
.

Definition eval_safety_wit_32 :=
(
forall (e0: expr) (l: (@list Z)) (e: Z) (var_value: Z) (e_t: Z)  (PreH1 : (safe_eval e0 l )) (PreH2 : (0 <> e_t)) (PreH3 : (1 <> e_t)) (PreH4 : (2 <> e_t)) (PreH5 : (3 <> e_t)),
  ((( &( "e" ) )) # Ptr  |-> e)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> e_t)
  **  (store_expr_aux e e_t e0 )
  **  ((( &( "var_value" ) )) # Ptr  |-> var_value)
  **  (IntArray.full var_value 100 l )
|--
  “ False ”
) \/
(
forall (e0: expr) (l: (@list Z)) (e: Z) (var_value: Z) (e_t: Z)  (PreH1 : (safe_eval e0 l )) (PreH2 : (0 <> e_t)) (PreH3 : (1 <> e_t)) (PreH4 : (2 <> e_t)) (PreH5 : (3 <> e_t)),
  ((( &( "e" ) )) # Ptr  |-> e)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> e_t)
  **  (store_expr_aux e e_t e0 )
  **  ((( &( "var_value" ) )) # Ptr  |-> var_value)
  **  (IntArray.full var_value 100 l )
|--
  “ False ”
).

Definition eval_safety_wit_32_split_goal_1 :=
forall (e0: expr) (l: (@list Z)) (e: Z) (var_value: Z) (e_t: Z)  (PreH1 : (safe_eval e0 l )) (PreH2 : (0 <> e_t)) (PreH3 : (1 <> e_t)) (PreH4 : (2 <> e_t)) (PreH5 : (3 <> e_t)),
  ((( &( "e" ) )) # Ptr  |-> e)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> e_t)
  **  (store_expr_aux e e_t e0 )
  **  ((( &( "var_value" ) )) # Ptr  |-> var_value)
  **  (IntArray.full var_value 100 l )
|--
  “ False ”
.

Definition eval_return_wit_1 :=
(
forall (e0: expr) (l: (@list Z)) (e: Z) (var_value: Z) (e_t: Z) (op: unop) (e1: expr) (v: Z) (v_2: Z) (retval: Z)  (PreH1 : (retval = (expr_eval (e1) (l)))) (PreH2 : (v <> 1)) (PreH3 : (e0 = (EUnop (op) (e1)))) (PreH4 : (v = (UnOpID (op)))) (PreH5 : (safe_eval e0 l )) (PreH6 : (0 <> e_t)) (PreH7 : (1 <> e_t)) (PreH8 : (2 <> e_t)) (PreH9 : (3 = e_t)),
  (store_expr v_2 e1 )
  **  (IntArray.full var_value 100 l )
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 3)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "UNOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "UNOP" .ₛ "arg")) # Ptr  |-> v_2)
|--
  “ ((-retval) = (expr_eval (e0) (l))) ”
  &&  (store_expr e e0 )
  **  (IntArray.full var_value 100 l )
) \/
(
forall (e0: expr) (l: (@list Z)) (e: Z) (e_t: Z) (op: unop) (e1: expr) (v: Z) (v_2: Z) (retval: Z)  (PreH1 : (v <= INT_MAX)) (PreH2 : (3 <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (3 >= INT_MIN)) (PreH5 : (retval = (expr_eval (e1) (l)))) (PreH6 : (v <> 1)) (PreH7 : (e0 = (EUnop (op) (e1)))) (PreH8 : (v = (UnOpID (op)))) (PreH9 : (safe_eval e0 l )) (PreH10 : (0 <> e_t)) (PreH11 : (1 <> e_t)) (PreH12 : (2 <> e_t)) (PreH13 : (3 = e_t)),
  (store_expr v_2 e1 )
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 3)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "UNOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "UNOP" .ₛ "arg")) # Ptr  |-> v_2)
|--
  “ ((-retval) = (expr_eval (e0) (l))) ”
  &&  (store_expr e e0 )
).

Definition eval_return_wit_1_split_goal_1 :=
forall (e0: expr) (l: (@list Z)) (e: Z) (e_t: Z) (op: unop) (e1: expr) (v: Z) (v_2: Z) (retval: Z)  (PreH1 : (v <= INT_MAX)) (PreH2 : (3 <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (3 >= INT_MIN)) (PreH5 : (retval = (expr_eval (e1) (l)))) (PreH6 : (v <> 1)) (PreH7 : (e0 = (EUnop (op) (e1)))) (PreH8 : (v = (UnOpID (op)))) (PreH9 : (safe_eval e0 l )) (PreH10 : (0 <> e_t)) (PreH11 : (1 <> e_t)) (PreH12 : (2 <> e_t)) (PreH13 : (3 = e_t)),
  (store_expr v_2 e1 )
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 3)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "UNOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "UNOP" .ₛ "arg")) # Ptr  |-> v_2)
|--
  “ ((-retval) = (expr_eval (e0) (l))) ”
.

Definition eval_return_wit_1_split_goal_spatial :=
forall (e0: expr) (l: (@list Z)) (e: Z) (e_t: Z) (op: unop) (e1: expr) (v: Z) (v_2: Z) (retval: Z)  (PreH1 : (v <= INT_MAX)) (PreH2 : (3 <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (3 >= INT_MIN)) (PreH5 : (retval = (expr_eval (e1) (l)))) (PreH6 : (v <> 1)) (PreH7 : (e0 = (EUnop (op) (e1)))) (PreH8 : (v = (UnOpID (op)))) (PreH9 : (safe_eval e0 l )) (PreH10 : (0 <> e_t)) (PreH11 : (1 <> e_t)) (PreH12 : (2 <> e_t)) (PreH13 : (3 = e_t)),
  (store_expr v_2 e1 )
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 3)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "UNOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "UNOP" .ₛ "arg")) # Ptr  |-> v_2)
|--
  (store_expr e e0 )
.

Definition eval_return_wit_2 :=
(
forall (e0: expr) (l: (@list Z)) (e: Z) (var_value: Z) (e_t: Z) (op: unop) (e1: expr) (v: Z) (v_2: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v = 1)) (PreH4 : (e0 = (EUnop (op) (e1)))) (PreH5 : (v = (UnOpID (op)))) (PreH6 : (safe_eval e0 l )) (PreH7 : (0 <> e_t)) (PreH8 : (1 <> e_t)) (PreH9 : (2 <> e_t)) (PreH10 : (3 = e_t)),
  (store_expr v_2 e1 )
  **  (IntArray.full var_value 100 l )
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 3)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "UNOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "UNOP" .ₛ "arg")) # Ptr  |-> v_2)
|--
  “ (0 = (expr_eval (e0) (l))) ”
  &&  (store_expr e e0 )
  **  (IntArray.full var_value 100 l )
) \/
(
forall (e0: expr) (l: (@list Z)) (e: Z) (e_t: Z) (op: unop) (e1: expr) (v: Z) (v_2: Z) (retval: Z)  (PreH1 : (v <= INT_MAX)) (PreH2 : (3 <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (3 >= INT_MIN)) (PreH5 : (retval <> 0)) (PreH6 : (retval = (expr_eval (e1) (l)))) (PreH7 : (v = 1)) (PreH8 : (e0 = (EUnop (op) (e1)))) (PreH9 : (v = (UnOpID (op)))) (PreH10 : (safe_eval e0 l )) (PreH11 : (0 <> e_t)) (PreH12 : (1 <> e_t)) (PreH13 : (2 <> e_t)) (PreH14 : (3 = e_t)),
  (store_expr v_2 e1 )
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 3)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "UNOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "UNOP" .ₛ "arg")) # Ptr  |-> v_2)
|--
  “ (0 = (expr_eval (e0) (l))) ”
  &&  (store_expr e e0 )
).

Definition eval_return_wit_2_split_goal_1 :=
forall (e0: expr) (l: (@list Z)) (e: Z) (e_t: Z) (op: unop) (e1: expr) (v: Z) (v_2: Z) (retval: Z)  (PreH1 : (v <= INT_MAX)) (PreH2 : (3 <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (3 >= INT_MIN)) (PreH5 : (retval <> 0)) (PreH6 : (retval = (expr_eval (e1) (l)))) (PreH7 : (v = 1)) (PreH8 : (e0 = (EUnop (op) (e1)))) (PreH9 : (v = (UnOpID (op)))) (PreH10 : (safe_eval e0 l )) (PreH11 : (0 <> e_t)) (PreH12 : (1 <> e_t)) (PreH13 : (2 <> e_t)) (PreH14 : (3 = e_t)),
  (store_expr v_2 e1 )
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 3)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "UNOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "UNOP" .ₛ "arg")) # Ptr  |-> v_2)
|--
  “ (0 = (expr_eval (e0) (l))) ”
.

Definition eval_return_wit_2_split_goal_spatial :=
forall (e0: expr) (l: (@list Z)) (e: Z) (e_t: Z) (op: unop) (e1: expr) (v: Z) (v_2: Z) (retval: Z)  (PreH1 : (v <= INT_MAX)) (PreH2 : (3 <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (3 >= INT_MIN)) (PreH5 : (retval <> 0)) (PreH6 : (retval = (expr_eval (e1) (l)))) (PreH7 : (v = 1)) (PreH8 : (e0 = (EUnop (op) (e1)))) (PreH9 : (v = (UnOpID (op)))) (PreH10 : (safe_eval e0 l )) (PreH11 : (0 <> e_t)) (PreH12 : (1 <> e_t)) (PreH13 : (2 <> e_t)) (PreH14 : (3 = e_t)),
  (store_expr v_2 e1 )
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 3)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "UNOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "UNOP" .ₛ "arg")) # Ptr  |-> v_2)
|--
  (store_expr e e0 )
.

Definition eval_return_wit_3 :=
(
forall (e0: expr) (l: (@list Z)) (e: Z) (var_value: Z) (e_t: Z) (op: unop) (e1: expr) (v: Z) (v_2: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v = 1)) (PreH4 : (e0 = (EUnop (op) (e1)))) (PreH5 : (v = (UnOpID (op)))) (PreH6 : (safe_eval e0 l )) (PreH7 : (0 <> e_t)) (PreH8 : (1 <> e_t)) (PreH9 : (2 <> e_t)) (PreH10 : (3 = e_t)),
  (store_expr v_2 e1 )
  **  (IntArray.full var_value 100 l )
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 3)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "UNOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "UNOP" .ₛ "arg")) # Ptr  |-> v_2)
|--
  “ (1 = (expr_eval (e0) (l))) ”
  &&  (store_expr e e0 )
  **  (IntArray.full var_value 100 l )
) \/
(
forall (e0: expr) (l: (@list Z)) (e: Z) (e_t: Z) (op: unop) (e1: expr) (v: Z) (v_2: Z) (retval: Z)  (PreH1 : (v <= INT_MAX)) (PreH2 : (3 <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (3 >= INT_MIN)) (PreH5 : (retval = 0)) (PreH6 : (retval = (expr_eval (e1) (l)))) (PreH7 : (v = 1)) (PreH8 : (e0 = (EUnop (op) (e1)))) (PreH9 : (v = (UnOpID (op)))) (PreH10 : (safe_eval e0 l )) (PreH11 : (0 <> e_t)) (PreH12 : (1 <> e_t)) (PreH13 : (2 <> e_t)) (PreH14 : (3 = e_t)),
  (store_expr v_2 e1 )
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 3)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "UNOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "UNOP" .ₛ "arg")) # Ptr  |-> v_2)
|--
  “ (1 = (expr_eval (e0) (l))) ”
  &&  (store_expr e e0 )
).

Definition eval_return_wit_3_split_goal_1 :=
forall (e0: expr) (l: (@list Z)) (e: Z) (e_t: Z) (op: unop) (e1: expr) (v: Z) (v_2: Z) (retval: Z)  (PreH1 : (v <= INT_MAX)) (PreH2 : (3 <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (3 >= INT_MIN)) (PreH5 : (retval = 0)) (PreH6 : (retval = (expr_eval (e1) (l)))) (PreH7 : (v = 1)) (PreH8 : (e0 = (EUnop (op) (e1)))) (PreH9 : (v = (UnOpID (op)))) (PreH10 : (safe_eval e0 l )) (PreH11 : (0 <> e_t)) (PreH12 : (1 <> e_t)) (PreH13 : (2 <> e_t)) (PreH14 : (3 = e_t)),
  (store_expr v_2 e1 )
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 3)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "UNOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "UNOP" .ₛ "arg")) # Ptr  |-> v_2)
|--
  “ (1 = (expr_eval (e0) (l))) ”
.

Definition eval_return_wit_3_split_goal_spatial :=
forall (e0: expr) (l: (@list Z)) (e: Z) (e_t: Z) (op: unop) (e1: expr) (v: Z) (v_2: Z) (retval: Z)  (PreH1 : (v <= INT_MAX)) (PreH2 : (3 <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (3 >= INT_MIN)) (PreH5 : (retval = 0)) (PreH6 : (retval = (expr_eval (e1) (l)))) (PreH7 : (v = 1)) (PreH8 : (e0 = (EUnop (op) (e1)))) (PreH9 : (v = (UnOpID (op)))) (PreH10 : (safe_eval e0 l )) (PreH11 : (0 <> e_t)) (PreH12 : (1 <> e_t)) (PreH13 : (2 <> e_t)) (PreH14 : (3 = e_t)),
  (store_expr v_2 e1 )
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 3)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "UNOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "UNOP" .ₛ "arg")) # Ptr  |-> v_2)
|--
  (store_expr e e0 )
.

Definition eval_return_wit_4 :=
(
forall (e0: expr) (l: (@list Z)) (e: Z) (var_value: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval = retval_2)) (PreH2 : (retval_2 = (expr_eval (e2) (l)))) (PreH3 : (retval = (expr_eval (e1) (l)))) (PreH4 : (v <> 12)) (PreH5 : (v <> 11)) (PreH6 : (e0 = (EBinop (op) (e1) (e2)))) (PreH7 : (v = (BinOpID (op)))) (PreH8 : (safe_eval e0 l )) (PreH9 : (0 <> e_t)) (PreH10 : (1 <> e_t)) (PreH11 : (2 = e_t)) (PreH12 : (0 <> v)) (PreH13 : (1 <> v)) (PreH14 : (2 <> v)) (PreH15 : (3 <> v)) (PreH16 : (4 <> v)) (PreH17 : (5 <> v)) (PreH18 : (6 <> v)) (PreH19 : (7 <> v)) (PreH20 : (8 <> v)) (PreH21 : (9 <> v)) (PreH22 : (10 = v)),
  (store_expr v_3 e2 )
  **  (IntArray.full var_value 100 l )
  **  (store_expr v_2 e1 )
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
|--
  “ (0 = (expr_eval (e0) (l))) ”
  &&  (store_expr e e0 )
  **  (IntArray.full var_value 100 l )
) \/
(
forall (e0: expr) (l: (@list Z)) (e: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z) (retval_2: Z)  (PreH1 : (v <= INT_MAX)) (PreH2 : (2 <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (2 >= INT_MIN)) (PreH5 : (retval = retval_2)) (PreH6 : (retval_2 = (expr_eval (e2) (l)))) (PreH7 : (retval = (expr_eval (e1) (l)))) (PreH8 : (v <> 12)) (PreH9 : (v <> 11)) (PreH10 : (e0 = (EBinop (op) (e1) (e2)))) (PreH11 : (v = (BinOpID (op)))) (PreH12 : (safe_eval e0 l )) (PreH13 : (0 <> e_t)) (PreH14 : (1 <> e_t)) (PreH15 : (2 = e_t)) (PreH16 : (0 <> v)) (PreH17 : (1 <> v)) (PreH18 : (2 <> v)) (PreH19 : (3 <> v)) (PreH20 : (4 <> v)) (PreH21 : (5 <> v)) (PreH22 : (6 <> v)) (PreH23 : (7 <> v)) (PreH24 : (8 <> v)) (PreH25 : (9 <> v)) (PreH26 : (10 = v)),
  (store_expr v_3 e2 )
  **  (store_expr v_2 e1 )
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
|--
  “ (0 = (expr_eval (e0) (l))) ”
  &&  (store_expr e e0 )
).

Definition eval_return_wit_4_split_goal_1 :=
forall (e0: expr) (l: (@list Z)) (e: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z) (retval_2: Z)  (PreH1 : (v <= INT_MAX)) (PreH2 : (2 <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (2 >= INT_MIN)) (PreH5 : (retval = retval_2)) (PreH6 : (retval_2 = (expr_eval (e2) (l)))) (PreH7 : (retval = (expr_eval (e1) (l)))) (PreH8 : (v <> 12)) (PreH9 : (v <> 11)) (PreH10 : (e0 = (EBinop (op) (e1) (e2)))) (PreH11 : (v = (BinOpID (op)))) (PreH12 : (safe_eval e0 l )) (PreH13 : (0 <> e_t)) (PreH14 : (1 <> e_t)) (PreH15 : (2 = e_t)) (PreH16 : (0 <> v)) (PreH17 : (1 <> v)) (PreH18 : (2 <> v)) (PreH19 : (3 <> v)) (PreH20 : (4 <> v)) (PreH21 : (5 <> v)) (PreH22 : (6 <> v)) (PreH23 : (7 <> v)) (PreH24 : (8 <> v)) (PreH25 : (9 <> v)) (PreH26 : (10 = v)),
  (store_expr v_3 e2 )
  **  (store_expr v_2 e1 )
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
|--
  “ (0 = (expr_eval (e0) (l))) ”
.

Definition eval_return_wit_4_split_goal_spatial :=
forall (e0: expr) (l: (@list Z)) (e: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z) (retval_2: Z)  (PreH1 : (v <= INT_MAX)) (PreH2 : (2 <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (2 >= INT_MIN)) (PreH5 : (retval = retval_2)) (PreH6 : (retval_2 = (expr_eval (e2) (l)))) (PreH7 : (retval = (expr_eval (e1) (l)))) (PreH8 : (v <> 12)) (PreH9 : (v <> 11)) (PreH10 : (e0 = (EBinop (op) (e1) (e2)))) (PreH11 : (v = (BinOpID (op)))) (PreH12 : (safe_eval e0 l )) (PreH13 : (0 <> e_t)) (PreH14 : (1 <> e_t)) (PreH15 : (2 = e_t)) (PreH16 : (0 <> v)) (PreH17 : (1 <> v)) (PreH18 : (2 <> v)) (PreH19 : (3 <> v)) (PreH20 : (4 <> v)) (PreH21 : (5 <> v)) (PreH22 : (6 <> v)) (PreH23 : (7 <> v)) (PreH24 : (8 <> v)) (PreH25 : (9 <> v)) (PreH26 : (10 = v)),
  (store_expr v_3 e2 )
  **  (store_expr v_2 e1 )
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
|--
  (store_expr e e0 )
.

Definition eval_return_wit_5 :=
(
forall (e0: expr) (l: (@list Z)) (e: Z) (var_value: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval <> retval_2)) (PreH2 : (retval_2 = (expr_eval (e2) (l)))) (PreH3 : (retval = (expr_eval (e1) (l)))) (PreH4 : (v <> 12)) (PreH5 : (v <> 11)) (PreH6 : (e0 = (EBinop (op) (e1) (e2)))) (PreH7 : (v = (BinOpID (op)))) (PreH8 : (safe_eval e0 l )) (PreH9 : (0 <> e_t)) (PreH10 : (1 <> e_t)) (PreH11 : (2 = e_t)) (PreH12 : (0 <> v)) (PreH13 : (1 <> v)) (PreH14 : (2 <> v)) (PreH15 : (3 <> v)) (PreH16 : (4 <> v)) (PreH17 : (5 <> v)) (PreH18 : (6 <> v)) (PreH19 : (7 <> v)) (PreH20 : (8 <> v)) (PreH21 : (9 <> v)) (PreH22 : (10 = v)),
  (store_expr v_3 e2 )
  **  (IntArray.full var_value 100 l )
  **  (store_expr v_2 e1 )
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
|--
  “ (1 = (expr_eval (e0) (l))) ”
  &&  (store_expr e e0 )
  **  (IntArray.full var_value 100 l )
) \/
(
forall (e0: expr) (l: (@list Z)) (e: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z) (retval_2: Z)  (PreH1 : (v <= INT_MAX)) (PreH2 : (2 <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (2 >= INT_MIN)) (PreH5 : (retval <> retval_2)) (PreH6 : (retval_2 = (expr_eval (e2) (l)))) (PreH7 : (retval = (expr_eval (e1) (l)))) (PreH8 : (v <> 12)) (PreH9 : (v <> 11)) (PreH10 : (e0 = (EBinop (op) (e1) (e2)))) (PreH11 : (v = (BinOpID (op)))) (PreH12 : (safe_eval e0 l )) (PreH13 : (0 <> e_t)) (PreH14 : (1 <> e_t)) (PreH15 : (2 = e_t)) (PreH16 : (0 <> v)) (PreH17 : (1 <> v)) (PreH18 : (2 <> v)) (PreH19 : (3 <> v)) (PreH20 : (4 <> v)) (PreH21 : (5 <> v)) (PreH22 : (6 <> v)) (PreH23 : (7 <> v)) (PreH24 : (8 <> v)) (PreH25 : (9 <> v)) (PreH26 : (10 = v)),
  (store_expr v_3 e2 )
  **  (store_expr v_2 e1 )
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
|--
  “ (1 = (expr_eval (e0) (l))) ”
  &&  (store_expr e e0 )
).

Definition eval_return_wit_5_split_goal_1 :=
forall (e0: expr) (l: (@list Z)) (e: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z) (retval_2: Z)  (PreH1 : (v <= INT_MAX)) (PreH2 : (2 <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (2 >= INT_MIN)) (PreH5 : (retval <> retval_2)) (PreH6 : (retval_2 = (expr_eval (e2) (l)))) (PreH7 : (retval = (expr_eval (e1) (l)))) (PreH8 : (v <> 12)) (PreH9 : (v <> 11)) (PreH10 : (e0 = (EBinop (op) (e1) (e2)))) (PreH11 : (v = (BinOpID (op)))) (PreH12 : (safe_eval e0 l )) (PreH13 : (0 <> e_t)) (PreH14 : (1 <> e_t)) (PreH15 : (2 = e_t)) (PreH16 : (0 <> v)) (PreH17 : (1 <> v)) (PreH18 : (2 <> v)) (PreH19 : (3 <> v)) (PreH20 : (4 <> v)) (PreH21 : (5 <> v)) (PreH22 : (6 <> v)) (PreH23 : (7 <> v)) (PreH24 : (8 <> v)) (PreH25 : (9 <> v)) (PreH26 : (10 = v)),
  (store_expr v_3 e2 )
  **  (store_expr v_2 e1 )
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
|--
  “ (1 = (expr_eval (e0) (l))) ”
.

Definition eval_return_wit_5_split_goal_spatial :=
forall (e0: expr) (l: (@list Z)) (e: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z) (retval_2: Z)  (PreH1 : (v <= INT_MAX)) (PreH2 : (2 <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (2 >= INT_MIN)) (PreH5 : (retval <> retval_2)) (PreH6 : (retval_2 = (expr_eval (e2) (l)))) (PreH7 : (retval = (expr_eval (e1) (l)))) (PreH8 : (v <> 12)) (PreH9 : (v <> 11)) (PreH10 : (e0 = (EBinop (op) (e1) (e2)))) (PreH11 : (v = (BinOpID (op)))) (PreH12 : (safe_eval e0 l )) (PreH13 : (0 <> e_t)) (PreH14 : (1 <> e_t)) (PreH15 : (2 = e_t)) (PreH16 : (0 <> v)) (PreH17 : (1 <> v)) (PreH18 : (2 <> v)) (PreH19 : (3 <> v)) (PreH20 : (4 <> v)) (PreH21 : (5 <> v)) (PreH22 : (6 <> v)) (PreH23 : (7 <> v)) (PreH24 : (8 <> v)) (PreH25 : (9 <> v)) (PreH26 : (10 = v)),
  (store_expr v_3 e2 )
  **  (store_expr v_2 e1 )
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
|--
  (store_expr e e0 )
.

Definition eval_return_wit_6 :=
(
forall (e0: expr) (l: (@list Z)) (e: Z) (var_value: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval <> retval_2)) (PreH2 : (retval_2 = (expr_eval (e2) (l)))) (PreH3 : (retval = (expr_eval (e1) (l)))) (PreH4 : (v <> 12)) (PreH5 : (v <> 11)) (PreH6 : (e0 = (EBinop (op) (e1) (e2)))) (PreH7 : (v = (BinOpID (op)))) (PreH8 : (safe_eval e0 l )) (PreH9 : (0 <> e_t)) (PreH10 : (1 <> e_t)) (PreH11 : (2 = e_t)) (PreH12 : (0 <> v)) (PreH13 : (1 <> v)) (PreH14 : (2 <> v)) (PreH15 : (3 <> v)) (PreH16 : (4 <> v)) (PreH17 : (5 <> v)) (PreH18 : (6 <> v)) (PreH19 : (7 <> v)) (PreH20 : (8 <> v)) (PreH21 : (9 = v)),
  (store_expr v_3 e2 )
  **  (IntArray.full var_value 100 l )
  **  (store_expr v_2 e1 )
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
|--
  “ (0 = (expr_eval (e0) (l))) ”
  &&  (store_expr e e0 )
  **  (IntArray.full var_value 100 l )
) \/
(
forall (e0: expr) (l: (@list Z)) (e: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z) (retval_2: Z)  (PreH1 : (v <= INT_MAX)) (PreH2 : (2 <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (2 >= INT_MIN)) (PreH5 : (retval <> retval_2)) (PreH6 : (retval_2 = (expr_eval (e2) (l)))) (PreH7 : (retval = (expr_eval (e1) (l)))) (PreH8 : (v <> 12)) (PreH9 : (v <> 11)) (PreH10 : (e0 = (EBinop (op) (e1) (e2)))) (PreH11 : (v = (BinOpID (op)))) (PreH12 : (safe_eval e0 l )) (PreH13 : (0 <> e_t)) (PreH14 : (1 <> e_t)) (PreH15 : (2 = e_t)) (PreH16 : (0 <> v)) (PreH17 : (1 <> v)) (PreH18 : (2 <> v)) (PreH19 : (3 <> v)) (PreH20 : (4 <> v)) (PreH21 : (5 <> v)) (PreH22 : (6 <> v)) (PreH23 : (7 <> v)) (PreH24 : (8 <> v)) (PreH25 : (9 = v)),
  (store_expr v_3 e2 )
  **  (store_expr v_2 e1 )
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
|--
  “ (0 = (expr_eval (e0) (l))) ”
  &&  (store_expr e e0 )
).

Definition eval_return_wit_6_split_goal_1 :=
forall (e0: expr) (l: (@list Z)) (e: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z) (retval_2: Z)  (PreH1 : (v <= INT_MAX)) (PreH2 : (2 <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (2 >= INT_MIN)) (PreH5 : (retval <> retval_2)) (PreH6 : (retval_2 = (expr_eval (e2) (l)))) (PreH7 : (retval = (expr_eval (e1) (l)))) (PreH8 : (v <> 12)) (PreH9 : (v <> 11)) (PreH10 : (e0 = (EBinop (op) (e1) (e2)))) (PreH11 : (v = (BinOpID (op)))) (PreH12 : (safe_eval e0 l )) (PreH13 : (0 <> e_t)) (PreH14 : (1 <> e_t)) (PreH15 : (2 = e_t)) (PreH16 : (0 <> v)) (PreH17 : (1 <> v)) (PreH18 : (2 <> v)) (PreH19 : (3 <> v)) (PreH20 : (4 <> v)) (PreH21 : (5 <> v)) (PreH22 : (6 <> v)) (PreH23 : (7 <> v)) (PreH24 : (8 <> v)) (PreH25 : (9 = v)),
  (store_expr v_3 e2 )
  **  (store_expr v_2 e1 )
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
|--
  “ (0 = (expr_eval (e0) (l))) ”
.

Definition eval_return_wit_6_split_goal_spatial :=
forall (e0: expr) (l: (@list Z)) (e: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z) (retval_2: Z)  (PreH1 : (v <= INT_MAX)) (PreH2 : (2 <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (2 >= INT_MIN)) (PreH5 : (retval <> retval_2)) (PreH6 : (retval_2 = (expr_eval (e2) (l)))) (PreH7 : (retval = (expr_eval (e1) (l)))) (PreH8 : (v <> 12)) (PreH9 : (v <> 11)) (PreH10 : (e0 = (EBinop (op) (e1) (e2)))) (PreH11 : (v = (BinOpID (op)))) (PreH12 : (safe_eval e0 l )) (PreH13 : (0 <> e_t)) (PreH14 : (1 <> e_t)) (PreH15 : (2 = e_t)) (PreH16 : (0 <> v)) (PreH17 : (1 <> v)) (PreH18 : (2 <> v)) (PreH19 : (3 <> v)) (PreH20 : (4 <> v)) (PreH21 : (5 <> v)) (PreH22 : (6 <> v)) (PreH23 : (7 <> v)) (PreH24 : (8 <> v)) (PreH25 : (9 = v)),
  (store_expr v_3 e2 )
  **  (store_expr v_2 e1 )
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
|--
  (store_expr e e0 )
.

Definition eval_return_wit_7 :=
(
forall (e0: expr) (l: (@list Z)) (e: Z) (var_value: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval = retval_2)) (PreH2 : (retval_2 = (expr_eval (e2) (l)))) (PreH3 : (retval = (expr_eval (e1) (l)))) (PreH4 : (v <> 12)) (PreH5 : (v <> 11)) (PreH6 : (e0 = (EBinop (op) (e1) (e2)))) (PreH7 : (v = (BinOpID (op)))) (PreH8 : (safe_eval e0 l )) (PreH9 : (0 <> e_t)) (PreH10 : (1 <> e_t)) (PreH11 : (2 = e_t)) (PreH12 : (0 <> v)) (PreH13 : (1 <> v)) (PreH14 : (2 <> v)) (PreH15 : (3 <> v)) (PreH16 : (4 <> v)) (PreH17 : (5 <> v)) (PreH18 : (6 <> v)) (PreH19 : (7 <> v)) (PreH20 : (8 <> v)) (PreH21 : (9 = v)),
  (store_expr v_3 e2 )
  **  (IntArray.full var_value 100 l )
  **  (store_expr v_2 e1 )
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
|--
  “ (1 = (expr_eval (e0) (l))) ”
  &&  (store_expr e e0 )
  **  (IntArray.full var_value 100 l )
) \/
(
forall (e0: expr) (l: (@list Z)) (e: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z) (retval_2: Z)  (PreH1 : (v <= INT_MAX)) (PreH2 : (2 <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (2 >= INT_MIN)) (PreH5 : (retval = retval_2)) (PreH6 : (retval_2 = (expr_eval (e2) (l)))) (PreH7 : (retval = (expr_eval (e1) (l)))) (PreH8 : (v <> 12)) (PreH9 : (v <> 11)) (PreH10 : (e0 = (EBinop (op) (e1) (e2)))) (PreH11 : (v = (BinOpID (op)))) (PreH12 : (safe_eval e0 l )) (PreH13 : (0 <> e_t)) (PreH14 : (1 <> e_t)) (PreH15 : (2 = e_t)) (PreH16 : (0 <> v)) (PreH17 : (1 <> v)) (PreH18 : (2 <> v)) (PreH19 : (3 <> v)) (PreH20 : (4 <> v)) (PreH21 : (5 <> v)) (PreH22 : (6 <> v)) (PreH23 : (7 <> v)) (PreH24 : (8 <> v)) (PreH25 : (9 = v)),
  (store_expr v_3 e2 )
  **  (store_expr v_2 e1 )
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
|--
  “ (1 = (expr_eval (e0) (l))) ”
  &&  (store_expr e e0 )
).

Definition eval_return_wit_7_split_goal_1 :=
forall (e0: expr) (l: (@list Z)) (e: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z) (retval_2: Z)  (PreH1 : (v <= INT_MAX)) (PreH2 : (2 <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (2 >= INT_MIN)) (PreH5 : (retval = retval_2)) (PreH6 : (retval_2 = (expr_eval (e2) (l)))) (PreH7 : (retval = (expr_eval (e1) (l)))) (PreH8 : (v <> 12)) (PreH9 : (v <> 11)) (PreH10 : (e0 = (EBinop (op) (e1) (e2)))) (PreH11 : (v = (BinOpID (op)))) (PreH12 : (safe_eval e0 l )) (PreH13 : (0 <> e_t)) (PreH14 : (1 <> e_t)) (PreH15 : (2 = e_t)) (PreH16 : (0 <> v)) (PreH17 : (1 <> v)) (PreH18 : (2 <> v)) (PreH19 : (3 <> v)) (PreH20 : (4 <> v)) (PreH21 : (5 <> v)) (PreH22 : (6 <> v)) (PreH23 : (7 <> v)) (PreH24 : (8 <> v)) (PreH25 : (9 = v)),
  (store_expr v_3 e2 )
  **  (store_expr v_2 e1 )
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
|--
  “ (1 = (expr_eval (e0) (l))) ”
.

Definition eval_return_wit_7_split_goal_spatial :=
forall (e0: expr) (l: (@list Z)) (e: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z) (retval_2: Z)  (PreH1 : (v <= INT_MAX)) (PreH2 : (2 <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (2 >= INT_MIN)) (PreH5 : (retval = retval_2)) (PreH6 : (retval_2 = (expr_eval (e2) (l)))) (PreH7 : (retval = (expr_eval (e1) (l)))) (PreH8 : (v <> 12)) (PreH9 : (v <> 11)) (PreH10 : (e0 = (EBinop (op) (e1) (e2)))) (PreH11 : (v = (BinOpID (op)))) (PreH12 : (safe_eval e0 l )) (PreH13 : (0 <> e_t)) (PreH14 : (1 <> e_t)) (PreH15 : (2 = e_t)) (PreH16 : (0 <> v)) (PreH17 : (1 <> v)) (PreH18 : (2 <> v)) (PreH19 : (3 <> v)) (PreH20 : (4 <> v)) (PreH21 : (5 <> v)) (PreH22 : (6 <> v)) (PreH23 : (7 <> v)) (PreH24 : (8 <> v)) (PreH25 : (9 = v)),
  (store_expr v_3 e2 )
  **  (store_expr v_2 e1 )
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
|--
  (store_expr e e0 )
.

Definition eval_return_wit_8 :=
(
forall (e0: expr) (l: (@list Z)) (e: Z) (var_value: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval < retval_2)) (PreH2 : (retval_2 = (expr_eval (e2) (l)))) (PreH3 : (retval = (expr_eval (e1) (l)))) (PreH4 : (v <> 12)) (PreH5 : (v <> 11)) (PreH6 : (e0 = (EBinop (op) (e1) (e2)))) (PreH7 : (v = (BinOpID (op)))) (PreH8 : (safe_eval e0 l )) (PreH9 : (0 <> e_t)) (PreH10 : (1 <> e_t)) (PreH11 : (2 = e_t)) (PreH12 : (0 <> v)) (PreH13 : (1 <> v)) (PreH14 : (2 <> v)) (PreH15 : (3 <> v)) (PreH16 : (4 <> v)) (PreH17 : (5 <> v)) (PreH18 : (6 <> v)) (PreH19 : (7 <> v)) (PreH20 : (8 = v)),
  (store_expr v_3 e2 )
  **  (IntArray.full var_value 100 l )
  **  (store_expr v_2 e1 )
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
|--
  “ (0 = (expr_eval (e0) (l))) ”
  &&  (store_expr e e0 )
  **  (IntArray.full var_value 100 l )
) \/
(
forall (e0: expr) (l: (@list Z)) (e: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z) (retval_2: Z)  (PreH1 : (v <= INT_MAX)) (PreH2 : (2 <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (2 >= INT_MIN)) (PreH5 : (retval < retval_2)) (PreH6 : (retval_2 = (expr_eval (e2) (l)))) (PreH7 : (retval = (expr_eval (e1) (l)))) (PreH8 : (v <> 12)) (PreH9 : (v <> 11)) (PreH10 : (e0 = (EBinop (op) (e1) (e2)))) (PreH11 : (v = (BinOpID (op)))) (PreH12 : (safe_eval e0 l )) (PreH13 : (0 <> e_t)) (PreH14 : (1 <> e_t)) (PreH15 : (2 = e_t)) (PreH16 : (0 <> v)) (PreH17 : (1 <> v)) (PreH18 : (2 <> v)) (PreH19 : (3 <> v)) (PreH20 : (4 <> v)) (PreH21 : (5 <> v)) (PreH22 : (6 <> v)) (PreH23 : (7 <> v)) (PreH24 : (8 = v)),
  (store_expr v_3 e2 )
  **  (store_expr v_2 e1 )
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
|--
  “ (0 = (expr_eval (e0) (l))) ”
  &&  (store_expr e e0 )
).

Definition eval_return_wit_8_split_goal_1 :=
forall (e0: expr) (l: (@list Z)) (e: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z) (retval_2: Z)  (PreH1 : (v <= INT_MAX)) (PreH2 : (2 <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (2 >= INT_MIN)) (PreH5 : (retval < retval_2)) (PreH6 : (retval_2 = (expr_eval (e2) (l)))) (PreH7 : (retval = (expr_eval (e1) (l)))) (PreH8 : (v <> 12)) (PreH9 : (v <> 11)) (PreH10 : (e0 = (EBinop (op) (e1) (e2)))) (PreH11 : (v = (BinOpID (op)))) (PreH12 : (safe_eval e0 l )) (PreH13 : (0 <> e_t)) (PreH14 : (1 <> e_t)) (PreH15 : (2 = e_t)) (PreH16 : (0 <> v)) (PreH17 : (1 <> v)) (PreH18 : (2 <> v)) (PreH19 : (3 <> v)) (PreH20 : (4 <> v)) (PreH21 : (5 <> v)) (PreH22 : (6 <> v)) (PreH23 : (7 <> v)) (PreH24 : (8 = v)),
  (store_expr v_3 e2 )
  **  (store_expr v_2 e1 )
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
|--
  “ (0 = (expr_eval (e0) (l))) ”
.

Definition eval_return_wit_8_split_goal_spatial :=
forall (e0: expr) (l: (@list Z)) (e: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z) (retval_2: Z)  (PreH1 : (v <= INT_MAX)) (PreH2 : (2 <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (2 >= INT_MIN)) (PreH5 : (retval < retval_2)) (PreH6 : (retval_2 = (expr_eval (e2) (l)))) (PreH7 : (retval = (expr_eval (e1) (l)))) (PreH8 : (v <> 12)) (PreH9 : (v <> 11)) (PreH10 : (e0 = (EBinop (op) (e1) (e2)))) (PreH11 : (v = (BinOpID (op)))) (PreH12 : (safe_eval e0 l )) (PreH13 : (0 <> e_t)) (PreH14 : (1 <> e_t)) (PreH15 : (2 = e_t)) (PreH16 : (0 <> v)) (PreH17 : (1 <> v)) (PreH18 : (2 <> v)) (PreH19 : (3 <> v)) (PreH20 : (4 <> v)) (PreH21 : (5 <> v)) (PreH22 : (6 <> v)) (PreH23 : (7 <> v)) (PreH24 : (8 = v)),
  (store_expr v_3 e2 )
  **  (store_expr v_2 e1 )
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
|--
  (store_expr e e0 )
.

Definition eval_return_wit_9 :=
(
forall (e0: expr) (l: (@list Z)) (e: Z) (var_value: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval >= retval_2)) (PreH2 : (retval_2 = (expr_eval (e2) (l)))) (PreH3 : (retval = (expr_eval (e1) (l)))) (PreH4 : (v <> 12)) (PreH5 : (v <> 11)) (PreH6 : (e0 = (EBinop (op) (e1) (e2)))) (PreH7 : (v = (BinOpID (op)))) (PreH8 : (safe_eval e0 l )) (PreH9 : (0 <> e_t)) (PreH10 : (1 <> e_t)) (PreH11 : (2 = e_t)) (PreH12 : (0 <> v)) (PreH13 : (1 <> v)) (PreH14 : (2 <> v)) (PreH15 : (3 <> v)) (PreH16 : (4 <> v)) (PreH17 : (5 <> v)) (PreH18 : (6 <> v)) (PreH19 : (7 <> v)) (PreH20 : (8 = v)),
  (store_expr v_3 e2 )
  **  (IntArray.full var_value 100 l )
  **  (store_expr v_2 e1 )
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
|--
  “ (1 = (expr_eval (e0) (l))) ”
  &&  (store_expr e e0 )
  **  (IntArray.full var_value 100 l )
) \/
(
forall (e0: expr) (l: (@list Z)) (e: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z) (retval_2: Z)  (PreH1 : (v <= INT_MAX)) (PreH2 : (2 <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (2 >= INT_MIN)) (PreH5 : (retval >= retval_2)) (PreH6 : (retval_2 = (expr_eval (e2) (l)))) (PreH7 : (retval = (expr_eval (e1) (l)))) (PreH8 : (v <> 12)) (PreH9 : (v <> 11)) (PreH10 : (e0 = (EBinop (op) (e1) (e2)))) (PreH11 : (v = (BinOpID (op)))) (PreH12 : (safe_eval e0 l )) (PreH13 : (0 <> e_t)) (PreH14 : (1 <> e_t)) (PreH15 : (2 = e_t)) (PreH16 : (0 <> v)) (PreH17 : (1 <> v)) (PreH18 : (2 <> v)) (PreH19 : (3 <> v)) (PreH20 : (4 <> v)) (PreH21 : (5 <> v)) (PreH22 : (6 <> v)) (PreH23 : (7 <> v)) (PreH24 : (8 = v)),
  (store_expr v_3 e2 )
  **  (store_expr v_2 e1 )
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
|--
  “ (1 = (expr_eval (e0) (l))) ”
  &&  (store_expr e e0 )
).

Definition eval_return_wit_9_split_goal_1 :=
forall (e0: expr) (l: (@list Z)) (e: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z) (retval_2: Z)  (PreH1 : (v <= INT_MAX)) (PreH2 : (2 <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (2 >= INT_MIN)) (PreH5 : (retval >= retval_2)) (PreH6 : (retval_2 = (expr_eval (e2) (l)))) (PreH7 : (retval = (expr_eval (e1) (l)))) (PreH8 : (v <> 12)) (PreH9 : (v <> 11)) (PreH10 : (e0 = (EBinop (op) (e1) (e2)))) (PreH11 : (v = (BinOpID (op)))) (PreH12 : (safe_eval e0 l )) (PreH13 : (0 <> e_t)) (PreH14 : (1 <> e_t)) (PreH15 : (2 = e_t)) (PreH16 : (0 <> v)) (PreH17 : (1 <> v)) (PreH18 : (2 <> v)) (PreH19 : (3 <> v)) (PreH20 : (4 <> v)) (PreH21 : (5 <> v)) (PreH22 : (6 <> v)) (PreH23 : (7 <> v)) (PreH24 : (8 = v)),
  (store_expr v_3 e2 )
  **  (store_expr v_2 e1 )
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
|--
  “ (1 = (expr_eval (e0) (l))) ”
.

Definition eval_return_wit_9_split_goal_spatial :=
forall (e0: expr) (l: (@list Z)) (e: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z) (retval_2: Z)  (PreH1 : (v <= INT_MAX)) (PreH2 : (2 <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (2 >= INT_MIN)) (PreH5 : (retval >= retval_2)) (PreH6 : (retval_2 = (expr_eval (e2) (l)))) (PreH7 : (retval = (expr_eval (e1) (l)))) (PreH8 : (v <> 12)) (PreH9 : (v <> 11)) (PreH10 : (e0 = (EBinop (op) (e1) (e2)))) (PreH11 : (v = (BinOpID (op)))) (PreH12 : (safe_eval e0 l )) (PreH13 : (0 <> e_t)) (PreH14 : (1 <> e_t)) (PreH15 : (2 = e_t)) (PreH16 : (0 <> v)) (PreH17 : (1 <> v)) (PreH18 : (2 <> v)) (PreH19 : (3 <> v)) (PreH20 : (4 <> v)) (PreH21 : (5 <> v)) (PreH22 : (6 <> v)) (PreH23 : (7 <> v)) (PreH24 : (8 = v)),
  (store_expr v_3 e2 )
  **  (store_expr v_2 e1 )
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
|--
  (store_expr e e0 )
.

Definition eval_return_wit_10 :=
(
forall (e0: expr) (l: (@list Z)) (e: Z) (var_value: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval > retval_2)) (PreH2 : (retval_2 = (expr_eval (e2) (l)))) (PreH3 : (retval = (expr_eval (e1) (l)))) (PreH4 : (v <> 12)) (PreH5 : (v <> 11)) (PreH6 : (e0 = (EBinop (op) (e1) (e2)))) (PreH7 : (v = (BinOpID (op)))) (PreH8 : (safe_eval e0 l )) (PreH9 : (0 <> e_t)) (PreH10 : (1 <> e_t)) (PreH11 : (2 = e_t)) (PreH12 : (0 <> v)) (PreH13 : (1 <> v)) (PreH14 : (2 <> v)) (PreH15 : (3 <> v)) (PreH16 : (4 <> v)) (PreH17 : (5 <> v)) (PreH18 : (6 <> v)) (PreH19 : (7 = v)),
  (store_expr v_3 e2 )
  **  (IntArray.full var_value 100 l )
  **  (store_expr v_2 e1 )
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
|--
  “ (0 = (expr_eval (e0) (l))) ”
  &&  (store_expr e e0 )
  **  (IntArray.full var_value 100 l )
) \/
(
forall (e0: expr) (l: (@list Z)) (e: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z) (retval_2: Z)  (PreH1 : (v <= INT_MAX)) (PreH2 : (2 <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (2 >= INT_MIN)) (PreH5 : (retval > retval_2)) (PreH6 : (retval_2 = (expr_eval (e2) (l)))) (PreH7 : (retval = (expr_eval (e1) (l)))) (PreH8 : (v <> 12)) (PreH9 : (v <> 11)) (PreH10 : (e0 = (EBinop (op) (e1) (e2)))) (PreH11 : (v = (BinOpID (op)))) (PreH12 : (safe_eval e0 l )) (PreH13 : (0 <> e_t)) (PreH14 : (1 <> e_t)) (PreH15 : (2 = e_t)) (PreH16 : (0 <> v)) (PreH17 : (1 <> v)) (PreH18 : (2 <> v)) (PreH19 : (3 <> v)) (PreH20 : (4 <> v)) (PreH21 : (5 <> v)) (PreH22 : (6 <> v)) (PreH23 : (7 = v)),
  (store_expr v_3 e2 )
  **  (store_expr v_2 e1 )
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
|--
  “ (0 = (expr_eval (e0) (l))) ”
  &&  (store_expr e e0 )
).

Definition eval_return_wit_10_split_goal_1 :=
forall (e0: expr) (l: (@list Z)) (e: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z) (retval_2: Z)  (PreH1 : (v <= INT_MAX)) (PreH2 : (2 <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (2 >= INT_MIN)) (PreH5 : (retval > retval_2)) (PreH6 : (retval_2 = (expr_eval (e2) (l)))) (PreH7 : (retval = (expr_eval (e1) (l)))) (PreH8 : (v <> 12)) (PreH9 : (v <> 11)) (PreH10 : (e0 = (EBinop (op) (e1) (e2)))) (PreH11 : (v = (BinOpID (op)))) (PreH12 : (safe_eval e0 l )) (PreH13 : (0 <> e_t)) (PreH14 : (1 <> e_t)) (PreH15 : (2 = e_t)) (PreH16 : (0 <> v)) (PreH17 : (1 <> v)) (PreH18 : (2 <> v)) (PreH19 : (3 <> v)) (PreH20 : (4 <> v)) (PreH21 : (5 <> v)) (PreH22 : (6 <> v)) (PreH23 : (7 = v)),
  (store_expr v_3 e2 )
  **  (store_expr v_2 e1 )
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
|--
  “ (0 = (expr_eval (e0) (l))) ”
.

Definition eval_return_wit_10_split_goal_spatial :=
forall (e0: expr) (l: (@list Z)) (e: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z) (retval_2: Z)  (PreH1 : (v <= INT_MAX)) (PreH2 : (2 <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (2 >= INT_MIN)) (PreH5 : (retval > retval_2)) (PreH6 : (retval_2 = (expr_eval (e2) (l)))) (PreH7 : (retval = (expr_eval (e1) (l)))) (PreH8 : (v <> 12)) (PreH9 : (v <> 11)) (PreH10 : (e0 = (EBinop (op) (e1) (e2)))) (PreH11 : (v = (BinOpID (op)))) (PreH12 : (safe_eval e0 l )) (PreH13 : (0 <> e_t)) (PreH14 : (1 <> e_t)) (PreH15 : (2 = e_t)) (PreH16 : (0 <> v)) (PreH17 : (1 <> v)) (PreH18 : (2 <> v)) (PreH19 : (3 <> v)) (PreH20 : (4 <> v)) (PreH21 : (5 <> v)) (PreH22 : (6 <> v)) (PreH23 : (7 = v)),
  (store_expr v_3 e2 )
  **  (store_expr v_2 e1 )
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
|--
  (store_expr e e0 )
.

Definition eval_return_wit_11 :=
(
forall (e0: expr) (l: (@list Z)) (e: Z) (var_value: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval <= retval_2)) (PreH2 : (retval_2 = (expr_eval (e2) (l)))) (PreH3 : (retval = (expr_eval (e1) (l)))) (PreH4 : (v <> 12)) (PreH5 : (v <> 11)) (PreH6 : (e0 = (EBinop (op) (e1) (e2)))) (PreH7 : (v = (BinOpID (op)))) (PreH8 : (safe_eval e0 l )) (PreH9 : (0 <> e_t)) (PreH10 : (1 <> e_t)) (PreH11 : (2 = e_t)) (PreH12 : (0 <> v)) (PreH13 : (1 <> v)) (PreH14 : (2 <> v)) (PreH15 : (3 <> v)) (PreH16 : (4 <> v)) (PreH17 : (5 <> v)) (PreH18 : (6 <> v)) (PreH19 : (7 = v)),
  (store_expr v_3 e2 )
  **  (IntArray.full var_value 100 l )
  **  (store_expr v_2 e1 )
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
|--
  “ (1 = (expr_eval (e0) (l))) ”
  &&  (store_expr e e0 )
  **  (IntArray.full var_value 100 l )
) \/
(
forall (e0: expr) (l: (@list Z)) (e: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z) (retval_2: Z)  (PreH1 : (v <= INT_MAX)) (PreH2 : (2 <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (2 >= INT_MIN)) (PreH5 : (retval <= retval_2)) (PreH6 : (retval_2 = (expr_eval (e2) (l)))) (PreH7 : (retval = (expr_eval (e1) (l)))) (PreH8 : (v <> 12)) (PreH9 : (v <> 11)) (PreH10 : (e0 = (EBinop (op) (e1) (e2)))) (PreH11 : (v = (BinOpID (op)))) (PreH12 : (safe_eval e0 l )) (PreH13 : (0 <> e_t)) (PreH14 : (1 <> e_t)) (PreH15 : (2 = e_t)) (PreH16 : (0 <> v)) (PreH17 : (1 <> v)) (PreH18 : (2 <> v)) (PreH19 : (3 <> v)) (PreH20 : (4 <> v)) (PreH21 : (5 <> v)) (PreH22 : (6 <> v)) (PreH23 : (7 = v)),
  (store_expr v_3 e2 )
  **  (store_expr v_2 e1 )
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
|--
  “ (1 = (expr_eval (e0) (l))) ”
  &&  (store_expr e e0 )
).

Definition eval_return_wit_11_split_goal_1 :=
forall (e0: expr) (l: (@list Z)) (e: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z) (retval_2: Z)  (PreH1 : (v <= INT_MAX)) (PreH2 : (2 <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (2 >= INT_MIN)) (PreH5 : (retval <= retval_2)) (PreH6 : (retval_2 = (expr_eval (e2) (l)))) (PreH7 : (retval = (expr_eval (e1) (l)))) (PreH8 : (v <> 12)) (PreH9 : (v <> 11)) (PreH10 : (e0 = (EBinop (op) (e1) (e2)))) (PreH11 : (v = (BinOpID (op)))) (PreH12 : (safe_eval e0 l )) (PreH13 : (0 <> e_t)) (PreH14 : (1 <> e_t)) (PreH15 : (2 = e_t)) (PreH16 : (0 <> v)) (PreH17 : (1 <> v)) (PreH18 : (2 <> v)) (PreH19 : (3 <> v)) (PreH20 : (4 <> v)) (PreH21 : (5 <> v)) (PreH22 : (6 <> v)) (PreH23 : (7 = v)),
  (store_expr v_3 e2 )
  **  (store_expr v_2 e1 )
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
|--
  “ (1 = (expr_eval (e0) (l))) ”
.

Definition eval_return_wit_11_split_goal_spatial :=
forall (e0: expr) (l: (@list Z)) (e: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z) (retval_2: Z)  (PreH1 : (v <= INT_MAX)) (PreH2 : (2 <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (2 >= INT_MIN)) (PreH5 : (retval <= retval_2)) (PreH6 : (retval_2 = (expr_eval (e2) (l)))) (PreH7 : (retval = (expr_eval (e1) (l)))) (PreH8 : (v <> 12)) (PreH9 : (v <> 11)) (PreH10 : (e0 = (EBinop (op) (e1) (e2)))) (PreH11 : (v = (BinOpID (op)))) (PreH12 : (safe_eval e0 l )) (PreH13 : (0 <> e_t)) (PreH14 : (1 <> e_t)) (PreH15 : (2 = e_t)) (PreH16 : (0 <> v)) (PreH17 : (1 <> v)) (PreH18 : (2 <> v)) (PreH19 : (3 <> v)) (PreH20 : (4 <> v)) (PreH21 : (5 <> v)) (PreH22 : (6 <> v)) (PreH23 : (7 = v)),
  (store_expr v_3 e2 )
  **  (store_expr v_2 e1 )
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
|--
  (store_expr e e0 )
.

Definition eval_return_wit_12 :=
(
forall (e0: expr) (l: (@list Z)) (e: Z) (var_value: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval <= retval_2)) (PreH2 : (retval_2 = (expr_eval (e2) (l)))) (PreH3 : (retval = (expr_eval (e1) (l)))) (PreH4 : (v <> 12)) (PreH5 : (v <> 11)) (PreH6 : (e0 = (EBinop (op) (e1) (e2)))) (PreH7 : (v = (BinOpID (op)))) (PreH8 : (safe_eval e0 l )) (PreH9 : (0 <> e_t)) (PreH10 : (1 <> e_t)) (PreH11 : (2 = e_t)) (PreH12 : (0 <> v)) (PreH13 : (1 <> v)) (PreH14 : (2 <> v)) (PreH15 : (3 <> v)) (PreH16 : (4 <> v)) (PreH17 : (5 <> v)) (PreH18 : (6 = v)),
  (store_expr v_3 e2 )
  **  (IntArray.full var_value 100 l )
  **  (store_expr v_2 e1 )
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
|--
  “ (0 = (expr_eval (e0) (l))) ”
  &&  (store_expr e e0 )
  **  (IntArray.full var_value 100 l )
) \/
(
forall (e0: expr) (l: (@list Z)) (e: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z) (retval_2: Z)  (PreH1 : (v <= INT_MAX)) (PreH2 : (2 <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (2 >= INT_MIN)) (PreH5 : (retval <= retval_2)) (PreH6 : (retval_2 = (expr_eval (e2) (l)))) (PreH7 : (retval = (expr_eval (e1) (l)))) (PreH8 : (v <> 12)) (PreH9 : (v <> 11)) (PreH10 : (e0 = (EBinop (op) (e1) (e2)))) (PreH11 : (v = (BinOpID (op)))) (PreH12 : (safe_eval e0 l )) (PreH13 : (0 <> e_t)) (PreH14 : (1 <> e_t)) (PreH15 : (2 = e_t)) (PreH16 : (0 <> v)) (PreH17 : (1 <> v)) (PreH18 : (2 <> v)) (PreH19 : (3 <> v)) (PreH20 : (4 <> v)) (PreH21 : (5 <> v)) (PreH22 : (6 = v)),
  (store_expr v_3 e2 )
  **  (store_expr v_2 e1 )
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
|--
  “ (0 = (expr_eval (e0) (l))) ”
  &&  (store_expr e e0 )
).

Definition eval_return_wit_12_split_goal_1 :=
forall (e0: expr) (l: (@list Z)) (e: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z) (retval_2: Z)  (PreH1 : (v <= INT_MAX)) (PreH2 : (2 <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (2 >= INT_MIN)) (PreH5 : (retval <= retval_2)) (PreH6 : (retval_2 = (expr_eval (e2) (l)))) (PreH7 : (retval = (expr_eval (e1) (l)))) (PreH8 : (v <> 12)) (PreH9 : (v <> 11)) (PreH10 : (e0 = (EBinop (op) (e1) (e2)))) (PreH11 : (v = (BinOpID (op)))) (PreH12 : (safe_eval e0 l )) (PreH13 : (0 <> e_t)) (PreH14 : (1 <> e_t)) (PreH15 : (2 = e_t)) (PreH16 : (0 <> v)) (PreH17 : (1 <> v)) (PreH18 : (2 <> v)) (PreH19 : (3 <> v)) (PreH20 : (4 <> v)) (PreH21 : (5 <> v)) (PreH22 : (6 = v)),
  (store_expr v_3 e2 )
  **  (store_expr v_2 e1 )
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
|--
  “ (0 = (expr_eval (e0) (l))) ”
.

Definition eval_return_wit_12_split_goal_spatial :=
forall (e0: expr) (l: (@list Z)) (e: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z) (retval_2: Z)  (PreH1 : (v <= INT_MAX)) (PreH2 : (2 <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (2 >= INT_MIN)) (PreH5 : (retval <= retval_2)) (PreH6 : (retval_2 = (expr_eval (e2) (l)))) (PreH7 : (retval = (expr_eval (e1) (l)))) (PreH8 : (v <> 12)) (PreH9 : (v <> 11)) (PreH10 : (e0 = (EBinop (op) (e1) (e2)))) (PreH11 : (v = (BinOpID (op)))) (PreH12 : (safe_eval e0 l )) (PreH13 : (0 <> e_t)) (PreH14 : (1 <> e_t)) (PreH15 : (2 = e_t)) (PreH16 : (0 <> v)) (PreH17 : (1 <> v)) (PreH18 : (2 <> v)) (PreH19 : (3 <> v)) (PreH20 : (4 <> v)) (PreH21 : (5 <> v)) (PreH22 : (6 = v)),
  (store_expr v_3 e2 )
  **  (store_expr v_2 e1 )
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
|--
  (store_expr e e0 )
.

Definition eval_return_wit_13 :=
(
forall (e0: expr) (l: (@list Z)) (e: Z) (var_value: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval > retval_2)) (PreH2 : (retval_2 = (expr_eval (e2) (l)))) (PreH3 : (retval = (expr_eval (e1) (l)))) (PreH4 : (v <> 12)) (PreH5 : (v <> 11)) (PreH6 : (e0 = (EBinop (op) (e1) (e2)))) (PreH7 : (v = (BinOpID (op)))) (PreH8 : (safe_eval e0 l )) (PreH9 : (0 <> e_t)) (PreH10 : (1 <> e_t)) (PreH11 : (2 = e_t)) (PreH12 : (0 <> v)) (PreH13 : (1 <> v)) (PreH14 : (2 <> v)) (PreH15 : (3 <> v)) (PreH16 : (4 <> v)) (PreH17 : (5 <> v)) (PreH18 : (6 = v)),
  (store_expr v_3 e2 )
  **  (IntArray.full var_value 100 l )
  **  (store_expr v_2 e1 )
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
|--
  “ (1 = (expr_eval (e0) (l))) ”
  &&  (store_expr e e0 )
  **  (IntArray.full var_value 100 l )
) \/
(
forall (e0: expr) (l: (@list Z)) (e: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z) (retval_2: Z)  (PreH1 : (v <= INT_MAX)) (PreH2 : (2 <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (2 >= INT_MIN)) (PreH5 : (retval > retval_2)) (PreH6 : (retval_2 = (expr_eval (e2) (l)))) (PreH7 : (retval = (expr_eval (e1) (l)))) (PreH8 : (v <> 12)) (PreH9 : (v <> 11)) (PreH10 : (e0 = (EBinop (op) (e1) (e2)))) (PreH11 : (v = (BinOpID (op)))) (PreH12 : (safe_eval e0 l )) (PreH13 : (0 <> e_t)) (PreH14 : (1 <> e_t)) (PreH15 : (2 = e_t)) (PreH16 : (0 <> v)) (PreH17 : (1 <> v)) (PreH18 : (2 <> v)) (PreH19 : (3 <> v)) (PreH20 : (4 <> v)) (PreH21 : (5 <> v)) (PreH22 : (6 = v)),
  (store_expr v_3 e2 )
  **  (store_expr v_2 e1 )
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
|--
  “ (1 = (expr_eval (e0) (l))) ”
  &&  (store_expr e e0 )
).

Definition eval_return_wit_13_split_goal_1 :=
forall (e0: expr) (l: (@list Z)) (e: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z) (retval_2: Z)  (PreH1 : (v <= INT_MAX)) (PreH2 : (2 <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (2 >= INT_MIN)) (PreH5 : (retval > retval_2)) (PreH6 : (retval_2 = (expr_eval (e2) (l)))) (PreH7 : (retval = (expr_eval (e1) (l)))) (PreH8 : (v <> 12)) (PreH9 : (v <> 11)) (PreH10 : (e0 = (EBinop (op) (e1) (e2)))) (PreH11 : (v = (BinOpID (op)))) (PreH12 : (safe_eval e0 l )) (PreH13 : (0 <> e_t)) (PreH14 : (1 <> e_t)) (PreH15 : (2 = e_t)) (PreH16 : (0 <> v)) (PreH17 : (1 <> v)) (PreH18 : (2 <> v)) (PreH19 : (3 <> v)) (PreH20 : (4 <> v)) (PreH21 : (5 <> v)) (PreH22 : (6 = v)),
  (store_expr v_3 e2 )
  **  (store_expr v_2 e1 )
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
|--
  “ (1 = (expr_eval (e0) (l))) ”
.

Definition eval_return_wit_13_split_goal_spatial :=
forall (e0: expr) (l: (@list Z)) (e: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z) (retval_2: Z)  (PreH1 : (v <= INT_MAX)) (PreH2 : (2 <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (2 >= INT_MIN)) (PreH5 : (retval > retval_2)) (PreH6 : (retval_2 = (expr_eval (e2) (l)))) (PreH7 : (retval = (expr_eval (e1) (l)))) (PreH8 : (v <> 12)) (PreH9 : (v <> 11)) (PreH10 : (e0 = (EBinop (op) (e1) (e2)))) (PreH11 : (v = (BinOpID (op)))) (PreH12 : (safe_eval e0 l )) (PreH13 : (0 <> e_t)) (PreH14 : (1 <> e_t)) (PreH15 : (2 = e_t)) (PreH16 : (0 <> v)) (PreH17 : (1 <> v)) (PreH18 : (2 <> v)) (PreH19 : (3 <> v)) (PreH20 : (4 <> v)) (PreH21 : (5 <> v)) (PreH22 : (6 = v)),
  (store_expr v_3 e2 )
  **  (store_expr v_2 e1 )
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
|--
  (store_expr e e0 )
.

Definition eval_return_wit_14 :=
(
forall (e0: expr) (l: (@list Z)) (e: Z) (var_value: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval >= retval_2)) (PreH2 : (retval_2 = (expr_eval (e2) (l)))) (PreH3 : (retval = (expr_eval (e1) (l)))) (PreH4 : (v <> 12)) (PreH5 : (v <> 11)) (PreH6 : (e0 = (EBinop (op) (e1) (e2)))) (PreH7 : (v = (BinOpID (op)))) (PreH8 : (safe_eval e0 l )) (PreH9 : (0 <> e_t)) (PreH10 : (1 <> e_t)) (PreH11 : (2 = e_t)) (PreH12 : (0 <> v)) (PreH13 : (1 <> v)) (PreH14 : (2 <> v)) (PreH15 : (3 <> v)) (PreH16 : (4 <> v)) (PreH17 : (5 = v)),
  (store_expr v_3 e2 )
  **  (IntArray.full var_value 100 l )
  **  (store_expr v_2 e1 )
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
|--
  “ (0 = (expr_eval (e0) (l))) ”
  &&  (store_expr e e0 )
  **  (IntArray.full var_value 100 l )
) \/
(
forall (e0: expr) (l: (@list Z)) (e: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z) (retval_2: Z)  (PreH1 : (v <= INT_MAX)) (PreH2 : (2 <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (2 >= INT_MIN)) (PreH5 : (retval >= retval_2)) (PreH6 : (retval_2 = (expr_eval (e2) (l)))) (PreH7 : (retval = (expr_eval (e1) (l)))) (PreH8 : (v <> 12)) (PreH9 : (v <> 11)) (PreH10 : (e0 = (EBinop (op) (e1) (e2)))) (PreH11 : (v = (BinOpID (op)))) (PreH12 : (safe_eval e0 l )) (PreH13 : (0 <> e_t)) (PreH14 : (1 <> e_t)) (PreH15 : (2 = e_t)) (PreH16 : (0 <> v)) (PreH17 : (1 <> v)) (PreH18 : (2 <> v)) (PreH19 : (3 <> v)) (PreH20 : (4 <> v)) (PreH21 : (5 = v)),
  (store_expr v_3 e2 )
  **  (store_expr v_2 e1 )
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
|--
  “ (0 = (expr_eval (e0) (l))) ”
  &&  (store_expr e e0 )
).

Definition eval_return_wit_14_split_goal_1 :=
forall (e0: expr) (l: (@list Z)) (e: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z) (retval_2: Z)  (PreH1 : (v <= INT_MAX)) (PreH2 : (2 <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (2 >= INT_MIN)) (PreH5 : (retval >= retval_2)) (PreH6 : (retval_2 = (expr_eval (e2) (l)))) (PreH7 : (retval = (expr_eval (e1) (l)))) (PreH8 : (v <> 12)) (PreH9 : (v <> 11)) (PreH10 : (e0 = (EBinop (op) (e1) (e2)))) (PreH11 : (v = (BinOpID (op)))) (PreH12 : (safe_eval e0 l )) (PreH13 : (0 <> e_t)) (PreH14 : (1 <> e_t)) (PreH15 : (2 = e_t)) (PreH16 : (0 <> v)) (PreH17 : (1 <> v)) (PreH18 : (2 <> v)) (PreH19 : (3 <> v)) (PreH20 : (4 <> v)) (PreH21 : (5 = v)),
  (store_expr v_3 e2 )
  **  (store_expr v_2 e1 )
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
|--
  “ (0 = (expr_eval (e0) (l))) ”
.

Definition eval_return_wit_14_split_goal_spatial :=
forall (e0: expr) (l: (@list Z)) (e: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z) (retval_2: Z)  (PreH1 : (v <= INT_MAX)) (PreH2 : (2 <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (2 >= INT_MIN)) (PreH5 : (retval >= retval_2)) (PreH6 : (retval_2 = (expr_eval (e2) (l)))) (PreH7 : (retval = (expr_eval (e1) (l)))) (PreH8 : (v <> 12)) (PreH9 : (v <> 11)) (PreH10 : (e0 = (EBinop (op) (e1) (e2)))) (PreH11 : (v = (BinOpID (op)))) (PreH12 : (safe_eval e0 l )) (PreH13 : (0 <> e_t)) (PreH14 : (1 <> e_t)) (PreH15 : (2 = e_t)) (PreH16 : (0 <> v)) (PreH17 : (1 <> v)) (PreH18 : (2 <> v)) (PreH19 : (3 <> v)) (PreH20 : (4 <> v)) (PreH21 : (5 = v)),
  (store_expr v_3 e2 )
  **  (store_expr v_2 e1 )
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
|--
  (store_expr e e0 )
.

Definition eval_return_wit_15 :=
(
forall (e0: expr) (l: (@list Z)) (e: Z) (var_value: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval < retval_2)) (PreH2 : (retval_2 = (expr_eval (e2) (l)))) (PreH3 : (retval = (expr_eval (e1) (l)))) (PreH4 : (v <> 12)) (PreH5 : (v <> 11)) (PreH6 : (e0 = (EBinop (op) (e1) (e2)))) (PreH7 : (v = (BinOpID (op)))) (PreH8 : (safe_eval e0 l )) (PreH9 : (0 <> e_t)) (PreH10 : (1 <> e_t)) (PreH11 : (2 = e_t)) (PreH12 : (0 <> v)) (PreH13 : (1 <> v)) (PreH14 : (2 <> v)) (PreH15 : (3 <> v)) (PreH16 : (4 <> v)) (PreH17 : (5 = v)),
  (store_expr v_3 e2 )
  **  (IntArray.full var_value 100 l )
  **  (store_expr v_2 e1 )
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
|--
  “ (1 = (expr_eval (e0) (l))) ”
  &&  (store_expr e e0 )
  **  (IntArray.full var_value 100 l )
) \/
(
forall (e0: expr) (l: (@list Z)) (e: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z) (retval_2: Z)  (PreH1 : (v <= INT_MAX)) (PreH2 : (2 <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (2 >= INT_MIN)) (PreH5 : (retval < retval_2)) (PreH6 : (retval_2 = (expr_eval (e2) (l)))) (PreH7 : (retval = (expr_eval (e1) (l)))) (PreH8 : (v <> 12)) (PreH9 : (v <> 11)) (PreH10 : (e0 = (EBinop (op) (e1) (e2)))) (PreH11 : (v = (BinOpID (op)))) (PreH12 : (safe_eval e0 l )) (PreH13 : (0 <> e_t)) (PreH14 : (1 <> e_t)) (PreH15 : (2 = e_t)) (PreH16 : (0 <> v)) (PreH17 : (1 <> v)) (PreH18 : (2 <> v)) (PreH19 : (3 <> v)) (PreH20 : (4 <> v)) (PreH21 : (5 = v)),
  (store_expr v_3 e2 )
  **  (store_expr v_2 e1 )
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
|--
  “ (1 = (expr_eval (e0) (l))) ”
  &&  (store_expr e e0 )
).

Definition eval_return_wit_15_split_goal_1 :=
forall (e0: expr) (l: (@list Z)) (e: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z) (retval_2: Z)  (PreH1 : (v <= INT_MAX)) (PreH2 : (2 <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (2 >= INT_MIN)) (PreH5 : (retval < retval_2)) (PreH6 : (retval_2 = (expr_eval (e2) (l)))) (PreH7 : (retval = (expr_eval (e1) (l)))) (PreH8 : (v <> 12)) (PreH9 : (v <> 11)) (PreH10 : (e0 = (EBinop (op) (e1) (e2)))) (PreH11 : (v = (BinOpID (op)))) (PreH12 : (safe_eval e0 l )) (PreH13 : (0 <> e_t)) (PreH14 : (1 <> e_t)) (PreH15 : (2 = e_t)) (PreH16 : (0 <> v)) (PreH17 : (1 <> v)) (PreH18 : (2 <> v)) (PreH19 : (3 <> v)) (PreH20 : (4 <> v)) (PreH21 : (5 = v)),
  (store_expr v_3 e2 )
  **  (store_expr v_2 e1 )
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
|--
  “ (1 = (expr_eval (e0) (l))) ”
.

Definition eval_return_wit_15_split_goal_spatial :=
forall (e0: expr) (l: (@list Z)) (e: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z) (retval_2: Z)  (PreH1 : (v <= INT_MAX)) (PreH2 : (2 <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (2 >= INT_MIN)) (PreH5 : (retval < retval_2)) (PreH6 : (retval_2 = (expr_eval (e2) (l)))) (PreH7 : (retval = (expr_eval (e1) (l)))) (PreH8 : (v <> 12)) (PreH9 : (v <> 11)) (PreH10 : (e0 = (EBinop (op) (e1) (e2)))) (PreH11 : (v = (BinOpID (op)))) (PreH12 : (safe_eval e0 l )) (PreH13 : (0 <> e_t)) (PreH14 : (1 <> e_t)) (PreH15 : (2 = e_t)) (PreH16 : (0 <> v)) (PreH17 : (1 <> v)) (PreH18 : (2 <> v)) (PreH19 : (3 <> v)) (PreH20 : (4 <> v)) (PreH21 : (5 = v)),
  (store_expr v_3 e2 )
  **  (store_expr v_2 e1 )
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
|--
  (store_expr e e0 )
.

Definition eval_return_wit_16 :=
(
forall (e0: expr) (l: (@list Z)) (e: Z) (var_value: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v <> 12)) (PreH4 : (v <> 11)) (PreH5 : (e0 = (EBinop (op) (e1) (e2)))) (PreH6 : (v = (BinOpID (op)))) (PreH7 : (safe_eval e0 l )) (PreH8 : (0 <> e_t)) (PreH9 : (1 <> e_t)) (PreH10 : (2 = e_t)) (PreH11 : (0 <> v)) (PreH12 : (1 <> v)) (PreH13 : (2 <> v)) (PreH14 : (3 <> v)) (PreH15 : (4 = v)),
  (store_expr v_3 e2 )
  **  (IntArray.full var_value 100 l )
  **  (store_expr v_2 e1 )
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
|--
  “ ((retval % ( retval_2 ) ) = (expr_eval (e0) (l))) ”
  &&  (store_expr e e0 )
  **  (IntArray.full var_value 100 l )
) \/
(
forall (e0: expr) (l: (@list Z)) (e: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z) (retval_2: Z)  (PreH1 : (v <= INT_MAX)) (PreH2 : (2 <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (2 >= INT_MIN)) (PreH5 : (retval_2 = (expr_eval (e2) (l)))) (PreH6 : (retval = (expr_eval (e1) (l)))) (PreH7 : (v <> 12)) (PreH8 : (v <> 11)) (PreH9 : (e0 = (EBinop (op) (e1) (e2)))) (PreH10 : (v = (BinOpID (op)))) (PreH11 : (safe_eval e0 l )) (PreH12 : (0 <> e_t)) (PreH13 : (1 <> e_t)) (PreH14 : (2 = e_t)) (PreH15 : (0 <> v)) (PreH16 : (1 <> v)) (PreH17 : (2 <> v)) (PreH18 : (3 <> v)) (PreH19 : (4 = v)),
  (store_expr v_3 e2 )
  **  (store_expr v_2 e1 )
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
|--
  “ ((retval % ( retval_2 ) ) = (expr_eval (e0) (l))) ”
  &&  (store_expr e e0 )
).

Definition eval_return_wit_16_split_goal_1 :=
forall (e0: expr) (l: (@list Z)) (e: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z) (retval_2: Z)  (PreH1 : (v <= INT_MAX)) (PreH2 : (2 <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (2 >= INT_MIN)) (PreH5 : (retval_2 = (expr_eval (e2) (l)))) (PreH6 : (retval = (expr_eval (e1) (l)))) (PreH7 : (v <> 12)) (PreH8 : (v <> 11)) (PreH9 : (e0 = (EBinop (op) (e1) (e2)))) (PreH10 : (v = (BinOpID (op)))) (PreH11 : (safe_eval e0 l )) (PreH12 : (0 <> e_t)) (PreH13 : (1 <> e_t)) (PreH14 : (2 = e_t)) (PreH15 : (0 <> v)) (PreH16 : (1 <> v)) (PreH17 : (2 <> v)) (PreH18 : (3 <> v)) (PreH19 : (4 = v)),
  (store_expr v_3 e2 )
  **  (store_expr v_2 e1 )
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
|--
  “ ((retval % ( retval_2 ) ) = (expr_eval (e0) (l))) ”
.

Definition eval_return_wit_16_split_goal_spatial :=
forall (e0: expr) (l: (@list Z)) (e: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z) (retval_2: Z)  (PreH1 : (v <= INT_MAX)) (PreH2 : (2 <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (2 >= INT_MIN)) (PreH5 : (retval_2 = (expr_eval (e2) (l)))) (PreH6 : (retval = (expr_eval (e1) (l)))) (PreH7 : (v <> 12)) (PreH8 : (v <> 11)) (PreH9 : (e0 = (EBinop (op) (e1) (e2)))) (PreH10 : (v = (BinOpID (op)))) (PreH11 : (safe_eval e0 l )) (PreH12 : (0 <> e_t)) (PreH13 : (1 <> e_t)) (PreH14 : (2 = e_t)) (PreH15 : (0 <> v)) (PreH16 : (1 <> v)) (PreH17 : (2 <> v)) (PreH18 : (3 <> v)) (PreH19 : (4 = v)),
  (store_expr v_3 e2 )
  **  (store_expr v_2 e1 )
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
|--
  (store_expr e e0 )
.

Definition eval_return_wit_17 :=
(
forall (e0: expr) (l: (@list Z)) (e: Z) (var_value: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v <> 12)) (PreH4 : (v <> 11)) (PreH5 : (e0 = (EBinop (op) (e1) (e2)))) (PreH6 : (v = (BinOpID (op)))) (PreH7 : (safe_eval e0 l )) (PreH8 : (0 <> e_t)) (PreH9 : (1 <> e_t)) (PreH10 : (2 = e_t)) (PreH11 : (0 <> v)) (PreH12 : (1 <> v)) (PreH13 : (2 <> v)) (PreH14 : (3 = v)),
  (store_expr v_3 e2 )
  **  (IntArray.full var_value 100 l )
  **  (store_expr v_2 e1 )
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
|--
  “ ((retval ÷ retval_2 ) = (expr_eval (e0) (l))) ”
  &&  (store_expr e e0 )
  **  (IntArray.full var_value 100 l )
) \/
(
forall (e0: expr) (l: (@list Z)) (e: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z) (retval_2: Z)  (PreH1 : (v <= INT_MAX)) (PreH2 : (2 <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (2 >= INT_MIN)) (PreH5 : (retval_2 = (expr_eval (e2) (l)))) (PreH6 : (retval = (expr_eval (e1) (l)))) (PreH7 : (v <> 12)) (PreH8 : (v <> 11)) (PreH9 : (e0 = (EBinop (op) (e1) (e2)))) (PreH10 : (v = (BinOpID (op)))) (PreH11 : (safe_eval e0 l )) (PreH12 : (0 <> e_t)) (PreH13 : (1 <> e_t)) (PreH14 : (2 = e_t)) (PreH15 : (0 <> v)) (PreH16 : (1 <> v)) (PreH17 : (2 <> v)) (PreH18 : (3 = v)),
  (store_expr v_3 e2 )
  **  (store_expr v_2 e1 )
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
|--
  “ ((retval ÷ retval_2 ) = (expr_eval (e0) (l))) ”
  &&  (store_expr e e0 )
).

Definition eval_return_wit_17_split_goal_1 :=
forall (e0: expr) (l: (@list Z)) (e: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z) (retval_2: Z)  (PreH1 : (v <= INT_MAX)) (PreH2 : (2 <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (2 >= INT_MIN)) (PreH5 : (retval_2 = (expr_eval (e2) (l)))) (PreH6 : (retval = (expr_eval (e1) (l)))) (PreH7 : (v <> 12)) (PreH8 : (v <> 11)) (PreH9 : (e0 = (EBinop (op) (e1) (e2)))) (PreH10 : (v = (BinOpID (op)))) (PreH11 : (safe_eval e0 l )) (PreH12 : (0 <> e_t)) (PreH13 : (1 <> e_t)) (PreH14 : (2 = e_t)) (PreH15 : (0 <> v)) (PreH16 : (1 <> v)) (PreH17 : (2 <> v)) (PreH18 : (3 = v)),
  (store_expr v_3 e2 )
  **  (store_expr v_2 e1 )
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
|--
  “ ((retval ÷ retval_2 ) = (expr_eval (e0) (l))) ”
.

Definition eval_return_wit_17_split_goal_spatial :=
forall (e0: expr) (l: (@list Z)) (e: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z) (retval_2: Z)  (PreH1 : (v <= INT_MAX)) (PreH2 : (2 <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (2 >= INT_MIN)) (PreH5 : (retval_2 = (expr_eval (e2) (l)))) (PreH6 : (retval = (expr_eval (e1) (l)))) (PreH7 : (v <> 12)) (PreH8 : (v <> 11)) (PreH9 : (e0 = (EBinop (op) (e1) (e2)))) (PreH10 : (v = (BinOpID (op)))) (PreH11 : (safe_eval e0 l )) (PreH12 : (0 <> e_t)) (PreH13 : (1 <> e_t)) (PreH14 : (2 = e_t)) (PreH15 : (0 <> v)) (PreH16 : (1 <> v)) (PreH17 : (2 <> v)) (PreH18 : (3 = v)),
  (store_expr v_3 e2 )
  **  (store_expr v_2 e1 )
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
|--
  (store_expr e e0 )
.

Definition eval_return_wit_18 :=
(
forall (e0: expr) (l: (@list Z)) (e: Z) (var_value: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v <> 12)) (PreH4 : (v <> 11)) (PreH5 : (e0 = (EBinop (op) (e1) (e2)))) (PreH6 : (v = (BinOpID (op)))) (PreH7 : (safe_eval e0 l )) (PreH8 : (0 <> e_t)) (PreH9 : (1 <> e_t)) (PreH10 : (2 = e_t)) (PreH11 : (0 <> v)) (PreH12 : (1 <> v)) (PreH13 : (2 = v)),
  (store_expr v_3 e2 )
  **  (IntArray.full var_value 100 l )
  **  (store_expr v_2 e1 )
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
|--
  “ ((retval * retval_2 ) = (expr_eval (e0) (l))) ”
  &&  (store_expr e e0 )
  **  (IntArray.full var_value 100 l )
) \/
(
forall (e0: expr) (l: (@list Z)) (e: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z) (retval_2: Z)  (PreH1 : (v <= INT_MAX)) (PreH2 : (2 <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (2 >= INT_MIN)) (PreH5 : (retval_2 = (expr_eval (e2) (l)))) (PreH6 : (retval = (expr_eval (e1) (l)))) (PreH7 : (v <> 12)) (PreH8 : (v <> 11)) (PreH9 : (e0 = (EBinop (op) (e1) (e2)))) (PreH10 : (v = (BinOpID (op)))) (PreH11 : (safe_eval e0 l )) (PreH12 : (0 <> e_t)) (PreH13 : (1 <> e_t)) (PreH14 : (2 = e_t)) (PreH15 : (0 <> v)) (PreH16 : (1 <> v)) (PreH17 : (2 = v)),
  (store_expr v_3 e2 )
  **  (store_expr v_2 e1 )
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
|--
  “ ((retval * retval_2 ) = (expr_eval (e0) (l))) ”
  &&  (store_expr e e0 )
).

Definition eval_return_wit_18_split_goal_1 :=
forall (e0: expr) (l: (@list Z)) (e: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z) (retval_2: Z)  (PreH1 : (v <= INT_MAX)) (PreH2 : (2 <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (2 >= INT_MIN)) (PreH5 : (retval_2 = (expr_eval (e2) (l)))) (PreH6 : (retval = (expr_eval (e1) (l)))) (PreH7 : (v <> 12)) (PreH8 : (v <> 11)) (PreH9 : (e0 = (EBinop (op) (e1) (e2)))) (PreH10 : (v = (BinOpID (op)))) (PreH11 : (safe_eval e0 l )) (PreH12 : (0 <> e_t)) (PreH13 : (1 <> e_t)) (PreH14 : (2 = e_t)) (PreH15 : (0 <> v)) (PreH16 : (1 <> v)) (PreH17 : (2 = v)),
  (store_expr v_3 e2 )
  **  (store_expr v_2 e1 )
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
|--
  “ ((retval * retval_2 ) = (expr_eval (e0) (l))) ”
.

Definition eval_return_wit_18_split_goal_spatial :=
forall (e0: expr) (l: (@list Z)) (e: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z) (retval_2: Z)  (PreH1 : (v <= INT_MAX)) (PreH2 : (2 <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (2 >= INT_MIN)) (PreH5 : (retval_2 = (expr_eval (e2) (l)))) (PreH6 : (retval = (expr_eval (e1) (l)))) (PreH7 : (v <> 12)) (PreH8 : (v <> 11)) (PreH9 : (e0 = (EBinop (op) (e1) (e2)))) (PreH10 : (v = (BinOpID (op)))) (PreH11 : (safe_eval e0 l )) (PreH12 : (0 <> e_t)) (PreH13 : (1 <> e_t)) (PreH14 : (2 = e_t)) (PreH15 : (0 <> v)) (PreH16 : (1 <> v)) (PreH17 : (2 = v)),
  (store_expr v_3 e2 )
  **  (store_expr v_2 e1 )
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
|--
  (store_expr e e0 )
.

Definition eval_return_wit_19 :=
(
forall (e0: expr) (l: (@list Z)) (e: Z) (var_value: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v <> 12)) (PreH4 : (v <> 11)) (PreH5 : (e0 = (EBinop (op) (e1) (e2)))) (PreH6 : (v = (BinOpID (op)))) (PreH7 : (safe_eval e0 l )) (PreH8 : (0 <> e_t)) (PreH9 : (1 <> e_t)) (PreH10 : (2 = e_t)) (PreH11 : (0 <> v)) (PreH12 : (1 = v)),
  (store_expr v_3 e2 )
  **  (IntArray.full var_value 100 l )
  **  (store_expr v_2 e1 )
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
|--
  “ ((retval - retval_2 ) = (expr_eval (e0) (l))) ”
  &&  (store_expr e e0 )
  **  (IntArray.full var_value 100 l )
) \/
(
forall (e0: expr) (l: (@list Z)) (e: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z) (retval_2: Z)  (PreH1 : (v <= INT_MAX)) (PreH2 : (2 <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (2 >= INT_MIN)) (PreH5 : (retval_2 = (expr_eval (e2) (l)))) (PreH6 : (retval = (expr_eval (e1) (l)))) (PreH7 : (v <> 12)) (PreH8 : (v <> 11)) (PreH9 : (e0 = (EBinop (op) (e1) (e2)))) (PreH10 : (v = (BinOpID (op)))) (PreH11 : (safe_eval e0 l )) (PreH12 : (0 <> e_t)) (PreH13 : (1 <> e_t)) (PreH14 : (2 = e_t)) (PreH15 : (0 <> v)) (PreH16 : (1 = v)),
  (store_expr v_3 e2 )
  **  (store_expr v_2 e1 )
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
|--
  “ ((retval - retval_2 ) = (expr_eval (e0) (l))) ”
  &&  (store_expr e e0 )
).

Definition eval_return_wit_19_split_goal_1 :=
forall (e0: expr) (l: (@list Z)) (e: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z) (retval_2: Z)  (PreH1 : (v <= INT_MAX)) (PreH2 : (2 <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (2 >= INT_MIN)) (PreH5 : (retval_2 = (expr_eval (e2) (l)))) (PreH6 : (retval = (expr_eval (e1) (l)))) (PreH7 : (v <> 12)) (PreH8 : (v <> 11)) (PreH9 : (e0 = (EBinop (op) (e1) (e2)))) (PreH10 : (v = (BinOpID (op)))) (PreH11 : (safe_eval e0 l )) (PreH12 : (0 <> e_t)) (PreH13 : (1 <> e_t)) (PreH14 : (2 = e_t)) (PreH15 : (0 <> v)) (PreH16 : (1 = v)),
  (store_expr v_3 e2 )
  **  (store_expr v_2 e1 )
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
|--
  “ ((retval - retval_2 ) = (expr_eval (e0) (l))) ”
.

Definition eval_return_wit_19_split_goal_spatial :=
forall (e0: expr) (l: (@list Z)) (e: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z) (retval_2: Z)  (PreH1 : (v <= INT_MAX)) (PreH2 : (2 <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (2 >= INT_MIN)) (PreH5 : (retval_2 = (expr_eval (e2) (l)))) (PreH6 : (retval = (expr_eval (e1) (l)))) (PreH7 : (v <> 12)) (PreH8 : (v <> 11)) (PreH9 : (e0 = (EBinop (op) (e1) (e2)))) (PreH10 : (v = (BinOpID (op)))) (PreH11 : (safe_eval e0 l )) (PreH12 : (0 <> e_t)) (PreH13 : (1 <> e_t)) (PreH14 : (2 = e_t)) (PreH15 : (0 <> v)) (PreH16 : (1 = v)),
  (store_expr v_3 e2 )
  **  (store_expr v_2 e1 )
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
|--
  (store_expr e e0 )
.

Definition eval_return_wit_20 :=
(
forall (e0: expr) (l: (@list Z)) (e: Z) (var_value: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v <> 12)) (PreH4 : (v <> 11)) (PreH5 : (e0 = (EBinop (op) (e1) (e2)))) (PreH6 : (v = (BinOpID (op)))) (PreH7 : (safe_eval e0 l )) (PreH8 : (0 <> e_t)) (PreH9 : (1 <> e_t)) (PreH10 : (2 = e_t)) (PreH11 : (0 = v)),
  (store_expr v_3 e2 )
  **  (IntArray.full var_value 100 l )
  **  (store_expr v_2 e1 )
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
|--
  “ ((retval + retval_2 ) = (expr_eval (e0) (l))) ”
  &&  (store_expr e e0 )
  **  (IntArray.full var_value 100 l )
) \/
(
forall (e0: expr) (l: (@list Z)) (e: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z) (retval_2: Z)  (PreH1 : (v <= INT_MAX)) (PreH2 : (2 <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (2 >= INT_MIN)) (PreH5 : (retval_2 = (expr_eval (e2) (l)))) (PreH6 : (retval = (expr_eval (e1) (l)))) (PreH7 : (v <> 12)) (PreH8 : (v <> 11)) (PreH9 : (e0 = (EBinop (op) (e1) (e2)))) (PreH10 : (v = (BinOpID (op)))) (PreH11 : (safe_eval e0 l )) (PreH12 : (0 <> e_t)) (PreH13 : (1 <> e_t)) (PreH14 : (2 = e_t)) (PreH15 : (0 = v)),
  (store_expr v_3 e2 )
  **  (store_expr v_2 e1 )
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
|--
  “ ((retval + retval_2 ) = (expr_eval (e0) (l))) ”
  &&  (store_expr e e0 )
).

Definition eval_return_wit_20_split_goal_1 :=
forall (e0: expr) (l: (@list Z)) (e: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z) (retval_2: Z)  (PreH1 : (v <= INT_MAX)) (PreH2 : (2 <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (2 >= INT_MIN)) (PreH5 : (retval_2 = (expr_eval (e2) (l)))) (PreH6 : (retval = (expr_eval (e1) (l)))) (PreH7 : (v <> 12)) (PreH8 : (v <> 11)) (PreH9 : (e0 = (EBinop (op) (e1) (e2)))) (PreH10 : (v = (BinOpID (op)))) (PreH11 : (safe_eval e0 l )) (PreH12 : (0 <> e_t)) (PreH13 : (1 <> e_t)) (PreH14 : (2 = e_t)) (PreH15 : (0 = v)),
  (store_expr v_3 e2 )
  **  (store_expr v_2 e1 )
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
|--
  “ ((retval + retval_2 ) = (expr_eval (e0) (l))) ”
.

Definition eval_return_wit_20_split_goal_spatial :=
forall (e0: expr) (l: (@list Z)) (e: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z) (retval_2: Z)  (PreH1 : (v <= INT_MAX)) (PreH2 : (2 <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (2 >= INT_MIN)) (PreH5 : (retval_2 = (expr_eval (e2) (l)))) (PreH6 : (retval = (expr_eval (e1) (l)))) (PreH7 : (v <> 12)) (PreH8 : (v <> 11)) (PreH9 : (e0 = (EBinop (op) (e1) (e2)))) (PreH10 : (v = (BinOpID (op)))) (PreH11 : (safe_eval e0 l )) (PreH12 : (0 <> e_t)) (PreH13 : (1 <> e_t)) (PreH14 : (2 = e_t)) (PreH15 : (0 = v)),
  (store_expr v_3 e2 )
  **  (store_expr v_2 e1 )
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
|--
  (store_expr e e0 )
.

Definition eval_return_wit_21 :=
(
forall (e0: expr) (l: (@list Z)) (e: Z) (var_value: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v = 12)) (PreH4 : (v <> 11)) (PreH5 : (e0 = (EBinop (op) (e1) (e2)))) (PreH6 : (v = (BinOpID (op)))) (PreH7 : (safe_eval e0 l )) (PreH8 : (0 <> e_t)) (PreH9 : (1 <> e_t)) (PreH10 : (2 = e_t)) (PreH11 : (retval = 0)) (PreH12 : (retval_2 = 0)),
  (store_expr v_3 e2 )
  **  (IntArray.full var_value 100 l )
  **  (store_expr v_2 e1 )
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
|--
  “ (0 = (expr_eval (e0) (l))) ”
  &&  (store_expr e e0 )
  **  (IntArray.full var_value 100 l )
) \/
(
forall (e0: expr) (l: (@list Z)) (e: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z) (retval_2: Z)  (PreH1 : (v <= INT_MAX)) (PreH2 : (2 <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (2 >= INT_MIN)) (PreH5 : (retval_2 = (expr_eval (e2) (l)))) (PreH6 : (retval = (expr_eval (e1) (l)))) (PreH7 : (v = 12)) (PreH8 : (v <> 11)) (PreH9 : (e0 = (EBinop (op) (e1) (e2)))) (PreH10 : (v = (BinOpID (op)))) (PreH11 : (safe_eval e0 l )) (PreH12 : (0 <> e_t)) (PreH13 : (1 <> e_t)) (PreH14 : (2 = e_t)) (PreH15 : (retval = 0)) (PreH16 : (retval_2 = 0)),
  (store_expr v_3 e2 )
  **  (store_expr v_2 e1 )
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
|--
  “ (0 = (expr_eval (e0) (l))) ”
  &&  (store_expr e e0 )
).

Definition eval_return_wit_21_split_goal_1 :=
forall (e0: expr) (l: (@list Z)) (e: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z) (retval_2: Z)  (PreH1 : (v <= INT_MAX)) (PreH2 : (2 <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (2 >= INT_MIN)) (PreH5 : (retval_2 = (expr_eval (e2) (l)))) (PreH6 : (retval = (expr_eval (e1) (l)))) (PreH7 : (v = 12)) (PreH8 : (v <> 11)) (PreH9 : (e0 = (EBinop (op) (e1) (e2)))) (PreH10 : (v = (BinOpID (op)))) (PreH11 : (safe_eval e0 l )) (PreH12 : (0 <> e_t)) (PreH13 : (1 <> e_t)) (PreH14 : (2 = e_t)) (PreH15 : (retval = 0)) (PreH16 : (retval_2 = 0)),
  (store_expr v_3 e2 )
  **  (store_expr v_2 e1 )
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
|--
  “ (0 = (expr_eval (e0) (l))) ”
.

Definition eval_return_wit_21_split_goal_spatial :=
forall (e0: expr) (l: (@list Z)) (e: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z) (retval_2: Z)  (PreH1 : (v <= INT_MAX)) (PreH2 : (2 <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (2 >= INT_MIN)) (PreH5 : (retval_2 = (expr_eval (e2) (l)))) (PreH6 : (retval = (expr_eval (e1) (l)))) (PreH7 : (v = 12)) (PreH8 : (v <> 11)) (PreH9 : (e0 = (EBinop (op) (e1) (e2)))) (PreH10 : (v = (BinOpID (op)))) (PreH11 : (safe_eval e0 l )) (PreH12 : (0 <> e_t)) (PreH13 : (1 <> e_t)) (PreH14 : (2 = e_t)) (PreH15 : (retval = 0)) (PreH16 : (retval_2 = 0)),
  (store_expr v_3 e2 )
  **  (store_expr v_2 e1 )
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
|--
  (store_expr e e0 )
.

Definition eval_return_wit_22 :=
(
forall (e0: expr) (l: (@list Z)) (e: Z) (var_value: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v = 12)) (PreH4 : (v <> 11)) (PreH5 : (e0 = (EBinop (op) (e1) (e2)))) (PreH6 : (v = (BinOpID (op)))) (PreH7 : (safe_eval e0 l )) (PreH8 : (0 <> e_t)) (PreH9 : (1 <> e_t)) (PreH10 : (2 = e_t)) (PreH11 : (retval = 0)) (PreH12 : (retval_2 <> 0)),
  (store_expr v_3 e2 )
  **  (IntArray.full var_value 100 l )
  **  (store_expr v_2 e1 )
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
|--
  “ (1 = (expr_eval (e0) (l))) ”
  &&  (store_expr e e0 )
  **  (IntArray.full var_value 100 l )
) \/
(
forall (e0: expr) (l: (@list Z)) (e: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z) (retval_2: Z)  (PreH1 : (v <= INT_MAX)) (PreH2 : (2 <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (2 >= INT_MIN)) (PreH5 : (retval_2 = (expr_eval (e2) (l)))) (PreH6 : (retval = (expr_eval (e1) (l)))) (PreH7 : (v = 12)) (PreH8 : (v <> 11)) (PreH9 : (e0 = (EBinop (op) (e1) (e2)))) (PreH10 : (v = (BinOpID (op)))) (PreH11 : (safe_eval e0 l )) (PreH12 : (0 <> e_t)) (PreH13 : (1 <> e_t)) (PreH14 : (2 = e_t)) (PreH15 : (retval = 0)) (PreH16 : (retval_2 <> 0)),
  (store_expr v_3 e2 )
  **  (store_expr v_2 e1 )
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
|--
  “ (1 = (expr_eval (e0) (l))) ”
  &&  (store_expr e e0 )
).

Definition eval_return_wit_22_split_goal_1 :=
forall (e0: expr) (l: (@list Z)) (e: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z) (retval_2: Z)  (PreH1 : (v <= INT_MAX)) (PreH2 : (2 <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (2 >= INT_MIN)) (PreH5 : (retval_2 = (expr_eval (e2) (l)))) (PreH6 : (retval = (expr_eval (e1) (l)))) (PreH7 : (v = 12)) (PreH8 : (v <> 11)) (PreH9 : (e0 = (EBinop (op) (e1) (e2)))) (PreH10 : (v = (BinOpID (op)))) (PreH11 : (safe_eval e0 l )) (PreH12 : (0 <> e_t)) (PreH13 : (1 <> e_t)) (PreH14 : (2 = e_t)) (PreH15 : (retval = 0)) (PreH16 : (retval_2 <> 0)),
  (store_expr v_3 e2 )
  **  (store_expr v_2 e1 )
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
|--
  “ (1 = (expr_eval (e0) (l))) ”
.

Definition eval_return_wit_22_split_goal_spatial :=
forall (e0: expr) (l: (@list Z)) (e: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z) (retval_2: Z)  (PreH1 : (v <= INT_MAX)) (PreH2 : (2 <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (2 >= INT_MIN)) (PreH5 : (retval_2 = (expr_eval (e2) (l)))) (PreH6 : (retval = (expr_eval (e1) (l)))) (PreH7 : (v = 12)) (PreH8 : (v <> 11)) (PreH9 : (e0 = (EBinop (op) (e1) (e2)))) (PreH10 : (v = (BinOpID (op)))) (PreH11 : (safe_eval e0 l )) (PreH12 : (0 <> e_t)) (PreH13 : (1 <> e_t)) (PreH14 : (2 = e_t)) (PreH15 : (retval = 0)) (PreH16 : (retval_2 <> 0)),
  (store_expr v_3 e2 )
  **  (store_expr v_2 e1 )
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
|--
  (store_expr e e0 )
.

Definition eval_return_wit_23 :=
(
forall (e0: expr) (l: (@list Z)) (e: Z) (var_value: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z)  (PreH1 : (retval = (expr_eval (e1) (l)))) (PreH2 : (v = 12)) (PreH3 : (v <> 11)) (PreH4 : (e0 = (EBinop (op) (e1) (e2)))) (PreH5 : (v = (BinOpID (op)))) (PreH6 : (safe_eval e0 l )) (PreH7 : (0 <> e_t)) (PreH8 : (1 <> e_t)) (PreH9 : (2 = e_t)) (PreH10 : (retval <> 0)),
  (store_expr v_2 e1 )
  **  (IntArray.full var_value 100 l )
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
  **  (store_expr v_3 e2 )
|--
  “ (1 = (expr_eval (e0) (l))) ”
  &&  (store_expr e e0 )
  **  (IntArray.full var_value 100 l )
) \/
(
forall (e0: expr) (l: (@list Z)) (e: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z)  (PreH1 : (v <= INT_MAX)) (PreH2 : (2 <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (2 >= INT_MIN)) (PreH5 : (retval = (expr_eval (e1) (l)))) (PreH6 : (v = 12)) (PreH7 : (v <> 11)) (PreH8 : (e0 = (EBinop (op) (e1) (e2)))) (PreH9 : (v = (BinOpID (op)))) (PreH10 : (safe_eval e0 l )) (PreH11 : (0 <> e_t)) (PreH12 : (1 <> e_t)) (PreH13 : (2 = e_t)) (PreH14 : (retval <> 0)),
  (store_expr v_2 e1 )
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
  **  (store_expr v_3 e2 )
|--
  “ (1 = (expr_eval (e0) (l))) ”
  &&  (store_expr e e0 )
).

Definition eval_return_wit_23_split_goal_1 :=
forall (e0: expr) (l: (@list Z)) (e: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z)  (PreH1 : (v <= INT_MAX)) (PreH2 : (2 <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (2 >= INT_MIN)) (PreH5 : (retval = (expr_eval (e1) (l)))) (PreH6 : (v = 12)) (PreH7 : (v <> 11)) (PreH8 : (e0 = (EBinop (op) (e1) (e2)))) (PreH9 : (v = (BinOpID (op)))) (PreH10 : (safe_eval e0 l )) (PreH11 : (0 <> e_t)) (PreH12 : (1 <> e_t)) (PreH13 : (2 = e_t)) (PreH14 : (retval <> 0)),
  (store_expr v_2 e1 )
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
  **  (store_expr v_3 e2 )
|--
  “ (1 = (expr_eval (e0) (l))) ”
.

Definition eval_return_wit_23_split_goal_spatial :=
forall (e0: expr) (l: (@list Z)) (e: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z)  (PreH1 : (v <= INT_MAX)) (PreH2 : (2 <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (2 >= INT_MIN)) (PreH5 : (retval = (expr_eval (e1) (l)))) (PreH6 : (v = 12)) (PreH7 : (v <> 11)) (PreH8 : (e0 = (EBinop (op) (e1) (e2)))) (PreH9 : (v = (BinOpID (op)))) (PreH10 : (safe_eval e0 l )) (PreH11 : (0 <> e_t)) (PreH12 : (1 <> e_t)) (PreH13 : (2 = e_t)) (PreH14 : (retval <> 0)),
  (store_expr v_2 e1 )
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
  **  (store_expr v_3 e2 )
|--
  (store_expr e e0 )
.

Definition eval_return_wit_24 :=
(
forall (e0: expr) (l: (@list Z)) (e: Z) (var_value: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z)  (PreH1 : (retval = (expr_eval (e1) (l)))) (PreH2 : (v = 11)) (PreH3 : (e0 = (EBinop (op) (e1) (e2)))) (PreH4 : (v = (BinOpID (op)))) (PreH5 : (safe_eval e0 l )) (PreH6 : (0 <> e_t)) (PreH7 : (1 <> e_t)) (PreH8 : (2 = e_t)) (PreH9 : (retval = 0)),
  (store_expr v_2 e1 )
  **  (IntArray.full var_value 100 l )
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
  **  (store_expr v_3 e2 )
|--
  “ (0 = (expr_eval (e0) (l))) ”
  &&  (store_expr e e0 )
  **  (IntArray.full var_value 100 l )
) \/
(
forall (e0: expr) (l: (@list Z)) (e: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z)  (PreH1 : (v <= INT_MAX)) (PreH2 : (2 <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (2 >= INT_MIN)) (PreH5 : (retval = (expr_eval (e1) (l)))) (PreH6 : (v = 11)) (PreH7 : (e0 = (EBinop (op) (e1) (e2)))) (PreH8 : (v = (BinOpID (op)))) (PreH9 : (safe_eval e0 l )) (PreH10 : (0 <> e_t)) (PreH11 : (1 <> e_t)) (PreH12 : (2 = e_t)) (PreH13 : (retval = 0)),
  (store_expr v_2 e1 )
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
  **  (store_expr v_3 e2 )
|--
  “ (0 = (expr_eval (e0) (l))) ”
  &&  (store_expr e e0 )
).

Definition eval_return_wit_24_split_goal_1 :=
forall (e0: expr) (l: (@list Z)) (e: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z)  (PreH1 : (v <= INT_MAX)) (PreH2 : (2 <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (2 >= INT_MIN)) (PreH5 : (retval = (expr_eval (e1) (l)))) (PreH6 : (v = 11)) (PreH7 : (e0 = (EBinop (op) (e1) (e2)))) (PreH8 : (v = (BinOpID (op)))) (PreH9 : (safe_eval e0 l )) (PreH10 : (0 <> e_t)) (PreH11 : (1 <> e_t)) (PreH12 : (2 = e_t)) (PreH13 : (retval = 0)),
  (store_expr v_2 e1 )
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
  **  (store_expr v_3 e2 )
|--
  “ (0 = (expr_eval (e0) (l))) ”
.

Definition eval_return_wit_24_split_goal_spatial :=
forall (e0: expr) (l: (@list Z)) (e: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z)  (PreH1 : (v <= INT_MAX)) (PreH2 : (2 <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (2 >= INT_MIN)) (PreH5 : (retval = (expr_eval (e1) (l)))) (PreH6 : (v = 11)) (PreH7 : (e0 = (EBinop (op) (e1) (e2)))) (PreH8 : (v = (BinOpID (op)))) (PreH9 : (safe_eval e0 l )) (PreH10 : (0 <> e_t)) (PreH11 : (1 <> e_t)) (PreH12 : (2 = e_t)) (PreH13 : (retval = 0)),
  (store_expr v_2 e1 )
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
  **  (store_expr v_3 e2 )
|--
  (store_expr e e0 )
.

Definition eval_return_wit_25 :=
(
forall (e0: expr) (l: (@list Z)) (e: Z) (var_value: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v = 11)) (PreH4 : (e0 = (EBinop (op) (e1) (e2)))) (PreH5 : (v = (BinOpID (op)))) (PreH6 : (safe_eval e0 l )) (PreH7 : (0 <> e_t)) (PreH8 : (1 <> e_t)) (PreH9 : (2 = e_t)) (PreH10 : (retval <> 0)) (PreH11 : (retval_2 = 0)),
  (store_expr v_3 e2 )
  **  (IntArray.full var_value 100 l )
  **  (store_expr v_2 e1 )
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
|--
  “ (0 = (expr_eval (e0) (l))) ”
  &&  (store_expr e e0 )
  **  (IntArray.full var_value 100 l )
) \/
(
forall (e0: expr) (l: (@list Z)) (e: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z) (retval_2: Z)  (PreH1 : (v <= INT_MAX)) (PreH2 : (2 <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (2 >= INT_MIN)) (PreH5 : (retval_2 = (expr_eval (e2) (l)))) (PreH6 : (retval = (expr_eval (e1) (l)))) (PreH7 : (v = 11)) (PreH8 : (e0 = (EBinop (op) (e1) (e2)))) (PreH9 : (v = (BinOpID (op)))) (PreH10 : (safe_eval e0 l )) (PreH11 : (0 <> e_t)) (PreH12 : (1 <> e_t)) (PreH13 : (2 = e_t)) (PreH14 : (retval <> 0)) (PreH15 : (retval_2 = 0)),
  (store_expr v_3 e2 )
  **  (store_expr v_2 e1 )
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
|--
  “ (0 = (expr_eval (e0) (l))) ”
  &&  (store_expr e e0 )
).

Definition eval_return_wit_25_split_goal_1 :=
forall (e0: expr) (l: (@list Z)) (e: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z) (retval_2: Z)  (PreH1 : (v <= INT_MAX)) (PreH2 : (2 <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (2 >= INT_MIN)) (PreH5 : (retval_2 = (expr_eval (e2) (l)))) (PreH6 : (retval = (expr_eval (e1) (l)))) (PreH7 : (v = 11)) (PreH8 : (e0 = (EBinop (op) (e1) (e2)))) (PreH9 : (v = (BinOpID (op)))) (PreH10 : (safe_eval e0 l )) (PreH11 : (0 <> e_t)) (PreH12 : (1 <> e_t)) (PreH13 : (2 = e_t)) (PreH14 : (retval <> 0)) (PreH15 : (retval_2 = 0)),
  (store_expr v_3 e2 )
  **  (store_expr v_2 e1 )
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
|--
  “ (0 = (expr_eval (e0) (l))) ”
.

Definition eval_return_wit_25_split_goal_spatial :=
forall (e0: expr) (l: (@list Z)) (e: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z) (retval_2: Z)  (PreH1 : (v <= INT_MAX)) (PreH2 : (2 <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (2 >= INT_MIN)) (PreH5 : (retval_2 = (expr_eval (e2) (l)))) (PreH6 : (retval = (expr_eval (e1) (l)))) (PreH7 : (v = 11)) (PreH8 : (e0 = (EBinop (op) (e1) (e2)))) (PreH9 : (v = (BinOpID (op)))) (PreH10 : (safe_eval e0 l )) (PreH11 : (0 <> e_t)) (PreH12 : (1 <> e_t)) (PreH13 : (2 = e_t)) (PreH14 : (retval <> 0)) (PreH15 : (retval_2 = 0)),
  (store_expr v_3 e2 )
  **  (store_expr v_2 e1 )
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
|--
  (store_expr e e0 )
.

Definition eval_return_wit_26 :=
(
forall (e0: expr) (l: (@list Z)) (e: Z) (var_value: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v = 11)) (PreH4 : (e0 = (EBinop (op) (e1) (e2)))) (PreH5 : (v = (BinOpID (op)))) (PreH6 : (safe_eval e0 l )) (PreH7 : (0 <> e_t)) (PreH8 : (1 <> e_t)) (PreH9 : (2 = e_t)) (PreH10 : (retval <> 0)) (PreH11 : (retval_2 <> 0)),
  (store_expr v_3 e2 )
  **  (IntArray.full var_value 100 l )
  **  (store_expr v_2 e1 )
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
|--
  “ (1 = (expr_eval (e0) (l))) ”
  &&  (store_expr e e0 )
  **  (IntArray.full var_value 100 l )
) \/
(
forall (e0: expr) (l: (@list Z)) (e: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z) (retval_2: Z)  (PreH1 : (v <= INT_MAX)) (PreH2 : (2 <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (2 >= INT_MIN)) (PreH5 : (retval_2 = (expr_eval (e2) (l)))) (PreH6 : (retval = (expr_eval (e1) (l)))) (PreH7 : (v = 11)) (PreH8 : (e0 = (EBinop (op) (e1) (e2)))) (PreH9 : (v = (BinOpID (op)))) (PreH10 : (safe_eval e0 l )) (PreH11 : (0 <> e_t)) (PreH12 : (1 <> e_t)) (PreH13 : (2 = e_t)) (PreH14 : (retval <> 0)) (PreH15 : (retval_2 <> 0)),
  (store_expr v_3 e2 )
  **  (store_expr v_2 e1 )
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
|--
  “ (1 = (expr_eval (e0) (l))) ”
  &&  (store_expr e e0 )
).

Definition eval_return_wit_26_split_goal_1 :=
forall (e0: expr) (l: (@list Z)) (e: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z) (retval_2: Z)  (PreH1 : (v <= INT_MAX)) (PreH2 : (2 <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (2 >= INT_MIN)) (PreH5 : (retval_2 = (expr_eval (e2) (l)))) (PreH6 : (retval = (expr_eval (e1) (l)))) (PreH7 : (v = 11)) (PreH8 : (e0 = (EBinop (op) (e1) (e2)))) (PreH9 : (v = (BinOpID (op)))) (PreH10 : (safe_eval e0 l )) (PreH11 : (0 <> e_t)) (PreH12 : (1 <> e_t)) (PreH13 : (2 = e_t)) (PreH14 : (retval <> 0)) (PreH15 : (retval_2 <> 0)),
  (store_expr v_3 e2 )
  **  (store_expr v_2 e1 )
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
|--
  “ (1 = (expr_eval (e0) (l))) ”
.

Definition eval_return_wit_26_split_goal_spatial :=
forall (e0: expr) (l: (@list Z)) (e: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z) (retval_2: Z)  (PreH1 : (v <= INT_MAX)) (PreH2 : (2 <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (2 >= INT_MIN)) (PreH5 : (retval_2 = (expr_eval (e2) (l)))) (PreH6 : (retval = (expr_eval (e1) (l)))) (PreH7 : (v = 11)) (PreH8 : (e0 = (EBinop (op) (e1) (e2)))) (PreH9 : (v = (BinOpID (op)))) (PreH10 : (safe_eval e0 l )) (PreH11 : (0 <> e_t)) (PreH12 : (1 <> e_t)) (PreH13 : (2 = e_t)) (PreH14 : (retval <> 0)) (PreH15 : (retval_2 <> 0)),
  (store_expr v_3 e2 )
  **  (store_expr v_2 e1 )
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
|--
  (store_expr e e0 )
.

Definition eval_return_wit_27 :=
(
forall (e0: expr) (l: (@list Z)) (e: Z) (var_value: Z) (e_t: Z) (n: Z)  (PreH1 : (0 <= n)) (PreH2 : (n < 100)) (PreH3 : (e0 = (EVar (n)))) (PreH4 : (safe_eval e0 l )) (PreH5 : (0 <> e_t)) (PreH6 : (1 = e_t)),
  (IntArray.full var_value 100 l )
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 1)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> n)
|--
  “ ((Znth n l 0) = (expr_eval (e0) (l))) ”
  &&  (store_expr e e0 )
  **  (IntArray.full var_value 100 l )
) \/
(
forall (e0: expr) (l: (@list Z)) (e: Z) (e_t: Z) (n: Z)  (PreH1 : (n <= INT_MAX)) (PreH2 : (1 <= INT_MAX)) (PreH3 : (n >= INT_MIN)) (PreH4 : (1 >= INT_MIN)) (PreH5 : (0 <= n)) (PreH6 : (n < 100)) (PreH7 : (e0 = (EVar (n)))) (PreH8 : (safe_eval e0 l )) (PreH9 : (0 <> e_t)) (PreH10 : (1 = e_t)),
  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 1)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> n)
|--
  “ ((Znth n l 0) = (expr_eval (e0) (l))) ”
  &&  (store_expr e e0 )
).

Definition eval_return_wit_27_split_goal_1 :=
forall (e0: expr) (l: (@list Z)) (e: Z) (e_t: Z) (n: Z)  (PreH1 : (n <= INT_MAX)) (PreH2 : (1 <= INT_MAX)) (PreH3 : (n >= INT_MIN)) (PreH4 : (1 >= INT_MIN)) (PreH5 : (0 <= n)) (PreH6 : (n < 100)) (PreH7 : (e0 = (EVar (n)))) (PreH8 : (safe_eval e0 l )) (PreH9 : (0 <> e_t)) (PreH10 : (1 = e_t)),
  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 1)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> n)
|--
  “ ((Znth n l 0) = (expr_eval (e0) (l))) ”
.

Definition eval_return_wit_27_split_goal_spatial :=
forall (e0: expr) (l: (@list Z)) (e: Z) (e_t: Z) (n: Z)  (PreH1 : (n <= INT_MAX)) (PreH2 : (1 <= INT_MAX)) (PreH3 : (n >= INT_MIN)) (PreH4 : (1 >= INT_MIN)) (PreH5 : (0 <= n)) (PreH6 : (n < 100)) (PreH7 : (e0 = (EVar (n)))) (PreH8 : (safe_eval e0 l )) (PreH9 : (0 <> e_t)) (PreH10 : (1 = e_t)),
  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 1)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> n)
|--
  (store_expr e e0 )
.

Definition eval_return_wit_28 :=
(
forall (e0: expr) (l: (@list Z)) (e: Z) (var_value: Z) (e_t: Z) (n: Z)  (PreH1 : (0 = 0)) (PreH2 : (e0 = (EConst (n)))) (PreH3 : (safe_eval e0 l )) (PreH4 : (0 = e_t)),
  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 0)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "CONST" .ₛ "value")) # Int  |-> n)
  **  (IntArray.full var_value 100 l )
|--
  “ (n = (expr_eval (e0) (l))) ”
  &&  (store_expr e e0 )
  **  (IntArray.full var_value 100 l )
) \/
(
forall (e0: expr) (l: (@list Z)) (e: Z) (e_t: Z) (n: Z)  (PreH1 : (n <= INT_MAX)) (PreH2 : (0 <= INT_MAX)) (PreH3 : (n >= INT_MIN)) (PreH4 : (0 >= INT_MIN)) (PreH5 : (e0 = (EConst (n)))) (PreH6 : (safe_eval e0 l )) (PreH7 : (0 = e_t)),
  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 0)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "CONST" .ₛ "value")) # Int  |-> n)
|--
  “ (n = (expr_eval (e0) (l))) ”
  &&  (store_expr e e0 )
).

Definition eval_return_wit_28_split_goal_1 :=
forall (e0: expr) (l: (@list Z)) (e: Z) (e_t: Z) (n: Z)  (PreH1 : (n <= INT_MAX)) (PreH2 : (0 <= INT_MAX)) (PreH3 : (n >= INT_MIN)) (PreH4 : (0 >= INT_MIN)) (PreH5 : (e0 = (EConst (n)))) (PreH6 : (safe_eval e0 l )) (PreH7 : (0 = e_t)),
  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 0)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "CONST" .ₛ "value")) # Int  |-> n)
|--
  “ (n = (expr_eval (e0) (l))) ”
.

Definition eval_return_wit_28_split_goal_spatial :=
forall (e0: expr) (l: (@list Z)) (e: Z) (e_t: Z) (n: Z)  (PreH1 : (n <= INT_MAX)) (PreH2 : (0 <= INT_MAX)) (PreH3 : (n >= INT_MIN)) (PreH4 : (0 >= INT_MIN)) (PreH5 : (e0 = (EConst (n)))) (PreH6 : (safe_eval e0 l )) (PreH7 : (0 = e_t)),
  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 0)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "CONST" .ₛ "value")) # Int  |-> n)
|--
  (store_expr e e0 )
.

Definition eval_partial_solve_wit_1 :=
forall (e0: expr) (l: (@list Z)) (e: Z) (var_value: Z)  (PreH1 : (safe_eval e0 l )),
  (store_expr e e0 )
  **  (IntArray.full var_value 100 l )
|--
  “ (safe_eval e0 l ) ”
  &&  (store_expr e e0 )
  **  (IntArray.full var_value 100 l )
.

Definition eval_partial_solve_wit_2 :=
forall (e0: expr) (l: (@list Z)) (e: Z) (var_value: Z) (e_t: Z)  (PreH1 : (safe_eval e0 l )) (PreH2 : (0 = e_t)),
  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> e_t)
  **  (store_expr_aux e e_t e0 )
  **  (IntArray.full var_value 100 l )
|--
  “ (0 = 0) ”
  &&  “ (safe_eval e0 l ) ”
  &&  “ (0 = e_t) ”
  &&  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 0)
  **  (store_expr_aux e 0 e0 )
  **  (IntArray.full var_value 100 l )
.

Definition eval_partial_solve_wit_3 :=
forall (e0: expr) (l: (@list Z)) (e: Z) (var_value: Z) (e_t: Z)  (PreH1 : (safe_eval e0 l )) (PreH2 : (0 <> e_t)) (PreH3 : (1 = e_t)),
  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> e_t)
  **  (store_expr_aux e e_t e0 )
  **  (IntArray.full var_value 100 l )
|--
  “ (1 = 1) ”
  &&  “ (safe_eval e0 l ) ”
  &&  “ (safe_eval e0 l ) ”
  &&  “ (0 <> e_t) ”
  &&  “ (1 = e_t) ”
  &&  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 1)
  **  (store_expr_aux e 1 e0 )
  **  (IntArray.full var_value 100 l )
.

Definition eval_partial_solve_wit_4 :=
forall (e0: expr) (l: (@list Z)) (e: Z) (var_value: Z) (e_t: Z) (n: Z)  (PreH1 : (0 <= n)) (PreH2 : (n < 100)) (PreH3 : (1 = 1)) (PreH4 : (e0 = (EVar (n)))) (PreH5 : (safe_eval e0 l )) (PreH6 : (0 <> e_t)) (PreH7 : (1 = e_t)),
  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 1)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> n)
  **  (IntArray.full var_value 100 l )
|--
  “ (0 <= n) ”
  &&  “ (n < 100) ”
  &&  “ (e0 = (EVar (n))) ”
  &&  “ (safe_eval e0 l ) ”
  &&  “ (0 <> e_t) ”
  &&  “ (1 = e_t) ”
  &&  (((var_value + (n * sizeof(INT)))) # Int  |-> (Znth n l 0))
  **  (IntArray.missing_i var_value n 0 100 l )
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 1)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> n)
.

Definition eval_partial_solve_wit_5 :=
forall (e0: expr) (l: (@list Z)) (e: Z) (var_value: Z) (e_t: Z)  (PreH1 : (safe_eval e0 l )) (PreH2 : (0 <> e_t)) (PreH3 : (1 <> e_t)) (PreH4 : (2 = e_t)),
  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> e_t)
  **  (store_expr_aux e e_t e0 )
  **  (IntArray.full var_value 100 l )
|--
  “ (2 = 2) ”
  &&  “ (safe_eval e0 l ) ”
  &&  “ (0 <> e_t) ”
  &&  “ (1 <> e_t) ”
  &&  “ (2 = e_t) ”
  &&  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  (store_expr_aux e 2 e0 )
  **  (IntArray.full var_value 100 l )
.

Definition eval_partial_solve_wit_6_pure :=
(
forall (e0: expr) (l: (@list Z)) (e: Z) (var_value: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z)  (PreH1 : (v = 11)) (PreH2 : (2 = 2)) (PreH3 : (e0 = (EBinop (op) (e1) (e2)))) (PreH4 : (v = (BinOpID (op)))) (PreH5 : (safe_eval e0 l )) (PreH6 : (0 <> e_t)) (PreH7 : (1 <> e_t)) (PreH8 : (2 = e_t)),
  ((( &( "e" ) )) # Ptr  |-> e)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  (store_expr v_2 e1 )
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
  **  (store_expr v_3 e2 )
  **  ((( &( "var_value" ) )) # Ptr  |-> var_value)
  **  (IntArray.full var_value 100 l )
|--
  “ (safe_eval e1 l ) ”
) \/
(
forall (e0: expr) (l: (@list Z)) (e: Z) (var_value: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z)  (PreH1 : (v <= INT_MAX)) (PreH2 : (2 <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (2 >= INT_MIN)) (PreH5 : (v = 11)) (PreH6 : (e0 = (EBinop (op) (e1) (e2)))) (PreH7 : (v = (BinOpID (op)))) (PreH8 : (safe_eval e0 l )) (PreH9 : (0 <> e_t)) (PreH10 : (1 <> e_t)) (PreH11 : (2 = e_t)),
  ((( &( "e" ) )) # Ptr  |-> e)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  (store_expr v_2 e1 )
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
  **  (store_expr v_3 e2 )
  **  ((( &( "var_value" ) )) # Ptr  |-> var_value)
  **  (IntArray.full var_value 100 l )
|--
  “ (safe_eval e1 l ) ”
).

Definition eval_partial_solve_wit_6_pure_split_goal_1 :=
forall (e0: expr) (l: (@list Z)) (e: Z) (var_value: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z)  (PreH1 : (v <= INT_MAX)) (PreH2 : (2 <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (2 >= INT_MIN)) (PreH5 : (v = 11)) (PreH6 : (e0 = (EBinop (op) (e1) (e2)))) (PreH7 : (v = (BinOpID (op)))) (PreH8 : (safe_eval e0 l )) (PreH9 : (0 <> e_t)) (PreH10 : (1 <> e_t)) (PreH11 : (2 = e_t)),
  ((( &( "e" ) )) # Ptr  |-> e)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  (store_expr v_2 e1 )
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
  **  (store_expr v_3 e2 )
  **  ((( &( "var_value" ) )) # Ptr  |-> var_value)
  **  (IntArray.full var_value 100 l )
|--
  “ (safe_eval e1 l ) ”
.

Definition eval_partial_solve_wit_6_aux :=
forall (e0: expr) (l: (@list Z)) (e: Z) (var_value: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z)  (PreH1 : (v = 11)) (PreH2 : (2 = 2)) (PreH3 : (e0 = (EBinop (op) (e1) (e2)))) (PreH4 : (v = (BinOpID (op)))) (PreH5 : (safe_eval e0 l )) (PreH6 : (0 <> e_t)) (PreH7 : (1 <> e_t)) (PreH8 : (2 = e_t)),
  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  (store_expr v_2 e1 )
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
  **  (store_expr v_3 e2 )
  **  (IntArray.full var_value 100 l )
|--
  “ (safe_eval e1 l ) ”
  &&  “ (v = 11) ”
  &&  “ (e0 = (EBinop (op) (e1) (e2))) ”
  &&  “ (v = (BinOpID (op))) ”
  &&  “ (safe_eval e0 l ) ”
  &&  “ (0 <> e_t) ”
  &&  “ (1 <> e_t) ”
  &&  “ (2 = e_t) ”
  &&  (store_expr v_2 e1 )
  **  (IntArray.full var_value 100 l )
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
  **  (store_expr v_3 e2 )
.

Definition eval_partial_solve_wit_6 := eval_partial_solve_wit_6_pure -> eval_partial_solve_wit_6_aux.

Definition eval_partial_solve_wit_7_pure :=
(
forall (e0: expr) (l: (@list Z)) (e: Z) (var_value: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z)  (PreH1 : (retval = (expr_eval (e1) (l)))) (PreH2 : (v = 11)) (PreH3 : (e0 = (EBinop (op) (e1) (e2)))) (PreH4 : (v = (BinOpID (op)))) (PreH5 : (safe_eval e0 l )) (PreH6 : (0 <> e_t)) (PreH7 : (1 <> e_t)) (PreH8 : (2 = e_t)) (PreH9 : (retval <> 0)),
  (store_expr v_2 e1 )
  **  (IntArray.full var_value 100 l )
  **  ((( &( "e" ) )) # Ptr  |-> e)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
  **  (store_expr v_3 e2 )
  **  ((( &( "var_value" ) )) # Ptr  |-> var_value)
|--
  “ (safe_eval e2 l ) ”
) \/
(
forall (e0: expr) (l: (@list Z)) (e: Z) (var_value: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z)  (PreH1 : (v <= INT_MAX)) (PreH2 : (2 <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (2 >= INT_MIN)) (PreH5 : (retval = (expr_eval (e1) (l)))) (PreH6 : (v = 11)) (PreH7 : (e0 = (EBinop (op) (e1) (e2)))) (PreH8 : (v = (BinOpID (op)))) (PreH9 : (safe_eval e0 l )) (PreH10 : (0 <> e_t)) (PreH11 : (1 <> e_t)) (PreH12 : (2 = e_t)) (PreH13 : (retval <> 0)),
  (store_expr v_2 e1 )
  **  (IntArray.full var_value 100 l )
  **  ((( &( "e" ) )) # Ptr  |-> e)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
  **  (store_expr v_3 e2 )
  **  ((( &( "var_value" ) )) # Ptr  |-> var_value)
|--
  “ (safe_eval e2 l ) ”
).

Definition eval_partial_solve_wit_7_pure_split_goal_1 :=
forall (e0: expr) (l: (@list Z)) (e: Z) (var_value: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z)  (PreH1 : (v <= INT_MAX)) (PreH2 : (2 <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (2 >= INT_MIN)) (PreH5 : (retval = (expr_eval (e1) (l)))) (PreH6 : (v = 11)) (PreH7 : (e0 = (EBinop (op) (e1) (e2)))) (PreH8 : (v = (BinOpID (op)))) (PreH9 : (safe_eval e0 l )) (PreH10 : (0 <> e_t)) (PreH11 : (1 <> e_t)) (PreH12 : (2 = e_t)) (PreH13 : (retval <> 0)),
  (store_expr v_2 e1 )
  **  (IntArray.full var_value 100 l )
  **  ((( &( "e" ) )) # Ptr  |-> e)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
  **  (store_expr v_3 e2 )
  **  ((( &( "var_value" ) )) # Ptr  |-> var_value)
|--
  “ (safe_eval e2 l ) ”
.

Definition eval_partial_solve_wit_7_aux :=
forall (e0: expr) (l: (@list Z)) (e: Z) (var_value: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z)  (PreH1 : (retval = (expr_eval (e1) (l)))) (PreH2 : (v = 11)) (PreH3 : (e0 = (EBinop (op) (e1) (e2)))) (PreH4 : (v = (BinOpID (op)))) (PreH5 : (safe_eval e0 l )) (PreH6 : (0 <> e_t)) (PreH7 : (1 <> e_t)) (PreH8 : (2 = e_t)) (PreH9 : (retval <> 0)),
  (store_expr v_2 e1 )
  **  (IntArray.full var_value 100 l )
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
  **  (store_expr v_3 e2 )
|--
  “ (safe_eval e2 l ) ”
  &&  “ (retval = (expr_eval (e1) (l))) ”
  &&  “ (v = 11) ”
  &&  “ (e0 = (EBinop (op) (e1) (e2))) ”
  &&  “ (v = (BinOpID (op))) ”
  &&  “ (safe_eval e0 l ) ”
  &&  “ (0 <> e_t) ”
  &&  “ (1 <> e_t) ”
  &&  “ (2 = e_t) ”
  &&  “ (retval <> 0) ”
  &&  (store_expr v_3 e2 )
  **  (IntArray.full var_value 100 l )
  **  (store_expr v_2 e1 )
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
.

Definition eval_partial_solve_wit_7 := eval_partial_solve_wit_7_pure -> eval_partial_solve_wit_7_aux.

Definition eval_partial_solve_wit_8_pure :=
(
forall (e0: expr) (l: (@list Z)) (e: Z) (var_value: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z)  (PreH1 : (v = 12)) (PreH2 : (v <> 11)) (PreH3 : (2 = 2)) (PreH4 : (e0 = (EBinop (op) (e1) (e2)))) (PreH5 : (v = (BinOpID (op)))) (PreH6 : (safe_eval e0 l )) (PreH7 : (0 <> e_t)) (PreH8 : (1 <> e_t)) (PreH9 : (2 = e_t)),
  ((( &( "e" ) )) # Ptr  |-> e)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  (store_expr v_2 e1 )
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
  **  (store_expr v_3 e2 )
  **  ((( &( "var_value" ) )) # Ptr  |-> var_value)
  **  (IntArray.full var_value 100 l )
|--
  “ (safe_eval e1 l ) ”
) \/
(
forall (e0: expr) (l: (@list Z)) (e: Z) (var_value: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z)  (PreH1 : (v <= INT_MAX)) (PreH2 : (2 <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (2 >= INT_MIN)) (PreH5 : (v = 12)) (PreH6 : (v <> 11)) (PreH7 : (e0 = (EBinop (op) (e1) (e2)))) (PreH8 : (v = (BinOpID (op)))) (PreH9 : (safe_eval e0 l )) (PreH10 : (0 <> e_t)) (PreH11 : (1 <> e_t)) (PreH12 : (2 = e_t)),
  ((( &( "e" ) )) # Ptr  |-> e)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  (store_expr v_2 e1 )
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
  **  (store_expr v_3 e2 )
  **  ((( &( "var_value" ) )) # Ptr  |-> var_value)
  **  (IntArray.full var_value 100 l )
|--
  “ (safe_eval e1 l ) ”
).

Definition eval_partial_solve_wit_8_pure_split_goal_1 :=
forall (e0: expr) (l: (@list Z)) (e: Z) (var_value: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z)  (PreH1 : (v <= INT_MAX)) (PreH2 : (2 <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (2 >= INT_MIN)) (PreH5 : (v = 12)) (PreH6 : (v <> 11)) (PreH7 : (e0 = (EBinop (op) (e1) (e2)))) (PreH8 : (v = (BinOpID (op)))) (PreH9 : (safe_eval e0 l )) (PreH10 : (0 <> e_t)) (PreH11 : (1 <> e_t)) (PreH12 : (2 = e_t)),
  ((( &( "e" ) )) # Ptr  |-> e)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  (store_expr v_2 e1 )
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
  **  (store_expr v_3 e2 )
  **  ((( &( "var_value" ) )) # Ptr  |-> var_value)
  **  (IntArray.full var_value 100 l )
|--
  “ (safe_eval e1 l ) ”
.

Definition eval_partial_solve_wit_8_aux :=
forall (e0: expr) (l: (@list Z)) (e: Z) (var_value: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z)  (PreH1 : (v = 12)) (PreH2 : (v <> 11)) (PreH3 : (2 = 2)) (PreH4 : (e0 = (EBinop (op) (e1) (e2)))) (PreH5 : (v = (BinOpID (op)))) (PreH6 : (safe_eval e0 l )) (PreH7 : (0 <> e_t)) (PreH8 : (1 <> e_t)) (PreH9 : (2 = e_t)),
  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  (store_expr v_2 e1 )
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
  **  (store_expr v_3 e2 )
  **  (IntArray.full var_value 100 l )
|--
  “ (safe_eval e1 l ) ”
  &&  “ (v = 12) ”
  &&  “ (v <> 11) ”
  &&  “ (e0 = (EBinop (op) (e1) (e2))) ”
  &&  “ (v = (BinOpID (op))) ”
  &&  “ (safe_eval e0 l ) ”
  &&  “ (0 <> e_t) ”
  &&  “ (1 <> e_t) ”
  &&  “ (2 = e_t) ”
  &&  (store_expr v_2 e1 )
  **  (IntArray.full var_value 100 l )
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
  **  (store_expr v_3 e2 )
.

Definition eval_partial_solve_wit_8 := eval_partial_solve_wit_8_pure -> eval_partial_solve_wit_8_aux.

Definition eval_partial_solve_wit_9_pure :=
(
forall (e0: expr) (l: (@list Z)) (e: Z) (var_value: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z)  (PreH1 : (retval = (expr_eval (e1) (l)))) (PreH2 : (v = 12)) (PreH3 : (v <> 11)) (PreH4 : (e0 = (EBinop (op) (e1) (e2)))) (PreH5 : (v = (BinOpID (op)))) (PreH6 : (safe_eval e0 l )) (PreH7 : (0 <> e_t)) (PreH8 : (1 <> e_t)) (PreH9 : (2 = e_t)) (PreH10 : (retval = 0)),
  (store_expr v_2 e1 )
  **  (IntArray.full var_value 100 l )
  **  ((( &( "e" ) )) # Ptr  |-> e)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
  **  (store_expr v_3 e2 )
  **  ((( &( "var_value" ) )) # Ptr  |-> var_value)
|--
  “ (safe_eval e2 l ) ”
) \/
(
forall (e0: expr) (l: (@list Z)) (e: Z) (var_value: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z)  (PreH1 : (v <= INT_MAX)) (PreH2 : (2 <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (2 >= INT_MIN)) (PreH5 : (retval = (expr_eval (e1) (l)))) (PreH6 : (v = 12)) (PreH7 : (v <> 11)) (PreH8 : (e0 = (EBinop (op) (e1) (e2)))) (PreH9 : (v = (BinOpID (op)))) (PreH10 : (safe_eval e0 l )) (PreH11 : (0 <> e_t)) (PreH12 : (1 <> e_t)) (PreH13 : (2 = e_t)) (PreH14 : (retval = 0)),
  (store_expr v_2 e1 )
  **  (IntArray.full var_value 100 l )
  **  ((( &( "e" ) )) # Ptr  |-> e)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
  **  (store_expr v_3 e2 )
  **  ((( &( "var_value" ) )) # Ptr  |-> var_value)
|--
  “ (safe_eval e2 l ) ”
).

Definition eval_partial_solve_wit_9_pure_split_goal_1 :=
forall (e0: expr) (l: (@list Z)) (e: Z) (var_value: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z)  (PreH1 : (v <= INT_MAX)) (PreH2 : (2 <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (2 >= INT_MIN)) (PreH5 : (retval = (expr_eval (e1) (l)))) (PreH6 : (v = 12)) (PreH7 : (v <> 11)) (PreH8 : (e0 = (EBinop (op) (e1) (e2)))) (PreH9 : (v = (BinOpID (op)))) (PreH10 : (safe_eval e0 l )) (PreH11 : (0 <> e_t)) (PreH12 : (1 <> e_t)) (PreH13 : (2 = e_t)) (PreH14 : (retval = 0)),
  (store_expr v_2 e1 )
  **  (IntArray.full var_value 100 l )
  **  ((( &( "e" ) )) # Ptr  |-> e)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
  **  (store_expr v_3 e2 )
  **  ((( &( "var_value" ) )) # Ptr  |-> var_value)
|--
  “ (safe_eval e2 l ) ”
.

Definition eval_partial_solve_wit_9_aux :=
forall (e0: expr) (l: (@list Z)) (e: Z) (var_value: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z)  (PreH1 : (retval = (expr_eval (e1) (l)))) (PreH2 : (v = 12)) (PreH3 : (v <> 11)) (PreH4 : (e0 = (EBinop (op) (e1) (e2)))) (PreH5 : (v = (BinOpID (op)))) (PreH6 : (safe_eval e0 l )) (PreH7 : (0 <> e_t)) (PreH8 : (1 <> e_t)) (PreH9 : (2 = e_t)) (PreH10 : (retval = 0)),
  (store_expr v_2 e1 )
  **  (IntArray.full var_value 100 l )
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
  **  (store_expr v_3 e2 )
|--
  “ (safe_eval e2 l ) ”
  &&  “ (retval = (expr_eval (e1) (l))) ”
  &&  “ (v = 12) ”
  &&  “ (v <> 11) ”
  &&  “ (e0 = (EBinop (op) (e1) (e2))) ”
  &&  “ (v = (BinOpID (op))) ”
  &&  “ (safe_eval e0 l ) ”
  &&  “ (0 <> e_t) ”
  &&  “ (1 <> e_t) ”
  &&  “ (2 = e_t) ”
  &&  “ (retval = 0) ”
  &&  (store_expr v_3 e2 )
  **  (IntArray.full var_value 100 l )
  **  (store_expr v_2 e1 )
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
.

Definition eval_partial_solve_wit_9 := eval_partial_solve_wit_9_pure -> eval_partial_solve_wit_9_aux.

Definition eval_partial_solve_wit_10_pure :=
(
forall (e0: expr) (l: (@list Z)) (e: Z) (var_value: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z)  (PreH1 : (v <> 12)) (PreH2 : (v <> 11)) (PreH3 : (2 = 2)) (PreH4 : (e0 = (EBinop (op) (e1) (e2)))) (PreH5 : (v = (BinOpID (op)))) (PreH6 : (safe_eval e0 l )) (PreH7 : (0 <> e_t)) (PreH8 : (1 <> e_t)) (PreH9 : (2 = e_t)),
  ((( &( "left_val" ) )) # Int  |->_)
  **  ((( &( "e" ) )) # Ptr  |-> e)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  (store_expr v_2 e1 )
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
  **  (store_expr v_3 e2 )
  **  ((( &( "var_value" ) )) # Ptr  |-> var_value)
  **  (IntArray.full var_value 100 l )
|--
  “ (safe_eval e1 l ) ”
) \/
(
forall (e0: expr) (l: (@list Z)) (e: Z) (var_value: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z)  (PreH1 : (v <= INT_MAX)) (PreH2 : (2 <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (2 >= INT_MIN)) (PreH5 : (v <> 12)) (PreH6 : (v <> 11)) (PreH7 : (e0 = (EBinop (op) (e1) (e2)))) (PreH8 : (v = (BinOpID (op)))) (PreH9 : (safe_eval e0 l )) (PreH10 : (0 <> e_t)) (PreH11 : (1 <> e_t)) (PreH12 : (2 = e_t)),
  ((( &( "left_val" ) )) # Int  |->_)
  **  ((( &( "e" ) )) # Ptr  |-> e)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  (store_expr v_2 e1 )
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
  **  (store_expr v_3 e2 )
  **  ((( &( "var_value" ) )) # Ptr  |-> var_value)
  **  (IntArray.full var_value 100 l )
|--
  “ (safe_eval e1 l ) ”
).

Definition eval_partial_solve_wit_10_pure_split_goal_1 :=
forall (e0: expr) (l: (@list Z)) (e: Z) (var_value: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z)  (PreH1 : (v <= INT_MAX)) (PreH2 : (2 <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (2 >= INT_MIN)) (PreH5 : (v <> 12)) (PreH6 : (v <> 11)) (PreH7 : (e0 = (EBinop (op) (e1) (e2)))) (PreH8 : (v = (BinOpID (op)))) (PreH9 : (safe_eval e0 l )) (PreH10 : (0 <> e_t)) (PreH11 : (1 <> e_t)) (PreH12 : (2 = e_t)),
  ((( &( "left_val" ) )) # Int  |->_)
  **  ((( &( "e" ) )) # Ptr  |-> e)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  (store_expr v_2 e1 )
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
  **  (store_expr v_3 e2 )
  **  ((( &( "var_value" ) )) # Ptr  |-> var_value)
  **  (IntArray.full var_value 100 l )
|--
  “ (safe_eval e1 l ) ”
.

Definition eval_partial_solve_wit_10_aux :=
forall (e0: expr) (l: (@list Z)) (e: Z) (var_value: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z)  (PreH1 : (v <> 12)) (PreH2 : (v <> 11)) (PreH3 : (2 = 2)) (PreH4 : (e0 = (EBinop (op) (e1) (e2)))) (PreH5 : (v = (BinOpID (op)))) (PreH6 : (safe_eval e0 l )) (PreH7 : (0 <> e_t)) (PreH8 : (1 <> e_t)) (PreH9 : (2 = e_t)),
  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  (store_expr v_2 e1 )
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
  **  (store_expr v_3 e2 )
  **  (IntArray.full var_value 100 l )
|--
  “ (safe_eval e1 l ) ”
  &&  “ (v <> 12) ”
  &&  “ (v <> 11) ”
  &&  “ (e0 = (EBinop (op) (e1) (e2))) ”
  &&  “ (v = (BinOpID (op))) ”
  &&  “ (safe_eval e0 l ) ”
  &&  “ (0 <> e_t) ”
  &&  “ (1 <> e_t) ”
  &&  “ (2 = e_t) ”
  &&  (store_expr v_2 e1 )
  **  (IntArray.full var_value 100 l )
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
  **  (store_expr v_3 e2 )
.

Definition eval_partial_solve_wit_10 := eval_partial_solve_wit_10_pure -> eval_partial_solve_wit_10_aux.

Definition eval_partial_solve_wit_11_pure :=
(
forall (e0: expr) (l: (@list Z)) (e: Z) (var_value: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z)  (PreH1 : (retval = (expr_eval (e1) (l)))) (PreH2 : (v <> 12)) (PreH3 : (v <> 11)) (PreH4 : (e0 = (EBinop (op) (e1) (e2)))) (PreH5 : (v = (BinOpID (op)))) (PreH6 : (safe_eval e0 l )) (PreH7 : (0 <> e_t)) (PreH8 : (1 <> e_t)) (PreH9 : (2 = e_t)),
  ((( &( "right_val" ) )) # Int  |->_)
  **  (store_expr v_2 e1 )
  **  (IntArray.full var_value 100 l )
  **  ((( &( "left_val" ) )) # Int  |-> retval)
  **  ((( &( "e" ) )) # Ptr  |-> e)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
  **  (store_expr v_3 e2 )
  **  ((( &( "var_value" ) )) # Ptr  |-> var_value)
|--
  “ (safe_eval e2 l ) ”
) \/
(
forall (e0: expr) (l: (@list Z)) (e: Z) (var_value: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z)  (PreH1 : (v <= INT_MAX)) (PreH2 : (2 <= INT_MAX)) (PreH3 : (retval <= INT_MAX)) (PreH4 : (v >= INT_MIN)) (PreH5 : (2 >= INT_MIN)) (PreH6 : (retval >= INT_MIN)) (PreH7 : (retval = (expr_eval (e1) (l)))) (PreH8 : (v <> 12)) (PreH9 : (v <> 11)) (PreH10 : (e0 = (EBinop (op) (e1) (e2)))) (PreH11 : (v = (BinOpID (op)))) (PreH12 : (safe_eval e0 l )) (PreH13 : (0 <> e_t)) (PreH14 : (1 <> e_t)) (PreH15 : (2 = e_t)),
  ((( &( "right_val" ) )) # Int  |->_)
  **  (store_expr v_2 e1 )
  **  (IntArray.full var_value 100 l )
  **  ((( &( "left_val" ) )) # Int  |-> retval)
  **  ((( &( "e" ) )) # Ptr  |-> e)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
  **  (store_expr v_3 e2 )
  **  ((( &( "var_value" ) )) # Ptr  |-> var_value)
|--
  “ (safe_eval e2 l ) ”
).

Definition eval_partial_solve_wit_11_pure_split_goal_1 :=
forall (e0: expr) (l: (@list Z)) (e: Z) (var_value: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z)  (PreH1 : (v <= INT_MAX)) (PreH2 : (2 <= INT_MAX)) (PreH3 : (retval <= INT_MAX)) (PreH4 : (v >= INT_MIN)) (PreH5 : (2 >= INT_MIN)) (PreH6 : (retval >= INT_MIN)) (PreH7 : (retval = (expr_eval (e1) (l)))) (PreH8 : (v <> 12)) (PreH9 : (v <> 11)) (PreH10 : (e0 = (EBinop (op) (e1) (e2)))) (PreH11 : (v = (BinOpID (op)))) (PreH12 : (safe_eval e0 l )) (PreH13 : (0 <> e_t)) (PreH14 : (1 <> e_t)) (PreH15 : (2 = e_t)),
  ((( &( "right_val" ) )) # Int  |->_)
  **  (store_expr v_2 e1 )
  **  (IntArray.full var_value 100 l )
  **  ((( &( "left_val" ) )) # Int  |-> retval)
  **  ((( &( "e" ) )) # Ptr  |-> e)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
  **  (store_expr v_3 e2 )
  **  ((( &( "var_value" ) )) # Ptr  |-> var_value)
|--
  “ (safe_eval e2 l ) ”
.

Definition eval_partial_solve_wit_11_aux :=
forall (e0: expr) (l: (@list Z)) (e: Z) (var_value: Z) (e_t: Z) (e1: expr) (e2: expr) (op: binop) (v: Z) (v_2: Z) (v_3: Z) (retval: Z)  (PreH1 : (retval = (expr_eval (e1) (l)))) (PreH2 : (v <> 12)) (PreH3 : (v <> 11)) (PreH4 : (e0 = (EBinop (op) (e1) (e2)))) (PreH5 : (v = (BinOpID (op)))) (PreH6 : (safe_eval e0 l )) (PreH7 : (0 <> e_t)) (PreH8 : (1 <> e_t)) (PreH9 : (2 = e_t)),
  (store_expr v_2 e1 )
  **  (IntArray.full var_value 100 l )
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
  **  (store_expr v_3 e2 )
|--
  “ (safe_eval e2 l ) ”
  &&  “ (retval = (expr_eval (e1) (l))) ”
  &&  “ (v <> 12) ”
  &&  “ (v <> 11) ”
  &&  “ (e0 = (EBinop (op) (e1) (e2))) ”
  &&  “ (v = (BinOpID (op))) ”
  &&  “ (safe_eval e0 l ) ”
  &&  “ (0 <> e_t) ”
  &&  “ (1 <> e_t) ”
  &&  “ (2 = e_t) ”
  &&  (store_expr v_3 e2 )
  **  (IntArray.full var_value 100 l )
  **  (store_expr v_2 e1 )
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
.

Definition eval_partial_solve_wit_11 := eval_partial_solve_wit_11_pure -> eval_partial_solve_wit_11_aux.

Definition eval_partial_solve_wit_12 :=
forall (e0: expr) (l: (@list Z)) (e: Z) (var_value: Z) (e_t: Z)  (PreH1 : (safe_eval e0 l )) (PreH2 : (0 <> e_t)) (PreH3 : (1 <> e_t)) (PreH4 : (2 <> e_t)) (PreH5 : (3 = e_t)),
  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> e_t)
  **  (store_expr_aux e e_t e0 )
  **  (IntArray.full var_value 100 l )
|--
  “ (3 = 3) ”
  &&  “ (safe_eval e0 l ) ”
  &&  “ (0 <> e_t) ”
  &&  “ (1 <> e_t) ”
  &&  “ (2 <> e_t) ”
  &&  “ (3 = e_t) ”
  &&  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 3)
  **  (store_expr_aux e 3 e0 )
  **  (IntArray.full var_value 100 l )
.

Definition eval_partial_solve_wit_13_pure :=
(
forall (e0: expr) (l: (@list Z)) (e: Z) (var_value: Z) (e_t: Z) (op: unop) (e1: expr) (v: Z) (v_2: Z)  (PreH1 : (v = 1)) (PreH2 : (3 = 3)) (PreH3 : (e0 = (EUnop (op) (e1)))) (PreH4 : (v = (UnOpID (op)))) (PreH5 : (safe_eval e0 l )) (PreH6 : (0 <> e_t)) (PreH7 : (1 <> e_t)) (PreH8 : (2 <> e_t)) (PreH9 : (3 = e_t)),
  ((( &( "e" ) )) # Ptr  |-> e)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 3)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "UNOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "UNOP" .ₛ "arg")) # Ptr  |-> v_2)
  **  (store_expr v_2 e1 )
  **  ((( &( "var_value" ) )) # Ptr  |-> var_value)
  **  (IntArray.full var_value 100 l )
|--
  “ (safe_eval e1 l ) ”
) \/
(
forall (e0: expr) (l: (@list Z)) (e: Z) (var_value: Z) (e_t: Z) (op: unop) (e1: expr) (v: Z) (v_2: Z)  (PreH1 : (v <= INT_MAX)) (PreH2 : (3 <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (3 >= INT_MIN)) (PreH5 : (v = 1)) (PreH6 : (e0 = (EUnop (op) (e1)))) (PreH7 : (v = (UnOpID (op)))) (PreH8 : (safe_eval e0 l )) (PreH9 : (0 <> e_t)) (PreH10 : (1 <> e_t)) (PreH11 : (2 <> e_t)) (PreH12 : (3 = e_t)),
  ((( &( "e" ) )) # Ptr  |-> e)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 3)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "UNOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "UNOP" .ₛ "arg")) # Ptr  |-> v_2)
  **  (store_expr v_2 e1 )
  **  ((( &( "var_value" ) )) # Ptr  |-> var_value)
  **  (IntArray.full var_value 100 l )
|--
  “ (safe_eval e1 l ) ”
).

Definition eval_partial_solve_wit_13_pure_split_goal_1 :=
forall (e0: expr) (l: (@list Z)) (e: Z) (var_value: Z) (e_t: Z) (op: unop) (e1: expr) (v: Z) (v_2: Z)  (PreH1 : (v <= INT_MAX)) (PreH2 : (3 <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (3 >= INT_MIN)) (PreH5 : (v = 1)) (PreH6 : (e0 = (EUnop (op) (e1)))) (PreH7 : (v = (UnOpID (op)))) (PreH8 : (safe_eval e0 l )) (PreH9 : (0 <> e_t)) (PreH10 : (1 <> e_t)) (PreH11 : (2 <> e_t)) (PreH12 : (3 = e_t)),
  ((( &( "e" ) )) # Ptr  |-> e)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 3)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "UNOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "UNOP" .ₛ "arg")) # Ptr  |-> v_2)
  **  (store_expr v_2 e1 )
  **  ((( &( "var_value" ) )) # Ptr  |-> var_value)
  **  (IntArray.full var_value 100 l )
|--
  “ (safe_eval e1 l ) ”
.

Definition eval_partial_solve_wit_13_aux :=
forall (e0: expr) (l: (@list Z)) (e: Z) (var_value: Z) (e_t: Z) (op: unop) (e1: expr) (v: Z) (v_2: Z)  (PreH1 : (v = 1)) (PreH2 : (3 = 3)) (PreH3 : (e0 = (EUnop (op) (e1)))) (PreH4 : (v = (UnOpID (op)))) (PreH5 : (safe_eval e0 l )) (PreH6 : (0 <> e_t)) (PreH7 : (1 <> e_t)) (PreH8 : (2 <> e_t)) (PreH9 : (3 = e_t)),
  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 3)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "UNOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "UNOP" .ₛ "arg")) # Ptr  |-> v_2)
  **  (store_expr v_2 e1 )
  **  (IntArray.full var_value 100 l )
|--
  “ (safe_eval e1 l ) ”
  &&  “ (v = 1) ”
  &&  “ (e0 = (EUnop (op) (e1))) ”
  &&  “ (v = (UnOpID (op))) ”
  &&  “ (safe_eval e0 l ) ”
  &&  “ (0 <> e_t) ”
  &&  “ (1 <> e_t) ”
  &&  “ (2 <> e_t) ”
  &&  “ (3 = e_t) ”
  &&  (store_expr v_2 e1 )
  **  (IntArray.full var_value 100 l )
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 3)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "UNOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "UNOP" .ₛ "arg")) # Ptr  |-> v_2)
.

Definition eval_partial_solve_wit_13 := eval_partial_solve_wit_13_pure -> eval_partial_solve_wit_13_aux.

Definition eval_partial_solve_wit_14_pure :=
(
forall (e0: expr) (l: (@list Z)) (e: Z) (var_value: Z) (e_t: Z) (op: unop) (e1: expr) (v: Z) (v_2: Z)  (PreH1 : (v <> 1)) (PreH2 : (3 = 3)) (PreH3 : (e0 = (EUnop (op) (e1)))) (PreH4 : (v = (UnOpID (op)))) (PreH5 : (safe_eval e0 l )) (PreH6 : (0 <> e_t)) (PreH7 : (1 <> e_t)) (PreH8 : (2 <> e_t)) (PreH9 : (3 = e_t)),
  ((( &( "e" ) )) # Ptr  |-> e)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 3)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "UNOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "UNOP" .ₛ "arg")) # Ptr  |-> v_2)
  **  (store_expr v_2 e1 )
  **  ((( &( "var_value" ) )) # Ptr  |-> var_value)
  **  (IntArray.full var_value 100 l )
|--
  “ (safe_eval e1 l ) ”
) \/
(
forall (e0: expr) (l: (@list Z)) (e: Z) (var_value: Z) (e_t: Z) (op: unop) (e1: expr) (v: Z) (v_2: Z)  (PreH1 : (v <= INT_MAX)) (PreH2 : (3 <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (3 >= INT_MIN)) (PreH5 : (v <> 1)) (PreH6 : (e0 = (EUnop (op) (e1)))) (PreH7 : (v = (UnOpID (op)))) (PreH8 : (safe_eval e0 l )) (PreH9 : (0 <> e_t)) (PreH10 : (1 <> e_t)) (PreH11 : (2 <> e_t)) (PreH12 : (3 = e_t)),
  ((( &( "e" ) )) # Ptr  |-> e)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 3)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "UNOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "UNOP" .ₛ "arg")) # Ptr  |-> v_2)
  **  (store_expr v_2 e1 )
  **  ((( &( "var_value" ) )) # Ptr  |-> var_value)
  **  (IntArray.full var_value 100 l )
|--
  “ (safe_eval e1 l ) ”
).

Definition eval_partial_solve_wit_14_pure_split_goal_1 :=
forall (e0: expr) (l: (@list Z)) (e: Z) (var_value: Z) (e_t: Z) (op: unop) (e1: expr) (v: Z) (v_2: Z)  (PreH1 : (v <= INT_MAX)) (PreH2 : (3 <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (3 >= INT_MIN)) (PreH5 : (v <> 1)) (PreH6 : (e0 = (EUnop (op) (e1)))) (PreH7 : (v = (UnOpID (op)))) (PreH8 : (safe_eval e0 l )) (PreH9 : (0 <> e_t)) (PreH10 : (1 <> e_t)) (PreH11 : (2 <> e_t)) (PreH12 : (3 = e_t)),
  ((( &( "e" ) )) # Ptr  |-> e)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 3)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "UNOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "UNOP" .ₛ "arg")) # Ptr  |-> v_2)
  **  (store_expr v_2 e1 )
  **  ((( &( "var_value" ) )) # Ptr  |-> var_value)
  **  (IntArray.full var_value 100 l )
|--
  “ (safe_eval e1 l ) ”
.

Definition eval_partial_solve_wit_14_aux :=
forall (e0: expr) (l: (@list Z)) (e: Z) (var_value: Z) (e_t: Z) (op: unop) (e1: expr) (v: Z) (v_2: Z)  (PreH1 : (v <> 1)) (PreH2 : (3 = 3)) (PreH3 : (e0 = (EUnop (op) (e1)))) (PreH4 : (v = (UnOpID (op)))) (PreH5 : (safe_eval e0 l )) (PreH6 : (0 <> e_t)) (PreH7 : (1 <> e_t)) (PreH8 : (2 <> e_t)) (PreH9 : (3 = e_t)),
  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 3)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "UNOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "UNOP" .ₛ "arg")) # Ptr  |-> v_2)
  **  (store_expr v_2 e1 )
  **  (IntArray.full var_value 100 l )
|--
  “ (safe_eval e1 l ) ”
  &&  “ (v <> 1) ”
  &&  “ (e0 = (EUnop (op) (e1))) ”
  &&  “ (v = (UnOpID (op))) ”
  &&  “ (safe_eval e0 l ) ”
  &&  “ (0 <> e_t) ”
  &&  “ (1 <> e_t) ”
  &&  “ (2 <> e_t) ”
  &&  “ (3 = e_t) ”
  &&  (store_expr v_2 e1 )
  **  (IntArray.full var_value 100 l )
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> 3)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "UNOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "UNOP" .ₛ "arg")) # Ptr  |-> v_2)
.

Definition eval_partial_solve_wit_14 := eval_partial_solve_wit_14_pure -> eval_partial_solve_wit_14_aux.

Definition eval_which_implies_wit_1 :=
(
forall (e0: expr) (e: Z) ,
  (store_expr e e0 )
|--
  EX (e_t: Z) ,
  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> e_t)
  **  (store_expr_aux e e_t e0 )
) \/
(
forall (e0: expr) (e: Z) ,
  (store_expr e e0 )
|--
  EX (e_t: Z) ,
  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> e_t)
  **  (store_expr_aux e e_t e0 )
).

Definition eval_which_implies_wit_2 :=
(
forall (e0: expr) (e: Z) (e_t: Z)  (PreH1 : (e_t = 0)),
  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> e_t)
  **  (store_expr_aux e e_t e0 )
|--
  EX (n: Z) ,
  “ (e_t = 0) ”
  &&  “ (e0 = (EConst (n))) ”
  &&  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> e_t)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "CONST" .ₛ "value")) # Int  |-> n)
) \/
(
forall (e0: expr) (e: Z) (e_t: Z)  (PreH1 : (e_t = 0)),
  (store_expr_aux e e_t e0 )
|--
  EX (n: Z) ,
  “ (e_t = 0) ”
  &&  “ (e0 = (EConst (n))) ”
  &&  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "CONST" .ₛ "value")) # Int  |-> n)
).

Definition eval_which_implies_wit_3 :=
(
forall (e0: expr) (l: (@list Z)) (e: Z) (e_t: Z) (var_value: Z)  (PreH1 : (e_t = 1)) (PreH2 : (safe_eval e0 l )),
  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> e_t)
  **  (store_expr_aux e e_t e0 )
  **  (IntArray.full var_value 100 l )
|--
  EX (n: Z) ,
  “ (0 <= n) ”
  &&  “ (n < 100) ”
  &&  “ (e_t = 1) ”
  &&  “ (e0 = (EVar (n))) ”
  &&  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> e_t)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> n)
  **  (IntArray.full var_value 100 l )
) \/
(
forall (e0: expr) (l: (@list Z)) (e: Z) (e_t: Z)  (PreH1 : (e_t = 1)) (PreH2 : (safe_eval e0 l )),
  (store_expr_aux e e_t e0 )
|--
  EX (n: Z) ,
  “ (0 <= n) ”
  &&  “ (n < 100) ”
  &&  “ (e_t = 1) ”
  &&  “ (e0 = (EVar (n))) ”
  &&  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> n)
).

Definition eval_which_implies_wit_4 :=
(
forall (e0: expr) (e: Z) (e_t: Z)  (PreH1 : (e_t = 2)),
  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> e_t)
  **  (store_expr_aux e e_t e0 )
|--
  EX (e1: expr)  (e2: expr)  (op: binop)  (v: Z)  (v_2: Z)  (v_3: Z) ,
  “ (e_t = 2) ”
  &&  “ (e0 = (EBinop (op) (e1) (e2))) ”
  &&  “ (v = (BinOpID (op))) ”
  &&  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> e_t)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v_2)
  **  (store_expr v_2 e1 )
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_3)
  **  (store_expr v_3 e2 )
) \/
(
forall (e0: expr) (e: Z) (e_t: Z)  (PreH1 : (e_t = 2)),
  (store_expr_aux e e_t e0 )
|--
  EX (e1: expr)  (e2: expr)  (op: binop)  (v: Z)  (v_2: Z) ,
  “ (e_t = 2) ”
  &&  “ (e0 = (EBinop (op) (e1) (e2))) ”
  &&  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "op")) # Int  |-> (BinOpID (op)))
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "left")) # Ptr  |-> v)
  **  (store_expr v e1 )
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "BINOP" .ₛ "right")) # Ptr  |-> v_2)
  **  (store_expr v_2 e2 )
).

Definition eval_which_implies_wit_5 :=
(
forall (e0: expr) (e: Z) (e_t: Z)  (PreH1 : (e_t = 3)),
  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> e_t)
  **  (store_expr_aux e e_t e0 )
|--
  EX (op: unop)  (e1: expr)  (v: Z)  (v_2: Z) ,
  “ (e_t = 3) ”
  &&  “ (e0 = (EUnop (op) (e1))) ”
  &&  “ (v = (UnOpID (op))) ”
  &&  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "t")) # Int  |-> e_t)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "UNOP" .ₛ "op")) # Int  |-> v)
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "UNOP" .ₛ "arg")) # Ptr  |-> v_2)
  **  (store_expr v_2 e1 )
) \/
(
forall (e0: expr) (e: Z) (e_t: Z)  (PreH1 : (e_t = 3)),
  (store_expr_aux e e_t e0 )
|--
  EX (op: unop)  (e1: expr)  (v: Z) ,
  “ (e_t = 3) ”
  &&  “ (e0 = (EUnop (op) (e1))) ”
  &&  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "UNOP" .ₛ "op")) # Int  |-> (UnOpID (op)))
  **  ((&(((RE_const (e) (FET_struct "expr"))) ->ₛ "d" .ₛ "UNOP" .ₛ "arg")) # Ptr  |-> v)
  **  (store_expr v e1 )
).

Module Type VC_Correct.

Include eval_Strategy_Correct.

Axiom proof_of_eval_safety_wit_1 : eval_safety_wit_1.
Axiom proof_of_eval_safety_wit_2 : eval_safety_wit_2.
Axiom proof_of_eval_safety_wit_3 : eval_safety_wit_3.
Axiom proof_of_eval_safety_wit_4 : eval_safety_wit_4.
Axiom proof_of_eval_safety_wit_5 : eval_safety_wit_5.
Axiom proof_of_eval_safety_wit_6 : eval_safety_wit_6.
Axiom proof_of_eval_safety_wit_7 : eval_safety_wit_7.
Axiom proof_of_eval_safety_wit_8 : eval_safety_wit_8.
Axiom proof_of_eval_safety_wit_9 : eval_safety_wit_9.
Axiom proof_of_eval_safety_wit_10 : eval_safety_wit_10.
Axiom proof_of_eval_safety_wit_11 : eval_safety_wit_11.
Axiom proof_of_eval_safety_wit_12 : eval_safety_wit_12.
Axiom proof_of_eval_safety_wit_13 : eval_safety_wit_13.
Axiom proof_of_eval_safety_wit_14 : eval_safety_wit_14.
Axiom proof_of_eval_safety_wit_15 : eval_safety_wit_15.
Axiom proof_of_eval_safety_wit_16 : eval_safety_wit_16.
Axiom proof_of_eval_safety_wit_17 : eval_safety_wit_17.
Axiom proof_of_eval_safety_wit_18 : eval_safety_wit_18.
Axiom proof_of_eval_safety_wit_19 : eval_safety_wit_19.
Axiom proof_of_eval_safety_wit_20 : eval_safety_wit_20.
Axiom proof_of_eval_safety_wit_21 : eval_safety_wit_21.
Axiom proof_of_eval_safety_wit_22 : eval_safety_wit_22.
Axiom proof_of_eval_safety_wit_23 : eval_safety_wit_23.
Axiom proof_of_eval_safety_wit_24 : eval_safety_wit_24.
Axiom proof_of_eval_safety_wit_25 : eval_safety_wit_25.
Axiom proof_of_eval_safety_wit_26 : eval_safety_wit_26.
Axiom proof_of_eval_safety_wit_27 : eval_safety_wit_27.
Axiom proof_of_eval_safety_wit_28 : eval_safety_wit_28.
Axiom proof_of_eval_safety_wit_29 : eval_safety_wit_29.
Axiom proof_of_eval_safety_wit_30 : eval_safety_wit_30.
Axiom proof_of_eval_safety_wit_31 : eval_safety_wit_31.
Axiom proof_of_eval_safety_wit_32 : eval_safety_wit_32.
Axiom proof_of_eval_return_wit_1 : eval_return_wit_1.
Axiom proof_of_eval_return_wit_2 : eval_return_wit_2.
Axiom proof_of_eval_return_wit_3 : eval_return_wit_3.
Axiom proof_of_eval_return_wit_4 : eval_return_wit_4.
Axiom proof_of_eval_return_wit_5 : eval_return_wit_5.
Axiom proof_of_eval_return_wit_6 : eval_return_wit_6.
Axiom proof_of_eval_return_wit_7 : eval_return_wit_7.
Axiom proof_of_eval_return_wit_8 : eval_return_wit_8.
Axiom proof_of_eval_return_wit_9 : eval_return_wit_9.
Axiom proof_of_eval_return_wit_10 : eval_return_wit_10.
Axiom proof_of_eval_return_wit_11 : eval_return_wit_11.
Axiom proof_of_eval_return_wit_12 : eval_return_wit_12.
Axiom proof_of_eval_return_wit_13 : eval_return_wit_13.
Axiom proof_of_eval_return_wit_14 : eval_return_wit_14.
Axiom proof_of_eval_return_wit_15 : eval_return_wit_15.
Axiom proof_of_eval_return_wit_16 : eval_return_wit_16.
Axiom proof_of_eval_return_wit_17 : eval_return_wit_17.
Axiom proof_of_eval_return_wit_18 : eval_return_wit_18.
Axiom proof_of_eval_return_wit_19 : eval_return_wit_19.
Axiom proof_of_eval_return_wit_20 : eval_return_wit_20.
Axiom proof_of_eval_return_wit_21 : eval_return_wit_21.
Axiom proof_of_eval_return_wit_22 : eval_return_wit_22.
Axiom proof_of_eval_return_wit_23 : eval_return_wit_23.
Axiom proof_of_eval_return_wit_24 : eval_return_wit_24.
Axiom proof_of_eval_return_wit_25 : eval_return_wit_25.
Axiom proof_of_eval_return_wit_26 : eval_return_wit_26.
Axiom proof_of_eval_return_wit_27 : eval_return_wit_27.
Axiom proof_of_eval_return_wit_28 : eval_return_wit_28.
Axiom proof_of_eval_partial_solve_wit_1 : eval_partial_solve_wit_1.
Axiom proof_of_eval_partial_solve_wit_2 : eval_partial_solve_wit_2.
Axiom proof_of_eval_partial_solve_wit_3 : eval_partial_solve_wit_3.
Axiom proof_of_eval_partial_solve_wit_4 : eval_partial_solve_wit_4.
Axiom proof_of_eval_partial_solve_wit_5 : eval_partial_solve_wit_5.
Axiom proof_of_eval_partial_solve_wit_6_pure : eval_partial_solve_wit_6_pure.
Axiom proof_of_eval_partial_solve_wit_6 : eval_partial_solve_wit_6.
Axiom proof_of_eval_partial_solve_wit_7_pure : eval_partial_solve_wit_7_pure.
Axiom proof_of_eval_partial_solve_wit_7 : eval_partial_solve_wit_7.
Axiom proof_of_eval_partial_solve_wit_8_pure : eval_partial_solve_wit_8_pure.
Axiom proof_of_eval_partial_solve_wit_8 : eval_partial_solve_wit_8.
Axiom proof_of_eval_partial_solve_wit_9_pure : eval_partial_solve_wit_9_pure.
Axiom proof_of_eval_partial_solve_wit_9 : eval_partial_solve_wit_9.
Axiom proof_of_eval_partial_solve_wit_10_pure : eval_partial_solve_wit_10_pure.
Axiom proof_of_eval_partial_solve_wit_10 : eval_partial_solve_wit_10.
Axiom proof_of_eval_partial_solve_wit_11_pure : eval_partial_solve_wit_11_pure.
Axiom proof_of_eval_partial_solve_wit_11 : eval_partial_solve_wit_11.
Axiom proof_of_eval_partial_solve_wit_12 : eval_partial_solve_wit_12.
Axiom proof_of_eval_partial_solve_wit_13_pure : eval_partial_solve_wit_13_pure.
Axiom proof_of_eval_partial_solve_wit_13 : eval_partial_solve_wit_13.
Axiom proof_of_eval_partial_solve_wit_14_pure : eval_partial_solve_wit_14_pure.
Axiom proof_of_eval_partial_solve_wit_14 : eval_partial_solve_wit_14.
Axiom proof_of_eval_which_implies_wit_1 : eval_which_implies_wit_1.
Axiom proof_of_eval_which_implies_wit_2 : eval_which_implies_wit_2.
Axiom proof_of_eval_which_implies_wit_3 : eval_which_implies_wit_3.
Axiom proof_of_eval_which_implies_wit_4 : eval_which_implies_wit_4.
Axiom proof_of_eval_which_implies_wit_5 : eval_which_implies_wit_5.

End VC_Correct.
