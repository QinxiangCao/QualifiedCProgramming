From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P041_1538F_interesting_function_lib.
Local Open Scope sac.

Module Specs.
Module solver.
Definition default : naive_C_Rules.Spec ([i64; i64], i64)%ctype :=
  fun F =>
HoareFun ([i64; i64], i64)%ctype
  (fun '((_ as l), (_ as r)) =>
  (“ (1 <= l) ”
  &&  “ (l < r) ”
  &&  “ (r <= 1000000000) ”
  &&  emp))
  (fun '((_ as l), (_ as r)) retval =>
  (“ (Spec l r retval ) ”
  &&  emp))
  F.
End solver.
Module changed_upto.
Definition default : naive_C_Rules.Spec ([i64], i64)%ctype :=
  fun F =>
HoareFun ([i64], i64)%ctype
  (fun x =>
  (“ (1 <= x) ”
  &&  “ (x <= 1000000000) ”
  &&  emp))
  (fun x retval =>
  (“ (0 <= retval) ”
  &&  “ (retval <= 1111111111) ”
  &&  “ (DecimalPrefixTotal x retval ) ”
  &&  emp))
  F.
End changed_upto.
End Specs.

Module FnPtrSpec.
Module solver.
Definition default : Assertion :=
  func_ptr_spec ( &( "solver" ) ) Specs.solver.default.
End solver.
Module changed_upto.
Definition default : Assertion :=
  func_ptr_spec ( &( "changed_upto" ) ) Specs.changed_upto.default.
End changed_upto.
End FnPtrSpec.

(*----- Function changed_upto -----*)

Definition changed_upto_safety_wit_1 :=
forall (x: Z)  (PreH1 : (1 <= x)) (PreH2 : (x <= 1000000000)),
  ((( &( "total" ) )) # Int64  |->_)
  **  ((( &( "x" ) )) # Int64  |-> x)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition changed_upto_safety_wit_2 :=
forall (x: Z)  (PreH1 : (1 <= x)) (PreH2 : (x <= 1000000000)),
  ((( &( "p" ) )) # Int64  |->_)
  **  ((( &( "total" ) )) # Int64  |-> 0)
  **  ((( &( "x" ) )) # Int64  |-> x)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition changed_upto_safety_wit_3 :=
forall (x: Z) (p: Z) (total: Z)  (PreH1 : (p <= x)) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000)) (PreH4 : (1 <= p)) (PreH5 : (p <= 10000000000)) (PreH6 : (0 <= total)) (PreH7 : (total <= 1111111111)) (PreH8 : (DecimalPlacePrefix x p total )),
  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "p" ) )) # Int64  |-> p)
  **  ((( &( "total" ) )) # Int64  |-> (total + (x ÷ p ) ))
|--
  “ ((p * 10 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (p * 10 )) ”
.

Definition changed_upto_safety_wit_4 :=
forall (x: Z) (p: Z) (total: Z)  (PreH1 : (p <= x)) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000)) (PreH4 : (1 <= p)) (PreH5 : (p <= 10000000000)) (PreH6 : (0 <= total)) (PreH7 : (total <= 1111111111)) (PreH8 : (DecimalPlacePrefix x p total )),
  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "p" ) )) # Int64  |-> p)
  **  ((( &( "total" ) )) # Int64  |-> (total + (x ÷ p ) ))
|--
  “ (10 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 10) ”
.

Definition changed_upto_safety_wit_5 :=
(
forall (x: Z) (p: Z) (total: Z)  (PreH1 : (p <= x)) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000)) (PreH4 : (1 <= p)) (PreH5 : (p <= 10000000000)) (PreH6 : (0 <= total)) (PreH7 : (total <= 1111111111)) (PreH8 : (DecimalPlacePrefix x p total )),
  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "p" ) )) # Int64  |-> p)
  **  ((( &( "total" ) )) # Int64  |-> total)
|--
  “ ((total + (x ÷ p ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (total + (x ÷ p ) )) ”
) \/
(
forall (x: Z) (p: Z) (total: Z)  (PreH1 : (p <= x)) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000)) (PreH4 : (1 <= p)) (PreH5 : (p <= 10000000000)) (PreH6 : (0 <= total)) (PreH7 : (total <= 1111111111)) (PreH8 : (DecimalPlacePrefix x p total )),
  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "p" ) )) # Int64  |-> p)
  **  ((( &( "total" ) )) # Int64  |-> total)
|--
  “ ((total + (x ÷ p ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (total + (x ÷ p ) )) ”
).

Definition changed_upto_safety_wit_5_split_goal_1 :=
forall (x: Z) (p: Z) (total: Z)  (PreH1 : (p <= x)) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000)) (PreH4 : (1 <= p)) (PreH5 : (p <= 10000000000)) (PreH6 : (0 <= total)) (PreH7 : (total <= 1111111111)) (PreH8 : (DecimalPlacePrefix x p total )),
  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "p" ) )) # Int64  |-> p)
  **  ((( &( "total" ) )) # Int64  |-> total)
|--
  “ ((total + (x ÷ p ) ) <= INT64_MAX) ”
.

Definition changed_upto_safety_wit_5_split_goal_2 :=
forall (x: Z) (p: Z) (total: Z)  (PreH1 : (p <= x)) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000)) (PreH4 : (1 <= p)) (PreH5 : (p <= 10000000000)) (PreH6 : (0 <= total)) (PreH7 : (total <= 1111111111)) (PreH8 : (DecimalPlacePrefix x p total )),
  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "p" ) )) # Int64  |-> p)
  **  ((( &( "total" ) )) # Int64  |-> total)
|--
  “ ((INT64_MIN) <= (total + (x ÷ p ) )) ”
.

Definition changed_upto_safety_wit_6 :=
forall (x: Z) (p: Z) (total: Z)  (PreH1 : (p <= x)) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000)) (PreH4 : (1 <= p)) (PreH5 : (p <= 10000000000)) (PreH6 : (0 <= total)) (PreH7 : (total <= 1111111111)) (PreH8 : (DecimalPlacePrefix x p total )),
  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "p" ) )) # Int64  |-> p)
  **  ((( &( "total" ) )) # Int64  |-> total)
|--
  “ ((x <> (INT64_MIN)) \/ (p <> (-1))) ”
  &&  “ (p <> 0) ”
.

Definition changed_upto_entail_wit_1 :=
(
forall (x: Z)  (PreH1 : (1 <= x)) (PreH2 : (x <= 1000000000)),
  TT && emp 
|--
  “ (1 <= x) ”
  &&  “ (x <= 1000000000) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= 10000000000) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 1111111111) ”
  &&  “ (DecimalPlacePrefix x 1 0 ) ”
  &&  emp
) \/
(
forall (x: Z)  (PreH1 : (1 <= x)) (PreH2 : (x <= 1000000000)),
  TT && emp 
|--
  “ (DecimalPlacePrefix x 1 0 ) ”
  &&  emp
).

Definition changed_upto_entail_wit_1_split_goal_1 :=
forall (x: Z)  (PreH1 : (1 <= x)) (PreH2 : (x <= 1000000000)),
  (DecimalPlacePrefix x 1 0 )
.

Definition changed_upto_entail_wit_2 :=
(
forall (x: Z) (p: Z) (total: Z)  (PreH1 : (p <= x)) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000)) (PreH4 : (1 <= p)) (PreH5 : (p <= 10000000000)) (PreH6 : (0 <= total)) (PreH7 : (total <= 1111111111)) (PreH8 : (DecimalPlacePrefix x p total )),
  TT && emp 
|--
  “ (1 <= x) ”
  &&  “ (x <= 1000000000) ”
  &&  “ (1 <= (p * 10 )) ”
  &&  “ ((p * 10 ) <= 10000000000) ”
  &&  “ (0 <= (total + (x ÷ p ) )) ”
  &&  “ ((total + (x ÷ p ) ) <= 1111111111) ”
  &&  “ (DecimalPlacePrefix x (p * 10 ) (total + (x ÷ p ) ) ) ”
  &&  emp
) \/
(
forall (x: Z) (p: Z) (total: Z)  (PreH1 : (p <= x)) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000)) (PreH4 : (1 <= p)) (PreH5 : (p <= 10000000000)) (PreH6 : (0 <= total)) (PreH7 : (total <= 1111111111)) (PreH8 : (DecimalPlacePrefix x p total )),
  TT && emp 
|--
  “ (DecimalPlacePrefix x (p * 10 ) (total + (x ÷ p ) ) ) ”
  &&  “ ((total + (x ÷ p ) ) <= 1111111111) ”
  &&  “ (0 <= (total + (x ÷ p ) )) ”
  &&  emp
).

Definition changed_upto_entail_wit_2_split_goal_1 :=
forall (x: Z) (p: Z) (total: Z)  (PreH1 : (p <= x)) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000)) (PreH4 : (1 <= p)) (PreH5 : (p <= 10000000000)) (PreH6 : (0 <= total)) (PreH7 : (total <= 1111111111)) (PreH8 : (DecimalPlacePrefix x p total )),
  (DecimalPlacePrefix x (p * 10 ) (total + (x ÷ p ) ) )
.

Definition changed_upto_entail_wit_2_split_goal_2 :=
forall (x: Z) (p: Z) (total: Z)  (PreH1 : (p <= x)) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000)) (PreH4 : (1 <= p)) (PreH5 : (p <= 10000000000)) (PreH6 : (0 <= total)) (PreH7 : (total <= 1111111111)) (PreH8 : (DecimalPlacePrefix x p total )),
  ((total + (x ÷ p ) ) <= 1111111111)
.

Definition changed_upto_entail_wit_2_split_goal_3 :=
forall (x: Z) (p: Z) (total: Z)  (PreH1 : (p <= x)) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000)) (PreH4 : (1 <= p)) (PreH5 : (p <= 10000000000)) (PreH6 : (0 <= total)) (PreH7 : (total <= 1111111111)) (PreH8 : (DecimalPlacePrefix x p total )),
  (0 <= (total + (x ÷ p ) ))
.

Definition changed_upto_return_wit_1 :=
(
forall (x: Z) (p: Z) (total: Z)  (PreH1 : (p > x)) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000)) (PreH4 : (1 <= p)) (PreH5 : (p <= 10000000000)) (PreH6 : (0 <= total)) (PreH7 : (total <= 1111111111)) (PreH8 : (DecimalPlacePrefix x p total )),
  TT && emp 
|--
  “ (0 <= total) ”
  &&  “ (total <= 1111111111) ”
  &&  “ (DecimalPrefixTotal x total ) ”
  &&  emp
) \/
(
forall (x: Z) (p: Z) (total: Z)  (PreH1 : (p > x)) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000)) (PreH4 : (1 <= p)) (PreH5 : (p <= 10000000000)) (PreH6 : (0 <= total)) (PreH7 : (total <= 1111111111)) (PreH8 : (DecimalPlacePrefix x p total )),
  TT && emp 
|--
  “ (DecimalPrefixTotal x total ) ”
  &&  emp
).

Definition changed_upto_return_wit_1_split_goal_1 :=
forall (x: Z) (p: Z) (total: Z)  (PreH1 : (p > x)) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000)) (PreH4 : (1 <= p)) (PreH5 : (p <= 10000000000)) (PreH6 : (0 <= total)) (PreH7 : (total <= 1111111111)) (PreH8 : (DecimalPlacePrefix x p total )),
  (DecimalPrefixTotal x total )
.

(*----- Function solver -----*)

Definition solver_safety_wit_1 :=
forall (l: Z) (r: Z) (retval: Z) (retval_2: Z)  (PreH1 : (0 <= retval_2)) (PreH2 : (retval_2 <= 1111111111)) (PreH3 : (DecimalPrefixTotal l retval_2 )) (PreH4 : (0 <= retval)) (PreH5 : (retval <= 1111111111)) (PreH6 : (DecimalPrefixTotal r retval )) (PreH7 : (1 <= l)) (PreH8 : (l < r)) (PreH9 : (r <= 1000000000)),
  ((( &( "l" ) )) # Int64  |-> l)
  **  ((( &( "r" ) )) # Int64  |-> r)
|--
  “ ((retval - retval_2 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (retval - retval_2 )) ”
.

Definition solver_return_wit_1 :=
(
forall (l: Z) (r: Z) (retval: Z) (retval_2: Z)  (PreH1 : (0 <= retval_2)) (PreH2 : (retval_2 <= 1111111111)) (PreH3 : (DecimalPrefixTotal l retval_2 )) (PreH4 : (0 <= retval)) (PreH5 : (retval <= 1111111111)) (PreH6 : (DecimalPrefixTotal r retval )) (PreH7 : (1 <= l)) (PreH8 : (l < r)) (PreH9 : (r <= 1000000000)),
  TT && emp 
|--
  “ (Spec l r (retval - retval_2 ) ) ”
  &&  emp
) \/
(
forall (l: Z) (r: Z) (retval: Z) (retval_2: Z)  (PreH1 : (0 <= retval_2)) (PreH2 : (retval_2 <= 1111111111)) (PreH3 : (DecimalPrefixTotal l retval_2 )) (PreH4 : (0 <= retval)) (PreH5 : (retval <= 1111111111)) (PreH6 : (DecimalPrefixTotal r retval )) (PreH7 : (1 <= l)) (PreH8 : (l < r)) (PreH9 : (r <= 1000000000)),
  TT && emp 
|--
  “ (Spec l r (retval - retval_2 ) ) ”
  &&  emp
).

Definition solver_return_wit_1_split_goal_1 :=
forall (l: Z) (r: Z) (retval: Z) (retval_2: Z)  (PreH1 : (0 <= retval_2)) (PreH2 : (retval_2 <= 1111111111)) (PreH3 : (DecimalPrefixTotal l retval_2 )) (PreH4 : (0 <= retval)) (PreH5 : (retval <= 1111111111)) (PreH6 : (DecimalPrefixTotal r retval )) (PreH7 : (1 <= l)) (PreH8 : (l < r)) (PreH9 : (r <= 1000000000)),
  (Spec l r (retval - retval_2 ) )
.

Definition solver_partial_solve_wit_1 :=
forall (l: Z) (r: Z)  (PreH1 : (1 <= l)) (PreH2 : (l < r)) (PreH3 : (r <= 1000000000)),
  TT && emp 
|--
  “ (1 <= r) ”
  &&  “ (r <= 1000000000) ”
  &&  “ (1 <= l) ”
  &&  “ (l < r) ”
  &&  “ (r <= 1000000000) ”
  &&  emp
.

Definition solver_partial_solve_wit_2 :=
forall (l: Z) (r: Z) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval <= 1111111111)) (PreH3 : (DecimalPrefixTotal r retval )) (PreH4 : (1 <= l)) (PreH5 : (l < r)) (PreH6 : (r <= 1000000000)),
  TT && emp 
|--
  “ (1 <= l) ”
  &&  “ (l <= 1000000000) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= 1111111111) ”
  &&  “ (DecimalPrefixTotal r retval ) ”
  &&  “ (1 <= l) ”
  &&  “ (l < r) ”
  &&  “ (r <= 1000000000) ”
  &&  emp
.

Module Type VC_Correct.


Axiom proof_of_changed_upto_safety_wit_1 : changed_upto_safety_wit_1.
Axiom proof_of_changed_upto_safety_wit_2 : changed_upto_safety_wit_2.
Axiom proof_of_changed_upto_safety_wit_3 : changed_upto_safety_wit_3.
Axiom proof_of_changed_upto_safety_wit_4 : changed_upto_safety_wit_4.
Axiom proof_of_changed_upto_safety_wit_5 : changed_upto_safety_wit_5.
Axiom proof_of_changed_upto_safety_wit_6 : changed_upto_safety_wit_6.
Axiom proof_of_changed_upto_entail_wit_1 : changed_upto_entail_wit_1.
Axiom proof_of_changed_upto_entail_wit_2 : changed_upto_entail_wit_2.
Axiom proof_of_changed_upto_return_wit_1 : changed_upto_return_wit_1.
Axiom proof_of_solver_safety_wit_1 : solver_safety_wit_1.
Axiom proof_of_solver_return_wit_1 : solver_return_wit_1.
Axiom proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1.
Axiom proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2.

End VC_Correct.
