From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P014_1765E_exchange_lib.
Local Open Scope sac.

Module Specs.
Module solver.
Definition default : naive_C_Rules.Spec ([i64; i64; i64], i64)%ctype :=
  fun F =>
HoareFun ([i64; i64; i64], i64)%ctype
  (fun '((_ as n), ((_ as a), (_ as b))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 10000000) ”
  &&  “ (1 <= a) ”
  &&  “ (a <= 50) ”
  &&  “ (1 <= b) ”
  &&  “ (b <= 50) ”
  &&  emp))
  (fun '((_ as n), ((_ as a), (_ as b))) retval =>
  (“ (Spec n a b retval ) ”
  &&  emp))
  F.
End solver.
End Specs.

Module FnPtrSpec.
Module solver.
Definition default : Assertion :=
  func_ptr_spec ( &( "solver" ) ) Specs.solver.default.
End solver.
End FnPtrSpec.

(*----- Function solver -----*)

Definition solver_safety_wit_1 :=
forall (n: Z) (a: Z) (b: Z)  (PreH1 : (a > b)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10000000)) (PreH4 : (1 <= a)) (PreH5 : (a <= 50)) (PreH6 : (1 <= b)) (PreH7 : (b <= 50)),
  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "b" ) )) # Int64  |-> b)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_2 :=
forall (n: Z) (a: Z) (b: Z)  (PreH1 : (a <= b)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10000000)) (PreH4 : (1 <= a)) (PreH5 : (a <= 50)) (PreH6 : (1 <= b)) (PreH7 : (b <= 50)),
  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "b" ) )) # Int64  |-> b)
|--
  “ ((((n + a ) - 1 ) <> (INT64_MIN)) \/ (a <> (-1))) ”
  &&  “ (a <> 0) ”
.

Definition solver_safety_wit_3 :=
forall (n: Z) (a: Z) (b: Z)  (PreH1 : (a <= b)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10000000)) (PreH4 : (1 <= a)) (PreH5 : (a <= 50)) (PreH6 : (1 <= b)) (PreH7 : (b <= 50)),
  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "b" ) )) # Int64  |-> b)
|--
  “ (((n + a ) - 1 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((n + a ) - 1 )) ”
.

Definition solver_safety_wit_4 :=
forall (n: Z) (a: Z) (b: Z)  (PreH1 : (a <= b)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10000000)) (PreH4 : (1 <= a)) (PreH5 : (a <= 50)) (PreH6 : (1 <= b)) (PreH7 : (b <= 50)),
  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "b" ) )) # Int64  |-> b)
|--
  “ ((n + a ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (n + a )) ”
.

Definition solver_safety_wit_5 :=
forall (n: Z) (a: Z) (b: Z)  (PreH1 : (a <= b)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10000000)) (PreH4 : (1 <= a)) (PreH5 : (a <= 50)) (PreH6 : (1 <= b)) (PreH7 : (b <= 50)),
  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "b" ) )) # Int64  |-> b)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_return_wit_1 :=
(
forall (n: Z) (a: Z) (b: Z)  (PreH1 : (a <= b)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10000000)) (PreH4 : (1 <= a)) (PreH5 : (a <= 50)) (PreH6 : (1 <= b)) (PreH7 : (b <= 50)),
  TT && emp 
|--
  “ (Spec n a b (((n + a ) - 1 ) ÷ a ) ) ”
  &&  emp
) \/
(
forall (n: Z) (a: Z) (b: Z)  (PreH1 : (a <= b)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10000000)) (PreH4 : (1 <= a)) (PreH5 : (a <= 50)) (PreH6 : (1 <= b)) (PreH7 : (b <= 50)),
  TT && emp 
|--
  “ (Spec n a b (((n + a ) - 1 ) ÷ a ) ) ”
  &&  emp
).

Definition solver_return_wit_1_split_goal_1 :=
forall (n: Z) (a: Z) (b: Z)  (PreH1 : (a <= b)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10000000)) (PreH4 : (1 <= a)) (PreH5 : (a <= 50)) (PreH6 : (1 <= b)) (PreH7 : (b <= 50)),
  (Spec n a b (((n + a ) - 1 ) ÷ a ) )
.

Definition solver_return_wit_2 :=
(
forall (n: Z) (a: Z) (b: Z)  (PreH1 : (a > b)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10000000)) (PreH4 : (1 <= a)) (PreH5 : (a <= 50)) (PreH6 : (1 <= b)) (PreH7 : (b <= 50)),
  TT && emp 
|--
  “ (Spec n a b 1 ) ”
  &&  emp
) \/
(
forall (n: Z) (a: Z) (b: Z)  (PreH1 : (a > b)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10000000)) (PreH4 : (1 <= a)) (PreH5 : (a <= 50)) (PreH6 : (1 <= b)) (PreH7 : (b <= 50)),
  TT && emp 
|--
  “ (Spec n a b 1 ) ”
  &&  emp
).

Definition solver_return_wit_2_split_goal_1 :=
forall (n: Z) (a: Z) (b: Z)  (PreH1 : (a > b)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10000000)) (PreH4 : (1 <= a)) (PreH5 : (a <= 50)) (PreH6 : (1 <= b)) (PreH7 : (b <= 50)),
  (Spec n a b 1 )
.

Module Type VC_Correct.


Axiom proof_of_solver_safety_wit_1 : solver_safety_wit_1.
Axiom proof_of_solver_safety_wit_2 : solver_safety_wit_2.
Axiom proof_of_solver_safety_wit_3 : solver_safety_wit_3.
Axiom proof_of_solver_safety_wit_4 : solver_safety_wit_4.
Axiom proof_of_solver_safety_wit_5 : solver_safety_wit_5.
Axiom proof_of_solver_return_wit_1 : solver_return_wit_1.
Axiom proof_of_solver_return_wit_2 : solver_return_wit_2.

End VC_Correct.
