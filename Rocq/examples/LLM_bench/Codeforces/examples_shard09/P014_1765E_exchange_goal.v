From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Import P014_1765E_exchange_c_program.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Import P014_1765E_exchange_c_program_spec.
Import P014_1765E_exchange_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P014_1765E_exchange_lib.
Local Open Scope sac_scope.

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
