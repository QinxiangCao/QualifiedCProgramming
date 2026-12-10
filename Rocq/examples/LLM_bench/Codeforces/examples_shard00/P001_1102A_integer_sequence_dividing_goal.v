From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P001_1102A_integer_sequence_dividing_lib.
Local Open Scope sac.

Module Specs.
Module solver.
Definition default : naive_C_Rules.Spec ([i64], i64)%ctype :=
  fun F =>
HoareFun ([i64], i64)%ctype
  (fun n =>
  (“ (1 <= n) ”
  &&  “ (n <= 2000000000) ”
  &&  emp))
  (fun n retval =>
  (“ (Spec n retval ) ”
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
forall (n: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 2000000000)),
  ((( &( "n" ) )) # Int64  |-> n)
|--
  “ (((n * (n + 1 ) ) <> (INT64_MIN)) \/ (2 <> (-1))) ”
  &&  “ (2 <> 0) ”
.

Definition solver_safety_wit_2 :=
forall (n: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 2000000000)),
  ((( &( "n" ) )) # Int64  |-> n)
|--
  “ ((n * (n + 1 ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (n * (n + 1 ) )) ”
.

Definition solver_safety_wit_3 :=
forall (n: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 2000000000)),
  ((( &( "n" ) )) # Int64  |-> n)
|--
  “ ((n + 1 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (n + 1 )) ”
.

Definition solver_safety_wit_4 :=
forall (n: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 2000000000)),
  ((( &( "n" ) )) # Int64  |-> n)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_5 :=
forall (n: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 2000000000)),
  ((( &( "n" ) )) # Int64  |-> n)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_6 :=
forall (n: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 2000000000)),
  ((( &( "n" ) )) # Int64  |-> n)
|--
  “ (1 <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= 1) ”
.

Definition solver_return_wit_1 :=
(
forall (n: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 2000000000)),
  TT && emp 
|--
  “ (Spec n (Z.land ((n * (n + 1 ) ) ÷ 2 ) 1) ) ”
  &&  emp
) \/
(
forall (n: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 2000000000)),
  TT && emp 
|--
  “ (Spec n (Z.land ((n * (n + 1 ) ) ÷ 2 ) 1) ) ”
  &&  emp
).

Definition solver_return_wit_1_split_goal_1 :=
forall (n: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 2000000000)),
  (Spec n (Z.land ((n * (n + 1 ) ) ÷ 2 ) 1) )
.

Module Type VC_Correct.


Axiom proof_of_solver_safety_wit_1 : solver_safety_wit_1.
Axiom proof_of_solver_safety_wit_2 : solver_safety_wit_2.
Axiom proof_of_solver_safety_wit_3 : solver_safety_wit_3.
Axiom proof_of_solver_safety_wit_4 : solver_safety_wit_4.
Axiom proof_of_solver_safety_wit_5 : solver_safety_wit_5.
Axiom proof_of_solver_safety_wit_6 : solver_safety_wit_6.
Axiom proof_of_solver_return_wit_1 : solver_return_wit_1.

End VC_Correct.
