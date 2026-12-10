From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P011_460A_vasya_and_socks_lib.
Local Open Scope sac.

Module Specs.
Module solver.
Definition default : naive_C_Rules.Spec ([i32; i32], i32)%ctype :=
  fun F =>
HoareFun ([i32; i32], i32)%ctype
  (fun '((_ as n), (_ as m)) =>
  (“ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (2 <= m) ”
  &&  “ (m <= 100) ”
  &&  emp))
  (fun '((_ as n), (_ as m)) retval =>
  (“ (Spec n m retval ) ”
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
forall (n: Z) (m: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : (2 <= m)) (PreH4 : (m <= 100)),
  ((( &( "days" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_2 :=
forall (n: Z) (m: Z) (days: Z) (n_2: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : (2 <= m)) (PreH4 : (m <= 100)) (PreH5 : (0 <= days)) (PreH6 : (days <= 200)) (PreH7 : (0 <= n_2)) (PreH8 : (n_2 <= 100)) (PreH9 : (n_2 = ((n + (days ÷ m ) ) - days ))) (PreH10 : forall (d : Z), (((1 <= d) /\ (d <= days)) -> (((n + ((d - 1 ) ÷ m ) ) - (d - 1 ) ) > 0))),
  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "days" ) )) # Int  |-> days)
  **  ((( &( "n" ) )) # Int  |-> n_2)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_3 :=
forall (n: Z) (m: Z) (days: Z) (n_2: Z)  (PreH1 : (n_2 > 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (2 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= days)) (PreH7 : (days <= 200)) (PreH8 : (0 <= n_2)) (PreH9 : (n_2 <= 100)) (PreH10 : (n_2 = ((n + (days ÷ m ) ) - days ))) (PreH11 : forall (d : Z), (((1 <= d) /\ (d <= days)) -> (((n + ((d - 1 ) ÷ m ) ) - (d - 1 ) ) > 0))),
  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "days" ) )) # Int  |-> days)
  **  ((( &( "n" ) )) # Int  |-> n_2)
|--
  “ ((days + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (days + 1 )) ”
.

Definition solver_safety_wit_4 :=
forall (n: Z) (m: Z) (days: Z) (n_2: Z)  (PreH1 : (n_2 > 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (2 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= days)) (PreH7 : (days <= 200)) (PreH8 : (0 <= n_2)) (PreH9 : (n_2 <= 100)) (PreH10 : (n_2 = ((n + (days ÷ m ) ) - days ))) (PreH11 : forall (d : Z), (((1 <= d) /\ (d <= days)) -> (((n + ((d - 1 ) ÷ m ) ) - (d - 1 ) ) > 0))),
  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "days" ) )) # Int  |-> days)
  **  ((( &( "n" ) )) # Int  |-> n_2)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_5 :=
forall (n: Z) (m: Z) (days: Z) (n_2: Z)  (PreH1 : (n_2 > 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (2 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= days)) (PreH7 : (days <= 200)) (PreH8 : (0 <= n_2)) (PreH9 : (n_2 <= 100)) (PreH10 : (n_2 = ((n + (days ÷ m ) ) - days ))) (PreH11 : forall (d : Z), (((1 <= d) /\ (d <= days)) -> (((n + ((d - 1 ) ÷ m ) ) - (d - 1 ) ) > 0))),
  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "days" ) )) # Int  |-> (days + 1 ))
  **  ((( &( "n" ) )) # Int  |-> n_2)
|--
  “ ((n_2 - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n_2 - 1 )) ”
.

Definition solver_safety_wit_6 :=
forall (n: Z) (m: Z) (days: Z) (n_2: Z)  (PreH1 : (n_2 > 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (2 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= days)) (PreH7 : (days <= 200)) (PreH8 : (0 <= n_2)) (PreH9 : (n_2 <= 100)) (PreH10 : (n_2 = ((n + (days ÷ m ) ) - days ))) (PreH11 : forall (d : Z), (((1 <= d) /\ (d <= days)) -> (((n + ((d - 1 ) ÷ m ) ) - (d - 1 ) ) > 0))),
  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "days" ) )) # Int  |-> (days + 1 ))
  **  ((( &( "n" ) )) # Int  |-> n_2)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_7 :=
forall (n: Z) (m: Z) (days: Z) (n_2: Z)  (PreH1 : (n_2 > 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (2 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= days)) (PreH7 : (days <= 200)) (PreH8 : (0 <= n_2)) (PreH9 : (n_2 <= 100)) (PreH10 : (n_2 = ((n + (days ÷ m ) ) - days ))) (PreH11 : forall (d : Z), (((1 <= d) /\ (d <= days)) -> (((n + ((d - 1 ) ÷ m ) ) - (d - 1 ) ) > 0))),
  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "days" ) )) # Int  |-> (days + 1 ))
  **  ((( &( "n" ) )) # Int  |-> (n_2 - 1 ))
|--
  “ (((days + 1 ) <> (INT_MIN)) \/ (m <> (-1))) ”
  &&  “ (m <> 0) ”
.

Definition solver_safety_wit_8 :=
forall (n: Z) (m: Z) (days: Z) (n_2: Z)  (PreH1 : (n_2 > 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (2 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= days)) (PreH7 : (days <= 200)) (PreH8 : (0 <= n_2)) (PreH9 : (n_2 <= 100)) (PreH10 : (n_2 = ((n + (days ÷ m ) ) - days ))) (PreH11 : forall (d : Z), (((1 <= d) /\ (d <= days)) -> (((n + ((d - 1 ) ÷ m ) ) - (d - 1 ) ) > 0))),
  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "days" ) )) # Int  |-> (days + 1 ))
  **  ((( &( "n" ) )) # Int  |-> (n_2 - 1 ))
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_9 :=
forall (n: Z) (m: Z) (days: Z) (n_2: Z)  (PreH1 : (((days + 1 ) % ( m ) ) = 0)) (PreH2 : (n_2 > 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (2 <= m)) (PreH6 : (m <= 100)) (PreH7 : (0 <= days)) (PreH8 : (days <= 200)) (PreH9 : (0 <= n_2)) (PreH10 : (n_2 <= 100)) (PreH11 : (n_2 = ((n + (days ÷ m ) ) - days ))) (PreH12 : forall (d : Z), (((1 <= d) /\ (d <= days)) -> (((n + ((d - 1 ) ÷ m ) ) - (d - 1 ) ) > 0))),
  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "days" ) )) # Int  |-> (days + 1 ))
  **  ((( &( "n" ) )) # Int  |-> (n_2 - 1 ))
|--
  “ (((n_2 - 1 ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((n_2 - 1 ) + 1 )) ”
.

Definition solver_safety_wit_10 :=
forall (n: Z) (m: Z) (days: Z) (n_2: Z)  (PreH1 : (((days + 1 ) % ( m ) ) = 0)) (PreH2 : (n_2 > 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (2 <= m)) (PreH6 : (m <= 100)) (PreH7 : (0 <= days)) (PreH8 : (days <= 200)) (PreH9 : (0 <= n_2)) (PreH10 : (n_2 <= 100)) (PreH11 : (n_2 = ((n + (days ÷ m ) ) - days ))) (PreH12 : forall (d : Z), (((1 <= d) /\ (d <= days)) -> (((n + ((d - 1 ) ÷ m ) ) - (d - 1 ) ) > 0))),
  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "days" ) )) # Int  |-> (days + 1 ))
  **  ((( &( "n" ) )) # Int  |-> (n_2 - 1 ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_entail_wit_1 :=
(
forall (n: Z) (m: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : (2 <= m)) (PreH4 : (m <= 100)),
  TT && emp 
|--
  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (2 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 200) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (n = ((n + (0 ÷ m ) ) - 0 )) ”
  &&  “ forall (d : Z), (((1 <= d) /\ (d <= 0)) -> (((n + ((d - 1 ) ÷ m ) ) - (d - 1 ) ) > 0)) ”
  &&  emp
) \/
(
forall (n: Z) (m: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : (2 <= m)) (PreH4 : (m <= 100)),
  TT && emp 
|--
  “ forall (d : Z), (((1 <= d) /\ (d <= 0)) -> (((n + ((d - 1 ) ÷ m ) ) - (d - 1 ) ) > 0)) ”
  &&  “ (n = ((n + (0 ÷ m ) ) - 0 )) ”
  &&  emp
).

Definition solver_entail_wit_1_split_goal_1 :=
forall (n: Z) (m: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : (2 <= m)) (PreH4 : (m <= 100)),
  forall (d : Z), (((1 <= d) /\ (d <= 0)) -> (((n + ((d - 1 ) ÷ m ) ) - (d - 1 ) ) > 0))
.

Definition solver_entail_wit_1_split_goal_2 :=
forall (n: Z) (m: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : (2 <= m)) (PreH4 : (m <= 100)),
  (n = ((n + (0 ÷ m ) ) - 0 ))
.

Definition solver_entail_wit_2_1 :=
(
forall (n: Z) (m: Z) (days: Z) (n_2: Z)  (PreH1 : (((days + 1 ) % ( m ) ) = 0)) (PreH2 : (n_2 > 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (2 <= m)) (PreH6 : (m <= 100)) (PreH7 : (0 <= days)) (PreH8 : (days <= 200)) (PreH9 : (0 <= n_2)) (PreH10 : (n_2 <= 100)) (PreH11 : (n_2 = ((n + (days ÷ m ) ) - days ))) (PreH12 : forall (d : Z), (((1 <= d) /\ (d <= days)) -> (((n + ((d - 1 ) ÷ m ) ) - (d - 1 ) ) > 0))),
  TT && emp 
|--
  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (2 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (0 <= (days + 1 )) ”
  &&  “ ((days + 1 ) <= 200) ”
  &&  “ (0 <= ((n_2 - 1 ) + 1 )) ”
  &&  “ (((n_2 - 1 ) + 1 ) <= 100) ”
  &&  “ (((n_2 - 1 ) + 1 ) = ((n + ((days + 1 ) ÷ m ) ) - (days + 1 ) )) ”
  &&  “ forall (d : Z), (((1 <= d) /\ (d <= (days + 1 ))) -> (((n + ((d - 1 ) ÷ m ) ) - (d - 1 ) ) > 0)) ”
  &&  emp
) \/
(
forall (n: Z) (m: Z) (days: Z) (n_2: Z)  (PreH1 : (((days + 1 ) % ( m ) ) = 0)) (PreH2 : (n_2 > 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (2 <= m)) (PreH6 : (m <= 100)) (PreH7 : (0 <= days)) (PreH8 : (days <= 200)) (PreH9 : (0 <= n_2)) (PreH10 : (n_2 <= 100)) (PreH11 : (n_2 = ((n + (days ÷ m ) ) - days ))) (PreH12 : forall (d : Z), (((1 <= d) /\ (d <= days)) -> (((n + ((d - 1 ) ÷ m ) ) - (d - 1 ) ) > 0))),
  TT && emp 
|--
  “ forall (d : Z), (((1 <= d) /\ (d <= (days + 1 ))) -> (((n + ((d - 1 ) ÷ m ) ) - (d - 1 ) ) > 0)) ”
  &&  “ (((((n + (days ÷ m ) ) - days ) - 1 ) + 1 ) = ((n + ((days + 1 ) ÷ m ) ) - (days + 1 ) )) ”
  &&  “ ((days + 1 ) <= 200) ”
  &&  emp
).

Definition solver_entail_wit_2_1_split_goal_1 :=
forall (n: Z) (m: Z) (days: Z) (n_2: Z)  (PreH1 : (((days + 1 ) % ( m ) ) = 0)) (PreH2 : (n_2 > 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (2 <= m)) (PreH6 : (m <= 100)) (PreH7 : (0 <= days)) (PreH8 : (days <= 200)) (PreH9 : (0 <= n_2)) (PreH10 : (n_2 <= 100)) (PreH11 : (n_2 = ((n + (days ÷ m ) ) - days ))) (PreH12 : forall (d : Z), (((1 <= d) /\ (d <= days)) -> (((n + ((d - 1 ) ÷ m ) ) - (d - 1 ) ) > 0))),
  forall (d : Z), (((1 <= d) /\ (d <= (days + 1 ))) -> (((n + ((d - 1 ) ÷ m ) ) - (d - 1 ) ) > 0))
.

Definition solver_entail_wit_2_1_split_goal_2 :=
forall (n: Z) (m: Z) (days: Z) (n_2: Z)  (PreH1 : (((days + 1 ) % ( m ) ) = 0)) (PreH2 : (n_2 > 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (2 <= m)) (PreH6 : (m <= 100)) (PreH7 : (0 <= days)) (PreH8 : (days <= 200)) (PreH9 : (0 <= n_2)) (PreH10 : (n_2 <= 100)) (PreH11 : (n_2 = ((n + (days ÷ m ) ) - days ))) (PreH12 : forall (d : Z), (((1 <= d) /\ (d <= days)) -> (((n + ((d - 1 ) ÷ m ) ) - (d - 1 ) ) > 0))),
  (((((n + (days ÷ m ) ) - days ) - 1 ) + 1 ) = ((n + ((days + 1 ) ÷ m ) ) - (days + 1 ) ))
.

Definition solver_entail_wit_2_1_split_goal_3 :=
forall (n: Z) (m: Z) (days: Z) (n_2: Z)  (PreH1 : (((days + 1 ) % ( m ) ) = 0)) (PreH2 : (n_2 > 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (2 <= m)) (PreH6 : (m <= 100)) (PreH7 : (0 <= days)) (PreH8 : (days <= 200)) (PreH9 : (0 <= n_2)) (PreH10 : (n_2 <= 100)) (PreH11 : (n_2 = ((n + (days ÷ m ) ) - days ))) (PreH12 : forall (d : Z), (((1 <= d) /\ (d <= days)) -> (((n + ((d - 1 ) ÷ m ) ) - (d - 1 ) ) > 0))),
  ((days + 1 ) <= 200)
.

Definition solver_entail_wit_2_2 :=
(
forall (n: Z) (m: Z) (days: Z) (n_2: Z)  (PreH1 : (((days + 1 ) % ( m ) ) <> 0)) (PreH2 : (n_2 > 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (2 <= m)) (PreH6 : (m <= 100)) (PreH7 : (0 <= days)) (PreH8 : (days <= 200)) (PreH9 : (0 <= n_2)) (PreH10 : (n_2 <= 100)) (PreH11 : (n_2 = ((n + (days ÷ m ) ) - days ))) (PreH12 : forall (d : Z), (((1 <= d) /\ (d <= days)) -> (((n + ((d - 1 ) ÷ m ) ) - (d - 1 ) ) > 0))),
  TT && emp 
|--
  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (2 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (0 <= (days + 1 )) ”
  &&  “ ((days + 1 ) <= 200) ”
  &&  “ (0 <= (n_2 - 1 )) ”
  &&  “ ((n_2 - 1 ) <= 100) ”
  &&  “ ((n_2 - 1 ) = ((n + ((days + 1 ) ÷ m ) ) - (days + 1 ) )) ”
  &&  “ forall (d : Z), (((1 <= d) /\ (d <= (days + 1 ))) -> (((n + ((d - 1 ) ÷ m ) ) - (d - 1 ) ) > 0)) ”
  &&  emp
) \/
(
forall (n: Z) (m: Z) (days: Z) (n_2: Z)  (PreH1 : (((days + 1 ) % ( m ) ) <> 0)) (PreH2 : (n_2 > 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (2 <= m)) (PreH6 : (m <= 100)) (PreH7 : (0 <= days)) (PreH8 : (days <= 200)) (PreH9 : (0 <= n_2)) (PreH10 : (n_2 <= 100)) (PreH11 : (n_2 = ((n + (days ÷ m ) ) - days ))) (PreH12 : forall (d : Z), (((1 <= d) /\ (d <= days)) -> (((n + ((d - 1 ) ÷ m ) ) - (d - 1 ) ) > 0))),
  TT && emp 
|--
  “ forall (d : Z), (((1 <= d) /\ (d <= (days + 1 ))) -> (((n + ((d - 1 ) ÷ m ) ) - (d - 1 ) ) > 0)) ”
  &&  “ ((((n + (days ÷ m ) ) - days ) - 1 ) = ((n + ((days + 1 ) ÷ m ) ) - (days + 1 ) )) ”
  &&  “ ((days + 1 ) <= 200) ”
  &&  emp
).

Definition solver_entail_wit_2_2_split_goal_1 :=
forall (n: Z) (m: Z) (days: Z) (n_2: Z)  (PreH1 : (((days + 1 ) % ( m ) ) <> 0)) (PreH2 : (n_2 > 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (2 <= m)) (PreH6 : (m <= 100)) (PreH7 : (0 <= days)) (PreH8 : (days <= 200)) (PreH9 : (0 <= n_2)) (PreH10 : (n_2 <= 100)) (PreH11 : (n_2 = ((n + (days ÷ m ) ) - days ))) (PreH12 : forall (d : Z), (((1 <= d) /\ (d <= days)) -> (((n + ((d - 1 ) ÷ m ) ) - (d - 1 ) ) > 0))),
  forall (d : Z), (((1 <= d) /\ (d <= (days + 1 ))) -> (((n + ((d - 1 ) ÷ m ) ) - (d - 1 ) ) > 0))
.

Definition solver_entail_wit_2_2_split_goal_2 :=
forall (n: Z) (m: Z) (days: Z) (n_2: Z)  (PreH1 : (((days + 1 ) % ( m ) ) <> 0)) (PreH2 : (n_2 > 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (2 <= m)) (PreH6 : (m <= 100)) (PreH7 : (0 <= days)) (PreH8 : (days <= 200)) (PreH9 : (0 <= n_2)) (PreH10 : (n_2 <= 100)) (PreH11 : (n_2 = ((n + (days ÷ m ) ) - days ))) (PreH12 : forall (d : Z), (((1 <= d) /\ (d <= days)) -> (((n + ((d - 1 ) ÷ m ) ) - (d - 1 ) ) > 0))),
  ((((n + (days ÷ m ) ) - days ) - 1 ) = ((n + ((days + 1 ) ÷ m ) ) - (days + 1 ) ))
.

Definition solver_entail_wit_2_2_split_goal_3 :=
forall (n: Z) (m: Z) (days: Z) (n_2: Z)  (PreH1 : (((days + 1 ) % ( m ) ) <> 0)) (PreH2 : (n_2 > 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (2 <= m)) (PreH6 : (m <= 100)) (PreH7 : (0 <= days)) (PreH8 : (days <= 200)) (PreH9 : (0 <= n_2)) (PreH10 : (n_2 <= 100)) (PreH11 : (n_2 = ((n + (days ÷ m ) ) - days ))) (PreH12 : forall (d : Z), (((1 <= d) /\ (d <= days)) -> (((n + ((d - 1 ) ÷ m ) ) - (d - 1 ) ) > 0))),
  ((days + 1 ) <= 200)
.

Definition solver_return_wit_1 :=
(
forall (n: Z) (m: Z) (days: Z) (n_2: Z)  (PreH1 : (n_2 <= 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (2 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= days)) (PreH7 : (days <= 200)) (PreH8 : (0 <= n_2)) (PreH9 : (n_2 <= 100)) (PreH10 : (n_2 = ((n + (days ÷ m ) ) - days ))) (PreH11 : forall (d : Z), (((1 <= d) /\ (d <= days)) -> (((n + ((d - 1 ) ÷ m ) ) - (d - 1 ) ) > 0))),
  TT && emp 
|--
  “ (Spec n m days ) ”
  &&  emp
) \/
(
forall (n: Z) (m: Z) (days: Z) (n_2: Z)  (PreH1 : (n_2 <= 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (2 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= days)) (PreH7 : (days <= 200)) (PreH8 : (0 <= n_2)) (PreH9 : (n_2 <= 100)) (PreH10 : (n_2 = ((n + (days ÷ m ) ) - days ))) (PreH11 : forall (d : Z), (((1 <= d) /\ (d <= days)) -> (((n + ((d - 1 ) ÷ m ) ) - (d - 1 ) ) > 0))),
  TT && emp 
|--
  “ (Spec n m days ) ”
  &&  emp
).

Definition solver_return_wit_1_split_goal_1 :=
forall (n: Z) (m: Z) (days: Z) (n_2: Z)  (PreH1 : (n_2 <= 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (2 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= days)) (PreH7 : (days <= 200)) (PreH8 : (0 <= n_2)) (PreH9 : (n_2 <= 100)) (PreH10 : (n_2 = ((n + (days ÷ m ) ) - days ))) (PreH11 : forall (d : Z), (((1 <= d) /\ (d <= days)) -> (((n + ((d - 1 ) ÷ m ) ) - (d - 1 ) ) > 0))),
  (Spec n m days )
.

Module Type VC_Correct.


Axiom proof_of_solver_safety_wit_1 : solver_safety_wit_1.
Axiom proof_of_solver_safety_wit_2 : solver_safety_wit_2.
Axiom proof_of_solver_safety_wit_3 : solver_safety_wit_3.
Axiom proof_of_solver_safety_wit_4 : solver_safety_wit_4.
Axiom proof_of_solver_safety_wit_5 : solver_safety_wit_5.
Axiom proof_of_solver_safety_wit_6 : solver_safety_wit_6.
Axiom proof_of_solver_safety_wit_7 : solver_safety_wit_7.
Axiom proof_of_solver_safety_wit_8 : solver_safety_wit_8.
Axiom proof_of_solver_safety_wit_9 : solver_safety_wit_9.
Axiom proof_of_solver_safety_wit_10 : solver_safety_wit_10.
Axiom proof_of_solver_entail_wit_1 : solver_entail_wit_1.
Axiom proof_of_solver_entail_wit_2_1 : solver_entail_wit_2_1.
Axiom proof_of_solver_entail_wit_2_2 : solver_entail_wit_2_2.
Axiom proof_of_solver_return_wit_1 : solver_return_wit_1.

End VC_Correct.
