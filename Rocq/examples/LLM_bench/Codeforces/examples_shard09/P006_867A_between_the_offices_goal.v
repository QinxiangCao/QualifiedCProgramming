From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P006_867A_between_the_offices_lib.
Local Open Scope sac.

Module Specs.
Module solver.
Definition default : naive_C_Rules.Spec ([ * i8; i32], i32)%ctype :=
  fun F =>
ALL (days: (@list Z)),
HoareFun ([ * i8; i32], i32)%ctype
  (fun '((_ as s), (_ as n)) =>
  (“ (n = ((@Zlength Z) (days))) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> (((Znth i days 0) = 83) \/ ((Znth i days 0) = 70))) ”
  &&  (CharArray.full s (n + 1 ) ((@app Z) (days) (((@cons Z) (0) ((@nil Z))))) )))
  (fun '((_ as s), (_ as n)) retval =>
  (EX (answer: bool) ,
  “ (Spec days answer ) ”
  &&  “ (VerdictCode answer retval ) ”
  &&  (CharArray.full s (n + 1 ) ((@app Z) (days) (((@cons Z) (0) ((@nil Z))))) )))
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
forall (days: (@list Z)) (s: Z) (n: Z)  (PreH1 : (((@Znth Z) (0) (days) (0)) = ((@Znth Z) (0) (((@app Z) (days) (((@cons Z) (0) ((@nil Z)))))) (0)))) (PreH2 : (((@Znth Z) ((n - 1 )) (days) (0)) = ((@Znth Z) ((n - 1 )) (((@app Z) (days) (((@cons Z) (0) ((@nil Z)))))) (0)))) (PreH3 : (n = ((@Zlength Z) (days)))) (PreH4 : (2 <= n)) (PreH5 : (n <= 100)) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((Znth i days 0) = 83) \/ ((Znth i days 0) = 70)))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (CharArray.full s (n + 1 ) ((@app Z) (days) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_2 :=
forall (days: (@list Z)) (s: Z) (n: Z)  (PreH1 : (((@Znth Z) (0) (days) (0)) = ((@Znth Z) (0) (((@app Z) (days) (((@cons Z) (0) ((@nil Z)))))) (0)))) (PreH2 : (((@Znth Z) ((n - 1 )) (days) (0)) = ((@Znth Z) ((n - 1 )) (((@app Z) (days) (((@cons Z) (0) ((@nil Z)))))) (0)))) (PreH3 : (n = ((@Zlength Z) (days)))) (PreH4 : (2 <= n)) (PreH5 : (n <= 100)) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((Znth i days 0) = 83) \/ ((Znth i days 0) = 70)))),
  (CharArray.full s (n + 1 ) ((@app Z) (days) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (83 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 83) ”
.

Definition solver_safety_wit_3 :=
forall (days: (@list Z)) (s: Z) (n: Z)  (PreH1 : ((Znth 0 ((@app Z) (days) (((@cons Z) (0) ((@nil Z))))) 0) = 83)) (PreH2 : (((@Znth Z) (0) (days) (0)) = ((@Znth Z) (0) (((@app Z) (days) (((@cons Z) (0) ((@nil Z)))))) (0)))) (PreH3 : (((@Znth Z) ((n - 1 )) (days) (0)) = ((@Znth Z) ((n - 1 )) (((@app Z) (days) (((@cons Z) (0) ((@nil Z)))))) (0)))) (PreH4 : (n = ((@Zlength Z) (days)))) (PreH5 : (2 <= n)) (PreH6 : (n <= 100)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((Znth i days 0) = 83) \/ ((Znth i days 0) = 70)))),
  (CharArray.full s (n + 1 ) ((@app Z) (days) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((n - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n - 1 )) ”
.

Definition solver_safety_wit_4 :=
forall (days: (@list Z)) (s: Z) (n: Z)  (PreH1 : ((Znth 0 ((@app Z) (days) (((@cons Z) (0) ((@nil Z))))) 0) = 83)) (PreH2 : (((@Znth Z) (0) (days) (0)) = ((@Znth Z) (0) (((@app Z) (days) (((@cons Z) (0) ((@nil Z)))))) (0)))) (PreH3 : (((@Znth Z) ((n - 1 )) (days) (0)) = ((@Znth Z) ((n - 1 )) (((@app Z) (days) (((@cons Z) (0) ((@nil Z)))))) (0)))) (PreH4 : (n = ((@Zlength Z) (days)))) (PreH5 : (2 <= n)) (PreH6 : (n <= 100)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((Znth i days 0) = 83) \/ ((Znth i days 0) = 70)))),
  (CharArray.full s (n + 1 ) ((@app Z) (days) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_5 :=
forall (days: (@list Z)) (s: Z) (n: Z)  (PreH1 : ((Znth 0 ((@app Z) (days) (((@cons Z) (0) ((@nil Z))))) 0) = 83)) (PreH2 : (((@Znth Z) (0) (days) (0)) = ((@Znth Z) (0) (((@app Z) (days) (((@cons Z) (0) ((@nil Z)))))) (0)))) (PreH3 : (((@Znth Z) ((n - 1 )) (days) (0)) = ((@Znth Z) ((n - 1 )) (((@app Z) (days) (((@cons Z) (0) ((@nil Z)))))) (0)))) (PreH4 : (n = ((@Zlength Z) (days)))) (PreH5 : (2 <= n)) (PreH6 : (n <= 100)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((Znth i days 0) = 83) \/ ((Znth i days 0) = 70)))),
  (CharArray.full s (n + 1 ) ((@app Z) (days) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (70 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 70) ”
.

Definition solver_entail_wit_1 :=
(
forall (days: (@list Z)) (s: Z) (n: Z)  (PreH1 : (n = ((@Zlength Z) (days)))) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((Znth i days 0) = 83) \/ ((Znth i days 0) = 70)))),
  (CharArray.full s (n + 1 ) ((@app Z) (days) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ (((@Znth Z) (0) (days) (0)) = ((@Znth Z) (0) (((@app Z) (days) (((@cons Z) (0) ((@nil Z)))))) (0))) ”
  &&  “ (((@Znth Z) ((n - 1 )) (days) (0)) = ((@Znth Z) ((n - 1 )) (((@app Z) (days) (((@cons Z) (0) ((@nil Z)))))) (0))) ”
  &&  “ (n = ((@Zlength Z) (days))) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> (((Znth i days 0) = 83) \/ ((Znth i days 0) = 70))) ”
  &&  (CharArray.full s (n + 1 ) ((@app Z) (days) (((@cons Z) (0) ((@nil Z))))) )
) \/
(
forall (days: (@list Z)) (n: Z)  (PreH1 : (n = ((@Zlength Z) (days)))) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((Znth i days 0) = 83) \/ ((Znth i days 0) = 70)))),
  TT && emp 
|--
  “ (((@Znth Z) ((n - 1 )) (days) (0)) = ((@Znth Z) ((n - 1 )) (((@app Z) (days) (((@cons Z) (0) ((@nil Z)))))) (0))) ”
  &&  “ (((@Znth Z) (0) (days) (0)) = ((@Znth Z) (0) (((@app Z) (days) (((@cons Z) (0) ((@nil Z)))))) (0))) ”
  &&  emp
).

Definition solver_entail_wit_1_split_goal_1 :=
forall (days: (@list Z)) (n: Z)  (PreH1 : (n = ((@Zlength Z) (days)))) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((Znth i days 0) = 83) \/ ((Znth i days 0) = 70)))),
  (((@Znth Z) ((n - 1 )) (days) (0)) = ((@Znth Z) ((n - 1 )) (((@app Z) (days) (((@cons Z) (0) ((@nil Z)))))) (0)))
.

Definition solver_entail_wit_1_split_goal_2 :=
forall (days: (@list Z)) (n: Z)  (PreH1 : (n = ((@Zlength Z) (days)))) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((Znth i days 0) = 83) \/ ((Znth i days 0) = 70)))),
  (((@Znth Z) (0) (days) (0)) = ((@Znth Z) (0) (((@app Z) (days) (((@cons Z) (0) ((@nil Z)))))) (0)))
.

Definition solver_return_wit_1 :=
(
forall (days: (@list Z)) (s: Z) (n: Z)  (PreH1 : ((Znth 0 ((@app Z) (days) (((@cons Z) (0) ((@nil Z))))) 0) <> 83)) (PreH2 : (((@Znth Z) (0) (days) (0)) = ((@Znth Z) (0) (((@app Z) (days) (((@cons Z) (0) ((@nil Z)))))) (0)))) (PreH3 : (((@Znth Z) ((n - 1 )) (days) (0)) = ((@Znth Z) ((n - 1 )) (((@app Z) (days) (((@cons Z) (0) ((@nil Z)))))) (0)))) (PreH4 : (n = ((@Zlength Z) (days)))) (PreH5 : (2 <= n)) (PreH6 : (n <= 100)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((Znth i days 0) = 83) \/ ((Znth i days 0) = 70)))),
  (CharArray.full s (n + 1 ) ((@app Z) (days) (((@cons Z) (0) ((@nil Z))))) )
|--
  EX (answer: bool) ,
  “ (Spec days answer ) ”
  &&  “ (VerdictCode answer 0 ) ”
  &&  (CharArray.full s (n + 1 ) ((@app Z) (days) (((@cons Z) (0) ((@nil Z))))) )
) \/
(
forall (days: (@list Z)) (n: Z)  (PreH1 : ((Znth 0 ((@app Z) (days) (((@cons Z) (0) ((@nil Z))))) 0) <> 83)) (PreH2 : (((@Znth Z) (0) (days) (0)) = ((@Znth Z) (0) (((@app Z) (days) (((@cons Z) (0) ((@nil Z)))))) (0)))) (PreH3 : (((@Znth Z) ((n - 1 )) (days) (0)) = ((@Znth Z) ((n - 1 )) (((@app Z) (days) (((@cons Z) (0) ((@nil Z)))))) (0)))) (PreH4 : (n = ((@Zlength Z) (days)))) (PreH5 : (2 <= n)) (PreH6 : (n <= 100)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((Znth i days 0) = 83) \/ ((Znth i days 0) = 70)))),
  TT && emp 
|--
  EX (answer: bool) ,
  “ (Spec days answer ) ”
  &&  “ (VerdictCode answer 0 ) ”
  &&  emp
).

Definition solver_return_wit_2 :=
(
forall (days: (@list Z)) (s: Z) (n: Z)  (PreH1 : ((Znth (n - 1 ) ((@app Z) (days) (((@cons Z) (0) ((@nil Z))))) 0) = 70)) (PreH2 : ((Znth 0 ((@app Z) (days) (((@cons Z) (0) ((@nil Z))))) 0) = 83)) (PreH3 : (((@Znth Z) (0) (days) (0)) = ((@Znth Z) (0) (((@app Z) (days) (((@cons Z) (0) ((@nil Z)))))) (0)))) (PreH4 : (((@Znth Z) ((n - 1 )) (days) (0)) = ((@Znth Z) ((n - 1 )) (((@app Z) (days) (((@cons Z) (0) ((@nil Z)))))) (0)))) (PreH5 : (n = ((@Zlength Z) (days)))) (PreH6 : (2 <= n)) (PreH7 : (n <= 100)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((Znth i days 0) = 83) \/ ((Znth i days 0) = 70)))),
  (CharArray.full s (n + 1 ) ((@app Z) (days) (((@cons Z) (0) ((@nil Z))))) )
|--
  EX (answer: bool) ,
  “ (Spec days answer ) ”
  &&  “ (VerdictCode answer 1 ) ”
  &&  (CharArray.full s (n + 1 ) ((@app Z) (days) (((@cons Z) (0) ((@nil Z))))) )
) \/
(
forall (days: (@list Z)) (n: Z)  (PreH1 : ((Znth (n - 1 ) ((@app Z) (days) (((@cons Z) (0) ((@nil Z))))) 0) = 70)) (PreH2 : ((Znth 0 ((@app Z) (days) (((@cons Z) (0) ((@nil Z))))) 0) = 83)) (PreH3 : (((@Znth Z) (0) (days) (0)) = ((@Znth Z) (0) (((@app Z) (days) (((@cons Z) (0) ((@nil Z)))))) (0)))) (PreH4 : (((@Znth Z) ((n - 1 )) (days) (0)) = ((@Znth Z) ((n - 1 )) (((@app Z) (days) (((@cons Z) (0) ((@nil Z)))))) (0)))) (PreH5 : (n = ((@Zlength Z) (days)))) (PreH6 : (2 <= n)) (PreH7 : (n <= 100)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((Znth i days 0) = 83) \/ ((Znth i days 0) = 70)))),
  TT && emp 
|--
  EX (answer: bool) ,
  “ (Spec days answer ) ”
  &&  “ (VerdictCode answer 1 ) ”
  &&  emp
).

Definition solver_return_wit_3 :=
(
forall (days: (@list Z)) (s: Z) (n: Z)  (PreH1 : ((Znth (n - 1 ) ((@app Z) (days) (((@cons Z) (0) ((@nil Z))))) 0) <> 70)) (PreH2 : ((Znth 0 ((@app Z) (days) (((@cons Z) (0) ((@nil Z))))) 0) = 83)) (PreH3 : (((@Znth Z) (0) (days) (0)) = ((@Znth Z) (0) (((@app Z) (days) (((@cons Z) (0) ((@nil Z)))))) (0)))) (PreH4 : (((@Znth Z) ((n - 1 )) (days) (0)) = ((@Znth Z) ((n - 1 )) (((@app Z) (days) (((@cons Z) (0) ((@nil Z)))))) (0)))) (PreH5 : (n = ((@Zlength Z) (days)))) (PreH6 : (2 <= n)) (PreH7 : (n <= 100)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((Znth i days 0) = 83) \/ ((Znth i days 0) = 70)))),
  (CharArray.full s (n + 1 ) ((@app Z) (days) (((@cons Z) (0) ((@nil Z))))) )
|--
  EX (answer: bool) ,
  “ (Spec days answer ) ”
  &&  “ (VerdictCode answer 0 ) ”
  &&  (CharArray.full s (n + 1 ) ((@app Z) (days) (((@cons Z) (0) ((@nil Z))))) )
) \/
(
forall (days: (@list Z)) (n: Z)  (PreH1 : ((Znth (n - 1 ) ((@app Z) (days) (((@cons Z) (0) ((@nil Z))))) 0) <> 70)) (PreH2 : ((Znth 0 ((@app Z) (days) (((@cons Z) (0) ((@nil Z))))) 0) = 83)) (PreH3 : (((@Znth Z) (0) (days) (0)) = ((@Znth Z) (0) (((@app Z) (days) (((@cons Z) (0) ((@nil Z)))))) (0)))) (PreH4 : (((@Znth Z) ((n - 1 )) (days) (0)) = ((@Znth Z) ((n - 1 )) (((@app Z) (days) (((@cons Z) (0) ((@nil Z)))))) (0)))) (PreH5 : (n = ((@Zlength Z) (days)))) (PreH6 : (2 <= n)) (PreH7 : (n <= 100)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((Znth i days 0) = 83) \/ ((Znth i days 0) = 70)))),
  TT && emp 
|--
  EX (answer: bool) ,
  “ (Spec days answer ) ”
  &&  “ (VerdictCode answer 0 ) ”
  &&  emp
).

Definition solver_partial_solve_wit_1 :=
forall (days: (@list Z)) (s: Z) (n: Z)  (PreH1 : (((@Znth Z) (0) (days) (0)) = ((@Znth Z) (0) (((@app Z) (days) (((@cons Z) (0) ((@nil Z)))))) (0)))) (PreH2 : (((@Znth Z) ((n - 1 )) (days) (0)) = ((@Znth Z) ((n - 1 )) (((@app Z) (days) (((@cons Z) (0) ((@nil Z)))))) (0)))) (PreH3 : (n = ((@Zlength Z) (days)))) (PreH4 : (2 <= n)) (PreH5 : (n <= 100)) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((Znth i days 0) = 83) \/ ((Znth i days 0) = 70)))),
  (CharArray.full s (n + 1 ) ((@app Z) (days) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ (((@Znth Z) (0) (days) (0)) = ((@Znth Z) (0) (((@app Z) (days) (((@cons Z) (0) ((@nil Z)))))) (0))) ”
  &&  “ (((@Znth Z) ((n - 1 )) (days) (0)) = ((@Znth Z) ((n - 1 )) (((@app Z) (days) (((@cons Z) (0) ((@nil Z)))))) (0))) ”
  &&  “ (n = ((@Zlength Z) (days))) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> (((Znth i days 0) = 83) \/ ((Znth i days 0) = 70))) ”
  &&  (((s + (0 * sizeof(CHAR)))) # Char  |-> (Znth 0 ((@app Z) (days) (((@cons Z) (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i s 0 0 (n + 1 ) ((@app Z) (days) (((@cons Z) (0) ((@nil Z))))) )
.

Definition solver_partial_solve_wit_2 :=
forall (days: (@list Z)) (s: Z) (n: Z)  (PreH1 : ((Znth 0 ((@app Z) (days) (((@cons Z) (0) ((@nil Z))))) 0) = 83)) (PreH2 : (((@Znth Z) (0) (days) (0)) = ((@Znth Z) (0) (((@app Z) (days) (((@cons Z) (0) ((@nil Z)))))) (0)))) (PreH3 : (((@Znth Z) ((n - 1 )) (days) (0)) = ((@Znth Z) ((n - 1 )) (((@app Z) (days) (((@cons Z) (0) ((@nil Z)))))) (0)))) (PreH4 : (n = ((@Zlength Z) (days)))) (PreH5 : (2 <= n)) (PreH6 : (n <= 100)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((Znth i days 0) = 83) \/ ((Znth i days 0) = 70)))),
  (CharArray.full s (n + 1 ) ((@app Z) (days) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ ((Znth 0 ((@app Z) (days) (((@cons Z) (0) ((@nil Z))))) 0) = 83) ”
  &&  “ (((@Znth Z) (0) (days) (0)) = ((@Znth Z) (0) (((@app Z) (days) (((@cons Z) (0) ((@nil Z)))))) (0))) ”
  &&  “ (((@Znth Z) ((n - 1 )) (days) (0)) = ((@Znth Z) ((n - 1 )) (((@app Z) (days) (((@cons Z) (0) ((@nil Z)))))) (0))) ”
  &&  “ (n = ((@Zlength Z) (days))) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> (((Znth i days 0) = 83) \/ ((Znth i days 0) = 70))) ”
  &&  (((s + ((n - 1 ) * sizeof(CHAR)))) # Char  |-> (Znth (n - 1 ) ((@app Z) (days) (((@cons Z) (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i s (n - 1 ) 0 (n + 1 ) ((@app Z) (days) (((@cons Z) (0) ((@nil Z))))) )
.

Module Type VC_Correct.


Axiom proof_of_solver_safety_wit_1 : solver_safety_wit_1.
Axiom proof_of_solver_safety_wit_2 : solver_safety_wit_2.
Axiom proof_of_solver_safety_wit_3 : solver_safety_wit_3.
Axiom proof_of_solver_safety_wit_4 : solver_safety_wit_4.
Axiom proof_of_solver_safety_wit_5 : solver_safety_wit_5.
Axiom proof_of_solver_entail_wit_1 : solver_entail_wit_1.
Axiom proof_of_solver_return_wit_1 : solver_return_wit_1.
Axiom proof_of_solver_return_wit_2 : solver_return_wit_2.
Axiom proof_of_solver_return_wit_3 : solver_return_wit_3.
Axiom proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1.
Axiom proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2.

End VC_Correct.
