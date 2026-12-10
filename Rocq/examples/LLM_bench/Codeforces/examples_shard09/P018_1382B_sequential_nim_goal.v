From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P018_1382B_sequential_nim_lib.
Local Open Scope sac.

Module Specs.
Module solver.
Definition default : naive_C_Rules.Spec ([ * i32; i32], i32)%ctype :=
  fun F =>
ALL (piles: (@list Z)),
HoareFun ([ * i32; i32], i32)%ctype
  (fun '((_ as a), (_ as n)) =>
  (“ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i piles 0)) /\ ((Znth i piles 0) <= 1000000000))) ”
  &&  “ (n = ((@Zlength Z) (piles))) ”
  &&  (IntArray.full a n piles )))
  (fun '((_ as a), (_ as n)) retval =>
  (EX (out: Z) ,
  “ (Spec piles out ) ”
  &&  “ (SolverReturnBridge out retval ) ”
  &&  (IntArray.full a n piles )))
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
forall (piles: (@list Z)) (a: Z) (n: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i piles 0)) /\ ((Znth i piles 0) <= 1000000000)))) (PreH4 : (n = ((@Zlength Z) (piles)))),
  ((( &( "c" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.full a n piles )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_2 :=
forall (piles: (@list Z)) (a: Z) (n: Z) (c: Z)  (PreH1 : (c < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (piles)))) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i piles 0)) /\ ((Znth i piles 0) <= 1000000000)))) (PreH6 : (0 <= c)) (PreH7 : (c <= n)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < c)) -> ((Znth i piles 0) = 1))),
  (IntArray.full a n piles )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Int  |-> c)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_3 :=
forall (piles: (@list Z)) (a: Z) (n: Z) (c: Z)  (PreH1 : ((Znth c piles 0) = 1)) (PreH2 : (c < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Z) (piles)))) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i piles 0)) /\ ((Znth i piles 0) <= 1000000000)))) (PreH7 : (0 <= c)) (PreH8 : (c <= n)) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < c)) -> ((Znth i piles 0) = 1))),
  (IntArray.full a n piles )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Int  |-> c)
|--
  “ ((c + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (c + 1 )) ”
.

Definition solver_safety_wit_4 :=
forall (piles: (@list Z)) (a: Z) (n: Z) (c: Z)  (PreH1 : ((Znth c piles 0) = 1)) (PreH2 : (c < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Z) (piles)))) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i piles 0)) /\ ((Znth i piles 0) <= 1000000000)))) (PreH7 : (0 <= c)) (PreH8 : (c <= n)) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < c)) -> ((Znth i piles 0) = 1))),
  (IntArray.full a n piles )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Int  |-> c)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_5 :=
forall (piles: (@list Z)) (a: Z) (n: Z) (c: Z)  (PreH1 : (c = n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (piles)))) (PreH5 : (0 <= c)) (PreH6 : (c <= n)) (PreH7 : (LeadingOnes piles c )),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  (IntArray.full a n piles )
|--
  “ ((n <> (INT_MIN)) \/ (2 <> (-1))) ”
  &&  “ (2 <> 0) ”
.

Definition solver_safety_wit_6 :=
forall (piles: (@list Z)) (a: Z) (n: Z) (c: Z)  (PreH1 : (c = n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (piles)))) (PreH5 : (0 <= c)) (PreH6 : (c <= n)) (PreH7 : (LeadingOnes piles c )),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  (IntArray.full a n piles )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_7 :=
forall (piles: (@list Z)) (a: Z) (n: Z) (c: Z)  (PreH1 : (c = n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (piles)))) (PreH5 : (0 <= c)) (PreH6 : (c <= n)) (PreH7 : (LeadingOnes piles c )),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  (IntArray.full a n piles )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_8 :=
forall (piles: (@list Z)) (a: Z) (n: Z) (c: Z)  (PreH1 : (c <> n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (piles)))) (PreH5 : (0 <= c)) (PreH6 : (c <= n)) (PreH7 : (LeadingOnes piles c )),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  (IntArray.full a n piles )
|--
  “ ((c <> (INT_MIN)) \/ (2 <> (-1))) ”
  &&  “ (2 <> 0) ”
.

Definition solver_safety_wit_9 :=
forall (piles: (@list Z)) (a: Z) (n: Z) (c: Z)  (PreH1 : (c <> n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (piles)))) (PreH5 : (0 <= c)) (PreH6 : (c <= n)) (PreH7 : (LeadingOnes piles c )),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  (IntArray.full a n piles )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_10 :=
forall (piles: (@list Z)) (a: Z) (n: Z) (c: Z)  (PreH1 : (c <> n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (piles)))) (PreH5 : (0 <= c)) (PreH6 : (c <= n)) (PreH7 : (LeadingOnes piles c )),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  (IntArray.full a n piles )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_entail_wit_1 :=
(
forall (piles: (@list Z)) (a: Z) (n: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i piles 0)) /\ ((Znth i piles 0) <= 1000000000)))) (PreH4 : (n = ((@Zlength Z) (piles)))),
  (IntArray.full a n piles )
|--
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (piles))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i piles 0)) /\ ((Znth i piles 0) <= 1000000000))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < 0)) -> ((Znth i piles 0) = 1)) ”
  &&  (IntArray.full a n piles )
) \/
(
forall (piles: (@list Z)) (n: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i piles 0)) /\ ((Znth i piles 0) <= 1000000000)))) (PreH4 : (n = ((@Zlength Z) (piles)))),
  TT && emp 
|--
  “ forall (i : Z), (((0 <= i) /\ (i < 0)) -> ((Znth i piles 0) = 1)) ”
  &&  emp
).

Definition solver_entail_wit_1_split_goal_1 :=
forall (piles: (@list Z)) (n: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i piles 0)) /\ ((Znth i piles 0) <= 1000000000)))) (PreH4 : (n = ((@Zlength Z) (piles)))),
  forall (i : Z), (((0 <= i) /\ (i < 0)) -> ((Znth i piles 0) = 1))
.

Definition solver_entail_wit_2 :=
forall (piles: (@list Z)) (a: Z) (n: Z) (c: Z)  (PreH1 : ((Znth c piles 0) = 1)) (PreH2 : (c < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Z) (piles)))) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i piles 0)) /\ ((Znth i piles 0) <= 1000000000)))) (PreH7 : (0 <= c)) (PreH8 : (c <= n)) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < c)) -> ((Znth i piles 0) = 1))),
  (IntArray.full a n piles )
|--
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (piles))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i piles 0)) /\ ((Znth i piles 0) <= 1000000000))) ”
  &&  “ (0 <= (c + 1 )) ”
  &&  “ ((c + 1 ) <= n) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < (c + 1 ))) -> ((Znth i piles 0) = 1)) ”
  &&  (IntArray.full a n piles )
.

Definition solver_entail_wit_3_1 :=
(
forall (piles: (@list Z)) (a: Z) (n: Z) (c: Z)  (PreH1 : (c >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (piles)))) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i piles 0)) /\ ((Znth i piles 0) <= 1000000000)))) (PreH6 : (0 <= c)) (PreH7 : (c <= n)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < c)) -> ((Znth i piles 0) = 1))),
  (IntArray.full a n piles )
|--
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (piles))) ”
  &&  “ (0 <= c) ”
  &&  “ (c <= n) ”
  &&  “ (LeadingOnes piles c ) ”
  &&  (IntArray.full a n piles )
) \/
(
forall (piles: (@list Z)) (n: Z) (c: Z)  (PreH1 : (c >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (piles)))) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i piles 0)) /\ ((Znth i piles 0) <= 1000000000)))) (PreH6 : (0 <= c)) (PreH7 : (c <= n)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < c)) -> ((Znth i piles 0) = 1))),
  TT && emp 
|--
  “ (LeadingOnes piles c ) ”
  &&  emp
).

Definition solver_entail_wit_3_1_split_goal_1 :=
forall (piles: (@list Z)) (n: Z) (c: Z)  (PreH1 : (c >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (piles)))) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i piles 0)) /\ ((Znth i piles 0) <= 1000000000)))) (PreH6 : (0 <= c)) (PreH7 : (c <= n)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < c)) -> ((Znth i piles 0) = 1))),
  (LeadingOnes piles c )
.

Definition solver_entail_wit_3_2 :=
(
forall (piles: (@list Z)) (a: Z) (n: Z) (c: Z)  (PreH1 : ((Znth c piles 0) <> 1)) (PreH2 : (c < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Z) (piles)))) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i piles 0)) /\ ((Znth i piles 0) <= 1000000000)))) (PreH7 : (0 <= c)) (PreH8 : (c <= n)) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < c)) -> ((Znth i piles 0) = 1))),
  (IntArray.full a n piles )
|--
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (piles))) ”
  &&  “ (0 <= c) ”
  &&  “ (c <= n) ”
  &&  “ (LeadingOnes piles c ) ”
  &&  (IntArray.full a n piles )
) \/
(
forall (piles: (@list Z)) (n: Z) (c: Z)  (PreH1 : ((Znth c piles 0) <> 1)) (PreH2 : (c < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Z) (piles)))) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i piles 0)) /\ ((Znth i piles 0) <= 1000000000)))) (PreH7 : (0 <= c)) (PreH8 : (c <= n)) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < c)) -> ((Znth i piles 0) = 1))),
  TT && emp 
|--
  “ (LeadingOnes piles c ) ”
  &&  emp
).

Definition solver_entail_wit_3_2_split_goal_1 :=
forall (piles: (@list Z)) (n: Z) (c: Z)  (PreH1 : ((Znth c piles 0) <> 1)) (PreH2 : (c < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Z) (piles)))) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i piles 0)) /\ ((Znth i piles 0) <= 1000000000)))) (PreH7 : (0 <= c)) (PreH8 : (c <= n)) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < c)) -> ((Znth i piles 0) = 1))),
  (LeadingOnes piles c )
.

Definition solver_return_wit_1 :=
(
forall (piles: (@list Z)) (a: Z) (n: Z) (c: Z)  (PreH1 : ((c % ( 2 ) ) <> 0)) (PreH2 : (c <> n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Z) (piles)))) (PreH6 : (0 <= c)) (PreH7 : (c <= n)) (PreH8 : (LeadingOnes piles c )),
  (IntArray.full a n piles )
|--
  EX (out: Z) ,
  “ (Spec piles out ) ”
  &&  “ (SolverReturnBridge out 0 ) ”
  &&  (IntArray.full a n piles )
) \/
(
forall (piles: (@list Z)) (n: Z) (c: Z)  (PreH1 : ((c % ( 2 ) ) <> 0)) (PreH2 : (c <> n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Z) (piles)))) (PreH6 : (0 <= c)) (PreH7 : (c <= n)) (PreH8 : (LeadingOnes piles c )),
  TT && emp 
|--
  EX (out: Z) ,
  “ (Spec piles out ) ”
  &&  “ (SolverReturnBridge out 0 ) ”
  &&  emp
).

Definition solver_return_wit_2 :=
(
forall (piles: (@list Z)) (a: Z) (n: Z) (c: Z)  (PreH1 : ((c % ( 2 ) ) = 0)) (PreH2 : (c <> n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Z) (piles)))) (PreH6 : (0 <= c)) (PreH7 : (c <= n)) (PreH8 : (LeadingOnes piles c )),
  (IntArray.full a n piles )
|--
  EX (out: Z) ,
  “ (Spec piles out ) ”
  &&  “ (SolverReturnBridge out 1 ) ”
  &&  (IntArray.full a n piles )
) \/
(
forall (piles: (@list Z)) (n: Z) (c: Z)  (PreH1 : ((c % ( 2 ) ) = 0)) (PreH2 : (c <> n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Z) (piles)))) (PreH6 : (0 <= c)) (PreH7 : (c <= n)) (PreH8 : (LeadingOnes piles c )),
  TT && emp 
|--
  EX (out: Z) ,
  “ (Spec piles out ) ”
  &&  “ (SolverReturnBridge out 1 ) ”
  &&  emp
).

Definition solver_return_wit_3 :=
(
forall (piles: (@list Z)) (a: Z) (n: Z) (c: Z)  (PreH1 : ((n % ( 2 ) ) <> 1)) (PreH2 : (c = n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Z) (piles)))) (PreH6 : (0 <= c)) (PreH7 : (c <= n)) (PreH8 : (LeadingOnes piles c )),
  (IntArray.full a n piles )
|--
  EX (out: Z) ,
  “ (Spec piles out ) ”
  &&  “ (SolverReturnBridge out 0 ) ”
  &&  (IntArray.full a n piles )
) \/
(
forall (piles: (@list Z)) (n: Z) (c: Z)  (PreH1 : ((n % ( 2 ) ) <> 1)) (PreH2 : (c = n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Z) (piles)))) (PreH6 : (0 <= c)) (PreH7 : (c <= n)) (PreH8 : (LeadingOnes piles c )),
  TT && emp 
|--
  EX (out: Z) ,
  “ (Spec piles out ) ”
  &&  “ (SolverReturnBridge out 0 ) ”
  &&  emp
).

Definition solver_return_wit_4 :=
(
forall (piles: (@list Z)) (a: Z) (n: Z) (c: Z)  (PreH1 : ((n % ( 2 ) ) = 1)) (PreH2 : (c = n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Z) (piles)))) (PreH6 : (0 <= c)) (PreH7 : (c <= n)) (PreH8 : (LeadingOnes piles c )),
  (IntArray.full a n piles )
|--
  EX (out: Z) ,
  “ (Spec piles out ) ”
  &&  “ (SolverReturnBridge out 1 ) ”
  &&  (IntArray.full a n piles )
) \/
(
forall (piles: (@list Z)) (n: Z) (c: Z)  (PreH1 : ((n % ( 2 ) ) = 1)) (PreH2 : (c = n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Z) (piles)))) (PreH6 : (0 <= c)) (PreH7 : (c <= n)) (PreH8 : (LeadingOnes piles c )),
  TT && emp 
|--
  EX (out: Z) ,
  “ (Spec piles out ) ”
  &&  “ (SolverReturnBridge out 1 ) ”
  &&  emp
).

Definition solver_partial_solve_wit_1 :=
forall (piles: (@list Z)) (a: Z) (n: Z) (c: Z)  (PreH1 : (c < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (piles)))) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i piles 0)) /\ ((Znth i piles 0) <= 1000000000)))) (PreH6 : (0 <= c)) (PreH7 : (c <= n)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < c)) -> ((Znth i piles 0) = 1))),
  (IntArray.full a n piles )
|--
  “ (c < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (piles))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i piles 0)) /\ ((Znth i piles 0) <= 1000000000))) ”
  &&  “ (0 <= c) ”
  &&  “ (c <= n) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < c)) -> ((Znth i piles 0) = 1)) ”
  &&  (((a + (c * sizeof(INT)))) # Int  |-> (Znth c piles 0))
  **  (IntArray.missing_i a c 0 n piles )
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
Axiom proof_of_solver_entail_wit_2 : solver_entail_wit_2.
Axiom proof_of_solver_entail_wit_3_1 : solver_entail_wit_3_1.
Axiom proof_of_solver_entail_wit_3_2 : solver_entail_wit_3_2.
Axiom proof_of_solver_return_wit_1 : solver_return_wit_1.
Axiom proof_of_solver_return_wit_2 : solver_return_wit_2.
Axiom proof_of_solver_return_wit_3 : solver_return_wit_3.
Axiom proof_of_solver_return_wit_4 : solver_return_wit_4.
Axiom proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1.

End VC_Correct.
