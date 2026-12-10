From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P003_1763A_absolute_maximization_lib.
Local Open Scope sac.

Module Specs.
Module solver.
Definition default : naive_C_Rules.Spec ([ * i32; i32], i32)%ctype :=
  fun F =>
ALL (input: (@list Z)),
HoareFun ([ * i32; i32], i32)%ctype
  (fun '((_ as a), (_ as n)) =>
  (“ (n = ((@Zlength Z) (input))) ”
  &&  “ (3 <= ((@Zlength Z) (input))) ”
  &&  “ (((@Zlength Z) (input)) <= 512) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (input)))) -> ((0 <= (Znth i input 0)) /\ ((Znth i input 0) < 1024))) ”
  &&  (IntArray.full a n input )
  **  (IntArray.undef_seg a n 512 )))
  (fun '((_ as a), (_ as n)) retval =>
  (“ (Spec input retval ) ”
  &&  (IntArray.full a n input )
  **  (IntArray.undef_seg a n 512 )))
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
forall (input: (@list Z)) (a: Z) (n: Z)  (PreH1 : (n = ((@Zlength Z) (input)))) (PreH2 : (3 <= ((@Zlength Z) (input)))) (PreH3 : (((@Zlength Z) (input)) <= 512)) (PreH4 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (input)))) -> ((0 <= (Znth i input 0)) /\ ((Znth i input 0) < 1024)))),
  ((( &( "all_and" ) )) # Int  |->_)
  **  ((( &( "all_or" ) )) # Int  |-> 0)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.full a n input )
  **  (IntArray.undef_seg a n 512 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_2 :=
forall (input: (@list Z)) (a: Z) (n: Z)  (PreH1 : (n = ((@Zlength Z) (input)))) (PreH2 : (3 <= ((@Zlength Z) (input)))) (PreH3 : (((@Zlength Z) (input)) <= 512)) (PreH4 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (input)))) -> ((0 <= (Znth i input 0)) /\ ((Znth i input 0) < 1024)))),
  ((( &( "all_or" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.full a n input )
  **  (IntArray.undef_seg a n 512 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_3 :=
forall (input: (@list Z)) (a: Z) (n: Z)  (PreH1 : (n = ((@Zlength Z) (input)))) (PreH2 : (3 <= ((@Zlength Z) (input)))) (PreH3 : (((@Zlength Z) (input)) <= 512)) (PreH4 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (input)))) -> ((0 <= (Znth i input 0)) /\ ((Znth i input 0) < 1024)))),
  ((( &( "i" ) )) # Int  |->_)
  **  (IntArray.full a n input )
  **  ((( &( "all_and" ) )) # Int  |-> (Znth 0 input 0))
  **  ((( &( "all_or" ) )) # Int  |-> 0)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.undef_seg a n 512 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_4 :=
forall (input: (@list Z)) (a: Z) (n: Z) (i: Z) (all_or: Z) (all_and: Z)  (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Z) (input)))) (PreH3 : (3 <= n)) (PreH4 : (n <= 512)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k input 0)) /\ ((Znth k input 0) < 1024)))) (PreH8 : (0 <= all_or)) (PreH9 : (all_or < 1024)) (PreH10 : (0 <= all_and)) (PreH11 : (all_and < 1024)) (PreH12 : (BitwiseScanState input i all_or all_and )),
  (IntArray.full a n input )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "all_or" ) )) # Int  |-> (Z.lor all_or (Znth i input 0)))
  **  ((( &( "all_and" ) )) # Int  |-> (Z.land all_and (Znth i input 0)))
  **  (IntArray.undef_seg a n 512 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_5 :=
forall (input: (@list Z)) (a: Z) (n: Z) (i: Z) (all_or: Z) (all_and: Z)  (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Z) (input)))) (PreH3 : (3 <= n)) (PreH4 : (n <= 512)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k input 0)) /\ ((Znth k input 0) < 1024)))) (PreH8 : (0 <= all_or)) (PreH9 : (all_or < 1024)) (PreH10 : (0 <= all_and)) (PreH11 : (all_and < 1024)) (PreH12 : (BitwiseScanState input i all_or all_and )),
  (IntArray.full a n input )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "all_or" ) )) # Int  |-> (Z.lor all_or (Znth i input 0)))
  **  ((( &( "all_and" ) )) # Int  |-> (Z.land all_and (Znth i input 0)))
  **  (IntArray.undef_seg a n 512 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_6 :=
forall (input: (@list Z)) (a: Z) (n: Z) (i: Z) (all_or: Z) (all_and: Z)  (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Z) (input)))) (PreH3 : (3 <= n)) (PreH4 : (n <= 512)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k input 0)) /\ ((Znth k input 0) < 1024)))) (PreH8 : (0 <= all_or)) (PreH9 : (all_or < 1024)) (PreH10 : (0 <= all_and)) (PreH11 : (all_and < 1024)) (PreH12 : (BitwiseScanState input i all_or all_and )),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "all_or" ) )) # Int  |-> all_or)
  **  ((( &( "all_and" ) )) # Int  |-> all_and)
  **  (IntArray.full a n input )
  **  (IntArray.undef_seg a n 512 )
|--
  “ ((all_or - all_and ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (all_or - all_and )) ”
.

Definition solver_entail_wit_1 :=
(
forall (input: (@list Z)) (a: Z) (n: Z)  (PreH1 : (n = ((@Zlength Z) (input)))) (PreH2 : (3 <= ((@Zlength Z) (input)))) (PreH3 : (((@Zlength Z) (input)) <= 512)) (PreH4 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (input)))) -> ((0 <= (Znth i input 0)) /\ ((Znth i input 0) < 1024)))),
  (IntArray.full a n input )
  **  (IntArray.undef_seg a n 512 )
|--
  “ (n = ((@Zlength Z) (input))) ”
  &&  “ (3 <= n) ”
  &&  “ (n <= 512) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k input 0)) /\ ((Znth k input 0) < 1024))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 < 1024) ”
  &&  “ (0 <= (Znth 0 input 0)) ”
  &&  “ ((Znth 0 input 0) < 1024) ”
  &&  “ (BitwiseScanState input 0 0 (Znth 0 input 0) ) ”
  &&  (IntArray.full a n input )
  **  (IntArray.undef_seg a n 512 )
) \/
(
forall (input: (@list Z)) (n: Z)  (PreH1 : (n = ((@Zlength Z) (input)))) (PreH2 : (3 <= ((@Zlength Z) (input)))) (PreH3 : (((@Zlength Z) (input)) <= 512)) (PreH4 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (input)))) -> ((0 <= (Znth i input 0)) /\ ((Znth i input 0) < 1024)))),
  TT && emp 
|--
  “ (BitwiseScanState input 0 0 (Znth 0 input 0) ) ”
  &&  emp
).

Definition solver_entail_wit_1_split_goal_1 :=
forall (input: (@list Z)) (n: Z)  (PreH1 : (n = ((@Zlength Z) (input)))) (PreH2 : (3 <= ((@Zlength Z) (input)))) (PreH3 : (((@Zlength Z) (input)) <= 512)) (PreH4 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (input)))) -> ((0 <= (Znth i input 0)) /\ ((Znth i input 0) < 1024)))),
  (BitwiseScanState input 0 0 (Znth 0 input 0) )
.

Definition solver_entail_wit_2 :=
(
forall (input: (@list Z)) (a: Z) (n: Z) (i: Z) (all_or: Z) (all_and: Z)  (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Z) (input)))) (PreH3 : (3 <= n)) (PreH4 : (n <= 512)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k input 0)) /\ ((Znth k input 0) < 1024)))) (PreH8 : (0 <= all_or)) (PreH9 : (all_or < 1024)) (PreH10 : (0 <= all_and)) (PreH11 : (all_and < 1024)) (PreH12 : (BitwiseScanState input i all_or all_and )),
  (IntArray.full a n input )
  **  (IntArray.undef_seg a n 512 )
|--
  “ (n = ((@Zlength Z) (input))) ”
  &&  “ (3 <= n) ”
  &&  “ (n <= 512) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k input 0)) /\ ((Znth k input 0) < 1024))) ”
  &&  “ (0 <= (Z.lor all_or (Znth i input 0))) ”
  &&  “ ((Z.lor all_or (Znth i input 0)) < 1024) ”
  &&  “ (0 <= (Z.land all_and (Znth i input 0))) ”
  &&  “ ((Z.land all_and (Znth i input 0)) < 1024) ”
  &&  “ (BitwiseScanState input (i + 1 ) (Z.lor all_or (Znth i input 0)) (Z.land all_and (Znth i input 0)) ) ”
  &&  (IntArray.full a n input )
  **  (IntArray.undef_seg a n 512 )
) \/
(
forall (input: (@list Z)) (n: Z) (i: Z) (all_or: Z) (all_and: Z)  (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Z) (input)))) (PreH3 : (3 <= n)) (PreH4 : (n <= 512)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k input 0)) /\ ((Znth k input 0) < 1024)))) (PreH8 : (0 <= all_or)) (PreH9 : (all_or < 1024)) (PreH10 : (0 <= all_and)) (PreH11 : (all_and < 1024)) (PreH12 : (BitwiseScanState input i all_or all_and )),
  TT && emp 
|--
  “ (BitwiseScanState input (i + 1 ) (Z.lor all_or (Znth i input 0)) (Z.land all_and (Znth i input 0)) ) ”
  &&  “ ((Z.land all_and (Znth i input 0)) < 1024) ”
  &&  “ (0 <= (Z.land all_and (Znth i input 0))) ”
  &&  “ ((Z.lor all_or (Znth i input 0)) < 1024) ”
  &&  “ (0 <= (Z.lor all_or (Znth i input 0))) ”
  &&  emp
).

Definition solver_entail_wit_2_split_goal_1 :=
forall (input: (@list Z)) (n: Z) (i: Z) (all_or: Z) (all_and: Z)  (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Z) (input)))) (PreH3 : (3 <= n)) (PreH4 : (n <= 512)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k input 0)) /\ ((Znth k input 0) < 1024)))) (PreH8 : (0 <= all_or)) (PreH9 : (all_or < 1024)) (PreH10 : (0 <= all_and)) (PreH11 : (all_and < 1024)) (PreH12 : (BitwiseScanState input i all_or all_and )),
  (BitwiseScanState input (i + 1 ) (Z.lor all_or (Znth i input 0)) (Z.land all_and (Znth i input 0)) )
.

Definition solver_entail_wit_2_split_goal_2 :=
forall (input: (@list Z)) (n: Z) (i: Z) (all_or: Z) (all_and: Z)  (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Z) (input)))) (PreH3 : (3 <= n)) (PreH4 : (n <= 512)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k input 0)) /\ ((Znth k input 0) < 1024)))) (PreH8 : (0 <= all_or)) (PreH9 : (all_or < 1024)) (PreH10 : (0 <= all_and)) (PreH11 : (all_and < 1024)) (PreH12 : (BitwiseScanState input i all_or all_and )),
  ((Z.land all_and (Znth i input 0)) < 1024)
.

Definition solver_entail_wit_2_split_goal_3 :=
forall (input: (@list Z)) (n: Z) (i: Z) (all_or: Z) (all_and: Z)  (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Z) (input)))) (PreH3 : (3 <= n)) (PreH4 : (n <= 512)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k input 0)) /\ ((Znth k input 0) < 1024)))) (PreH8 : (0 <= all_or)) (PreH9 : (all_or < 1024)) (PreH10 : (0 <= all_and)) (PreH11 : (all_and < 1024)) (PreH12 : (BitwiseScanState input i all_or all_and )),
  (0 <= (Z.land all_and (Znth i input 0)))
.

Definition solver_entail_wit_2_split_goal_4 :=
forall (input: (@list Z)) (n: Z) (i: Z) (all_or: Z) (all_and: Z)  (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Z) (input)))) (PreH3 : (3 <= n)) (PreH4 : (n <= 512)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k input 0)) /\ ((Znth k input 0) < 1024)))) (PreH8 : (0 <= all_or)) (PreH9 : (all_or < 1024)) (PreH10 : (0 <= all_and)) (PreH11 : (all_and < 1024)) (PreH12 : (BitwiseScanState input i all_or all_and )),
  ((Z.lor all_or (Znth i input 0)) < 1024)
.

Definition solver_entail_wit_2_split_goal_5 :=
forall (input: (@list Z)) (n: Z) (i: Z) (all_or: Z) (all_and: Z)  (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Z) (input)))) (PreH3 : (3 <= n)) (PreH4 : (n <= 512)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k input 0)) /\ ((Znth k input 0) < 1024)))) (PreH8 : (0 <= all_or)) (PreH9 : (all_or < 1024)) (PreH10 : (0 <= all_and)) (PreH11 : (all_and < 1024)) (PreH12 : (BitwiseScanState input i all_or all_and )),
  (0 <= (Z.lor all_or (Znth i input 0)))
.

Definition solver_return_wit_1 :=
(
forall (input: (@list Z)) (a: Z) (n: Z) (i: Z) (all_or: Z) (all_and: Z)  (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Z) (input)))) (PreH3 : (3 <= n)) (PreH4 : (n <= 512)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k input 0)) /\ ((Znth k input 0) < 1024)))) (PreH8 : (0 <= all_or)) (PreH9 : (all_or < 1024)) (PreH10 : (0 <= all_and)) (PreH11 : (all_and < 1024)) (PreH12 : (BitwiseScanState input i all_or all_and )),
  (IntArray.full a n input )
  **  (IntArray.undef_seg a n 512 )
|--
  “ (Spec input (all_or - all_and ) ) ”
  &&  (IntArray.full a n input )
  **  (IntArray.undef_seg a n 512 )
) \/
(
forall (input: (@list Z)) (n: Z) (i: Z) (all_or: Z) (all_and: Z)  (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Z) (input)))) (PreH3 : (3 <= n)) (PreH4 : (n <= 512)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k input 0)) /\ ((Znth k input 0) < 1024)))) (PreH8 : (0 <= all_or)) (PreH9 : (all_or < 1024)) (PreH10 : (0 <= all_and)) (PreH11 : (all_and < 1024)) (PreH12 : (BitwiseScanState input i all_or all_and )),
  TT && emp 
|--
  “ (Spec input (all_or - all_and ) ) ”
  &&  emp
).

Definition solver_return_wit_1_split_goal_1 :=
forall (input: (@list Z)) (n: Z) (i: Z) (all_or: Z) (all_and: Z)  (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Z) (input)))) (PreH3 : (3 <= n)) (PreH4 : (n <= 512)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k input 0)) /\ ((Znth k input 0) < 1024)))) (PreH8 : (0 <= all_or)) (PreH9 : (all_or < 1024)) (PreH10 : (0 <= all_and)) (PreH11 : (all_and < 1024)) (PreH12 : (BitwiseScanState input i all_or all_and )),
  (Spec input (all_or - all_and ) )
.

Definition solver_partial_solve_wit_1 :=
forall (input: (@list Z)) (a: Z) (n: Z)  (PreH1 : (n = ((@Zlength Z) (input)))) (PreH2 : (3 <= ((@Zlength Z) (input)))) (PreH3 : (((@Zlength Z) (input)) <= 512)) (PreH4 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (input)))) -> ((0 <= (Znth i input 0)) /\ ((Znth i input 0) < 1024)))),
  (IntArray.full a n input )
  **  (IntArray.undef_seg a n 512 )
|--
  “ (n = ((@Zlength Z) (input))) ”
  &&  “ (3 <= ((@Zlength Z) (input))) ”
  &&  “ (((@Zlength Z) (input)) <= 512) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (input)))) -> ((0 <= (Znth i input 0)) /\ ((Znth i input 0) < 1024))) ”
  &&  (((a + (0 * sizeof(INT)))) # Int  |-> (Znth 0 input 0))
  **  (IntArray.missing_i a 0 0 n input )
  **  (IntArray.undef_seg a n 512 )
.

Definition solver_partial_solve_wit_2 :=
forall (input: (@list Z)) (a: Z) (n: Z) (i: Z) (all_or: Z) (all_and: Z)  (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Z) (input)))) (PreH3 : (3 <= n)) (PreH4 : (n <= 512)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k input 0)) /\ ((Znth k input 0) < 1024)))) (PreH8 : (0 <= all_or)) (PreH9 : (all_or < 1024)) (PreH10 : (0 <= all_and)) (PreH11 : (all_and < 1024)) (PreH12 : (BitwiseScanState input i all_or all_and )),
  (IntArray.full a n input )
  **  (IntArray.undef_seg a n 512 )
|--
  “ (i < n) ”
  &&  “ (n = ((@Zlength Z) (input))) ”
  &&  “ (3 <= n) ”
  &&  “ (n <= 512) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k input 0)) /\ ((Znth k input 0) < 1024))) ”
  &&  “ (0 <= all_or) ”
  &&  “ (all_or < 1024) ”
  &&  “ (0 <= all_and) ”
  &&  “ (all_and < 1024) ”
  &&  “ (BitwiseScanState input i all_or all_and ) ”
  &&  (((a + (i * sizeof(INT)))) # Int  |-> (Znth i input 0))
  **  (IntArray.missing_i a i 0 n input )
  **  (IntArray.undef_seg a n 512 )
.

Definition solver_partial_solve_wit_3 :=
forall (input: (@list Z)) (a: Z) (n: Z) (i: Z) (all_or: Z) (all_and: Z)  (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Z) (input)))) (PreH3 : (3 <= n)) (PreH4 : (n <= 512)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k input 0)) /\ ((Znth k input 0) < 1024)))) (PreH8 : (0 <= all_or)) (PreH9 : (all_or < 1024)) (PreH10 : (0 <= all_and)) (PreH11 : (all_and < 1024)) (PreH12 : (BitwiseScanState input i all_or all_and )),
  (IntArray.full a n input )
  **  (IntArray.undef_seg a n 512 )
|--
  “ (i < n) ”
  &&  “ (n = ((@Zlength Z) (input))) ”
  &&  “ (3 <= n) ”
  &&  “ (n <= 512) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k input 0)) /\ ((Znth k input 0) < 1024))) ”
  &&  “ (0 <= all_or) ”
  &&  “ (all_or < 1024) ”
  &&  “ (0 <= all_and) ”
  &&  “ (all_and < 1024) ”
  &&  “ (BitwiseScanState input i all_or all_and ) ”
  &&  (((a + (i * sizeof(INT)))) # Int  |-> (Znth i input 0))
  **  (IntArray.missing_i a i 0 n input )
  **  (IntArray.undef_seg a n 512 )
.

Module Type VC_Correct.


Axiom proof_of_solver_safety_wit_1 : solver_safety_wit_1.
Axiom proof_of_solver_safety_wit_2 : solver_safety_wit_2.
Axiom proof_of_solver_safety_wit_3 : solver_safety_wit_3.
Axiom proof_of_solver_safety_wit_4 : solver_safety_wit_4.
Axiom proof_of_solver_safety_wit_5 : solver_safety_wit_5.
Axiom proof_of_solver_safety_wit_6 : solver_safety_wit_6.
Axiom proof_of_solver_entail_wit_1 : solver_entail_wit_1.
Axiom proof_of_solver_entail_wit_2 : solver_entail_wit_2.
Axiom proof_of_solver_return_wit_1 : solver_return_wit_1.
Axiom proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1.
Axiom proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2.
Axiom proof_of_solver_partial_solve_wit_3 : solver_partial_solve_wit_3.

End VC_Correct.
