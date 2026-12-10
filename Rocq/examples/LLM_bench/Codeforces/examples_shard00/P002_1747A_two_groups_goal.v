From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P002_1747A_two_groups_lib.
Local Open Scope sac.

Module Specs.
Module solver.
Definition default : naive_C_Rules.Spec ([ * i64; i32], i64)%ctype :=
  fun F =>
ALL (input: (@list Z)),
HoareFun ([ * i64; i32], i64)%ctype
  (fun '((_ as a), (_ as n)) =>
  (“ (n = ((@Zlength Z) (input))) ”
  &&  “ (1 <= ((@Zlength Z) (input))) ”
  &&  “ (((@Zlength Z) (input)) <= 100000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (input)))) -> (((-1000000000) <= (Znth i input 0)) /\ ((Znth i input 0) <= 1000000000))) ”
  &&  (Int64Array.full a n input )
  **  (Int64Array.undef_seg a n 100005 )))
  (fun '((_ as a), (_ as n)) retval =>
  (“ (Spec input retval ) ”
  &&  (Int64Array.full a n input )
  **  (Int64Array.undef_seg a n 100005 )))
  F.
End solver.
Module llabs.
Definition default : naive_C_Rules.Spec ([i64], i64)%ctype :=
  fun F =>
HoareFun ([i64], i64)%ctype
  (fun x =>
  (“ ((-100000000000000) <= x) ”
  &&  “ (x <= 100000000000000) ”
  &&  emp))
  (fun x retval =>
  (“ (retval = (Z.abs (x))) ”
  &&  emp))
  F.
End llabs.
End Specs.

Module FnPtrSpec.
Module solver.
Definition default : Assertion :=
  func_ptr_spec ( &( "solver" ) ) Specs.solver.default.
End solver.
Module llabs.
Definition default : Assertion :=
  func_ptr_spec ( &( "llabs" ) ) Specs.llabs.default.
End llabs.
End FnPtrSpec.

(*----- Function llabs -----*)

Definition llabs_safety_wit_1 :=
forall (x: Z)  (PreH1 : (x < 0)) (PreH2 : ((-100000000000000) <= x)) (PreH3 : (x <= 100000000000000)),
  ((( &( "x" ) )) # Int64  |-> x)
|--
  “ (x <> (INT64_MIN)) ”
.

Definition llabs_safety_wit_2 :=
forall (x: Z)  (PreH1 : ((-100000000000000) <= x)) (PreH2 : (x <= 100000000000000)),
  ((( &( "x" ) )) # Int64  |-> x)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition llabs_return_wit_1 :=
(
forall (x: Z)  (PreH1 : (x < 0)) (PreH2 : ((-100000000000000) <= x)) (PreH3 : (x <= 100000000000000)),
  TT && emp 
|--
  “ ((-x) = (Z.abs (x))) ”
  &&  emp
) \/
(
forall (x: Z)  (PreH1 : (x < 0)) (PreH2 : ((-100000000000000) <= x)) (PreH3 : (x <= 100000000000000)),
  TT && emp 
|--
  “ ((-x) = (Z.abs (x))) ”
  &&  emp
).

Definition llabs_return_wit_1_split_goal_1 :=
forall (x: Z)  (PreH1 : (x < 0)) (PreH2 : ((-100000000000000) <= x)) (PreH3 : (x <= 100000000000000)),
  ((-x) = (Z.abs (x)))
.

Definition llabs_return_wit_2 :=
(
forall (x: Z)  (PreH1 : (x >= 0)) (PreH2 : ((-100000000000000) <= x)) (PreH3 : (x <= 100000000000000)),
  TT && emp 
|--
  “ (x = (Z.abs (x))) ”
  &&  emp
) \/
(
forall (x: Z)  (PreH1 : (x >= 0)) (PreH2 : ((-100000000000000) <= x)) (PreH3 : (x <= 100000000000000)),
  TT && emp 
|--
  “ (x = (Z.abs (x))) ”
  &&  emp
).

Definition llabs_return_wit_2_split_goal_1 :=
forall (x: Z)  (PreH1 : (x >= 0)) (PreH2 : ((-100000000000000) <= x)) (PreH3 : (x <= 100000000000000)),
  (x = (Z.abs (x)))
.

(*----- Function solver -----*)

Definition solver_safety_wit_1 :=
forall (input: (@list Z)) (a: Z) (n: Z)  (PreH1 : (n = ((@Zlength Z) (input)))) (PreH2 : (1 <= ((@Zlength Z) (input)))) (PreH3 : (((@Zlength Z) (input)) <= 100000)) (PreH4 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (input)))) -> (((-1000000000) <= (Znth i input 0)) /\ ((Znth i input 0) <= 1000000000)))),
  ((( &( "sum" ) )) # Int64  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (Int64Array.full a n input )
  **  (Int64Array.undef_seg a n 100005 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_2 :=
forall (input: (@list Z)) (a: Z) (n: Z)  (PreH1 : (n = ((@Zlength Z) (input)))) (PreH2 : (1 <= ((@Zlength Z) (input)))) (PreH3 : (((@Zlength Z) (input)) <= 100000)) (PreH4 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (input)))) -> (((-1000000000) <= (Znth i input 0)) /\ ((Znth i input 0) <= 1000000000)))),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "sum" ) )) # Int64  |-> 0)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (Int64Array.full a n input )
  **  (Int64Array.undef_seg a n 100005 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_3 :=
forall (input: (@list Z)) (a: Z) (n: Z) (i: Z) (sum_2: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (input)) = n)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((-1000000000) <= (Znth k input 0)) /\ ((Znth k input 0) <= 1000000000)))) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (sum_2 = (ListLib.sum (((@sublist Z) (0) (i) (input)))))) (PreH9 : (((-1000000000) * i ) <= sum_2)) (PreH10 : (sum_2 <= (1000000000 * i ))),
  (Int64Array.full a n input )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sum" ) )) # Int64  |-> (sum_2 + (Znth i input 0) ))
  **  (Int64Array.undef_seg a n 100005 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_4 :=
forall (input: (@list Z)) (a: Z) (n: Z) (i: Z) (sum_2: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (input)) = n)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((-1000000000) <= (Znth k input 0)) /\ ((Znth k input 0) <= 1000000000)))) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (sum_2 = (ListLib.sum (((@sublist Z) (0) (i) (input)))))) (PreH9 : (((-1000000000) * i ) <= sum_2)) (PreH10 : (sum_2 <= (1000000000 * i ))),
  (Int64Array.full a n input )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sum" ) )) # Int64  |-> (sum_2 + (Znth i input 0) ))
  **  (Int64Array.undef_seg a n 100005 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_5 :=
forall (input: (@list Z)) (a: Z) (n: Z) (i: Z) (sum_2: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (input)) = n)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((-1000000000) <= (Znth k input 0)) /\ ((Znth k input 0) <= 1000000000)))) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (sum_2 = (ListLib.sum (((@sublist Z) (0) (i) (input)))))) (PreH9 : (((-1000000000) * i ) <= sum_2)) (PreH10 : (sum_2 <= (1000000000 * i ))),
  (Int64Array.full a n input )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sum" ) )) # Int64  |-> sum_2)
  **  (Int64Array.undef_seg a n 100005 )
|--
  “ ((sum_2 + (Znth i input 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (sum_2 + (Znth i input 0) )) ”
.

Definition solver_entail_wit_1 :=
(
forall (input: (@list Z)) (a: Z) (n: Z)  (PreH1 : (n = ((@Zlength Z) (input)))) (PreH2 : (1 <= ((@Zlength Z) (input)))) (PreH3 : (((@Zlength Z) (input)) <= 100000)) (PreH4 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (input)))) -> (((-1000000000) <= (Znth i input 0)) /\ ((Znth i input 0) <= 1000000000)))),
  (Int64Array.full a n input )
  **  (Int64Array.undef_seg a n 100005 )
|--
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (input)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (((-1000000000) <= (Znth k input 0)) /\ ((Znth k input 0) <= 1000000000))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (0 = (ListLib.sum (((@sublist Z) (0) (0) (input))))) ”
  &&  “ (((-1000000000) * 0 ) <= 0) ”
  &&  “ (0 <= (1000000000 * 0 )) ”
  &&  (Int64Array.full a n input )
  **  (Int64Array.undef_seg a n 100005 )
) \/
(
forall (input: (@list Z)) (n: Z)  (PreH1 : (n = ((@Zlength Z) (input)))) (PreH2 : (1 <= ((@Zlength Z) (input)))) (PreH3 : (((@Zlength Z) (input)) <= 100000)) (PreH4 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (input)))) -> (((-1000000000) <= (Znth i input 0)) /\ ((Znth i input 0) <= 1000000000)))),
  TT && emp 
|--
  “ (0 = (ListLib.sum (((@sublist Z) (0) (0) (input))))) ”
  &&  emp
).

Definition solver_entail_wit_1_split_goal_1 :=
forall (input: (@list Z)) (n: Z)  (PreH1 : (n = ((@Zlength Z) (input)))) (PreH2 : (1 <= ((@Zlength Z) (input)))) (PreH3 : (((@Zlength Z) (input)) <= 100000)) (PreH4 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (input)))) -> (((-1000000000) <= (Znth i input 0)) /\ ((Znth i input 0) <= 1000000000)))),
  (0 = (ListLib.sum (((@sublist Z) (0) (0) (input)))))
.

Definition solver_entail_wit_2 :=
(
forall (input: (@list Z)) (a: Z) (n: Z) (i: Z) (sum_2: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (input)) = n)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((-1000000000) <= (Znth k input 0)) /\ ((Znth k input 0) <= 1000000000)))) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (sum_2 = (ListLib.sum (((@sublist Z) (0) (i) (input)))))) (PreH9 : (((-1000000000) * i ) <= sum_2)) (PreH10 : (sum_2 <= (1000000000 * i ))),
  (Int64Array.full a n input )
  **  (Int64Array.undef_seg a n 100005 )
|--
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (input)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (((-1000000000) <= (Znth k input 0)) /\ ((Znth k input 0) <= 1000000000))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ ((sum_2 + (Znth i input 0) ) = (ListLib.sum (((@sublist Z) (0) ((i + 1 )) (input))))) ”
  &&  “ (((-1000000000) * (i + 1 ) ) <= (sum_2 + (Znth i input 0) )) ”
  &&  “ ((sum_2 + (Znth i input 0) ) <= (1000000000 * (i + 1 ) )) ”
  &&  (Int64Array.full a n input )
  **  (Int64Array.undef_seg a n 100005 )
) \/
(
forall (input: (@list Z)) (n: Z) (i: Z) (sum_2: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (input)) = n)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((-1000000000) <= (Znth k input 0)) /\ ((Znth k input 0) <= 1000000000)))) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (sum_2 = (ListLib.sum (((@sublist Z) (0) (i) (input)))))) (PreH9 : (((-1000000000) * i ) <= sum_2)) (PreH10 : (sum_2 <= (1000000000 * i ))),
  TT && emp 
|--
  “ (((-1000000000) * (i + 1 ) ) <= (sum_2 + (Znth i input 0) )) ”
  &&  “ ((sum_2 + (Znth i input 0) ) = (ListLib.sum (((@sublist Z) (0) ((i + 1 )) (input))))) ”
  &&  emp
).

Definition solver_entail_wit_2_split_goal_1 :=
forall (input: (@list Z)) (n: Z) (i: Z) (sum_2: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (input)) = n)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((-1000000000) <= (Znth k input 0)) /\ ((Znth k input 0) <= 1000000000)))) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (sum_2 = (ListLib.sum (((@sublist Z) (0) (i) (input)))))) (PreH9 : (((-1000000000) * i ) <= sum_2)) (PreH10 : (sum_2 <= (1000000000 * i ))),
  (((-1000000000) * (i + 1 ) ) <= (sum_2 + (Znth i input 0) ))
.

Definition solver_entail_wit_2_split_goal_2 :=
forall (input: (@list Z)) (n: Z) (i: Z) (sum_2: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (input)) = n)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((-1000000000) <= (Znth k input 0)) /\ ((Znth k input 0) <= 1000000000)))) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (sum_2 = (ListLib.sum (((@sublist Z) (0) (i) (input)))))) (PreH9 : (((-1000000000) * i ) <= sum_2)) (PreH10 : (sum_2 <= (1000000000 * i ))),
  ((sum_2 + (Znth i input 0) ) = (ListLib.sum (((@sublist Z) (0) ((i + 1 )) (input)))))
.

Definition solver_return_wit_1 :=
(
forall (input: (@list Z)) (a: Z) (n: Z) (i: Z) (sum_2: Z) (retval: Z)  (PreH1 : (retval = (Z.abs (sum_2)))) (PreH2 : (i >= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Z) (input)) = n)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((-1000000000) <= (Znth k input 0)) /\ ((Znth k input 0) <= 1000000000)))) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (sum_2 = (ListLib.sum (((@sublist Z) (0) (i) (input)))))) (PreH10 : (((-1000000000) * i ) <= sum_2)) (PreH11 : (sum_2 <= (1000000000 * i ))),
  (Int64Array.full a n input )
  **  (Int64Array.undef_seg a n 100005 )
|--
  “ (Spec input retval ) ”
  &&  (Int64Array.full a n input )
  **  (Int64Array.undef_seg a n 100005 )
) \/
(
forall (input: (@list Z)) (n: Z) (i: Z) (sum_2: Z) (retval: Z)  (PreH1 : (retval = (Z.abs (sum_2)))) (PreH2 : (i >= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Z) (input)) = n)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((-1000000000) <= (Znth k input 0)) /\ ((Znth k input 0) <= 1000000000)))) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (sum_2 = (ListLib.sum (((@sublist Z) (0) (i) (input)))))) (PreH10 : (((-1000000000) * i ) <= sum_2)) (PreH11 : (sum_2 <= (1000000000 * i ))),
  TT && emp 
|--
  “ (Spec input retval ) ”
  &&  emp
).

Definition solver_return_wit_1_split_goal_1 :=
forall (input: (@list Z)) (n: Z) (i: Z) (sum_2: Z) (retval: Z)  (PreH1 : (retval = (Z.abs (sum_2)))) (PreH2 : (i >= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Z) (input)) = n)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((-1000000000) <= (Znth k input 0)) /\ ((Znth k input 0) <= 1000000000)))) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (sum_2 = (ListLib.sum (((@sublist Z) (0) (i) (input)))))) (PreH10 : (((-1000000000) * i ) <= sum_2)) (PreH11 : (sum_2 <= (1000000000 * i ))),
  (Spec input retval )
.

Definition solver_partial_solve_wit_1 :=
forall (input: (@list Z)) (a: Z) (n: Z) (i: Z) (sum_2: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (input)) = n)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((-1000000000) <= (Znth k input 0)) /\ ((Znth k input 0) <= 1000000000)))) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (sum_2 = (ListLib.sum (((@sublist Z) (0) (i) (input)))))) (PreH9 : (((-1000000000) * i ) <= sum_2)) (PreH10 : (sum_2 <= (1000000000 * i ))),
  (Int64Array.full a n input )
  **  (Int64Array.undef_seg a n 100005 )
|--
  “ (i < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (input)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (((-1000000000) <= (Znth k input 0)) /\ ((Znth k input 0) <= 1000000000))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (sum_2 = (ListLib.sum (((@sublist Z) (0) (i) (input))))) ”
  &&  “ (((-1000000000) * i ) <= sum_2) ”
  &&  “ (sum_2 <= (1000000000 * i )) ”
  &&  (((a + (i * sizeof(INT64)))) # Int64  |-> (Znth i input 0))
  **  (Int64Array.missing_i a i 0 n input )
  **  (Int64Array.undef_seg a n 100005 )
.

Definition solver_partial_solve_wit_2 :=
forall (input: (@list Z)) (a: Z) (n: Z) (i: Z) (sum_2: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (input)) = n)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((-1000000000) <= (Znth k input 0)) /\ ((Znth k input 0) <= 1000000000)))) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (sum_2 = (ListLib.sum (((@sublist Z) (0) (i) (input)))))) (PreH9 : (((-1000000000) * i ) <= sum_2)) (PreH10 : (sum_2 <= (1000000000 * i ))),
  (Int64Array.full a n input )
  **  (Int64Array.undef_seg a n 100005 )
|--
  “ ((-100000000000000) <= sum_2) ”
  &&  “ (sum_2 <= 100000000000000) ”
  &&  “ (i >= n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (input)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (((-1000000000) <= (Znth k input 0)) /\ ((Znth k input 0) <= 1000000000))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (sum_2 = (ListLib.sum (((@sublist Z) (0) (i) (input))))) ”
  &&  “ (((-1000000000) * i ) <= sum_2) ”
  &&  “ (sum_2 <= (1000000000 * i )) ”
  &&  (Int64Array.full a n input )
  **  (Int64Array.undef_seg a n 100005 )
.

Module Type VC_Correct.


Axiom proof_of_llabs_safety_wit_1 : llabs_safety_wit_1.
Axiom proof_of_llabs_safety_wit_2 : llabs_safety_wit_2.
Axiom proof_of_llabs_return_wit_1 : llabs_return_wit_1.
Axiom proof_of_llabs_return_wit_2 : llabs_return_wit_2.
Axiom proof_of_solver_safety_wit_1 : solver_safety_wit_1.
Axiom proof_of_solver_safety_wit_2 : solver_safety_wit_2.
Axiom proof_of_solver_safety_wit_3 : solver_safety_wit_3.
Axiom proof_of_solver_safety_wit_4 : solver_safety_wit_4.
Axiom proof_of_solver_safety_wit_5 : solver_safety_wit_5.
Axiom proof_of_solver_entail_wit_1 : solver_entail_wit_1.
Axiom proof_of_solver_entail_wit_2 : solver_entail_wit_2.
Axiom proof_of_solver_return_wit_1 : solver_return_wit_1.
Axiom proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1.
Axiom proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2.

End VC_Correct.
