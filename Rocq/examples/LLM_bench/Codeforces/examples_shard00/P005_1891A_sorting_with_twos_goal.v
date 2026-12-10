From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P005_1891A_sorting_with_twos_lib.
Local Open Scope sac.

Module Specs.
Module solver.
Definition default : naive_C_Rules.Spec ([ * i32; i32], i32)%ctype :=
  fun F =>
ALL (input: (@list Z)),
HoareFun ([ * i32; i32], i32)%ctype
  (fun '((_ as a), (_ as n)) =>
  (“ (n = ((@Zlength Z) (input))) ”
  &&  “ (1 <= ((@Zlength Z) (input))) ”
  &&  “ (((@Zlength Z) (input)) <= 20) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (input)))) -> ((0 <= (Znth i input 0)) /\ ((Znth i input 0) <= 1000))) ”
  &&  (IntArray.full a n input )
  **  (IntArray.undef_seg a n 20 )))
  (fun '((_ as a), (_ as n)) retval =>
  (“ (Spec input retval ) ”
  &&  (IntArray.full a n input )
  **  (IntArray.undef_seg a n 20 )))
  F.
End solver.
Module is_power_of_two.
Definition default : naive_C_Rules.Spec ([i32], i32)%ctype :=
  fun F =>
HoareFun ([i32], i32)%ctype
  (fun x =>
  (“ (1 <= x) ”
  &&  “ (x <= 20) ”
  &&  emp))
  (fun x retval =>
(orp
  (“ (retval = 0) ”
  &&  “ (NonPowerOfTwo x ) ”
  &&  emp)
  (“ (retval = 1) ”
  &&  “ (PowerOfTwoPrefix x x ) ”
  &&  emp)))
  F.
End is_power_of_two.
End Specs.

Module FnPtrSpec.
Module solver.
Definition default : Assertion :=
  func_ptr_spec ( &( "solver" ) ) Specs.solver.default.
End solver.
Module is_power_of_two.
Definition default : Assertion :=
  func_ptr_spec ( &( "is_power_of_two" ) ) Specs.is_power_of_two.default.
End is_power_of_two.
End FnPtrSpec.

(*----- Function is_power_of_two -----*)

Definition is_power_of_two_safety_wit_1 :=
forall (x: Z)  (PreH1 : (1 <= x)) (PreH2 : (x <= 20)),
  ((( &( "x" ) )) # Int  |-> x)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition is_power_of_two_safety_wit_2 :=
forall (x: Z)  (PreH1 : (x <= 0)) (PreH2 : (1 <= x)) (PreH3 : (x <= 20)),
  ((( &( "x" ) )) # Int  |-> x)
|--
  “ False ”
.

Definition is_power_of_two_safety_wit_3 :=
forall (x: Z)  (PreH1 : (x > 0)) (PreH2 : (1 <= x)) (PreH3 : (x <= 20)),
  ((( &( "x" ) )) # Int  |-> x)
|--
  “ ((x - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (x - 1 )) ”
.

Definition is_power_of_two_safety_wit_4 :=
forall (x: Z)  (PreH1 : (x > 0)) (PreH2 : (1 <= x)) (PreH3 : (x <= 20)),
  ((( &( "x" ) )) # Int  |-> x)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition is_power_of_two_safety_wit_5 :=
forall (x: Z)  (PreH1 : (x > 0)) (PreH2 : (1 <= x)) (PreH3 : (x <= 20)),
  ((( &( "x" ) )) # Int  |-> x)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition is_power_of_two_return_wit_1 :=
(
forall (x: Z)  (PreH1 : ((Z.land x (x - 1 )) <> 0)) (PreH2 : (x > 0)) (PreH3 : (1 <= x)) (PreH4 : (x <= 20)),
  TT && emp 
|--
  “ (0 = 0) ”
  &&  “ (NonPowerOfTwo x ) ”
  &&  emp
) \/
(
forall (x: Z)  (PreH1 : ((Z.land x (x - 1 )) <> 0)) (PreH2 : (x > 0)) (PreH3 : (1 <= x)) (PreH4 : (x <= 20)),
  TT && emp 
|--
  “ (NonPowerOfTwo x ) ”
  &&  emp
).

Definition is_power_of_two_return_wit_1_split_goal_1 :=
forall (x: Z)  (PreH1 : ((Z.land x (x - 1 )) <> 0)) (PreH2 : (x > 0)) (PreH3 : (1 <= x)) (PreH4 : (x <= 20)),
  (NonPowerOfTwo x )
.

Definition is_power_of_two_return_wit_2 :=
(
forall (x: Z)  (PreH1 : ((Z.land x (x - 1 )) = 0)) (PreH2 : (x > 0)) (PreH3 : (1 <= x)) (PreH4 : (x <= 20)),
  TT && emp 
|--
  “ (1 = 1) ”
  &&  “ (PowerOfTwoPrefix x x ) ”
  &&  emp
) \/
(
forall (x: Z)  (PreH1 : ((Z.land x (x - 1 )) = 0)) (PreH2 : (x > 0)) (PreH3 : (1 <= x)) (PreH4 : (x <= 20)),
  TT && emp 
|--
  “ (PowerOfTwoPrefix x x ) ”
  &&  emp
).

Definition is_power_of_two_return_wit_2_split_goal_1 :=
forall (x: Z)  (PreH1 : ((Z.land x (x - 1 )) = 0)) (PreH2 : (x > 0)) (PreH3 : (1 <= x)) (PreH4 : (x <= 20)),
  (PowerOfTwoPrefix x x )
.

(*----- Function solver -----*)

Definition solver_safety_wit_1 :=
forall (input: (@list Z)) (a: Z) (n: Z)  (PreH1 : (n = ((@Zlength Z) (input)))) (PreH2 : (1 <= ((@Zlength Z) (input)))) (PreH3 : (((@Zlength Z) (input)) <= 20)) (PreH4 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (input)))) -> ((0 <= (Znth i input 0)) /\ ((Znth i input 0) <= 1000)))),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.full a n input )
  **  (IntArray.undef_seg a n 20 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_2 :=
forall (input: (@list Z)) (a: Z) (n: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Z) (input)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 20)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k input 0)) /\ ((Znth k input 0) <= 1000)))) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (SortingWithTwosPrefix input i )),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full a n input )
  **  (IntArray.undef_seg a n 20 )
|--
  “ ((i - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i - 1 )) ”
.

Definition solver_safety_wit_3 :=
forall (input: (@list Z)) (a: Z) (n: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Z) (input)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 20)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k input 0)) /\ ((Znth k input 0) <= 1000)))) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (SortingWithTwosPrefix input i )),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full a n input )
  **  (IntArray.undef_seg a n 20 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_4 :=
forall (input: (@list Z)) (a: Z) (n: Z) (i: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (retval = 0)) (PreH3 : (NonPowerOfTwo i )) (PreH4 : ((Znth (i - 1 ) input 0) > (Znth i input 0))) (PreH5 : (i < n)) (PreH6 : (n = ((@Zlength Z) (input)))) (PreH7 : (1 <= n)) (PreH8 : (n <= 20)) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k input 0)) /\ ((Znth k input 0) <= 1000)))) (PreH10 : (1 <= i)) (PreH11 : (i <= n)) (PreH12 : (SortingWithTwosPrefix input i )),
  (IntArray.full a n input )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.undef_seg a n 20 )
|--
  “ False ”
.

Definition solver_safety_wit_5 :=
forall (input: (@list Z)) (a: Z) (n: Z) (i: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (retval = 1)) (PreH3 : (PowerOfTwoPrefix i i )) (PreH4 : ((Znth (i - 1 ) input 0) > (Znth i input 0))) (PreH5 : (i < n)) (PreH6 : (n = ((@Zlength Z) (input)))) (PreH7 : (1 <= n)) (PreH8 : (n <= 20)) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k input 0)) /\ ((Znth k input 0) <= 1000)))) (PreH10 : (1 <= i)) (PreH11 : (i <= n)) (PreH12 : (SortingWithTwosPrefix input i )),
  (IntArray.full a n input )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.undef_seg a n 20 )
|--
  “ False ”
.

Definition solver_safety_wit_6 :=
forall (input: (@list Z)) (a: Z) (n: Z) (i: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (retval = 0)) (PreH3 : (NonPowerOfTwo i )) (PreH4 : ((Znth (i - 1 ) input 0) > (Znth i input 0))) (PreH5 : (i < n)) (PreH6 : (n = ((@Zlength Z) (input)))) (PreH7 : (1 <= n)) (PreH8 : (n <= 20)) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k input 0)) /\ ((Znth k input 0) <= 1000)))) (PreH10 : (1 <= i)) (PreH11 : (i <= n)) (PreH12 : (SortingWithTwosPrefix input i )),
  (IntArray.full a n input )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.undef_seg a n 20 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_7 :=
forall (input: (@list Z)) (a: Z) (n: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Z) (input)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 20)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k input 0)) /\ ((Znth k input 0) <= 1000)))) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (SortingWithTwosPrefix input i )),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.full a n input )
  **  (IntArray.undef_seg a n 20 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_8 :=
forall (input: (@list Z)) (a: Z) (n: Z) (i: Z)  (PreH1 : ((Znth (i - 1 ) input 0) <= (Znth i input 0))) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (input)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 20)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k input 0)) /\ ((Znth k input 0) <= 1000)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (SortingWithTwosPrefix input i )),
  (IntArray.full a n input )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.undef_seg a n 20 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_9 :=
forall (input: (@list Z)) (a: Z) (n: Z) (i: Z)  (PreH1 : ((Znth (i - 1 ) input 0) <= (Znth i input 0))) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (input)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 20)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k input 0)) /\ ((Znth k input 0) <= 1000)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (SortingWithTwosPrefix input i )),
  (IntArray.full a n input )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.undef_seg a n 20 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_10 :=
forall (input: (@list Z)) (a: Z) (n: Z) (i: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (retval = 1)) (PreH3 : (PowerOfTwoPrefix i i )) (PreH4 : ((Znth (i - 1 ) input 0) > (Znth i input 0))) (PreH5 : (i < n)) (PreH6 : (n = ((@Zlength Z) (input)))) (PreH7 : (1 <= n)) (PreH8 : (n <= 20)) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k input 0)) /\ ((Znth k input 0) <= 1000)))) (PreH10 : (1 <= i)) (PreH11 : (i <= n)) (PreH12 : (SortingWithTwosPrefix input i )),
  (IntArray.full a n input )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.undef_seg a n 20 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_11 :=
forall (input: (@list Z)) (a: Z) (n: Z) (i: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (retval = 1)) (PreH3 : (PowerOfTwoPrefix i i )) (PreH4 : ((Znth (i - 1 ) input 0) > (Znth i input 0))) (PreH5 : (i < n)) (PreH6 : (n = ((@Zlength Z) (input)))) (PreH7 : (1 <= n)) (PreH8 : (n <= 20)) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k input 0)) /\ ((Znth k input 0) <= 1000)))) (PreH10 : (1 <= i)) (PreH11 : (i <= n)) (PreH12 : (SortingWithTwosPrefix input i )),
  (IntArray.full a n input )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.undef_seg a n 20 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_entail_wit_1 :=
(
forall (input: (@list Z)) (a: Z) (n: Z)  (PreH1 : (n = ((@Zlength Z) (input)))) (PreH2 : (1 <= ((@Zlength Z) (input)))) (PreH3 : (((@Zlength Z) (input)) <= 20)) (PreH4 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (input)))) -> ((0 <= (Znth i input 0)) /\ ((Znth i input 0) <= 1000)))),
  (IntArray.full a n input )
  **  (IntArray.undef_seg a n 20 )
|--
  “ (n = ((@Zlength Z) (input))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 20) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k input 0)) /\ ((Znth k input 0) <= 1000))) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= n) ”
  &&  “ (SortingWithTwosPrefix input 1 ) ”
  &&  (IntArray.full a n input )
  **  (IntArray.undef_seg a n 20 )
) \/
(
forall (input: (@list Z)) (n: Z)  (PreH1 : (n = ((@Zlength Z) (input)))) (PreH2 : (1 <= ((@Zlength Z) (input)))) (PreH3 : (((@Zlength Z) (input)) <= 20)) (PreH4 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (input)))) -> ((0 <= (Znth i input 0)) /\ ((Znth i input 0) <= 1000)))),
  TT && emp 
|--
  “ (SortingWithTwosPrefix input 1 ) ”
  &&  emp
).

Definition solver_entail_wit_1_split_goal_1 :=
forall (input: (@list Z)) (n: Z)  (PreH1 : (n = ((@Zlength Z) (input)))) (PreH2 : (1 <= ((@Zlength Z) (input)))) (PreH3 : (((@Zlength Z) (input)) <= 20)) (PreH4 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (input)))) -> ((0 <= (Znth i input 0)) /\ ((Znth i input 0) <= 1000)))),
  (SortingWithTwosPrefix input 1 )
.

Definition solver_entail_wit_2_1 :=
(
forall (input: (@list Z)) (a: Z) (n: Z) (i: Z)  (PreH1 : ((Znth (i - 1 ) input 0) <= (Znth i input 0))) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (input)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 20)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k input 0)) /\ ((Znth k input 0) <= 1000)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (SortingWithTwosPrefix input i )),
  (IntArray.full a n input )
  **  (IntArray.undef_seg a n 20 )
|--
  “ (n = ((@Zlength Z) (input))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 20) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k input 0)) /\ ((Znth k input 0) <= 1000))) ”
  &&  “ (1 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (SortingWithTwosPrefix input (i + 1 ) ) ”
  &&  (IntArray.full a n input )
  **  (IntArray.undef_seg a n 20 )
) \/
(
forall (input: (@list Z)) (n: Z) (i: Z)  (PreH1 : ((Znth (i - 1 ) input 0) <= (Znth i input 0))) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (input)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 20)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k input 0)) /\ ((Znth k input 0) <= 1000)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (SortingWithTwosPrefix input i )),
  TT && emp 
|--
  “ (SortingWithTwosPrefix input (i + 1 ) ) ”
  &&  emp
).

Definition solver_entail_wit_2_1_split_goal_1 :=
forall (input: (@list Z)) (n: Z) (i: Z)  (PreH1 : ((Znth (i - 1 ) input 0) <= (Znth i input 0))) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (input)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 20)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k input 0)) /\ ((Znth k input 0) <= 1000)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (SortingWithTwosPrefix input i )),
  (SortingWithTwosPrefix input (i + 1 ) )
.

Definition solver_entail_wit_2_2 :=
(
forall (input: (@list Z)) (a: Z) (n: Z) (i: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (retval = 1)) (PreH3 : (PowerOfTwoPrefix i i )) (PreH4 : ((Znth (i - 1 ) input 0) > (Znth i input 0))) (PreH5 : (i < n)) (PreH6 : (n = ((@Zlength Z) (input)))) (PreH7 : (1 <= n)) (PreH8 : (n <= 20)) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k input 0)) /\ ((Znth k input 0) <= 1000)))) (PreH10 : (1 <= i)) (PreH11 : (i <= n)) (PreH12 : (SortingWithTwosPrefix input i )),
  (IntArray.full a n input )
  **  (IntArray.undef_seg a n 20 )
|--
  “ (n = ((@Zlength Z) (input))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 20) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k input 0)) /\ ((Znth k input 0) <= 1000))) ”
  &&  “ (1 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (SortingWithTwosPrefix input (i + 1 ) ) ”
  &&  (IntArray.full a n input )
  **  (IntArray.undef_seg a n 20 )
) \/
(
forall (input: (@list Z)) (n: Z) (i: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (retval = 1)) (PreH3 : (PowerOfTwoPrefix i i )) (PreH4 : ((Znth (i - 1 ) input 0) > (Znth i input 0))) (PreH5 : (i < n)) (PreH6 : (n = ((@Zlength Z) (input)))) (PreH7 : (1 <= n)) (PreH8 : (n <= 20)) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k input 0)) /\ ((Znth k input 0) <= 1000)))) (PreH10 : (1 <= i)) (PreH11 : (i <= n)) (PreH12 : (SortingWithTwosPrefix input i )),
  TT && emp 
|--
  “ (SortingWithTwosPrefix input (i + 1 ) ) ”
  &&  emp
).

Definition solver_entail_wit_2_2_split_goal_1 :=
forall (input: (@list Z)) (n: Z) (i: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (retval = 1)) (PreH3 : (PowerOfTwoPrefix i i )) (PreH4 : ((Znth (i - 1 ) input 0) > (Znth i input 0))) (PreH5 : (i < n)) (PreH6 : (n = ((@Zlength Z) (input)))) (PreH7 : (1 <= n)) (PreH8 : (n <= 20)) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k input 0)) /\ ((Znth k input 0) <= 1000)))) (PreH10 : (1 <= i)) (PreH11 : (i <= n)) (PreH12 : (SortingWithTwosPrefix input i )),
  (SortingWithTwosPrefix input (i + 1 ) )
.

Definition solver_return_wit_1 :=
(
forall (input: (@list Z)) (a: Z) (n: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Z) (input)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 20)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k input 0)) /\ ((Znth k input 0) <= 1000)))) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (SortingWithTwosPrefix input i )),
  (IntArray.full a n input )
  **  (IntArray.undef_seg a n 20 )
|--
  “ (Spec input 1 ) ”
  &&  (IntArray.full a n input )
  **  (IntArray.undef_seg a n 20 )
) \/
(
forall (input: (@list Z)) (n: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Z) (input)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 20)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k input 0)) /\ ((Znth k input 0) <= 1000)))) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (SortingWithTwosPrefix input i )),
  TT && emp 
|--
  “ (Spec input 1 ) ”
  &&  emp
).

Definition solver_return_wit_1_split_goal_1 :=
forall (input: (@list Z)) (n: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Z) (input)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 20)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k input 0)) /\ ((Znth k input 0) <= 1000)))) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (SortingWithTwosPrefix input i )),
  (Spec input 1 )
.

Definition solver_return_wit_2 :=
(
forall (input: (@list Z)) (a: Z) (n: Z) (i: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (retval = 0)) (PreH3 : (NonPowerOfTwo i )) (PreH4 : ((Znth (i - 1 ) input 0) > (Znth i input 0))) (PreH5 : (i < n)) (PreH6 : (n = ((@Zlength Z) (input)))) (PreH7 : (1 <= n)) (PreH8 : (n <= 20)) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k input 0)) /\ ((Znth k input 0) <= 1000)))) (PreH10 : (1 <= i)) (PreH11 : (i <= n)) (PreH12 : (SortingWithTwosPrefix input i )),
  (IntArray.full a n input )
  **  (IntArray.undef_seg a n 20 )
|--
  “ (Spec input 0 ) ”
  &&  (IntArray.full a n input )
  **  (IntArray.undef_seg a n 20 )
) \/
(
forall (input: (@list Z)) (n: Z) (i: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (retval = 0)) (PreH3 : (NonPowerOfTwo i )) (PreH4 : ((Znth (i - 1 ) input 0) > (Znth i input 0))) (PreH5 : (i < n)) (PreH6 : (n = ((@Zlength Z) (input)))) (PreH7 : (1 <= n)) (PreH8 : (n <= 20)) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k input 0)) /\ ((Znth k input 0) <= 1000)))) (PreH10 : (1 <= i)) (PreH11 : (i <= n)) (PreH12 : (SortingWithTwosPrefix input i )),
  TT && emp 
|--
  “ (Spec input 0 ) ”
  &&  emp
).

Definition solver_return_wit_2_split_goal_1 :=
forall (input: (@list Z)) (n: Z) (i: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (retval = 0)) (PreH3 : (NonPowerOfTwo i )) (PreH4 : ((Znth (i - 1 ) input 0) > (Znth i input 0))) (PreH5 : (i < n)) (PreH6 : (n = ((@Zlength Z) (input)))) (PreH7 : (1 <= n)) (PreH8 : (n <= 20)) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k input 0)) /\ ((Znth k input 0) <= 1000)))) (PreH10 : (1 <= i)) (PreH11 : (i <= n)) (PreH12 : (SortingWithTwosPrefix input i )),
  (Spec input 0 )
.

Definition solver_partial_solve_wit_1 :=
forall (input: (@list Z)) (a: Z) (n: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Z) (input)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 20)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k input 0)) /\ ((Znth k input 0) <= 1000)))) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (SortingWithTwosPrefix input i )),
  (IntArray.full a n input )
  **  (IntArray.undef_seg a n 20 )
|--
  “ (i < n) ”
  &&  “ (n = ((@Zlength Z) (input))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 20) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k input 0)) /\ ((Znth k input 0) <= 1000))) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (SortingWithTwosPrefix input i ) ”
  &&  (((a + ((i - 1 ) * sizeof(INT)))) # Int  |-> (Znth (i - 1 ) input 0))
  **  (IntArray.missing_i a (i - 1 ) 0 n input )
  **  (IntArray.undef_seg a n 20 )
.

Definition solver_partial_solve_wit_2 :=
forall (input: (@list Z)) (a: Z) (n: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Z) (input)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 20)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k input 0)) /\ ((Znth k input 0) <= 1000)))) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (SortingWithTwosPrefix input i )),
  (IntArray.full a n input )
  **  (IntArray.undef_seg a n 20 )
|--
  “ (i < n) ”
  &&  “ (n = ((@Zlength Z) (input))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 20) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k input 0)) /\ ((Znth k input 0) <= 1000))) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (SortingWithTwosPrefix input i ) ”
  &&  (((a + (i * sizeof(INT)))) # Int  |-> (Znth i input 0))
  **  (IntArray.missing_i a i 0 n input )
  **  (IntArray.undef_seg a n 20 )
.

Definition solver_partial_solve_wit_3 :=
forall (input: (@list Z)) (a: Z) (n: Z) (i: Z)  (PreH1 : ((Znth (i - 1 ) input 0) > (Znth i input 0))) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (input)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 20)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k input 0)) /\ ((Znth k input 0) <= 1000)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (SortingWithTwosPrefix input i )),
  (IntArray.full a n input )
  **  (IntArray.undef_seg a n 20 )
|--
  “ (1 <= i) ”
  &&  “ (i <= 20) ”
  &&  “ ((Znth (i - 1 ) input 0) > (Znth i input 0)) ”
  &&  “ (i < n) ”
  &&  “ (n = ((@Zlength Z) (input))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 20) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k input 0)) /\ ((Znth k input 0) <= 1000))) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (SortingWithTwosPrefix input i ) ”
  &&  (IntArray.full a n input )
  **  (IntArray.undef_seg a n 20 )
.

Module Type VC_Correct.


Axiom proof_of_is_power_of_two_safety_wit_1 : is_power_of_two_safety_wit_1.
Axiom proof_of_is_power_of_two_safety_wit_2 : is_power_of_two_safety_wit_2.
Axiom proof_of_is_power_of_two_safety_wit_3 : is_power_of_two_safety_wit_3.
Axiom proof_of_is_power_of_two_safety_wit_4 : is_power_of_two_safety_wit_4.
Axiom proof_of_is_power_of_two_safety_wit_5 : is_power_of_two_safety_wit_5.
Axiom proof_of_is_power_of_two_return_wit_1 : is_power_of_two_return_wit_1.
Axiom proof_of_is_power_of_two_return_wit_2 : is_power_of_two_return_wit_2.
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
Axiom proof_of_solver_safety_wit_11 : solver_safety_wit_11.
Axiom proof_of_solver_entail_wit_1 : solver_entail_wit_1.
Axiom proof_of_solver_entail_wit_2_1 : solver_entail_wit_2_1.
Axiom proof_of_solver_entail_wit_2_2 : solver_entail_wit_2_2.
Axiom proof_of_solver_return_wit_1 : solver_return_wit_1.
Axiom proof_of_solver_return_wit_2 : solver_return_wit_2.
Axiom proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1.
Axiom proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2.
Axiom proof_of_solver_partial_solve_wit_3 : solver_partial_solve_wit_3.

End VC_Correct.
