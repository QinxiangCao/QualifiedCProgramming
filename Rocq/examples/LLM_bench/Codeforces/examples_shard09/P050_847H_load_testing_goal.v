From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P050_847H_load_testing_lib.
Local Open Scope sac.

Module Specs.
Module solver.
Definition default : naive_C_Rules.Spec ([ * i64; i32;  * i64;  * i64;  * i64;  * i64], i64)%ctype :=
  fun F =>
ALL (values: (@list Z)),
HoareFun ([ * i64; i32;  * i64;  * i64;  * i64;  * i64], i64)%ctype
  (fun '((_ as a), ((_ as n), ((_ as inc), ((_ as dec), ((_ as pre), (_ as suf)))))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i values 0)) /\ ((Znth i values 0) <= 1000000000))) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  (Int64Array.full a n values )
  **  (Int64Array.undef_full inc n )
  **  (Int64Array.undef_full dec n )
  **  (Int64Array.undef_full pre n )
  **  (Int64Array.undef_full suf n )))
  (fun '((_ as a), ((_ as n), ((_ as inc), ((_ as dec), ((_ as pre), (_ as suf)))))) retval =>
  (“ (Spec values retval ) ”
  &&  (Int64Array.full a n values )
  **  (Int64Array.full_shape inc n )
  **  (Int64Array.full_shape dec n )
  **  (Int64Array.full_shape pre n )
  **  (Int64Array.full_shape suf n )))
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
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i values 0)) /\ ((Znth i values 0) <= 1000000000)))) (PreH4 : (n = ((@Zlength Z) (values)))),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "inc" ) )) # Ptr  |-> inc)
  **  ((( &( "dec" ) )) # Ptr  |-> dec)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  (Int64Array.full a n values )
  **  (Int64Array.undef_full inc n )
  **  (Int64Array.undef_full dec n )
  **  (Int64Array.undef_full pre n )
  **  (Int64Array.undef_full suf n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_2 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i values 0)) /\ ((Znth i values 0) <= 1000000000)))) (PreH4 : (n = ((@Zlength Z) (values)))),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "inc" ) )) # Ptr  |-> inc)
  **  ((( &( "dec" ) )) # Ptr  |-> dec)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  (Int64Array.full a n values )
  **  (Int64Array.undef_full inc n )
  **  (Int64Array.undef_full dec n )
  **  (Int64Array.undef_full pre n )
  **  (Int64Array.undef_full suf n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_3 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i values 0)) /\ ((Znth i values 0) <= 1000000000)))) (PreH4 : (n = ((@Zlength Z) (values)))),
  ((( &( "i" ) )) # Int  |->_)
  **  (((inc + (0 * sizeof(INT64)))) # Int64  |-> (Znth 0 values 0))
  **  (Int64Array.undef_seg inc 1 n )
  **  (Int64Array.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "inc" ) )) # Ptr  |-> inc)
  **  ((( &( "dec" ) )) # Ptr  |-> dec)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  (Int64Array.undef_full dec n )
  **  (Int64Array.undef_full pre n )
  **  (Int64Array.undef_full suf n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_4 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (i: Z)  (PreH1 : ((Znth i values 0) > ((Znth ((i - 1 ) - 0 ) inc_values 0) + 1 ))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Z) (inc_values)) = i)) (PreH10 : (LeftProfilePrefix values inc_values )) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)))),
  (Int64Array.seg inc 0 (i + 1 ) ((@app Z) (inc_values) (((@cons Z) ((Znth i values 0)) ((@nil Z))))) )
  **  (Int64Array.undef_seg inc (i + 1 ) n )
  **  (Int64Array.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "inc" ) )) # Ptr  |-> inc)
  **  ((( &( "dec" ) )) # Ptr  |-> dec)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.undef_full dec n )
  **  (Int64Array.undef_full pre n )
  **  (Int64Array.undef_full suf n )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_5 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (i: Z)  (PreH1 : ((Znth i values 0) > ((Znth ((i - 1 ) - 0 ) inc_values 0) + 1 ))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Z) (inc_values)) = i)) (PreH10 : (LeftProfilePrefix values inc_values )) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)))),
  (Int64Array.seg inc 0 (i + 1 ) ((@app Z) (inc_values) (((@cons Z) ((Znth i values 0)) ((@nil Z))))) )
  **  (Int64Array.undef_seg inc (i + 1 ) n )
  **  (Int64Array.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "inc" ) )) # Ptr  |-> inc)
  **  ((( &( "dec" ) )) # Ptr  |-> dec)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.undef_full dec n )
  **  (Int64Array.undef_full pre n )
  **  (Int64Array.undef_full suf n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_6 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (i: Z)  (PreH1 : ((Znth i values 0) <= ((Znth ((i - 1 ) - 0 ) inc_values 0) + 1 ))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Z) (inc_values)) = i)) (PreH10 : (LeftProfilePrefix values inc_values )) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)))),
  (Int64Array.seg inc 0 (i + 1 ) ((@app Z) (inc_values) (((@cons Z) (((Znth ((i - 1 ) - 0 ) inc_values 0) + 1 )) ((@nil Z))))) )
  **  (Int64Array.undef_seg inc (i + 1 ) n )
  **  (Int64Array.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "inc" ) )) # Ptr  |-> inc)
  **  ((( &( "dec" ) )) # Ptr  |-> dec)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.undef_full dec n )
  **  (Int64Array.undef_full pre n )
  **  (Int64Array.undef_full suf n )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_7 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (i: Z)  (PreH1 : ((Znth i values 0) <= ((Znth ((i - 1 ) - 0 ) inc_values 0) + 1 ))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Z) (inc_values)) = i)) (PreH10 : (LeftProfilePrefix values inc_values )) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)))),
  (Int64Array.seg inc 0 (i + 1 ) ((@app Z) (inc_values) (((@cons Z) (((Znth ((i - 1 ) - 0 ) inc_values 0) + 1 )) ((@nil Z))))) )
  **  (Int64Array.undef_seg inc (i + 1 ) n )
  **  (Int64Array.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "inc" ) )) # Ptr  |-> inc)
  **  ((( &( "dec" ) )) # Ptr  |-> dec)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.undef_full dec n )
  **  (Int64Array.undef_full pre n )
  **  (Int64Array.undef_full suf n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_8 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Z) (inc_values)) = i)) (PreH9 : (LeftProfilePrefix values inc_values )) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)))),
  (Int64Array.seg inc 0 i inc_values )
  **  (Int64Array.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "inc" ) )) # Ptr  |-> inc)
  **  ((( &( "dec" ) )) # Ptr  |-> dec)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.undef_seg inc i n )
  **  (Int64Array.undef_full dec n )
  **  (Int64Array.undef_full pre n )
  **  (Int64Array.undef_full suf n )
|--
  “ (((Znth ((i - 1 ) - 0 ) inc_values 0) + 1 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth ((i - 1 ) - 0 ) inc_values 0) + 1 )) ”
.

Definition solver_safety_wit_9 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Z) (inc_values)) = i)) (PreH9 : (LeftProfilePrefix values inc_values )) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)))),
  (Int64Array.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "inc" ) )) # Ptr  |-> inc)
  **  ((( &( "dec" ) )) # Ptr  |-> dec)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.seg inc 0 i inc_values )
  **  (Int64Array.undef_seg inc i n )
  **  (Int64Array.undef_full dec n )
  **  (Int64Array.undef_full pre n )
  **  (Int64Array.undef_full suf n )
|--
  “ ((i - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i - 1 )) ”
.

Definition solver_safety_wit_10 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Z) (inc_values)) = i)) (PreH9 : (LeftProfilePrefix values inc_values )) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)))),
  (Int64Array.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "inc" ) )) # Ptr  |-> inc)
  **  ((( &( "dec" ) )) # Ptr  |-> dec)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.seg inc 0 i inc_values )
  **  (Int64Array.undef_seg inc i n )
  **  (Int64Array.undef_full dec n )
  **  (Int64Array.undef_full pre n )
  **  (Int64Array.undef_full suf n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_11 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Z) (inc_values)) = i)) (PreH9 : (LeftProfilePrefix values inc_values )) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)))),
  (Int64Array.seg inc 0 i inc_values )
  **  (Int64Array.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "inc" ) )) # Ptr  |-> inc)
  **  ((( &( "dec" ) )) # Ptr  |-> dec)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.undef_seg inc i n )
  **  (Int64Array.undef_full dec n )
  **  (Int64Array.undef_full pre n )
  **  (Int64Array.undef_full suf n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_12 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (i: Z)  (PreH1 : ((Znth i values 0) <= ((Znth ((i - 1 ) - 0 ) inc_values 0) + 1 ))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Z) (inc_values)) = i)) (PreH10 : (LeftProfilePrefix values inc_values )) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)))),
  (Int64Array.seg inc 0 i inc_values )
  **  (Int64Array.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "inc" ) )) # Ptr  |-> inc)
  **  ((( &( "dec" ) )) # Ptr  |-> dec)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.undef_seg inc i n )
  **  (Int64Array.undef_full dec n )
  **  (Int64Array.undef_full pre n )
  **  (Int64Array.undef_full suf n )
|--
  “ (((Znth ((i - 1 ) - 0 ) inc_values 0) + 1 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth ((i - 1 ) - 0 ) inc_values 0) + 1 )) ”
.

Definition solver_safety_wit_13 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (i: Z)  (PreH1 : ((Znth i values 0) <= ((Znth ((i - 1 ) - 0 ) inc_values 0) + 1 ))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Z) (inc_values)) = i)) (PreH10 : (LeftProfilePrefix values inc_values )) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)))),
  (Int64Array.seg inc 0 i inc_values )
  **  (Int64Array.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "inc" ) )) # Ptr  |-> inc)
  **  ((( &( "dec" ) )) # Ptr  |-> dec)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.undef_seg inc i n )
  **  (Int64Array.undef_full dec n )
  **  (Int64Array.undef_full pre n )
  **  (Int64Array.undef_full suf n )
|--
  “ ((i - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i - 1 )) ”
.

Definition solver_safety_wit_14 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (i: Z)  (PreH1 : ((Znth i values 0) <= ((Znth ((i - 1 ) - 0 ) inc_values 0) + 1 ))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Z) (inc_values)) = i)) (PreH10 : (LeftProfilePrefix values inc_values )) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)))),
  (Int64Array.seg inc 0 i inc_values )
  **  (Int64Array.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "inc" ) )) # Ptr  |-> inc)
  **  ((( &( "dec" ) )) # Ptr  |-> dec)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.undef_seg inc i n )
  **  (Int64Array.undef_full dec n )
  **  (Int64Array.undef_full pre n )
  **  (Int64Array.undef_full suf n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_15 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (i: Z)  (PreH1 : ((Znth i values 0) <= ((Znth ((i - 1 ) - 0 ) inc_values 0) + 1 ))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Z) (inc_values)) = i)) (PreH10 : (LeftProfilePrefix values inc_values )) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)))),
  (Int64Array.seg inc 0 i inc_values )
  **  (Int64Array.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "inc" ) )) # Ptr  |-> inc)
  **  ((( &( "dec" ) )) # Ptr  |-> dec)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.undef_seg inc i n )
  **  (Int64Array.undef_full dec n )
  **  (Int64Array.undef_full pre n )
  **  (Int64Array.undef_full suf n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_16 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z))  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH5 : (((@Zlength Z) (inc_values)) = n)) (PreH6 : (LeftProfilePrefix values inc_values )) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)))),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "inc" ) )) # Ptr  |-> inc)
  **  ((( &( "dec" ) )) # Ptr  |-> dec)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  (Int64Array.full a n values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.undef_full dec n )
  **  (Int64Array.undef_full pre n )
  **  (Int64Array.undef_full suf n )
|--
  “ ((n - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n - 1 )) ”
.

Definition solver_safety_wit_17 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z))  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH5 : (((@Zlength Z) (inc_values)) = n)) (PreH6 : (LeftProfilePrefix values inc_values )) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)))),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "inc" ) )) # Ptr  |-> inc)
  **  ((( &( "dec" ) )) # Ptr  |-> dec)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  (Int64Array.full a n values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.undef_full dec n )
  **  (Int64Array.undef_full pre n )
  **  (Int64Array.undef_full suf n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_18 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z))  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH5 : (((@Zlength Z) (inc_values)) = n)) (PreH6 : (LeftProfilePrefix values inc_values )) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)))),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "inc" ) )) # Ptr  |-> inc)
  **  ((( &( "dec" ) )) # Ptr  |-> dec)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  (Int64Array.full a n values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.undef_full dec n )
  **  (Int64Array.undef_full pre n )
  **  (Int64Array.undef_full suf n )
|--
  “ ((n - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n - 1 )) ”
.

Definition solver_safety_wit_19 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z))  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH5 : (((@Zlength Z) (inc_values)) = n)) (PreH6 : (LeftProfilePrefix values inc_values )) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)))),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "inc" ) )) # Ptr  |-> inc)
  **  ((( &( "dec" ) )) # Ptr  |-> dec)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  (Int64Array.full a n values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.undef_full dec n )
  **  (Int64Array.undef_full pre n )
  **  (Int64Array.undef_full suf n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_20 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z))  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH5 : (((@Zlength Z) (inc_values)) = n)) (PreH6 : (LeftProfilePrefix values inc_values )) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)))),
  ((( &( "i" ) )) # Int  |->_)
  **  (Int64Array.undef_seg dec 0 (n - 1 ) )
  **  (((dec + ((n - 1 ) * sizeof(INT64)))) # Int64  |-> (Znth (n - 1 ) values 0))
  **  (Int64Array.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "inc" ) )) # Ptr  |-> inc)
  **  ((( &( "dec" ) )) # Ptr  |-> dec)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.undef_full pre n )
  **  (Int64Array.undef_full suf n )
|--
  “ ((n - 2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n - 2 )) ”
.

Definition solver_safety_wit_21 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z))  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH5 : (((@Zlength Z) (inc_values)) = n)) (PreH6 : (LeftProfilePrefix values inc_values )) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)))),
  ((( &( "i" ) )) # Int  |->_)
  **  (Int64Array.undef_seg dec 0 (n - 1 ) )
  **  (((dec + ((n - 1 ) * sizeof(INT64)))) # Int64  |-> (Znth (n - 1 ) values 0))
  **  (Int64Array.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "inc" ) )) # Ptr  |-> inc)
  **  ((( &( "dec" ) )) # Ptr  |-> dec)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.undef_full pre n )
  **  (Int64Array.undef_full suf n )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_22 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (i: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH5 : (((@Zlength Z) (inc_values)) = n)) (PreH6 : (LeftProfilePrefix values inc_values )) (PreH7 : ((-1) <= i)) (PreH8 : (i <= (n - 2 ))) (PreH9 : (((@Zlength Z) (dec_values)) = ((n - i ) - 1 ))) (PreH10 : (RightProfileSuffix values dec_values )) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (dec_values)))) -> ((1 <= (Znth k dec_values 0)) /\ ((Znth k dec_values 0) <= 1000100000)))),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "inc" ) )) # Ptr  |-> inc)
  **  ((( &( "dec" ) )) # Ptr  |-> dec)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full a n values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.undef_seg dec 0 (i + 1 ) )
  **  (Int64Array.seg dec (i + 1 ) n dec_values )
  **  (Int64Array.undef_full pre n )
  **  (Int64Array.undef_full suf n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_23 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (i: Z)  (PreH1 : ((Znth i values 0) > ((Znth ((i + 1 ) - (i + 1 ) ) dec_values 0) + 1 ))) (PreH2 : (i >= 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH7 : (((@Zlength Z) (inc_values)) = n)) (PreH8 : (LeftProfilePrefix values inc_values )) (PreH9 : ((-1) <= i)) (PreH10 : (i <= (n - 2 ))) (PreH11 : (((@Zlength Z) (dec_values)) = ((n - i ) - 1 ))) (PreH12 : (RightProfileSuffix values dec_values )) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (dec_values)))) -> ((1 <= (Znth k dec_values 0)) /\ ((Znth k dec_values 0) <= 1000100000)))),
  (Int64Array.undef_seg dec 0 i )
  **  (((dec + (i * sizeof(INT64)))) # Int64  |-> (Znth i values 0))
  **  (Int64Array.full a n values )
  **  (Int64Array.seg dec (i + 1 ) n dec_values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "inc" ) )) # Ptr  |-> inc)
  **  ((( &( "dec" ) )) # Ptr  |-> dec)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.undef_full pre n )
  **  (Int64Array.undef_full suf n )
|--
  “ ((i - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i - 1 )) ”
.

Definition solver_safety_wit_24 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (i: Z)  (PreH1 : ((Znth i values 0) > ((Znth ((i + 1 ) - (i + 1 ) ) dec_values 0) + 1 ))) (PreH2 : (i >= 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH7 : (((@Zlength Z) (inc_values)) = n)) (PreH8 : (LeftProfilePrefix values inc_values )) (PreH9 : ((-1) <= i)) (PreH10 : (i <= (n - 2 ))) (PreH11 : (((@Zlength Z) (dec_values)) = ((n - i ) - 1 ))) (PreH12 : (RightProfileSuffix values dec_values )) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (dec_values)))) -> ((1 <= (Znth k dec_values 0)) /\ ((Znth k dec_values 0) <= 1000100000)))),
  (Int64Array.undef_seg dec 0 i )
  **  (((dec + (i * sizeof(INT64)))) # Int64  |-> (Znth i values 0))
  **  (Int64Array.full a n values )
  **  (Int64Array.seg dec (i + 1 ) n dec_values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "inc" ) )) # Ptr  |-> inc)
  **  ((( &( "dec" ) )) # Ptr  |-> dec)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.undef_full pre n )
  **  (Int64Array.undef_full suf n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_25 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (i: Z)  (PreH1 : ((Znth i values 0) <= ((Znth ((i + 1 ) - (i + 1 ) ) dec_values 0) + 1 ))) (PreH2 : (i >= 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH7 : (((@Zlength Z) (inc_values)) = n)) (PreH8 : (LeftProfilePrefix values inc_values )) (PreH9 : ((-1) <= i)) (PreH10 : (i <= (n - 2 ))) (PreH11 : (((@Zlength Z) (dec_values)) = ((n - i ) - 1 ))) (PreH12 : (RightProfileSuffix values dec_values )) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (dec_values)))) -> ((1 <= (Znth k dec_values 0)) /\ ((Znth k dec_values 0) <= 1000100000)))),
  (Int64Array.undef_seg dec 0 i )
  **  (((dec + (i * sizeof(INT64)))) # Int64  |-> ((Znth ((i + 1 ) - (i + 1 ) ) dec_values 0) + 1 ))
  **  (Int64Array.seg dec (i + 1 ) n dec_values )
  **  (Int64Array.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "inc" ) )) # Ptr  |-> inc)
  **  ((( &( "dec" ) )) # Ptr  |-> dec)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.undef_full pre n )
  **  (Int64Array.undef_full suf n )
|--
  “ ((i - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i - 1 )) ”
.

Definition solver_safety_wit_26 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (i: Z)  (PreH1 : ((Znth i values 0) <= ((Znth ((i + 1 ) - (i + 1 ) ) dec_values 0) + 1 ))) (PreH2 : (i >= 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH7 : (((@Zlength Z) (inc_values)) = n)) (PreH8 : (LeftProfilePrefix values inc_values )) (PreH9 : ((-1) <= i)) (PreH10 : (i <= (n - 2 ))) (PreH11 : (((@Zlength Z) (dec_values)) = ((n - i ) - 1 ))) (PreH12 : (RightProfileSuffix values dec_values )) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (dec_values)))) -> ((1 <= (Znth k dec_values 0)) /\ ((Znth k dec_values 0) <= 1000100000)))),
  (Int64Array.undef_seg dec 0 i )
  **  (((dec + (i * sizeof(INT64)))) # Int64  |-> ((Znth ((i + 1 ) - (i + 1 ) ) dec_values 0) + 1 ))
  **  (Int64Array.seg dec (i + 1 ) n dec_values )
  **  (Int64Array.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "inc" ) )) # Ptr  |-> inc)
  **  ((( &( "dec" ) )) # Ptr  |-> dec)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.undef_full pre n )
  **  (Int64Array.undef_full suf n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_27 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (i: Z)  (PreH1 : (i >= 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH6 : (((@Zlength Z) (inc_values)) = n)) (PreH7 : (LeftProfilePrefix values inc_values )) (PreH8 : ((-1) <= i)) (PreH9 : (i <= (n - 2 ))) (PreH10 : (((@Zlength Z) (dec_values)) = ((n - i ) - 1 ))) (PreH11 : (RightProfileSuffix values dec_values )) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (dec_values)))) -> ((1 <= (Znth k dec_values 0)) /\ ((Znth k dec_values 0) <= 1000100000)))),
  (Int64Array.seg dec (i + 1 ) n dec_values )
  **  (Int64Array.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "inc" ) )) # Ptr  |-> inc)
  **  ((( &( "dec" ) )) # Ptr  |-> dec)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.undef_seg dec 0 (i + 1 ) )
  **  (Int64Array.undef_full pre n )
  **  (Int64Array.undef_full suf n )
|--
  “ (((Znth ((i + 1 ) - (i + 1 ) ) dec_values 0) + 1 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth ((i + 1 ) - (i + 1 ) ) dec_values 0) + 1 )) ”
.

Definition solver_safety_wit_28 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (i: Z)  (PreH1 : (i >= 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH6 : (((@Zlength Z) (inc_values)) = n)) (PreH7 : (LeftProfilePrefix values inc_values )) (PreH8 : ((-1) <= i)) (PreH9 : (i <= (n - 2 ))) (PreH10 : (((@Zlength Z) (dec_values)) = ((n - i ) - 1 ))) (PreH11 : (RightProfileSuffix values dec_values )) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (dec_values)))) -> ((1 <= (Znth k dec_values 0)) /\ ((Znth k dec_values 0) <= 1000100000)))),
  (Int64Array.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "inc" ) )) # Ptr  |-> inc)
  **  ((( &( "dec" ) )) # Ptr  |-> dec)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.undef_seg dec 0 (i + 1 ) )
  **  (Int64Array.seg dec (i + 1 ) n dec_values )
  **  (Int64Array.undef_full pre n )
  **  (Int64Array.undef_full suf n )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_29 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (i: Z)  (PreH1 : (i >= 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH6 : (((@Zlength Z) (inc_values)) = n)) (PreH7 : (LeftProfilePrefix values inc_values )) (PreH8 : ((-1) <= i)) (PreH9 : (i <= (n - 2 ))) (PreH10 : (((@Zlength Z) (dec_values)) = ((n - i ) - 1 ))) (PreH11 : (RightProfileSuffix values dec_values )) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (dec_values)))) -> ((1 <= (Znth k dec_values 0)) /\ ((Znth k dec_values 0) <= 1000100000)))),
  (Int64Array.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "inc" ) )) # Ptr  |-> inc)
  **  ((( &( "dec" ) )) # Ptr  |-> dec)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.undef_seg dec 0 (i + 1 ) )
  **  (Int64Array.seg dec (i + 1 ) n dec_values )
  **  (Int64Array.undef_full pre n )
  **  (Int64Array.undef_full suf n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_30 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (i: Z)  (PreH1 : (i >= 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH6 : (((@Zlength Z) (inc_values)) = n)) (PreH7 : (LeftProfilePrefix values inc_values )) (PreH8 : ((-1) <= i)) (PreH9 : (i <= (n - 2 ))) (PreH10 : (((@Zlength Z) (dec_values)) = ((n - i ) - 1 ))) (PreH11 : (RightProfileSuffix values dec_values )) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (dec_values)))) -> ((1 <= (Znth k dec_values 0)) /\ ((Znth k dec_values 0) <= 1000100000)))),
  (Int64Array.seg dec (i + 1 ) n dec_values )
  **  (Int64Array.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "inc" ) )) # Ptr  |-> inc)
  **  ((( &( "dec" ) )) # Ptr  |-> dec)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.undef_seg dec 0 (i + 1 ) )
  **  (Int64Array.undef_full pre n )
  **  (Int64Array.undef_full suf n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_31 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (i: Z)  (PreH1 : ((Znth i values 0) <= ((Znth ((i + 1 ) - (i + 1 ) ) dec_values 0) + 1 ))) (PreH2 : (i >= 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH7 : (((@Zlength Z) (inc_values)) = n)) (PreH8 : (LeftProfilePrefix values inc_values )) (PreH9 : ((-1) <= i)) (PreH10 : (i <= (n - 2 ))) (PreH11 : (((@Zlength Z) (dec_values)) = ((n - i ) - 1 ))) (PreH12 : (RightProfileSuffix values dec_values )) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (dec_values)))) -> ((1 <= (Znth k dec_values 0)) /\ ((Znth k dec_values 0) <= 1000100000)))),
  (Int64Array.seg dec (i + 1 ) n dec_values )
  **  (Int64Array.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "inc" ) )) # Ptr  |-> inc)
  **  ((( &( "dec" ) )) # Ptr  |-> dec)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.undef_seg dec 0 (i + 1 ) )
  **  (Int64Array.undef_full pre n )
  **  (Int64Array.undef_full suf n )
|--
  “ (((Znth ((i + 1 ) - (i + 1 ) ) dec_values 0) + 1 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth ((i + 1 ) - (i + 1 ) ) dec_values 0) + 1 )) ”
.

Definition solver_safety_wit_32 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (i: Z)  (PreH1 : ((Znth i values 0) <= ((Znth ((i + 1 ) - (i + 1 ) ) dec_values 0) + 1 ))) (PreH2 : (i >= 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH7 : (((@Zlength Z) (inc_values)) = n)) (PreH8 : (LeftProfilePrefix values inc_values )) (PreH9 : ((-1) <= i)) (PreH10 : (i <= (n - 2 ))) (PreH11 : (((@Zlength Z) (dec_values)) = ((n - i ) - 1 ))) (PreH12 : (RightProfileSuffix values dec_values )) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (dec_values)))) -> ((1 <= (Znth k dec_values 0)) /\ ((Znth k dec_values 0) <= 1000100000)))),
  (Int64Array.seg dec (i + 1 ) n dec_values )
  **  (Int64Array.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "inc" ) )) # Ptr  |-> inc)
  **  ((( &( "dec" ) )) # Ptr  |-> dec)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.undef_seg dec 0 (i + 1 ) )
  **  (Int64Array.undef_full pre n )
  **  (Int64Array.undef_full suf n )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_33 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (i: Z)  (PreH1 : ((Znth i values 0) <= ((Znth ((i + 1 ) - (i + 1 ) ) dec_values 0) + 1 ))) (PreH2 : (i >= 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH7 : (((@Zlength Z) (inc_values)) = n)) (PreH8 : (LeftProfilePrefix values inc_values )) (PreH9 : ((-1) <= i)) (PreH10 : (i <= (n - 2 ))) (PreH11 : (((@Zlength Z) (dec_values)) = ((n - i ) - 1 ))) (PreH12 : (RightProfileSuffix values dec_values )) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (dec_values)))) -> ((1 <= (Znth k dec_values 0)) /\ ((Znth k dec_values 0) <= 1000100000)))),
  (Int64Array.seg dec (i + 1 ) n dec_values )
  **  (Int64Array.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "inc" ) )) # Ptr  |-> inc)
  **  ((( &( "dec" ) )) # Ptr  |-> dec)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.undef_seg dec 0 (i + 1 ) )
  **  (Int64Array.undef_full pre n )
  **  (Int64Array.undef_full suf n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_34 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (i: Z)  (PreH1 : ((Znth i values 0) <= ((Znth ((i + 1 ) - (i + 1 ) ) dec_values 0) + 1 ))) (PreH2 : (i >= 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH7 : (((@Zlength Z) (inc_values)) = n)) (PreH8 : (LeftProfilePrefix values inc_values )) (PreH9 : ((-1) <= i)) (PreH10 : (i <= (n - 2 ))) (PreH11 : (((@Zlength Z) (dec_values)) = ((n - i ) - 1 ))) (PreH12 : (RightProfileSuffix values dec_values )) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (dec_values)))) -> ((1 <= (Znth k dec_values 0)) /\ ((Znth k dec_values 0) <= 1000100000)))),
  (Int64Array.seg dec (i + 1 ) n dec_values )
  **  (Int64Array.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "inc" ) )) # Ptr  |-> inc)
  **  ((( &( "dec" ) )) # Ptr  |-> dec)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.undef_seg dec 0 (i + 1 ) )
  **  (Int64Array.undef_full pre n )
  **  (Int64Array.undef_full suf n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_35 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (dec_values: (@list Z))  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH5 : (((@Zlength Z) (inc_values)) = n)) (PreH6 : (LeftProfilePrefix values inc_values )) (PreH7 : (((@Zlength Z) (dec_values)) = n)) (PreH8 : (RightProfileSuffix values dec_values )) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k dec_values 0)) /\ ((Znth k dec_values 0) <= 1000100000)))),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "inc" ) )) # Ptr  |-> inc)
  **  ((( &( "dec" ) )) # Ptr  |-> dec)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  (Int64Array.full a n values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.full dec n dec_values )
  **  (Int64Array.undef_full pre n )
  **  (Int64Array.undef_full suf n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_36 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (dec_values: (@list Z))  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH5 : (((@Zlength Z) (inc_values)) = n)) (PreH6 : (LeftProfilePrefix values inc_values )) (PreH7 : (((@Zlength Z) (dec_values)) = n)) (PreH8 : (RightProfileSuffix values dec_values )) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k dec_values 0)) /\ ((Znth k dec_values 0) <= 1000100000)))),
  (Int64Array.full a n values )
  **  (Int64Array.full inc n inc_values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "inc" ) )) # Ptr  |-> inc)
  **  ((( &( "dec" ) )) # Ptr  |-> dec)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  (Int64Array.full dec n dec_values )
  **  (Int64Array.undef_full pre n )
  **  (Int64Array.undef_full suf n )
|--
  “ (((Znth 0 inc_values 0) - (Znth 0 values 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth 0 inc_values 0) - (Znth 0 values 0) )) ”
.

Definition solver_safety_wit_37 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (dec_values: (@list Z))  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH5 : (((@Zlength Z) (inc_values)) = n)) (PreH6 : (LeftProfilePrefix values inc_values )) (PreH7 : (((@Zlength Z) (dec_values)) = n)) (PreH8 : (RightProfileSuffix values dec_values )) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k dec_values 0)) /\ ((Znth k dec_values 0) <= 1000100000)))),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "inc" ) )) # Ptr  |-> inc)
  **  ((( &( "dec" ) )) # Ptr  |-> dec)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  (Int64Array.full a n values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.full dec n dec_values )
  **  (Int64Array.undef_full pre n )
  **  (Int64Array.undef_full suf n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_38 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (dec_values: (@list Z))  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH5 : (((@Zlength Z) (inc_values)) = n)) (PreH6 : (LeftProfilePrefix values inc_values )) (PreH7 : (((@Zlength Z) (dec_values)) = n)) (PreH8 : (RightProfileSuffix values dec_values )) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k dec_values 0)) /\ ((Znth k dec_values 0) <= 1000100000)))),
  (Int64Array.full inc n inc_values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "inc" ) )) # Ptr  |-> inc)
  **  ((( &( "dec" ) )) # Ptr  |-> dec)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  (Int64Array.full a n values )
  **  (Int64Array.full dec n dec_values )
  **  (Int64Array.undef_full pre n )
  **  (Int64Array.undef_full suf n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_39 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (dec_values: (@list Z))  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH5 : (((@Zlength Z) (inc_values)) = n)) (PreH6 : (LeftProfilePrefix values inc_values )) (PreH7 : (((@Zlength Z) (dec_values)) = n)) (PreH8 : (RightProfileSuffix values dec_values )) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k dec_values 0)) /\ ((Znth k dec_values 0) <= 1000100000)))),
  ((( &( "i" ) )) # Int  |->_)
  **  (((pre + (0 * sizeof(INT64)))) # Int64  |-> ((Znth 0 inc_values 0) - (Znth 0 values 0) ))
  **  (Int64Array.undef_seg pre 1 n )
  **  (Int64Array.full a n values )
  **  (Int64Array.full inc n inc_values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "inc" ) )) # Ptr  |-> inc)
  **  ((( &( "dec" ) )) # Ptr  |-> dec)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  (Int64Array.full dec n dec_values )
  **  (Int64Array.undef_full suf n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_40 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (pre_values: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH6 : (((@Zlength Z) (inc_values)) = n)) (PreH7 : (LeftProfilePrefix values inc_values )) (PreH8 : (((@Zlength Z) (dec_values)) = n)) (PreH9 : (RightProfileSuffix values dec_values )) (PreH10 : (1 <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Z) (pre_values)) = i)) (PreH13 : (PartialPrefixCosts values inc_values pre_values )) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= 100010000000000)))),
  (Int64Array.seg pre 0 (i + 1 ) ((@app Z) (pre_values) (((@cons Z) (((Znth ((i - 1 ) - 0 ) pre_values 0) + ((Znth i inc_values 0) - (Znth i values 0) ) )) ((@nil Z))))) )
  **  (Int64Array.undef_seg pre (i + 1 ) n )
  **  (Int64Array.full a n values )
  **  (Int64Array.full inc n inc_values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "inc" ) )) # Ptr  |-> inc)
  **  ((( &( "dec" ) )) # Ptr  |-> dec)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full dec n dec_values )
  **  (Int64Array.undef_full suf n )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_41 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (pre_values: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH6 : (((@Zlength Z) (inc_values)) = n)) (PreH7 : (LeftProfilePrefix values inc_values )) (PreH8 : (((@Zlength Z) (dec_values)) = n)) (PreH9 : (RightProfileSuffix values dec_values )) (PreH10 : (1 <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Z) (pre_values)) = i)) (PreH13 : (PartialPrefixCosts values inc_values pre_values )) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= 100010000000000)))),
  (Int64Array.seg pre 0 (i + 1 ) ((@app Z) (pre_values) (((@cons Z) (((Znth ((i - 1 ) - 0 ) pre_values 0) + ((Znth i inc_values 0) - (Znth i values 0) ) )) ((@nil Z))))) )
  **  (Int64Array.undef_seg pre (i + 1 ) n )
  **  (Int64Array.full a n values )
  **  (Int64Array.full inc n inc_values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "inc" ) )) # Ptr  |-> inc)
  **  ((( &( "dec" ) )) # Ptr  |-> dec)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full dec n dec_values )
  **  (Int64Array.undef_full suf n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_42 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (pre_values: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH6 : (((@Zlength Z) (inc_values)) = n)) (PreH7 : (LeftProfilePrefix values inc_values )) (PreH8 : (((@Zlength Z) (dec_values)) = n)) (PreH9 : (RightProfileSuffix values dec_values )) (PreH10 : (1 <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Z) (pre_values)) = i)) (PreH13 : (PartialPrefixCosts values inc_values pre_values )) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= 100010000000000)))),
  (Int64Array.full a n values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.seg pre 0 i pre_values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "inc" ) )) # Ptr  |-> inc)
  **  ((( &( "dec" ) )) # Ptr  |-> dec)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full dec n dec_values )
  **  (Int64Array.undef_seg pre i n )
  **  (Int64Array.undef_full suf n )
|--
  “ (((Znth ((i - 1 ) - 0 ) pre_values 0) + ((Znth i inc_values 0) - (Znth i values 0) ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth ((i - 1 ) - 0 ) pre_values 0) + ((Znth i inc_values 0) - (Znth i values 0) ) )) ”
.

Definition solver_safety_wit_43 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (pre_values: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH6 : (((@Zlength Z) (inc_values)) = n)) (PreH7 : (LeftProfilePrefix values inc_values )) (PreH8 : (((@Zlength Z) (dec_values)) = n)) (PreH9 : (RightProfileSuffix values dec_values )) (PreH10 : (1 <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Z) (pre_values)) = i)) (PreH13 : (PartialPrefixCosts values inc_values pre_values )) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= 100010000000000)))),
  (Int64Array.full a n values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.seg pre 0 i pre_values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "inc" ) )) # Ptr  |-> inc)
  **  ((( &( "dec" ) )) # Ptr  |-> dec)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full dec n dec_values )
  **  (Int64Array.undef_seg pre i n )
  **  (Int64Array.undef_full suf n )
|--
  “ (((Znth i inc_values 0) - (Znth i values 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth i inc_values 0) - (Znth i values 0) )) ”
.

Definition solver_safety_wit_44 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (pre_values: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH6 : (((@Zlength Z) (inc_values)) = n)) (PreH7 : (LeftProfilePrefix values inc_values )) (PreH8 : (((@Zlength Z) (dec_values)) = n)) (PreH9 : (RightProfileSuffix values dec_values )) (PreH10 : (1 <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Z) (pre_values)) = i)) (PreH13 : (PartialPrefixCosts values inc_values pre_values )) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= 100010000000000)))),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "inc" ) )) # Ptr  |-> inc)
  **  ((( &( "dec" ) )) # Ptr  |-> dec)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full a n values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.full dec n dec_values )
  **  (Int64Array.seg pre 0 i pre_values )
  **  (Int64Array.undef_seg pre i n )
  **  (Int64Array.undef_full suf n )
|--
  “ ((i - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i - 1 )) ”
.

Definition solver_safety_wit_45 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (pre_values: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH6 : (((@Zlength Z) (inc_values)) = n)) (PreH7 : (LeftProfilePrefix values inc_values )) (PreH8 : (((@Zlength Z) (dec_values)) = n)) (PreH9 : (RightProfileSuffix values dec_values )) (PreH10 : (1 <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Z) (pre_values)) = i)) (PreH13 : (PartialPrefixCosts values inc_values pre_values )) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= 100010000000000)))),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "inc" ) )) # Ptr  |-> inc)
  **  ((( &( "dec" ) )) # Ptr  |-> dec)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full a n values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.full dec n dec_values )
  **  (Int64Array.seg pre 0 i pre_values )
  **  (Int64Array.undef_seg pre i n )
  **  (Int64Array.undef_full suf n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_46 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (pre_values: (@list Z))  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH5 : (((@Zlength Z) (inc_values)) = n)) (PreH6 : (LeftProfilePrefix values inc_values )) (PreH7 : (((@Zlength Z) (dec_values)) = n)) (PreH8 : (RightProfileSuffix values dec_values )) (PreH9 : (((@Zlength Z) (pre_values)) = n)) (PreH10 : (PrefixCosts values inc_values pre_values )) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000)))),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "inc" ) )) # Ptr  |-> inc)
  **  ((( &( "dec" ) )) # Ptr  |-> dec)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  (Int64Array.full a n values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.full dec n dec_values )
  **  (Int64Array.full pre n pre_values )
  **  (Int64Array.undef_full suf n )
|--
  “ ((n - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n - 1 )) ”
.

Definition solver_safety_wit_47 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (pre_values: (@list Z))  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH5 : (((@Zlength Z) (inc_values)) = n)) (PreH6 : (LeftProfilePrefix values inc_values )) (PreH7 : (((@Zlength Z) (dec_values)) = n)) (PreH8 : (RightProfileSuffix values dec_values )) (PreH9 : (((@Zlength Z) (pre_values)) = n)) (PreH10 : (PrefixCosts values inc_values pre_values )) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000)))),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "inc" ) )) # Ptr  |-> inc)
  **  ((( &( "dec" ) )) # Ptr  |-> dec)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  (Int64Array.full a n values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.full dec n dec_values )
  **  (Int64Array.full pre n pre_values )
  **  (Int64Array.undef_full suf n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_48 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (pre_values: (@list Z))  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH5 : (((@Zlength Z) (inc_values)) = n)) (PreH6 : (LeftProfilePrefix values inc_values )) (PreH7 : (((@Zlength Z) (dec_values)) = n)) (PreH8 : (RightProfileSuffix values dec_values )) (PreH9 : (((@Zlength Z) (pre_values)) = n)) (PreH10 : (PrefixCosts values inc_values pre_values )) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000)))),
  (Int64Array.full a n values )
  **  (Int64Array.full dec n dec_values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "inc" ) )) # Ptr  |-> inc)
  **  ((( &( "dec" ) )) # Ptr  |-> dec)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.full pre n pre_values )
  **  (Int64Array.undef_full suf n )
|--
  “ (((Znth (n - 1 ) dec_values 0) - (Znth (n - 1 ) values 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth (n - 1 ) dec_values 0) - (Znth (n - 1 ) values 0) )) ”
.

Definition solver_safety_wit_49 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (pre_values: (@list Z))  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH5 : (((@Zlength Z) (inc_values)) = n)) (PreH6 : (LeftProfilePrefix values inc_values )) (PreH7 : (((@Zlength Z) (dec_values)) = n)) (PreH8 : (RightProfileSuffix values dec_values )) (PreH9 : (((@Zlength Z) (pre_values)) = n)) (PreH10 : (PrefixCosts values inc_values pre_values )) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000)))),
  (Int64Array.full dec n dec_values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "inc" ) )) # Ptr  |-> inc)
  **  ((( &( "dec" ) )) # Ptr  |-> dec)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  (Int64Array.full a n values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.full pre n pre_values )
  **  (Int64Array.undef_full suf n )
|--
  “ ((n - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n - 1 )) ”
.

Definition solver_safety_wit_50 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (pre_values: (@list Z))  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH5 : (((@Zlength Z) (inc_values)) = n)) (PreH6 : (LeftProfilePrefix values inc_values )) (PreH7 : (((@Zlength Z) (dec_values)) = n)) (PreH8 : (RightProfileSuffix values dec_values )) (PreH9 : (((@Zlength Z) (pre_values)) = n)) (PreH10 : (PrefixCosts values inc_values pre_values )) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000)))),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "inc" ) )) # Ptr  |-> inc)
  **  ((( &( "dec" ) )) # Ptr  |-> dec)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  (Int64Array.full a n values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.full dec n dec_values )
  **  (Int64Array.full pre n pre_values )
  **  (Int64Array.undef_full suf n )
|--
  “ ((n - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n - 1 )) ”
.

Definition solver_safety_wit_51 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (pre_values: (@list Z))  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH5 : (((@Zlength Z) (inc_values)) = n)) (PreH6 : (LeftProfilePrefix values inc_values )) (PreH7 : (((@Zlength Z) (dec_values)) = n)) (PreH8 : (RightProfileSuffix values dec_values )) (PreH9 : (((@Zlength Z) (pre_values)) = n)) (PreH10 : (PrefixCosts values inc_values pre_values )) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000)))),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "inc" ) )) # Ptr  |-> inc)
  **  ((( &( "dec" ) )) # Ptr  |-> dec)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  (Int64Array.full a n values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.full dec n dec_values )
  **  (Int64Array.full pre n pre_values )
  **  (Int64Array.undef_full suf n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_52 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (pre_values: (@list Z))  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH5 : (((@Zlength Z) (inc_values)) = n)) (PreH6 : (LeftProfilePrefix values inc_values )) (PreH7 : (((@Zlength Z) (dec_values)) = n)) (PreH8 : (RightProfileSuffix values dec_values )) (PreH9 : (((@Zlength Z) (pre_values)) = n)) (PreH10 : (PrefixCosts values inc_values pre_values )) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000)))),
  (Int64Array.full dec n dec_values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "inc" ) )) # Ptr  |-> inc)
  **  ((( &( "dec" ) )) # Ptr  |-> dec)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  (Int64Array.full a n values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.full pre n pre_values )
  **  (Int64Array.undef_full suf n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_53 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (pre_values: (@list Z))  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH5 : (((@Zlength Z) (inc_values)) = n)) (PreH6 : (LeftProfilePrefix values inc_values )) (PreH7 : (((@Zlength Z) (dec_values)) = n)) (PreH8 : (RightProfileSuffix values dec_values )) (PreH9 : (((@Zlength Z) (pre_values)) = n)) (PreH10 : (PrefixCosts values inc_values pre_values )) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000)))),
  ((( &( "i" ) )) # Int  |->_)
  **  (Int64Array.undef_seg suf 0 (n - 1 ) )
  **  (((suf + ((n - 1 ) * sizeof(INT64)))) # Int64  |-> ((Znth (n - 1 ) dec_values 0) - (Znth (n - 1 ) values 0) ))
  **  (Int64Array.full a n values )
  **  (Int64Array.full dec n dec_values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "inc" ) )) # Ptr  |-> inc)
  **  ((( &( "dec" ) )) # Ptr  |-> dec)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.full pre n pre_values )
|--
  “ ((n - 2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n - 2 )) ”
.

Definition solver_safety_wit_54 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (pre_values: (@list Z))  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH5 : (((@Zlength Z) (inc_values)) = n)) (PreH6 : (LeftProfilePrefix values inc_values )) (PreH7 : (((@Zlength Z) (dec_values)) = n)) (PreH8 : (RightProfileSuffix values dec_values )) (PreH9 : (((@Zlength Z) (pre_values)) = n)) (PreH10 : (PrefixCosts values inc_values pre_values )) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000)))),
  ((( &( "i" ) )) # Int  |->_)
  **  (Int64Array.undef_seg suf 0 (n - 1 ) )
  **  (((suf + ((n - 1 ) * sizeof(INT64)))) # Int64  |-> ((Znth (n - 1 ) dec_values 0) - (Znth (n - 1 ) values 0) ))
  **  (Int64Array.full a n values )
  **  (Int64Array.full dec n dec_values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "inc" ) )) # Ptr  |-> inc)
  **  ((( &( "dec" ) )) # Ptr  |-> dec)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.full pre n pre_values )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_55 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (pre_values: (@list Z)) (suf_values: (@list Z)) (i: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH5 : (((@Zlength Z) (inc_values)) = n)) (PreH6 : (LeftProfilePrefix values inc_values )) (PreH7 : (((@Zlength Z) (dec_values)) = n)) (PreH8 : (RightProfileSuffix values dec_values )) (PreH9 : (((@Zlength Z) (pre_values)) = n)) (PreH10 : (PrefixCosts values inc_values pre_values )) (PreH11 : ((-1) <= i)) (PreH12 : (i <= (n - 2 ))) (PreH13 : (((@Zlength Z) (suf_values)) = ((n - i ) - 1 ))) (PreH14 : (PartialSuffixCosts values dec_values suf_values )) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000)))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (suf_values)))) -> ((0 <= (Znth k suf_values 0)) /\ ((Znth k suf_values 0) <= 100010000000000)))),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "inc" ) )) # Ptr  |-> inc)
  **  ((( &( "dec" ) )) # Ptr  |-> dec)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full a n values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.full dec n dec_values )
  **  (Int64Array.full pre n pre_values )
  **  (Int64Array.undef_seg suf 0 (i + 1 ) )
  **  (Int64Array.seg suf (i + 1 ) n suf_values )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_56 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (pre_values: (@list Z)) (suf_values: (@list Z)) (i: Z)  (PreH1 : (i >= 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH6 : (((@Zlength Z) (inc_values)) = n)) (PreH7 : (LeftProfilePrefix values inc_values )) (PreH8 : (((@Zlength Z) (dec_values)) = n)) (PreH9 : (RightProfileSuffix values dec_values )) (PreH10 : (((@Zlength Z) (pre_values)) = n)) (PreH11 : (PrefixCosts values inc_values pre_values )) (PreH12 : ((-1) <= i)) (PreH13 : (i <= (n - 2 ))) (PreH14 : (((@Zlength Z) (suf_values)) = ((n - i ) - 1 ))) (PreH15 : (PartialSuffixCosts values dec_values suf_values )) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000)))) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (suf_values)))) -> ((0 <= (Znth k suf_values 0)) /\ ((Znth k suf_values 0) <= 100010000000000)))),
  (Int64Array.undef_seg suf 0 i )
  **  (((suf + (i * sizeof(INT64)))) # Int64  |-> ((Znth ((i + 1 ) - (i + 1 ) ) suf_values 0) + ((Znth i dec_values 0) - (Znth i values 0) ) ))
  **  (Int64Array.full a n values )
  **  (Int64Array.full dec n dec_values )
  **  (Int64Array.seg suf (i + 1 ) n suf_values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "inc" ) )) # Ptr  |-> inc)
  **  ((( &( "dec" ) )) # Ptr  |-> dec)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.full pre n pre_values )
|--
  “ ((i - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i - 1 )) ”
.

Definition solver_safety_wit_57 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (pre_values: (@list Z)) (suf_values: (@list Z)) (i: Z)  (PreH1 : (i >= 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH6 : (((@Zlength Z) (inc_values)) = n)) (PreH7 : (LeftProfilePrefix values inc_values )) (PreH8 : (((@Zlength Z) (dec_values)) = n)) (PreH9 : (RightProfileSuffix values dec_values )) (PreH10 : (((@Zlength Z) (pre_values)) = n)) (PreH11 : (PrefixCosts values inc_values pre_values )) (PreH12 : ((-1) <= i)) (PreH13 : (i <= (n - 2 ))) (PreH14 : (((@Zlength Z) (suf_values)) = ((n - i ) - 1 ))) (PreH15 : (PartialSuffixCosts values dec_values suf_values )) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000)))) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (suf_values)))) -> ((0 <= (Znth k suf_values 0)) /\ ((Znth k suf_values 0) <= 100010000000000)))),
  (Int64Array.undef_seg suf 0 i )
  **  (((suf + (i * sizeof(INT64)))) # Int64  |-> ((Znth ((i + 1 ) - (i + 1 ) ) suf_values 0) + ((Znth i dec_values 0) - (Znth i values 0) ) ))
  **  (Int64Array.full a n values )
  **  (Int64Array.full dec n dec_values )
  **  (Int64Array.seg suf (i + 1 ) n suf_values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "inc" ) )) # Ptr  |-> inc)
  **  ((( &( "dec" ) )) # Ptr  |-> dec)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.full pre n pre_values )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_58 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (pre_values: (@list Z)) (suf_values: (@list Z)) (i: Z)  (PreH1 : (i >= 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH6 : (((@Zlength Z) (inc_values)) = n)) (PreH7 : (LeftProfilePrefix values inc_values )) (PreH8 : (((@Zlength Z) (dec_values)) = n)) (PreH9 : (RightProfileSuffix values dec_values )) (PreH10 : (((@Zlength Z) (pre_values)) = n)) (PreH11 : (PrefixCosts values inc_values pre_values )) (PreH12 : ((-1) <= i)) (PreH13 : (i <= (n - 2 ))) (PreH14 : (((@Zlength Z) (suf_values)) = ((n - i ) - 1 ))) (PreH15 : (PartialSuffixCosts values dec_values suf_values )) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000)))) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (suf_values)))) -> ((0 <= (Znth k suf_values 0)) /\ ((Znth k suf_values 0) <= 100010000000000)))),
  (Int64Array.full a n values )
  **  (Int64Array.full dec n dec_values )
  **  (Int64Array.seg suf (i + 1 ) n suf_values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "inc" ) )) # Ptr  |-> inc)
  **  ((( &( "dec" ) )) # Ptr  |-> dec)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.full pre n pre_values )
  **  (Int64Array.undef_seg suf 0 (i + 1 ) )
|--
  “ (((Znth ((i + 1 ) - (i + 1 ) ) suf_values 0) + ((Znth i dec_values 0) - (Znth i values 0) ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth ((i + 1 ) - (i + 1 ) ) suf_values 0) + ((Znth i dec_values 0) - (Znth i values 0) ) )) ”
.

Definition solver_safety_wit_59 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (pre_values: (@list Z)) (suf_values: (@list Z)) (i: Z)  (PreH1 : (i >= 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH6 : (((@Zlength Z) (inc_values)) = n)) (PreH7 : (LeftProfilePrefix values inc_values )) (PreH8 : (((@Zlength Z) (dec_values)) = n)) (PreH9 : (RightProfileSuffix values dec_values )) (PreH10 : (((@Zlength Z) (pre_values)) = n)) (PreH11 : (PrefixCosts values inc_values pre_values )) (PreH12 : ((-1) <= i)) (PreH13 : (i <= (n - 2 ))) (PreH14 : (((@Zlength Z) (suf_values)) = ((n - i ) - 1 ))) (PreH15 : (PartialSuffixCosts values dec_values suf_values )) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000)))) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (suf_values)))) -> ((0 <= (Znth k suf_values 0)) /\ ((Znth k suf_values 0) <= 100010000000000)))),
  (Int64Array.full a n values )
  **  (Int64Array.full dec n dec_values )
  **  (Int64Array.seg suf (i + 1 ) n suf_values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "inc" ) )) # Ptr  |-> inc)
  **  ((( &( "dec" ) )) # Ptr  |-> dec)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.full pre n pre_values )
  **  (Int64Array.undef_seg suf 0 (i + 1 ) )
|--
  “ (((Znth i dec_values 0) - (Znth i values 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth i dec_values 0) - (Znth i values 0) )) ”
.

Definition solver_safety_wit_60 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (pre_values: (@list Z)) (suf_values: (@list Z)) (i: Z)  (PreH1 : (i >= 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH6 : (((@Zlength Z) (inc_values)) = n)) (PreH7 : (LeftProfilePrefix values inc_values )) (PreH8 : (((@Zlength Z) (dec_values)) = n)) (PreH9 : (RightProfileSuffix values dec_values )) (PreH10 : (((@Zlength Z) (pre_values)) = n)) (PreH11 : (PrefixCosts values inc_values pre_values )) (PreH12 : ((-1) <= i)) (PreH13 : (i <= (n - 2 ))) (PreH14 : (((@Zlength Z) (suf_values)) = ((n - i ) - 1 ))) (PreH15 : (PartialSuffixCosts values dec_values suf_values )) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000)))) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (suf_values)))) -> ((0 <= (Znth k suf_values 0)) /\ ((Znth k suf_values 0) <= 100010000000000)))),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "inc" ) )) # Ptr  |-> inc)
  **  ((( &( "dec" ) )) # Ptr  |-> dec)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full a n values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.full dec n dec_values )
  **  (Int64Array.full pre n pre_values )
  **  (Int64Array.undef_seg suf 0 (i + 1 ) )
  **  (Int64Array.seg suf (i + 1 ) n suf_values )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_61 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (pre_values: (@list Z)) (suf_values: (@list Z)) (i: Z)  (PreH1 : (i >= 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH6 : (((@Zlength Z) (inc_values)) = n)) (PreH7 : (LeftProfilePrefix values inc_values )) (PreH8 : (((@Zlength Z) (dec_values)) = n)) (PreH9 : (RightProfileSuffix values dec_values )) (PreH10 : (((@Zlength Z) (pre_values)) = n)) (PreH11 : (PrefixCosts values inc_values pre_values )) (PreH12 : ((-1) <= i)) (PreH13 : (i <= (n - 2 ))) (PreH14 : (((@Zlength Z) (suf_values)) = ((n - i ) - 1 ))) (PreH15 : (PartialSuffixCosts values dec_values suf_values )) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000)))) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (suf_values)))) -> ((0 <= (Znth k suf_values 0)) /\ ((Znth k suf_values 0) <= 100010000000000)))),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "inc" ) )) # Ptr  |-> inc)
  **  ((( &( "dec" ) )) # Ptr  |-> dec)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full a n values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.full dec n dec_values )
  **  (Int64Array.full pre n pre_values )
  **  (Int64Array.undef_seg suf 0 (i + 1 ) )
  **  (Int64Array.seg suf (i + 1 ) n suf_values )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_62 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (pre_values: (@list Z)) (suf_values: (@list Z))  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH5 : (((@Zlength Z) (inc_values)) = n)) (PreH6 : (LeftProfilePrefix values inc_values )) (PreH7 : (((@Zlength Z) (dec_values)) = n)) (PreH8 : (RightProfileSuffix values dec_values )) (PreH9 : (((@Zlength Z) (pre_values)) = n)) (PreH10 : (PrefixCosts values inc_values pre_values )) (PreH11 : (((@Zlength Z) (suf_values)) = n)) (PreH12 : (SuffixCosts values dec_values suf_values )) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000)) /\ (0 <= (Znth k suf_values 0))) /\ ((Znth k suf_values 0) <= 100010000000000)))),
  ((( &( "best" ) )) # Int64  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "inc" ) )) # Ptr  |-> inc)
  **  ((( &( "dec" ) )) # Ptr  |-> dec)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  (Int64Array.full a n values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.full dec n dec_values )
  **  (Int64Array.full pre n pre_values )
  **  (Int64Array.full suf n suf_values )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition solver_safety_wit_63 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (pre_values: (@list Z)) (suf_values: (@list Z))  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH5 : (((@Zlength Z) (inc_values)) = n)) (PreH6 : (LeftProfilePrefix values inc_values )) (PreH7 : (((@Zlength Z) (dec_values)) = n)) (PreH8 : (RightProfileSuffix values dec_values )) (PreH9 : (((@Zlength Z) (pre_values)) = n)) (PreH10 : (PrefixCosts values inc_values pre_values )) (PreH11 : (((@Zlength Z) (suf_values)) = n)) (PreH12 : (SuffixCosts values dec_values suf_values )) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000)) /\ (0 <= (Znth k suf_values 0))) /\ ((Znth k suf_values 0) <= 100010000000000)))),
  ((( &( "best" ) )) # Int64  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "inc" ) )) # Ptr  |-> inc)
  **  ((( &( "dec" ) )) # Ptr  |-> dec)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  (Int64Array.full a n values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.full dec n dec_values )
  **  (Int64Array.full pre n pre_values )
  **  (Int64Array.full suf n suf_values )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_64 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (pre_values: (@list Z)) (suf_values: (@list Z))  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH5 : (((@Zlength Z) (inc_values)) = n)) (PreH6 : (LeftProfilePrefix values inc_values )) (PreH7 : (((@Zlength Z) (dec_values)) = n)) (PreH8 : (RightProfileSuffix values dec_values )) (PreH9 : (((@Zlength Z) (pre_values)) = n)) (PreH10 : (PrefixCosts values inc_values pre_values )) (PreH11 : (((@Zlength Z) (suf_values)) = n)) (PreH12 : (SuffixCosts values dec_values suf_values )) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000)) /\ (0 <= (Znth k suf_values 0))) /\ ((Znth k suf_values 0) <= 100010000000000)))),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int64  |-> (-1))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "inc" ) )) # Ptr  |-> inc)
  **  ((( &( "dec" ) )) # Ptr  |-> dec)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  (Int64Array.full a n values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.full dec n dec_values )
  **  (Int64Array.full pre n pre_values )
  **  (Int64Array.full suf n suf_values )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_65 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (pre_values: (@list Z)) (suf_values: (@list Z)) (i: Z) (best: Z)  (PreH1 : ((Znth i inc_values 0) > (Znth i dec_values 0))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH7 : (((@Zlength Z) (inc_values)) = n)) (PreH8 : (LeftProfilePrefix values inc_values )) (PreH9 : (((@Zlength Z) (dec_values)) = n)) (PreH10 : (RightProfileSuffix values dec_values )) (PreH11 : (((@Zlength Z) (pre_values)) = n)) (PreH12 : (PrefixCosts values inc_values pre_values )) (PreH13 : (((@Zlength Z) (suf_values)) = n)) (PreH14 : (SuffixCosts values dec_values suf_values )) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best )) (PreH18 : ((-1) <= best)) (PreH19 : (best <= 200020000000000)) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000)) /\ (0 <= (Znth k suf_values 0))) /\ ((Znth k suf_values 0) <= 100010000000000)))),
  (Int64Array.full a n values )
  **  (Int64Array.full dec n dec_values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.full suf n suf_values )
  **  (Int64Array.full pre n pre_values )
  **  ((( &( "cost" ) )) # Int64  |->_)
  **  ((( &( "peak" ) )) # Int64  |-> (Znth i inc_values 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "inc" ) )) # Ptr  |-> inc)
  **  ((( &( "dec" ) )) # Ptr  |-> dec)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int64  |-> best)
|--
  “ ((((((Znth i pre_values 0) + (Znth i suf_values 0) ) - ((Znth i inc_values 0) - (Znth i values 0) ) ) - ((Znth i dec_values 0) - (Znth i values 0) ) ) + ((Znth i inc_values 0) - (Znth i values 0) ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (((((Znth i pre_values 0) + (Znth i suf_values 0) ) - ((Znth i inc_values 0) - (Znth i values 0) ) ) - ((Znth i dec_values 0) - (Znth i values 0) ) ) + ((Znth i inc_values 0) - (Znth i values 0) ) )) ”
.

Definition solver_safety_wit_66 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (pre_values: (@list Z)) (suf_values: (@list Z)) (i: Z) (best: Z)  (PreH1 : ((Znth i inc_values 0) > (Znth i dec_values 0))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH7 : (((@Zlength Z) (inc_values)) = n)) (PreH8 : (LeftProfilePrefix values inc_values )) (PreH9 : (((@Zlength Z) (dec_values)) = n)) (PreH10 : (RightProfileSuffix values dec_values )) (PreH11 : (((@Zlength Z) (pre_values)) = n)) (PreH12 : (PrefixCosts values inc_values pre_values )) (PreH13 : (((@Zlength Z) (suf_values)) = n)) (PreH14 : (SuffixCosts values dec_values suf_values )) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best )) (PreH18 : ((-1) <= best)) (PreH19 : (best <= 200020000000000)) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000)) /\ (0 <= (Znth k suf_values 0))) /\ ((Znth k suf_values 0) <= 100010000000000)))),
  (Int64Array.full a n values )
  **  (Int64Array.full dec n dec_values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.full suf n suf_values )
  **  (Int64Array.full pre n pre_values )
  **  ((( &( "cost" ) )) # Int64  |->_)
  **  ((( &( "peak" ) )) # Int64  |-> (Znth i inc_values 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "inc" ) )) # Ptr  |-> inc)
  **  ((( &( "dec" ) )) # Ptr  |-> dec)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int64  |-> best)
|--
  “ (((Znth i inc_values 0) - (Znth i values 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth i inc_values 0) - (Znth i values 0) )) ”
.

Definition solver_safety_wit_67 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (pre_values: (@list Z)) (suf_values: (@list Z)) (i: Z) (best: Z)  (PreH1 : ((Znth i inc_values 0) > (Znth i dec_values 0))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH7 : (((@Zlength Z) (inc_values)) = n)) (PreH8 : (LeftProfilePrefix values inc_values )) (PreH9 : (((@Zlength Z) (dec_values)) = n)) (PreH10 : (RightProfileSuffix values dec_values )) (PreH11 : (((@Zlength Z) (pre_values)) = n)) (PreH12 : (PrefixCosts values inc_values pre_values )) (PreH13 : (((@Zlength Z) (suf_values)) = n)) (PreH14 : (SuffixCosts values dec_values suf_values )) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best )) (PreH18 : ((-1) <= best)) (PreH19 : (best <= 200020000000000)) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000)) /\ (0 <= (Znth k suf_values 0))) /\ ((Znth k suf_values 0) <= 100010000000000)))),
  (Int64Array.full a n values )
  **  (Int64Array.full dec n dec_values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.full suf n suf_values )
  **  (Int64Array.full pre n pre_values )
  **  ((( &( "cost" ) )) # Int64  |->_)
  **  ((( &( "peak" ) )) # Int64  |-> (Znth i inc_values 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "inc" ) )) # Ptr  |-> inc)
  **  ((( &( "dec" ) )) # Ptr  |-> dec)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int64  |-> best)
|--
  “ (((((Znth i pre_values 0) + (Znth i suf_values 0) ) - ((Znth i inc_values 0) - (Znth i values 0) ) ) - ((Znth i dec_values 0) - (Znth i values 0) ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((((Znth i pre_values 0) + (Znth i suf_values 0) ) - ((Znth i inc_values 0) - (Znth i values 0) ) ) - ((Znth i dec_values 0) - (Znth i values 0) ) )) ”
.

Definition solver_safety_wit_68 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (pre_values: (@list Z)) (suf_values: (@list Z)) (i: Z) (best: Z)  (PreH1 : ((Znth i inc_values 0) > (Znth i dec_values 0))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH7 : (((@Zlength Z) (inc_values)) = n)) (PreH8 : (LeftProfilePrefix values inc_values )) (PreH9 : (((@Zlength Z) (dec_values)) = n)) (PreH10 : (RightProfileSuffix values dec_values )) (PreH11 : (((@Zlength Z) (pre_values)) = n)) (PreH12 : (PrefixCosts values inc_values pre_values )) (PreH13 : (((@Zlength Z) (suf_values)) = n)) (PreH14 : (SuffixCosts values dec_values suf_values )) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best )) (PreH18 : ((-1) <= best)) (PreH19 : (best <= 200020000000000)) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000)) /\ (0 <= (Znth k suf_values 0))) /\ ((Znth k suf_values 0) <= 100010000000000)))),
  (Int64Array.full a n values )
  **  (Int64Array.full dec n dec_values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.full suf n suf_values )
  **  (Int64Array.full pre n pre_values )
  **  ((( &( "cost" ) )) # Int64  |->_)
  **  ((( &( "peak" ) )) # Int64  |-> (Znth i inc_values 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "inc" ) )) # Ptr  |-> inc)
  **  ((( &( "dec" ) )) # Ptr  |-> dec)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int64  |-> best)
|--
  “ (((Znth i dec_values 0) - (Znth i values 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth i dec_values 0) - (Znth i values 0) )) ”
.

Definition solver_safety_wit_69 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (pre_values: (@list Z)) (suf_values: (@list Z)) (i: Z) (best: Z)  (PreH1 : ((Znth i inc_values 0) > (Znth i dec_values 0))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH7 : (((@Zlength Z) (inc_values)) = n)) (PreH8 : (LeftProfilePrefix values inc_values )) (PreH9 : (((@Zlength Z) (dec_values)) = n)) (PreH10 : (RightProfileSuffix values dec_values )) (PreH11 : (((@Zlength Z) (pre_values)) = n)) (PreH12 : (PrefixCosts values inc_values pre_values )) (PreH13 : (((@Zlength Z) (suf_values)) = n)) (PreH14 : (SuffixCosts values dec_values suf_values )) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best )) (PreH18 : ((-1) <= best)) (PreH19 : (best <= 200020000000000)) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000)) /\ (0 <= (Znth k suf_values 0))) /\ ((Znth k suf_values 0) <= 100010000000000)))),
  (Int64Array.full a n values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.full suf n suf_values )
  **  (Int64Array.full pre n pre_values )
  **  ((( &( "cost" ) )) # Int64  |->_)
  **  (Int64Array.full dec n dec_values )
  **  ((( &( "peak" ) )) # Int64  |-> (Znth i inc_values 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "inc" ) )) # Ptr  |-> inc)
  **  ((( &( "dec" ) )) # Ptr  |-> dec)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int64  |-> best)
|--
  “ ((((Znth i pre_values 0) + (Znth i suf_values 0) ) - ((Znth i inc_values 0) - (Znth i values 0) ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (((Znth i pre_values 0) + (Znth i suf_values 0) ) - ((Znth i inc_values 0) - (Znth i values 0) ) )) ”
.

Definition solver_safety_wit_70 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (pre_values: (@list Z)) (suf_values: (@list Z)) (i: Z) (best: Z)  (PreH1 : ((Znth i inc_values 0) > (Znth i dec_values 0))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH7 : (((@Zlength Z) (inc_values)) = n)) (PreH8 : (LeftProfilePrefix values inc_values )) (PreH9 : (((@Zlength Z) (dec_values)) = n)) (PreH10 : (RightProfileSuffix values dec_values )) (PreH11 : (((@Zlength Z) (pre_values)) = n)) (PreH12 : (PrefixCosts values inc_values pre_values )) (PreH13 : (((@Zlength Z) (suf_values)) = n)) (PreH14 : (SuffixCosts values dec_values suf_values )) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best )) (PreH18 : ((-1) <= best)) (PreH19 : (best <= 200020000000000)) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000)) /\ (0 <= (Znth k suf_values 0))) /\ ((Znth k suf_values 0) <= 100010000000000)))),
  (Int64Array.full a n values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.full suf n suf_values )
  **  (Int64Array.full pre n pre_values )
  **  ((( &( "cost" ) )) # Int64  |->_)
  **  (Int64Array.full dec n dec_values )
  **  ((( &( "peak" ) )) # Int64  |-> (Znth i inc_values 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "inc" ) )) # Ptr  |-> inc)
  **  ((( &( "dec" ) )) # Ptr  |-> dec)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int64  |-> best)
|--
  “ (((Znth i inc_values 0) - (Znth i values 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth i inc_values 0) - (Znth i values 0) )) ”
.

Definition solver_safety_wit_71 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (pre_values: (@list Z)) (suf_values: (@list Z)) (i: Z) (best: Z)  (PreH1 : ((Znth i inc_values 0) > (Znth i dec_values 0))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH7 : (((@Zlength Z) (inc_values)) = n)) (PreH8 : (LeftProfilePrefix values inc_values )) (PreH9 : (((@Zlength Z) (dec_values)) = n)) (PreH10 : (RightProfileSuffix values dec_values )) (PreH11 : (((@Zlength Z) (pre_values)) = n)) (PreH12 : (PrefixCosts values inc_values pre_values )) (PreH13 : (((@Zlength Z) (suf_values)) = n)) (PreH14 : (SuffixCosts values dec_values suf_values )) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best )) (PreH18 : ((-1) <= best)) (PreH19 : (best <= 200020000000000)) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000)) /\ (0 <= (Znth k suf_values 0))) /\ ((Znth k suf_values 0) <= 100010000000000)))),
  (Int64Array.full suf n suf_values )
  **  (Int64Array.full pre n pre_values )
  **  ((( &( "cost" ) )) # Int64  |->_)
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.full dec n dec_values )
  **  ((( &( "peak" ) )) # Int64  |-> (Znth i inc_values 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "inc" ) )) # Ptr  |-> inc)
  **  ((( &( "dec" ) )) # Ptr  |-> dec)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int64  |-> best)
  **  (Int64Array.full a n values )
|--
  “ (((Znth i pre_values 0) + (Znth i suf_values 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth i pre_values 0) + (Znth i suf_values 0) )) ”
.

Definition solver_safety_wit_72 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (pre_values: (@list Z)) (suf_values: (@list Z)) (i: Z) (best: Z)  (PreH1 : ((Znth i inc_values 0) <= (Znth i dec_values 0))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH7 : (((@Zlength Z) (inc_values)) = n)) (PreH8 : (LeftProfilePrefix values inc_values )) (PreH9 : (((@Zlength Z) (dec_values)) = n)) (PreH10 : (RightProfileSuffix values dec_values )) (PreH11 : (((@Zlength Z) (pre_values)) = n)) (PreH12 : (PrefixCosts values inc_values pre_values )) (PreH13 : (((@Zlength Z) (suf_values)) = n)) (PreH14 : (SuffixCosts values dec_values suf_values )) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best )) (PreH18 : ((-1) <= best)) (PreH19 : (best <= 200020000000000)) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000)) /\ (0 <= (Znth k suf_values 0))) /\ ((Znth k suf_values 0) <= 100010000000000)))),
  (Int64Array.full a n values )
  **  (Int64Array.full dec n dec_values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.full suf n suf_values )
  **  (Int64Array.full pre n pre_values )
  **  ((( &( "cost" ) )) # Int64  |->_)
  **  ((( &( "peak" ) )) # Int64  |-> (Znth i dec_values 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "inc" ) )) # Ptr  |-> inc)
  **  ((( &( "dec" ) )) # Ptr  |-> dec)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int64  |-> best)
|--
  “ ((((((Znth i pre_values 0) + (Znth i suf_values 0) ) - ((Znth i inc_values 0) - (Znth i values 0) ) ) - ((Znth i dec_values 0) - (Znth i values 0) ) ) + ((Znth i dec_values 0) - (Znth i values 0) ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (((((Znth i pre_values 0) + (Znth i suf_values 0) ) - ((Znth i inc_values 0) - (Znth i values 0) ) ) - ((Znth i dec_values 0) - (Znth i values 0) ) ) + ((Znth i dec_values 0) - (Znth i values 0) ) )) ”
.

Definition solver_safety_wit_73 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (pre_values: (@list Z)) (suf_values: (@list Z)) (i: Z) (best: Z)  (PreH1 : ((Znth i inc_values 0) <= (Znth i dec_values 0))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH7 : (((@Zlength Z) (inc_values)) = n)) (PreH8 : (LeftProfilePrefix values inc_values )) (PreH9 : (((@Zlength Z) (dec_values)) = n)) (PreH10 : (RightProfileSuffix values dec_values )) (PreH11 : (((@Zlength Z) (pre_values)) = n)) (PreH12 : (PrefixCosts values inc_values pre_values )) (PreH13 : (((@Zlength Z) (suf_values)) = n)) (PreH14 : (SuffixCosts values dec_values suf_values )) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best )) (PreH18 : ((-1) <= best)) (PreH19 : (best <= 200020000000000)) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000)) /\ (0 <= (Znth k suf_values 0))) /\ ((Znth k suf_values 0) <= 100010000000000)))),
  (Int64Array.full a n values )
  **  (Int64Array.full dec n dec_values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.full suf n suf_values )
  **  (Int64Array.full pre n pre_values )
  **  ((( &( "cost" ) )) # Int64  |->_)
  **  ((( &( "peak" ) )) # Int64  |-> (Znth i dec_values 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "inc" ) )) # Ptr  |-> inc)
  **  ((( &( "dec" ) )) # Ptr  |-> dec)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int64  |-> best)
|--
  “ (((Znth i dec_values 0) - (Znth i values 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth i dec_values 0) - (Znth i values 0) )) ”
.

Definition solver_safety_wit_74 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (pre_values: (@list Z)) (suf_values: (@list Z)) (i: Z) (best: Z)  (PreH1 : ((Znth i inc_values 0) <= (Znth i dec_values 0))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH7 : (((@Zlength Z) (inc_values)) = n)) (PreH8 : (LeftProfilePrefix values inc_values )) (PreH9 : (((@Zlength Z) (dec_values)) = n)) (PreH10 : (RightProfileSuffix values dec_values )) (PreH11 : (((@Zlength Z) (pre_values)) = n)) (PreH12 : (PrefixCosts values inc_values pre_values )) (PreH13 : (((@Zlength Z) (suf_values)) = n)) (PreH14 : (SuffixCosts values dec_values suf_values )) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best )) (PreH18 : ((-1) <= best)) (PreH19 : (best <= 200020000000000)) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000)) /\ (0 <= (Znth k suf_values 0))) /\ ((Znth k suf_values 0) <= 100010000000000)))),
  (Int64Array.full a n values )
  **  (Int64Array.full dec n dec_values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.full suf n suf_values )
  **  (Int64Array.full pre n pre_values )
  **  ((( &( "cost" ) )) # Int64  |->_)
  **  ((( &( "peak" ) )) # Int64  |-> (Znth i dec_values 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "inc" ) )) # Ptr  |-> inc)
  **  ((( &( "dec" ) )) # Ptr  |-> dec)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int64  |-> best)
|--
  “ (((((Znth i pre_values 0) + (Znth i suf_values 0) ) - ((Znth i inc_values 0) - (Znth i values 0) ) ) - ((Znth i dec_values 0) - (Znth i values 0) ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((((Znth i pre_values 0) + (Znth i suf_values 0) ) - ((Znth i inc_values 0) - (Znth i values 0) ) ) - ((Znth i dec_values 0) - (Znth i values 0) ) )) ”
.

Definition solver_safety_wit_75 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (pre_values: (@list Z)) (suf_values: (@list Z)) (i: Z) (best: Z)  (PreH1 : ((Znth i inc_values 0) <= (Znth i dec_values 0))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH7 : (((@Zlength Z) (inc_values)) = n)) (PreH8 : (LeftProfilePrefix values inc_values )) (PreH9 : (((@Zlength Z) (dec_values)) = n)) (PreH10 : (RightProfileSuffix values dec_values )) (PreH11 : (((@Zlength Z) (pre_values)) = n)) (PreH12 : (PrefixCosts values inc_values pre_values )) (PreH13 : (((@Zlength Z) (suf_values)) = n)) (PreH14 : (SuffixCosts values dec_values suf_values )) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best )) (PreH18 : ((-1) <= best)) (PreH19 : (best <= 200020000000000)) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000)) /\ (0 <= (Znth k suf_values 0))) /\ ((Znth k suf_values 0) <= 100010000000000)))),
  (Int64Array.full a n values )
  **  (Int64Array.full dec n dec_values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.full suf n suf_values )
  **  (Int64Array.full pre n pre_values )
  **  ((( &( "cost" ) )) # Int64  |->_)
  **  ((( &( "peak" ) )) # Int64  |-> (Znth i dec_values 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "inc" ) )) # Ptr  |-> inc)
  **  ((( &( "dec" ) )) # Ptr  |-> dec)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int64  |-> best)
|--
  “ (((Znth i dec_values 0) - (Znth i values 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth i dec_values 0) - (Znth i values 0) )) ”
.

Definition solver_safety_wit_76 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (pre_values: (@list Z)) (suf_values: (@list Z)) (i: Z) (best: Z)  (PreH1 : ((Znth i inc_values 0) <= (Znth i dec_values 0))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH7 : (((@Zlength Z) (inc_values)) = n)) (PreH8 : (LeftProfilePrefix values inc_values )) (PreH9 : (((@Zlength Z) (dec_values)) = n)) (PreH10 : (RightProfileSuffix values dec_values )) (PreH11 : (((@Zlength Z) (pre_values)) = n)) (PreH12 : (PrefixCosts values inc_values pre_values )) (PreH13 : (((@Zlength Z) (suf_values)) = n)) (PreH14 : (SuffixCosts values dec_values suf_values )) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best )) (PreH18 : ((-1) <= best)) (PreH19 : (best <= 200020000000000)) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000)) /\ (0 <= (Znth k suf_values 0))) /\ ((Znth k suf_values 0) <= 100010000000000)))),
  (Int64Array.full a n values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.full suf n suf_values )
  **  (Int64Array.full pre n pre_values )
  **  ((( &( "cost" ) )) # Int64  |->_)
  **  (Int64Array.full dec n dec_values )
  **  ((( &( "peak" ) )) # Int64  |-> (Znth i dec_values 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "inc" ) )) # Ptr  |-> inc)
  **  ((( &( "dec" ) )) # Ptr  |-> dec)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int64  |-> best)
|--
  “ ((((Znth i pre_values 0) + (Znth i suf_values 0) ) - ((Znth i inc_values 0) - (Znth i values 0) ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (((Znth i pre_values 0) + (Znth i suf_values 0) ) - ((Znth i inc_values 0) - (Znth i values 0) ) )) ”
.

Definition solver_safety_wit_77 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (pre_values: (@list Z)) (suf_values: (@list Z)) (i: Z) (best: Z)  (PreH1 : ((Znth i inc_values 0) <= (Znth i dec_values 0))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH7 : (((@Zlength Z) (inc_values)) = n)) (PreH8 : (LeftProfilePrefix values inc_values )) (PreH9 : (((@Zlength Z) (dec_values)) = n)) (PreH10 : (RightProfileSuffix values dec_values )) (PreH11 : (((@Zlength Z) (pre_values)) = n)) (PreH12 : (PrefixCosts values inc_values pre_values )) (PreH13 : (((@Zlength Z) (suf_values)) = n)) (PreH14 : (SuffixCosts values dec_values suf_values )) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best )) (PreH18 : ((-1) <= best)) (PreH19 : (best <= 200020000000000)) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000)) /\ (0 <= (Znth k suf_values 0))) /\ ((Znth k suf_values 0) <= 100010000000000)))),
  (Int64Array.full a n values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.full suf n suf_values )
  **  (Int64Array.full pre n pre_values )
  **  ((( &( "cost" ) )) # Int64  |->_)
  **  (Int64Array.full dec n dec_values )
  **  ((( &( "peak" ) )) # Int64  |-> (Znth i dec_values 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "inc" ) )) # Ptr  |-> inc)
  **  ((( &( "dec" ) )) # Ptr  |-> dec)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int64  |-> best)
|--
  “ (((Znth i inc_values 0) - (Znth i values 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth i inc_values 0) - (Znth i values 0) )) ”
.

Definition solver_safety_wit_78 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (pre_values: (@list Z)) (suf_values: (@list Z)) (i: Z) (best: Z)  (PreH1 : ((Znth i inc_values 0) <= (Znth i dec_values 0))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH7 : (((@Zlength Z) (inc_values)) = n)) (PreH8 : (LeftProfilePrefix values inc_values )) (PreH9 : (((@Zlength Z) (dec_values)) = n)) (PreH10 : (RightProfileSuffix values dec_values )) (PreH11 : (((@Zlength Z) (pre_values)) = n)) (PreH12 : (PrefixCosts values inc_values pre_values )) (PreH13 : (((@Zlength Z) (suf_values)) = n)) (PreH14 : (SuffixCosts values dec_values suf_values )) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best )) (PreH18 : ((-1) <= best)) (PreH19 : (best <= 200020000000000)) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000)) /\ (0 <= (Znth k suf_values 0))) /\ ((Znth k suf_values 0) <= 100010000000000)))),
  (Int64Array.full suf n suf_values )
  **  (Int64Array.full pre n pre_values )
  **  ((( &( "cost" ) )) # Int64  |->_)
  **  (Int64Array.full dec n dec_values )
  **  (Int64Array.full inc n inc_values )
  **  ((( &( "peak" ) )) # Int64  |-> (Znth i dec_values 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "inc" ) )) # Ptr  |-> inc)
  **  ((( &( "dec" ) )) # Ptr  |-> dec)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int64  |-> best)
  **  (Int64Array.full a n values )
|--
  “ (((Znth i pre_values 0) + (Znth i suf_values 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth i pre_values 0) + (Znth i suf_values 0) )) ”
.

Definition solver_safety_wit_79 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (pre_values: (@list Z)) (suf_values: (@list Z)) (i: Z) (best: Z)  (PreH1 : ((Znth i inc_values 0) > (Znth i dec_values 0))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH7 : (((@Zlength Z) (inc_values)) = n)) (PreH8 : (LeftProfilePrefix values inc_values )) (PreH9 : (((@Zlength Z) (dec_values)) = n)) (PreH10 : (RightProfileSuffix values dec_values )) (PreH11 : (((@Zlength Z) (pre_values)) = n)) (PreH12 : (PrefixCosts values inc_values pre_values )) (PreH13 : (((@Zlength Z) (suf_values)) = n)) (PreH14 : (SuffixCosts values dec_values suf_values )) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best )) (PreH18 : ((-1) <= best)) (PreH19 : (best <= 200020000000000)) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000)) /\ (0 <= (Znth k suf_values 0))) /\ ((Znth k suf_values 0) <= 100010000000000)))),
  (Int64Array.full a n values )
  **  (Int64Array.full dec n dec_values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.full suf n suf_values )
  **  (Int64Array.full pre n pre_values )
  **  ((( &( "cost" ) )) # Int64  |-> (((((Znth i pre_values 0) + (Znth i suf_values 0) ) - ((Znth i inc_values 0) - (Znth i values 0) ) ) - ((Znth i dec_values 0) - (Znth i values 0) ) ) + ((Znth i inc_values 0) - (Znth i values 0) ) ))
  **  ((( &( "peak" ) )) # Int64  |-> (Znth i inc_values 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "inc" ) )) # Ptr  |-> inc)
  **  ((( &( "dec" ) )) # Ptr  |-> dec)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int64  |-> best)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_80 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (pre_values: (@list Z)) (suf_values: (@list Z)) (i: Z) (best: Z)  (PreH1 : ((Znth i inc_values 0) <= (Znth i dec_values 0))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH7 : (((@Zlength Z) (inc_values)) = n)) (PreH8 : (LeftProfilePrefix values inc_values )) (PreH9 : (((@Zlength Z) (dec_values)) = n)) (PreH10 : (RightProfileSuffix values dec_values )) (PreH11 : (((@Zlength Z) (pre_values)) = n)) (PreH12 : (PrefixCosts values inc_values pre_values )) (PreH13 : (((@Zlength Z) (suf_values)) = n)) (PreH14 : (SuffixCosts values dec_values suf_values )) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best )) (PreH18 : ((-1) <= best)) (PreH19 : (best <= 200020000000000)) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000)) /\ (0 <= (Znth k suf_values 0))) /\ ((Znth k suf_values 0) <= 100010000000000)))),
  (Int64Array.full a n values )
  **  (Int64Array.full dec n dec_values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.full suf n suf_values )
  **  (Int64Array.full pre n pre_values )
  **  ((( &( "cost" ) )) # Int64  |-> (((((Znth i pre_values 0) + (Znth i suf_values 0) ) - ((Znth i inc_values 0) - (Znth i values 0) ) ) - ((Znth i dec_values 0) - (Znth i values 0) ) ) + ((Znth i dec_values 0) - (Znth i values 0) ) ))
  **  ((( &( "peak" ) )) # Int64  |-> (Znth i dec_values 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "inc" ) )) # Ptr  |-> inc)
  **  ((( &( "dec" ) )) # Ptr  |-> dec)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int64  |-> best)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_81 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (pre_values: (@list Z)) (suf_values: (@list Z)) (i: Z) (best: Z)  (PreH1 : (best < 0)) (PreH2 : ((Znth i inc_values 0) <= (Znth i dec_values 0))) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH8 : (((@Zlength Z) (inc_values)) = n)) (PreH9 : (LeftProfilePrefix values inc_values )) (PreH10 : (((@Zlength Z) (dec_values)) = n)) (PreH11 : (RightProfileSuffix values dec_values )) (PreH12 : (((@Zlength Z) (pre_values)) = n)) (PreH13 : (PrefixCosts values inc_values pre_values )) (PreH14 : (((@Zlength Z) (suf_values)) = n)) (PreH15 : (SuffixCosts values dec_values suf_values )) (PreH16 : (0 <= i)) (PreH17 : (i <= n)) (PreH18 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best )) (PreH19 : ((-1) <= best)) (PreH20 : (best <= 200020000000000)) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000)) /\ (0 <= (Znth k suf_values 0))) /\ ((Znth k suf_values 0) <= 100010000000000)))),
  (Int64Array.full a n values )
  **  (Int64Array.full dec n dec_values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.full suf n suf_values )
  **  (Int64Array.full pre n pre_values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "inc" ) )) # Ptr  |-> inc)
  **  ((( &( "dec" ) )) # Ptr  |-> dec)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int64  |-> (((((Znth i pre_values 0) + (Znth i suf_values 0) ) - ((Znth i inc_values 0) - (Znth i values 0) ) ) - ((Znth i dec_values 0) - (Znth i values 0) ) ) + ((Znth i dec_values 0) - (Znth i values 0) ) ))
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_82 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (pre_values: (@list Z)) (suf_values: (@list Z)) (i: Z) (best: Z)  (PreH1 : (best < 0)) (PreH2 : ((Znth i inc_values 0) <= (Znth i dec_values 0))) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH8 : (((@Zlength Z) (inc_values)) = n)) (PreH9 : (LeftProfilePrefix values inc_values )) (PreH10 : (((@Zlength Z) (dec_values)) = n)) (PreH11 : (RightProfileSuffix values dec_values )) (PreH12 : (((@Zlength Z) (pre_values)) = n)) (PreH13 : (PrefixCosts values inc_values pre_values )) (PreH14 : (((@Zlength Z) (suf_values)) = n)) (PreH15 : (SuffixCosts values dec_values suf_values )) (PreH16 : (0 <= i)) (PreH17 : (i <= n)) (PreH18 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best )) (PreH19 : ((-1) <= best)) (PreH20 : (best <= 200020000000000)) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000)) /\ (0 <= (Znth k suf_values 0))) /\ ((Znth k suf_values 0) <= 100010000000000)))),
  (Int64Array.full a n values )
  **  (Int64Array.full dec n dec_values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.full suf n suf_values )
  **  (Int64Array.full pre n pre_values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "inc" ) )) # Ptr  |-> inc)
  **  ((( &( "dec" ) )) # Ptr  |-> dec)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int64  |-> (((((Znth i pre_values 0) + (Znth i suf_values 0) ) - ((Znth i inc_values 0) - (Znth i values 0) ) ) - ((Znth i dec_values 0) - (Znth i values 0) ) ) + ((Znth i dec_values 0) - (Znth i values 0) ) ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_83 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (pre_values: (@list Z)) (suf_values: (@list Z)) (i: Z) (best: Z)  (PreH1 : (best < 0)) (PreH2 : ((Znth i inc_values 0) > (Znth i dec_values 0))) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH8 : (((@Zlength Z) (inc_values)) = n)) (PreH9 : (LeftProfilePrefix values inc_values )) (PreH10 : (((@Zlength Z) (dec_values)) = n)) (PreH11 : (RightProfileSuffix values dec_values )) (PreH12 : (((@Zlength Z) (pre_values)) = n)) (PreH13 : (PrefixCosts values inc_values pre_values )) (PreH14 : (((@Zlength Z) (suf_values)) = n)) (PreH15 : (SuffixCosts values dec_values suf_values )) (PreH16 : (0 <= i)) (PreH17 : (i <= n)) (PreH18 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best )) (PreH19 : ((-1) <= best)) (PreH20 : (best <= 200020000000000)) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000)) /\ (0 <= (Znth k suf_values 0))) /\ ((Znth k suf_values 0) <= 100010000000000)))),
  (Int64Array.full a n values )
  **  (Int64Array.full dec n dec_values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.full suf n suf_values )
  **  (Int64Array.full pre n pre_values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "inc" ) )) # Ptr  |-> inc)
  **  ((( &( "dec" ) )) # Ptr  |-> dec)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int64  |-> (((((Znth i pre_values 0) + (Znth i suf_values 0) ) - ((Znth i inc_values 0) - (Znth i values 0) ) ) - ((Znth i dec_values 0) - (Znth i values 0) ) ) + ((Znth i inc_values 0) - (Znth i values 0) ) ))
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_84 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (pre_values: (@list Z)) (suf_values: (@list Z)) (i: Z) (best: Z)  (PreH1 : (best < 0)) (PreH2 : ((Znth i inc_values 0) > (Znth i dec_values 0))) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH8 : (((@Zlength Z) (inc_values)) = n)) (PreH9 : (LeftProfilePrefix values inc_values )) (PreH10 : (((@Zlength Z) (dec_values)) = n)) (PreH11 : (RightProfileSuffix values dec_values )) (PreH12 : (((@Zlength Z) (pre_values)) = n)) (PreH13 : (PrefixCosts values inc_values pre_values )) (PreH14 : (((@Zlength Z) (suf_values)) = n)) (PreH15 : (SuffixCosts values dec_values suf_values )) (PreH16 : (0 <= i)) (PreH17 : (i <= n)) (PreH18 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best )) (PreH19 : ((-1) <= best)) (PreH20 : (best <= 200020000000000)) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000)) /\ (0 <= (Znth k suf_values 0))) /\ ((Znth k suf_values 0) <= 100010000000000)))),
  (Int64Array.full a n values )
  **  (Int64Array.full dec n dec_values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.full suf n suf_values )
  **  (Int64Array.full pre n pre_values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "inc" ) )) # Ptr  |-> inc)
  **  ((( &( "dec" ) )) # Ptr  |-> dec)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int64  |-> (((((Znth i pre_values 0) + (Znth i suf_values 0) ) - ((Znth i inc_values 0) - (Znth i values 0) ) ) - ((Znth i dec_values 0) - (Znth i values 0) ) ) + ((Znth i inc_values 0) - (Znth i values 0) ) ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_85 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (pre_values: (@list Z)) (suf_values: (@list Z)) (i: Z) (best: Z)  (PreH1 : ((((((Znth i pre_values 0) + (Znth i suf_values 0) ) - ((Znth i inc_values 0) - (Znth i values 0) ) ) - ((Znth i dec_values 0) - (Znth i values 0) ) ) + ((Znth i inc_values 0) - (Znth i values 0) ) ) < best)) (PreH2 : (best >= 0)) (PreH3 : ((Znth i inc_values 0) > (Znth i dec_values 0))) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (n = ((@Zlength Z) (values)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH9 : (((@Zlength Z) (inc_values)) = n)) (PreH10 : (LeftProfilePrefix values inc_values )) (PreH11 : (((@Zlength Z) (dec_values)) = n)) (PreH12 : (RightProfileSuffix values dec_values )) (PreH13 : (((@Zlength Z) (pre_values)) = n)) (PreH14 : (PrefixCosts values inc_values pre_values )) (PreH15 : (((@Zlength Z) (suf_values)) = n)) (PreH16 : (SuffixCosts values dec_values suf_values )) (PreH17 : (0 <= i)) (PreH18 : (i <= n)) (PreH19 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best )) (PreH20 : ((-1) <= best)) (PreH21 : (best <= 200020000000000)) (PreH22 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000)) /\ (0 <= (Znth k suf_values 0))) /\ ((Znth k suf_values 0) <= 100010000000000)))),
  (Int64Array.full a n values )
  **  (Int64Array.full dec n dec_values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.full suf n suf_values )
  **  (Int64Array.full pre n pre_values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "inc" ) )) # Ptr  |-> inc)
  **  ((( &( "dec" ) )) # Ptr  |-> dec)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int64  |-> (((((Znth i pre_values 0) + (Znth i suf_values 0) ) - ((Znth i inc_values 0) - (Znth i values 0) ) ) - ((Znth i dec_values 0) - (Znth i values 0) ) ) + ((Znth i inc_values 0) - (Znth i values 0) ) ))
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_86 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (pre_values: (@list Z)) (suf_values: (@list Z)) (i: Z) (best: Z)  (PreH1 : ((((((Znth i pre_values 0) + (Znth i suf_values 0) ) - ((Znth i inc_values 0) - (Znth i values 0) ) ) - ((Znth i dec_values 0) - (Znth i values 0) ) ) + ((Znth i inc_values 0) - (Znth i values 0) ) ) < best)) (PreH2 : (best >= 0)) (PreH3 : ((Znth i inc_values 0) > (Znth i dec_values 0))) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (n = ((@Zlength Z) (values)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH9 : (((@Zlength Z) (inc_values)) = n)) (PreH10 : (LeftProfilePrefix values inc_values )) (PreH11 : (((@Zlength Z) (dec_values)) = n)) (PreH12 : (RightProfileSuffix values dec_values )) (PreH13 : (((@Zlength Z) (pre_values)) = n)) (PreH14 : (PrefixCosts values inc_values pre_values )) (PreH15 : (((@Zlength Z) (suf_values)) = n)) (PreH16 : (SuffixCosts values dec_values suf_values )) (PreH17 : (0 <= i)) (PreH18 : (i <= n)) (PreH19 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best )) (PreH20 : ((-1) <= best)) (PreH21 : (best <= 200020000000000)) (PreH22 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000)) /\ (0 <= (Znth k suf_values 0))) /\ ((Znth k suf_values 0) <= 100010000000000)))),
  (Int64Array.full a n values )
  **  (Int64Array.full dec n dec_values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.full suf n suf_values )
  **  (Int64Array.full pre n pre_values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "inc" ) )) # Ptr  |-> inc)
  **  ((( &( "dec" ) )) # Ptr  |-> dec)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int64  |-> (((((Znth i pre_values 0) + (Znth i suf_values 0) ) - ((Znth i inc_values 0) - (Znth i values 0) ) ) - ((Znth i dec_values 0) - (Znth i values 0) ) ) + ((Znth i inc_values 0) - (Znth i values 0) ) ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_87 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (pre_values: (@list Z)) (suf_values: (@list Z)) (i: Z) (best: Z)  (PreH1 : ((((((Znth i pre_values 0) + (Znth i suf_values 0) ) - ((Znth i inc_values 0) - (Znth i values 0) ) ) - ((Znth i dec_values 0) - (Znth i values 0) ) ) + ((Znth i dec_values 0) - (Znth i values 0) ) ) < best)) (PreH2 : (best >= 0)) (PreH3 : ((Znth i inc_values 0) <= (Znth i dec_values 0))) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (n = ((@Zlength Z) (values)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH9 : (((@Zlength Z) (inc_values)) = n)) (PreH10 : (LeftProfilePrefix values inc_values )) (PreH11 : (((@Zlength Z) (dec_values)) = n)) (PreH12 : (RightProfileSuffix values dec_values )) (PreH13 : (((@Zlength Z) (pre_values)) = n)) (PreH14 : (PrefixCosts values inc_values pre_values )) (PreH15 : (((@Zlength Z) (suf_values)) = n)) (PreH16 : (SuffixCosts values dec_values suf_values )) (PreH17 : (0 <= i)) (PreH18 : (i <= n)) (PreH19 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best )) (PreH20 : ((-1) <= best)) (PreH21 : (best <= 200020000000000)) (PreH22 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000)) /\ (0 <= (Znth k suf_values 0))) /\ ((Znth k suf_values 0) <= 100010000000000)))),
  (Int64Array.full a n values )
  **  (Int64Array.full dec n dec_values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.full suf n suf_values )
  **  (Int64Array.full pre n pre_values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "inc" ) )) # Ptr  |-> inc)
  **  ((( &( "dec" ) )) # Ptr  |-> dec)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int64  |-> (((((Znth i pre_values 0) + (Znth i suf_values 0) ) - ((Znth i inc_values 0) - (Znth i values 0) ) ) - ((Znth i dec_values 0) - (Znth i values 0) ) ) + ((Znth i dec_values 0) - (Znth i values 0) ) ))
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_88 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (pre_values: (@list Z)) (suf_values: (@list Z)) (i: Z) (best: Z)  (PreH1 : ((((((Znth i pre_values 0) + (Znth i suf_values 0) ) - ((Znth i inc_values 0) - (Znth i values 0) ) ) - ((Znth i dec_values 0) - (Znth i values 0) ) ) + ((Znth i dec_values 0) - (Znth i values 0) ) ) < best)) (PreH2 : (best >= 0)) (PreH3 : ((Znth i inc_values 0) <= (Znth i dec_values 0))) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (n = ((@Zlength Z) (values)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH9 : (((@Zlength Z) (inc_values)) = n)) (PreH10 : (LeftProfilePrefix values inc_values )) (PreH11 : (((@Zlength Z) (dec_values)) = n)) (PreH12 : (RightProfileSuffix values dec_values )) (PreH13 : (((@Zlength Z) (pre_values)) = n)) (PreH14 : (PrefixCosts values inc_values pre_values )) (PreH15 : (((@Zlength Z) (suf_values)) = n)) (PreH16 : (SuffixCosts values dec_values suf_values )) (PreH17 : (0 <= i)) (PreH18 : (i <= n)) (PreH19 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best )) (PreH20 : ((-1) <= best)) (PreH21 : (best <= 200020000000000)) (PreH22 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000)) /\ (0 <= (Znth k suf_values 0))) /\ ((Znth k suf_values 0) <= 100010000000000)))),
  (Int64Array.full a n values )
  **  (Int64Array.full dec n dec_values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.full suf n suf_values )
  **  (Int64Array.full pre n pre_values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "inc" ) )) # Ptr  |-> inc)
  **  ((( &( "dec" ) )) # Ptr  |-> dec)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int64  |-> (((((Znth i pre_values 0) + (Znth i suf_values 0) ) - ((Znth i inc_values 0) - (Znth i values 0) ) ) - ((Znth i dec_values 0) - (Znth i values 0) ) ) + ((Znth i dec_values 0) - (Znth i values 0) ) ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_89 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (pre_values: (@list Z)) (suf_values: (@list Z)) (i: Z) (best: Z)  (PreH1 : ((((((Znth i pre_values 0) + (Znth i suf_values 0) ) - ((Znth i inc_values 0) - (Znth i values 0) ) ) - ((Znth i dec_values 0) - (Znth i values 0) ) ) + ((Znth i inc_values 0) - (Znth i values 0) ) ) >= best)) (PreH2 : (best >= 0)) (PreH3 : ((Znth i inc_values 0) > (Znth i dec_values 0))) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (n = ((@Zlength Z) (values)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH9 : (((@Zlength Z) (inc_values)) = n)) (PreH10 : (LeftProfilePrefix values inc_values )) (PreH11 : (((@Zlength Z) (dec_values)) = n)) (PreH12 : (RightProfileSuffix values dec_values )) (PreH13 : (((@Zlength Z) (pre_values)) = n)) (PreH14 : (PrefixCosts values inc_values pre_values )) (PreH15 : (((@Zlength Z) (suf_values)) = n)) (PreH16 : (SuffixCosts values dec_values suf_values )) (PreH17 : (0 <= i)) (PreH18 : (i <= n)) (PreH19 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best )) (PreH20 : ((-1) <= best)) (PreH21 : (best <= 200020000000000)) (PreH22 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000)) /\ (0 <= (Znth k suf_values 0))) /\ ((Znth k suf_values 0) <= 100010000000000)))),
  (Int64Array.full a n values )
  **  (Int64Array.full dec n dec_values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.full suf n suf_values )
  **  (Int64Array.full pre n pre_values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "inc" ) )) # Ptr  |-> inc)
  **  ((( &( "dec" ) )) # Ptr  |-> dec)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int64  |-> best)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_90 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (pre_values: (@list Z)) (suf_values: (@list Z)) (i: Z) (best: Z)  (PreH1 : ((((((Znth i pre_values 0) + (Znth i suf_values 0) ) - ((Znth i inc_values 0) - (Znth i values 0) ) ) - ((Znth i dec_values 0) - (Znth i values 0) ) ) + ((Znth i inc_values 0) - (Znth i values 0) ) ) >= best)) (PreH2 : (best >= 0)) (PreH3 : ((Znth i inc_values 0) > (Znth i dec_values 0))) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (n = ((@Zlength Z) (values)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH9 : (((@Zlength Z) (inc_values)) = n)) (PreH10 : (LeftProfilePrefix values inc_values )) (PreH11 : (((@Zlength Z) (dec_values)) = n)) (PreH12 : (RightProfileSuffix values dec_values )) (PreH13 : (((@Zlength Z) (pre_values)) = n)) (PreH14 : (PrefixCosts values inc_values pre_values )) (PreH15 : (((@Zlength Z) (suf_values)) = n)) (PreH16 : (SuffixCosts values dec_values suf_values )) (PreH17 : (0 <= i)) (PreH18 : (i <= n)) (PreH19 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best )) (PreH20 : ((-1) <= best)) (PreH21 : (best <= 200020000000000)) (PreH22 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000)) /\ (0 <= (Znth k suf_values 0))) /\ ((Znth k suf_values 0) <= 100010000000000)))),
  (Int64Array.full a n values )
  **  (Int64Array.full dec n dec_values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.full suf n suf_values )
  **  (Int64Array.full pre n pre_values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "inc" ) )) # Ptr  |-> inc)
  **  ((( &( "dec" ) )) # Ptr  |-> dec)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int64  |-> best)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_91 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (pre_values: (@list Z)) (suf_values: (@list Z)) (i: Z) (best: Z)  (PreH1 : ((((((Znth i pre_values 0) + (Znth i suf_values 0) ) - ((Znth i inc_values 0) - (Znth i values 0) ) ) - ((Znth i dec_values 0) - (Znth i values 0) ) ) + ((Znth i dec_values 0) - (Znth i values 0) ) ) >= best)) (PreH2 : (best >= 0)) (PreH3 : ((Znth i inc_values 0) <= (Znth i dec_values 0))) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (n = ((@Zlength Z) (values)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH9 : (((@Zlength Z) (inc_values)) = n)) (PreH10 : (LeftProfilePrefix values inc_values )) (PreH11 : (((@Zlength Z) (dec_values)) = n)) (PreH12 : (RightProfileSuffix values dec_values )) (PreH13 : (((@Zlength Z) (pre_values)) = n)) (PreH14 : (PrefixCosts values inc_values pre_values )) (PreH15 : (((@Zlength Z) (suf_values)) = n)) (PreH16 : (SuffixCosts values dec_values suf_values )) (PreH17 : (0 <= i)) (PreH18 : (i <= n)) (PreH19 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best )) (PreH20 : ((-1) <= best)) (PreH21 : (best <= 200020000000000)) (PreH22 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000)) /\ (0 <= (Znth k suf_values 0))) /\ ((Znth k suf_values 0) <= 100010000000000)))),
  (Int64Array.full a n values )
  **  (Int64Array.full dec n dec_values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.full suf n suf_values )
  **  (Int64Array.full pre n pre_values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "inc" ) )) # Ptr  |-> inc)
  **  ((( &( "dec" ) )) # Ptr  |-> dec)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int64  |-> best)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_92 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (pre_values: (@list Z)) (suf_values: (@list Z)) (i: Z) (best: Z)  (PreH1 : ((((((Znth i pre_values 0) + (Znth i suf_values 0) ) - ((Znth i inc_values 0) - (Znth i values 0) ) ) - ((Znth i dec_values 0) - (Znth i values 0) ) ) + ((Znth i dec_values 0) - (Znth i values 0) ) ) >= best)) (PreH2 : (best >= 0)) (PreH3 : ((Znth i inc_values 0) <= (Znth i dec_values 0))) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (n = ((@Zlength Z) (values)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH9 : (((@Zlength Z) (inc_values)) = n)) (PreH10 : (LeftProfilePrefix values inc_values )) (PreH11 : (((@Zlength Z) (dec_values)) = n)) (PreH12 : (RightProfileSuffix values dec_values )) (PreH13 : (((@Zlength Z) (pre_values)) = n)) (PreH14 : (PrefixCosts values inc_values pre_values )) (PreH15 : (((@Zlength Z) (suf_values)) = n)) (PreH16 : (SuffixCosts values dec_values suf_values )) (PreH17 : (0 <= i)) (PreH18 : (i <= n)) (PreH19 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best )) (PreH20 : ((-1) <= best)) (PreH21 : (best <= 200020000000000)) (PreH22 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000)) /\ (0 <= (Znth k suf_values 0))) /\ ((Znth k suf_values 0) <= 100010000000000)))),
  (Int64Array.full a n values )
  **  (Int64Array.full dec n dec_values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.full suf n suf_values )
  **  (Int64Array.full pre n pre_values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "inc" ) )) # Ptr  |-> inc)
  **  ((( &( "dec" ) )) # Ptr  |-> dec)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int64  |-> best)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_entail_wit_1 :=
(
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i values 0)) /\ ((Znth i values 0) <= 1000000000)))) (PreH4 : (n = ((@Zlength Z) (values)))),
  (((inc + (0 * sizeof(INT64)))) # Int64  |-> (Znth 0 values 0))
  **  (Int64Array.undef_seg inc 1 n )
  **  (Int64Array.full a n values )
  **  (Int64Array.undef_full dec n )
  **  (Int64Array.undef_full pre n )
  **  (Int64Array.undef_full suf n )
|--
  EX (inc_values: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= n) ”
  &&  “ (((@Zlength Z) (inc_values)) = 1) ”
  &&  “ (LeftProfilePrefix values inc_values ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 1)) -> ((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000))) ”
  &&  (Int64Array.full a n values )
  **  (Int64Array.seg inc 0 1 inc_values )
  **  (Int64Array.undef_seg inc 1 n )
  **  (Int64Array.undef_full dec n )
  **  (Int64Array.undef_full pre n )
  **  (Int64Array.undef_full suf n )
) \/
(
forall (values: (@list Z)) (n: Z) (inc: Z)  (PreH1 : ((Znth 0 values 0) <= INT64_MAX)) (PreH2 : ((Znth 0 values 0) >= INT64_MIN)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i values 0)) /\ ((Znth i values 0) <= 1000000000)))) (PreH6 : (n = ((@Zlength Z) (values)))),
  (((inc + (0 * sizeof(INT64)))) # Int64  |-> (Znth 0 values 0))
|--
  EX (inc_values: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= n) ”
  &&  “ (((@Zlength Z) (inc_values)) = 1) ”
  &&  “ (LeftProfilePrefix values inc_values ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 1)) -> ((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000))) ”
  &&  (Int64Array.seg inc 0 1 inc_values )
).

Definition solver_entail_wit_2_1 :=
(
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (i: Z)  (PreH1 : ((Znth i values 0) > ((Znth ((i - 1 ) - 0 ) inc_values 0) + 1 ))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Z) (inc_values)) = i)) (PreH10 : (LeftProfilePrefix values inc_values )) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)))),
  (Int64Array.seg inc 0 (i + 1 ) ((@app Z) (inc_values) (((@cons Z) ((Znth i values 0)) ((@nil Z))))) )
  **  (Int64Array.undef_seg inc (i + 1 ) n )
  **  (Int64Array.full a n values )
  **  (Int64Array.undef_full dec n )
  **  (Int64Array.undef_full pre n )
  **  (Int64Array.undef_full suf n )
|--
  EX (inc_values_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (1 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (((@Zlength Z) (inc_values_2)) = (i + 1 )) ”
  &&  “ (LeftProfilePrefix values inc_values_2 ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((1 <= (Znth k inc_values_2 0)) /\ ((Znth k inc_values_2 0) <= 1000100000))) ”
  &&  (Int64Array.full a n values )
  **  (Int64Array.seg inc 0 (i + 1 ) inc_values_2 )
  **  (Int64Array.undef_seg inc (i + 1 ) n )
  **  (Int64Array.undef_full dec n )
  **  (Int64Array.undef_full pre n )
  **  (Int64Array.undef_full suf n )
) \/
(
forall (values: (@list Z)) (n: Z) (inc_values: (@list Z)) (i: Z)  (PreH1 : ((Znth i values 0) > ((Znth ((i - 1 ) - 0 ) inc_values 0) + 1 ))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Z) (inc_values)) = i)) (PreH10 : (LeftProfilePrefix values inc_values )) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)))),
  TT && emp 
|--
  “ forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((1 <= (Znth k ((@app Z) (inc_values) (((@cons Z) ((Znth i values 0)) ((@nil Z))))) 0)) /\ ((Znth k ((@app Z) (inc_values) (((@cons Z) ((Znth i values 0)) ((@nil Z))))) 0) <= 1000100000))) ”
  &&  “ (LeftProfilePrefix values ((@app Z) (inc_values) (((@cons Z) ((Znth i values 0)) ((@nil Z))))) ) ”
  &&  “ (((@Zlength Z) (((@app Z) (inc_values) (((@cons Z) ((Znth i values 0)) ((@nil Z))))))) = (i + 1 )) ”
  &&  emp
).

Definition solver_entail_wit_2_1_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (inc_values: (@list Z)) (i: Z)  (PreH1 : ((Znth i values 0) > ((Znth ((i - 1 ) - 0 ) inc_values 0) + 1 ))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Z) (inc_values)) = i)) (PreH10 : (LeftProfilePrefix values inc_values )) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)))),
  forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((1 <= (Znth k ((@app Z) (inc_values) (((@cons Z) ((Znth i values 0)) ((@nil Z))))) 0)) /\ ((Znth k ((@app Z) (inc_values) (((@cons Z) ((Znth i values 0)) ((@nil Z))))) 0) <= 1000100000)))
.

Definition solver_entail_wit_2_1_split_goal_2 :=
forall (values: (@list Z)) (n: Z) (inc_values: (@list Z)) (i: Z)  (PreH1 : ((Znth i values 0) > ((Znth ((i - 1 ) - 0 ) inc_values 0) + 1 ))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Z) (inc_values)) = i)) (PreH10 : (LeftProfilePrefix values inc_values )) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)))),
  (LeftProfilePrefix values ((@app Z) (inc_values) (((@cons Z) ((Znth i values 0)) ((@nil Z))))) )
.

Definition solver_entail_wit_2_1_split_goal_3 :=
forall (values: (@list Z)) (n: Z) (inc_values: (@list Z)) (i: Z)  (PreH1 : ((Znth i values 0) > ((Znth ((i - 1 ) - 0 ) inc_values 0) + 1 ))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Z) (inc_values)) = i)) (PreH10 : (LeftProfilePrefix values inc_values )) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)))),
  (((@Zlength Z) (((@app Z) (inc_values) (((@cons Z) ((Znth i values 0)) ((@nil Z))))))) = (i + 1 ))
.

Definition solver_entail_wit_2_2 :=
(
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (i: Z)  (PreH1 : ((Znth i values 0) <= ((Znth ((i - 1 ) - 0 ) inc_values 0) + 1 ))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Z) (inc_values)) = i)) (PreH10 : (LeftProfilePrefix values inc_values )) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)))),
  (Int64Array.seg inc 0 (i + 1 ) ((@app Z) (inc_values) (((@cons Z) (((Znth ((i - 1 ) - 0 ) inc_values 0) + 1 )) ((@nil Z))))) )
  **  (Int64Array.undef_seg inc (i + 1 ) n )
  **  (Int64Array.full a n values )
  **  (Int64Array.undef_full dec n )
  **  (Int64Array.undef_full pre n )
  **  (Int64Array.undef_full suf n )
|--
  EX (inc_values_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (1 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (((@Zlength Z) (inc_values_2)) = (i + 1 )) ”
  &&  “ (LeftProfilePrefix values inc_values_2 ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((1 <= (Znth k inc_values_2 0)) /\ ((Znth k inc_values_2 0) <= 1000100000))) ”
  &&  (Int64Array.full a n values )
  **  (Int64Array.seg inc 0 (i + 1 ) inc_values_2 )
  **  (Int64Array.undef_seg inc (i + 1 ) n )
  **  (Int64Array.undef_full dec n )
  **  (Int64Array.undef_full pre n )
  **  (Int64Array.undef_full suf n )
) \/
(
forall (values: (@list Z)) (n: Z) (inc_values: (@list Z)) (i: Z)  (PreH1 : ((Znth i values 0) <= ((Znth ((i - 1 ) - 0 ) inc_values 0) + 1 ))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Z) (inc_values)) = i)) (PreH10 : (LeftProfilePrefix values inc_values )) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)))),
  TT && emp 
|--
  “ forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((1 <= (Znth k ((@app Z) (inc_values) (((@cons Z) (((Znth ((i - 1 ) - 0 ) inc_values 0) + 1 )) ((@nil Z))))) 0)) /\ ((Znth k ((@app Z) (inc_values) (((@cons Z) (((Znth ((i - 1 ) - 0 ) inc_values 0) + 1 )) ((@nil Z))))) 0) <= 1000100000))) ”
  &&  “ (LeftProfilePrefix values ((@app Z) (inc_values) (((@cons Z) (((Znth ((i - 1 ) - 0 ) inc_values 0) + 1 )) ((@nil Z))))) ) ”
  &&  “ (((@Zlength Z) (((@app Z) (inc_values) (((@cons Z) (((Znth ((i - 1 ) - 0 ) inc_values 0) + 1 )) ((@nil Z))))))) = (i + 1 )) ”
  &&  emp
).

Definition solver_entail_wit_2_2_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (inc_values: (@list Z)) (i: Z)  (PreH1 : ((Znth i values 0) <= ((Znth ((i - 1 ) - 0 ) inc_values 0) + 1 ))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Z) (inc_values)) = i)) (PreH10 : (LeftProfilePrefix values inc_values )) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)))),
  forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((1 <= (Znth k ((@app Z) (inc_values) (((@cons Z) (((Znth ((i - 1 ) - 0 ) inc_values 0) + 1 )) ((@nil Z))))) 0)) /\ ((Znth k ((@app Z) (inc_values) (((@cons Z) (((Znth ((i - 1 ) - 0 ) inc_values 0) + 1 )) ((@nil Z))))) 0) <= 1000100000)))
.

Definition solver_entail_wit_2_2_split_goal_2 :=
forall (values: (@list Z)) (n: Z) (inc_values: (@list Z)) (i: Z)  (PreH1 : ((Znth i values 0) <= ((Znth ((i - 1 ) - 0 ) inc_values 0) + 1 ))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Z) (inc_values)) = i)) (PreH10 : (LeftProfilePrefix values inc_values )) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)))),
  (LeftProfilePrefix values ((@app Z) (inc_values) (((@cons Z) (((Znth ((i - 1 ) - 0 ) inc_values 0) + 1 )) ((@nil Z))))) )
.

Definition solver_entail_wit_2_2_split_goal_3 :=
forall (values: (@list Z)) (n: Z) (inc_values: (@list Z)) (i: Z)  (PreH1 : ((Znth i values 0) <= ((Znth ((i - 1 ) - 0 ) inc_values 0) + 1 ))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Z) (inc_values)) = i)) (PreH10 : (LeftProfilePrefix values inc_values )) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)))),
  (((@Zlength Z) (((@app Z) (inc_values) (((@cons Z) (((Znth ((i - 1 ) - 0 ) inc_values 0) + 1 )) ((@nil Z))))))) = (i + 1 ))
.

Definition solver_entail_wit_3 :=
(
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Z) (inc_values)) = i)) (PreH9 : (LeftProfilePrefix values inc_values )) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)))),
  (Int64Array.full a n values )
  **  (Int64Array.seg inc 0 i inc_values )
  **  (Int64Array.undef_seg inc i n )
  **  (Int64Array.undef_full dec n )
  **  (Int64Array.undef_full pre n )
  **  (Int64Array.undef_full suf n )
|--
  EX (inc_values_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (((@Zlength Z) (inc_values_2)) = n) ”
  &&  “ (LeftProfilePrefix values inc_values_2 ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k inc_values_2 0)) /\ ((Znth k inc_values_2 0) <= 1000100000))) ”
  &&  (Int64Array.full a n values )
  **  (Int64Array.full inc n inc_values_2 )
  **  (Int64Array.undef_full dec n )
  **  (Int64Array.undef_full pre n )
  **  (Int64Array.undef_full suf n )
) \/
(
forall (values: (@list Z)) (n: Z) (inc_values: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Z) (inc_values)) = i)) (PreH9 : (LeftProfilePrefix values inc_values )) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)))),
  TT && emp 
|--
  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000))) ”
  &&  emp
).

Definition solver_entail_wit_3_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (inc_values: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Z) (inc_values)) = i)) (PreH9 : (LeftProfilePrefix values inc_values )) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)))),
  forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)))
.

Definition solver_entail_wit_4 :=
(
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z))  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH5 : (((@Zlength Z) (inc_values)) = n)) (PreH6 : (LeftProfilePrefix values inc_values )) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)))),
  (Int64Array.undef_seg dec 0 (n - 1 ) )
  **  (((dec + ((n - 1 ) * sizeof(INT64)))) # Int64  |-> (Znth (n - 1 ) values 0))
  **  (Int64Array.full a n values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.undef_full pre n )
  **  (Int64Array.undef_full suf n )
|--
  EX (inc_values_2: (@list Z))  (dec_values: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (((@Zlength Z) (inc_values_2)) = n) ”
  &&  “ (LeftProfilePrefix values inc_values_2 ) ”
  &&  “ ((-1) <= (n - 2 )) ”
  &&  “ ((n - 2 ) <= (n - 2 )) ”
  &&  “ (((@Zlength Z) (dec_values)) = ((n - (n - 2 ) ) - 1 )) ”
  &&  “ (RightProfileSuffix values dec_values ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k inc_values_2 0)) /\ ((Znth k inc_values_2 0) <= 1000100000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (dec_values)))) -> ((1 <= (Znth k dec_values 0)) /\ ((Znth k dec_values 0) <= 1000100000))) ”
  &&  (Int64Array.full a n values )
  **  (Int64Array.full inc n inc_values_2 )
  **  (Int64Array.undef_seg dec 0 ((n - 2 ) + 1 ) )
  **  (Int64Array.seg dec ((n - 2 ) + 1 ) n dec_values )
  **  (Int64Array.undef_full pre n )
  **  (Int64Array.undef_full suf n )
) \/
(
forall (values: (@list Z)) (n: Z) (dec: Z) (inc_values: (@list Z))  (PreH1 : ((Znth (n - 1 ) values 0) <= INT64_MAX)) (PreH2 : ((Znth (n - 1 ) values 0) >= INT64_MIN)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH7 : (((@Zlength Z) (inc_values)) = n)) (PreH8 : (LeftProfilePrefix values inc_values )) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)))),
  (((dec + ((n - 1 ) * sizeof(INT64)))) # Int64  |-> (Znth (n - 1 ) values 0))
|--
  EX (dec_values: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (((@Zlength Z) (inc_values)) = n) ”
  &&  “ (LeftProfilePrefix values inc_values ) ”
  &&  “ ((-1) <= (n - 2 )) ”
  &&  “ ((n - 2 ) <= (n - 2 )) ”
  &&  “ (((@Zlength Z) (dec_values)) = ((n - (n - 2 ) ) - 1 )) ”
  &&  “ (RightProfileSuffix values dec_values ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (dec_values)))) -> ((1 <= (Znth k dec_values 0)) /\ ((Znth k dec_values 0) <= 1000100000))) ”
  &&  (Int64Array.seg dec ((n - 2 ) + 1 ) n dec_values )
).

Definition solver_entail_wit_5_1 :=
(
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (i: Z)  (PreH1 : ((Znth i values 0) > ((Znth ((i + 1 ) - (i + 1 ) ) dec_values 0) + 1 ))) (PreH2 : (i >= 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH7 : (((@Zlength Z) (inc_values)) = n)) (PreH8 : (LeftProfilePrefix values inc_values )) (PreH9 : ((-1) <= i)) (PreH10 : (i <= (n - 2 ))) (PreH11 : (((@Zlength Z) (dec_values)) = ((n - i ) - 1 ))) (PreH12 : (RightProfileSuffix values dec_values )) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (dec_values)))) -> ((1 <= (Znth k dec_values 0)) /\ ((Znth k dec_values 0) <= 1000100000)))),
  (Int64Array.undef_seg dec 0 i )
  **  (((dec + (i * sizeof(INT64)))) # Int64  |-> (Znth i values 0))
  **  (Int64Array.full a n values )
  **  (Int64Array.seg dec (i + 1 ) n dec_values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.undef_full pre n )
  **  (Int64Array.undef_full suf n )
|--
  EX (inc_values_2: (@list Z))  (dec_values_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (((@Zlength Z) (inc_values_2)) = n) ”
  &&  “ (LeftProfilePrefix values inc_values_2 ) ”
  &&  “ ((-1) <= (i - 1 )) ”
  &&  “ ((i - 1 ) <= (n - 2 )) ”
  &&  “ (((@Zlength Z) (dec_values_2)) = ((n - (i - 1 ) ) - 1 )) ”
  &&  “ (RightProfileSuffix values dec_values_2 ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k inc_values_2 0)) /\ ((Znth k inc_values_2 0) <= 1000100000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (dec_values_2)))) -> ((1 <= (Znth k dec_values_2 0)) /\ ((Znth k dec_values_2 0) <= 1000100000))) ”
  &&  (Int64Array.full a n values )
  **  (Int64Array.full inc n inc_values_2 )
  **  (Int64Array.undef_seg dec 0 ((i - 1 ) + 1 ) )
  **  (Int64Array.seg dec ((i - 1 ) + 1 ) n dec_values_2 )
  **  (Int64Array.undef_full pre n )
  **  (Int64Array.undef_full suf n )
) \/
(
forall (values: (@list Z)) (n: Z) (dec: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (i: Z)  (PreH1 : ((Znth i values 0) <= INT64_MAX)) (PreH2 : ((Znth i values 0) >= INT64_MIN)) (PreH3 : ((Znth i values 0) > ((Znth ((i + 1 ) - (i + 1 ) ) dec_values 0) + 1 ))) (PreH4 : (i >= 0)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (n = ((@Zlength Z) (values)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH9 : (((@Zlength Z) (inc_values)) = n)) (PreH10 : (LeftProfilePrefix values inc_values )) (PreH11 : ((-1) <= i)) (PreH12 : (i <= (n - 2 ))) (PreH13 : (((@Zlength Z) (dec_values)) = ((n - i ) - 1 ))) (PreH14 : (RightProfileSuffix values dec_values )) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (dec_values)))) -> ((1 <= (Znth k dec_values 0)) /\ ((Znth k dec_values 0) <= 1000100000)))),
  (((dec + (i * sizeof(INT64)))) # Int64  |-> (Znth i values 0))
  **  (Int64Array.seg dec (i + 1 ) n dec_values )
|--
  EX (dec_values_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (((@Zlength Z) (inc_values)) = n) ”
  &&  “ (LeftProfilePrefix values inc_values ) ”
  &&  “ ((-1) <= (i - 1 )) ”
  &&  “ ((i - 1 ) <= (n - 2 )) ”
  &&  “ (((@Zlength Z) (dec_values_2)) = ((n - (i - 1 ) ) - 1 )) ”
  &&  “ (RightProfileSuffix values dec_values_2 ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (dec_values_2)))) -> ((1 <= (Znth k dec_values_2 0)) /\ ((Znth k dec_values_2 0) <= 1000100000))) ”
  &&  (Int64Array.seg dec ((i - 1 ) + 1 ) n dec_values_2 )
).

Definition solver_entail_wit_5_2 :=
(
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (i: Z)  (PreH1 : ((Znth i values 0) <= ((Znth ((i + 1 ) - (i + 1 ) ) dec_values 0) + 1 ))) (PreH2 : (i >= 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH7 : (((@Zlength Z) (inc_values)) = n)) (PreH8 : (LeftProfilePrefix values inc_values )) (PreH9 : ((-1) <= i)) (PreH10 : (i <= (n - 2 ))) (PreH11 : (((@Zlength Z) (dec_values)) = ((n - i ) - 1 ))) (PreH12 : (RightProfileSuffix values dec_values )) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (dec_values)))) -> ((1 <= (Znth k dec_values 0)) /\ ((Znth k dec_values 0) <= 1000100000)))),
  (Int64Array.undef_seg dec 0 i )
  **  (((dec + (i * sizeof(INT64)))) # Int64  |-> ((Znth ((i + 1 ) - (i + 1 ) ) dec_values 0) + 1 ))
  **  (Int64Array.seg dec (i + 1 ) n dec_values )
  **  (Int64Array.full a n values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.undef_full pre n )
  **  (Int64Array.undef_full suf n )
|--
  EX (inc_values_2: (@list Z))  (dec_values_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (((@Zlength Z) (inc_values_2)) = n) ”
  &&  “ (LeftProfilePrefix values inc_values_2 ) ”
  &&  “ ((-1) <= (i - 1 )) ”
  &&  “ ((i - 1 ) <= (n - 2 )) ”
  &&  “ (((@Zlength Z) (dec_values_2)) = ((n - (i - 1 ) ) - 1 )) ”
  &&  “ (RightProfileSuffix values dec_values_2 ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k inc_values_2 0)) /\ ((Znth k inc_values_2 0) <= 1000100000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (dec_values_2)))) -> ((1 <= (Znth k dec_values_2 0)) /\ ((Znth k dec_values_2 0) <= 1000100000))) ”
  &&  (Int64Array.full a n values )
  **  (Int64Array.full inc n inc_values_2 )
  **  (Int64Array.undef_seg dec 0 ((i - 1 ) + 1 ) )
  **  (Int64Array.seg dec ((i - 1 ) + 1 ) n dec_values_2 )
  **  (Int64Array.undef_full pre n )
  **  (Int64Array.undef_full suf n )
) \/
(
forall (values: (@list Z)) (n: Z) (dec: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (i: Z)  (PreH1 : (((Znth ((i + 1 ) - (i + 1 ) ) dec_values 0) + 1 ) <= INT64_MAX)) (PreH2 : (((Znth ((i + 1 ) - (i + 1 ) ) dec_values 0) + 1 ) >= INT64_MIN)) (PreH3 : ((Znth i values 0) <= ((Znth ((i + 1 ) - (i + 1 ) ) dec_values 0) + 1 ))) (PreH4 : (i >= 0)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (n = ((@Zlength Z) (values)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH9 : (((@Zlength Z) (inc_values)) = n)) (PreH10 : (LeftProfilePrefix values inc_values )) (PreH11 : ((-1) <= i)) (PreH12 : (i <= (n - 2 ))) (PreH13 : (((@Zlength Z) (dec_values)) = ((n - i ) - 1 ))) (PreH14 : (RightProfileSuffix values dec_values )) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (dec_values)))) -> ((1 <= (Znth k dec_values 0)) /\ ((Znth k dec_values 0) <= 1000100000)))),
  (((dec + (i * sizeof(INT64)))) # Int64  |-> ((Znth ((i + 1 ) - (i + 1 ) ) dec_values 0) + 1 ))
  **  (Int64Array.seg dec (i + 1 ) n dec_values )
|--
  EX (dec_values_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (((@Zlength Z) (inc_values)) = n) ”
  &&  “ (LeftProfilePrefix values inc_values ) ”
  &&  “ ((-1) <= (i - 1 )) ”
  &&  “ ((i - 1 ) <= (n - 2 )) ”
  &&  “ (((@Zlength Z) (dec_values_2)) = ((n - (i - 1 ) ) - 1 )) ”
  &&  “ (RightProfileSuffix values dec_values_2 ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (dec_values_2)))) -> ((1 <= (Znth k dec_values_2 0)) /\ ((Znth k dec_values_2 0) <= 1000100000))) ”
  &&  (Int64Array.seg dec ((i - 1 ) + 1 ) n dec_values_2 )
).

Definition solver_entail_wit_6 :=
(
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (i: Z)  (PreH1 : (i < 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH6 : (((@Zlength Z) (inc_values)) = n)) (PreH7 : (LeftProfilePrefix values inc_values )) (PreH8 : ((-1) <= i)) (PreH9 : (i <= (n - 2 ))) (PreH10 : (((@Zlength Z) (dec_values)) = ((n - i ) - 1 ))) (PreH11 : (RightProfileSuffix values dec_values )) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (dec_values)))) -> ((1 <= (Znth k dec_values 0)) /\ ((Znth k dec_values 0) <= 1000100000)))),
  (Int64Array.full a n values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.undef_seg dec 0 (i + 1 ) )
  **  (Int64Array.seg dec (i + 1 ) n dec_values )
  **  (Int64Array.undef_full pre n )
  **  (Int64Array.undef_full suf n )
|--
  EX (inc_values_2: (@list Z))  (dec_values_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (((@Zlength Z) (inc_values_2)) = n) ”
  &&  “ (LeftProfilePrefix values inc_values_2 ) ”
  &&  “ (((@Zlength Z) (dec_values_2)) = n) ”
  &&  “ (RightProfileSuffix values dec_values_2 ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k inc_values_2 0)) /\ ((Znth k inc_values_2 0) <= 1000100000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k dec_values_2 0)) /\ ((Znth k dec_values_2 0) <= 1000100000))) ”
  &&  (Int64Array.full a n values )
  **  (Int64Array.full inc n inc_values_2 )
  **  (Int64Array.full dec n dec_values_2 )
  **  (Int64Array.undef_full pre n )
  **  (Int64Array.undef_full suf n )
) \/
(
forall (values: (@list Z)) (n: Z) (dec: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (i: Z)  (PreH1 : (i < 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH6 : (((@Zlength Z) (inc_values)) = n)) (PreH7 : (LeftProfilePrefix values inc_values )) (PreH8 : ((-1) <= i)) (PreH9 : (i <= (n - 2 ))) (PreH10 : (((@Zlength Z) (dec_values)) = ((n - i ) - 1 ))) (PreH11 : (RightProfileSuffix values dec_values )) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (dec_values)))) -> ((1 <= (Znth k dec_values 0)) /\ ((Znth k dec_values 0) <= 1000100000)))),
  (Int64Array.seg dec (i + 1 ) n dec_values )
|--
  EX (dec_values_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (((@Zlength Z) (inc_values)) = n) ”
  &&  “ (LeftProfilePrefix values inc_values ) ”
  &&  “ (((@Zlength Z) (dec_values_2)) = n) ”
  &&  “ (RightProfileSuffix values dec_values_2 ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k dec_values_2 0)) /\ ((Znth k dec_values_2 0) <= 1000100000))) ”
  &&  (Int64Array.full dec n dec_values_2 )
).

Definition solver_entail_wit_7 :=
(
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (dec_values: (@list Z))  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH5 : (((@Zlength Z) (inc_values)) = n)) (PreH6 : (LeftProfilePrefix values inc_values )) (PreH7 : (((@Zlength Z) (dec_values)) = n)) (PreH8 : (RightProfileSuffix values dec_values )) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k dec_values 0)) /\ ((Znth k dec_values 0) <= 1000100000)))),
  (((pre + (0 * sizeof(INT64)))) # Int64  |-> ((Znth 0 inc_values 0) - (Znth 0 values 0) ))
  **  (Int64Array.undef_seg pre 1 n )
  **  (Int64Array.full a n values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.full dec n dec_values )
  **  (Int64Array.undef_full suf n )
|--
  EX (inc_values_2: (@list Z))  (dec_values_2: (@list Z))  (pre_values: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (((@Zlength Z) (inc_values_2)) = n) ”
  &&  “ (LeftProfilePrefix values inc_values_2 ) ”
  &&  “ (((@Zlength Z) (dec_values_2)) = n) ”
  &&  “ (RightProfileSuffix values dec_values_2 ) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= n) ”
  &&  “ (((@Zlength Z) (pre_values)) = 1) ”
  &&  “ (PartialPrefixCosts values inc_values_2 pre_values ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((1 <= (Znth k inc_values_2 0)) /\ ((Znth k inc_values_2 0) <= 1000100000)) /\ (1 <= (Znth k dec_values_2 0))) /\ ((Znth k dec_values_2 0) <= 1000100000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 1)) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= 100010000000000))) ”
  &&  (Int64Array.full a n values )
  **  (Int64Array.full inc n inc_values_2 )
  **  (Int64Array.full dec n dec_values_2 )
  **  (Int64Array.seg pre 0 1 pre_values )
  **  (Int64Array.undef_seg pre 1 n )
  **  (Int64Array.undef_full suf n )
) \/
(
forall (values: (@list Z)) (n: Z) (pre: Z) (inc_values: (@list Z)) (dec_values: (@list Z))  (PreH1 : (((Znth 0 inc_values 0) - (Znth 0 values 0) ) <= INT64_MAX)) (PreH2 : (((Znth 0 inc_values 0) - (Znth 0 values 0) ) >= INT64_MIN)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH7 : (((@Zlength Z) (inc_values)) = n)) (PreH8 : (LeftProfilePrefix values inc_values )) (PreH9 : (((@Zlength Z) (dec_values)) = n)) (PreH10 : (RightProfileSuffix values dec_values )) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k dec_values 0)) /\ ((Znth k dec_values 0) <= 1000100000)))),
  (((pre + (0 * sizeof(INT64)))) # Int64  |-> ((Znth 0 inc_values 0) - (Znth 0 values 0) ))
|--
  EX (pre_values: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (((@Zlength Z) (inc_values)) = n) ”
  &&  “ (LeftProfilePrefix values inc_values ) ”
  &&  “ (((@Zlength Z) (dec_values)) = n) ”
  &&  “ (RightProfileSuffix values dec_values ) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= n) ”
  &&  “ (((@Zlength Z) (pre_values)) = 1) ”
  &&  “ (PartialPrefixCosts values inc_values pre_values ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 1)) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= 100010000000000))) ”
  &&  (Int64Array.seg pre 0 1 pre_values )
).

Definition solver_entail_wit_8 :=
(
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (pre_values: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH6 : (((@Zlength Z) (inc_values)) = n)) (PreH7 : (LeftProfilePrefix values inc_values )) (PreH8 : (((@Zlength Z) (dec_values)) = n)) (PreH9 : (RightProfileSuffix values dec_values )) (PreH10 : (1 <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Z) (pre_values)) = i)) (PreH13 : (PartialPrefixCosts values inc_values pre_values )) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= 100010000000000)))),
  (Int64Array.seg pre 0 (i + 1 ) ((@app Z) (pre_values) (((@cons Z) (((Znth ((i - 1 ) - 0 ) pre_values 0) + ((Znth i inc_values 0) - (Znth i values 0) ) )) ((@nil Z))))) )
  **  (Int64Array.undef_seg pre (i + 1 ) n )
  **  (Int64Array.full a n values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.full dec n dec_values )
  **  (Int64Array.undef_full suf n )
|--
  EX (inc_values_2: (@list Z))  (dec_values_2: (@list Z))  (pre_values_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (((@Zlength Z) (inc_values_2)) = n) ”
  &&  “ (LeftProfilePrefix values inc_values_2 ) ”
  &&  “ (((@Zlength Z) (dec_values_2)) = n) ”
  &&  “ (RightProfileSuffix values dec_values_2 ) ”
  &&  “ (1 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (((@Zlength Z) (pre_values_2)) = (i + 1 )) ”
  &&  “ (PartialPrefixCosts values inc_values_2 pre_values_2 ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((1 <= (Znth k inc_values_2 0)) /\ ((Znth k inc_values_2 0) <= 1000100000)) /\ (1 <= (Znth k dec_values_2 0))) /\ ((Znth k dec_values_2 0) <= 1000100000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((0 <= (Znth k pre_values_2 0)) /\ ((Znth k pre_values_2 0) <= 100010000000000))) ”
  &&  (Int64Array.full a n values )
  **  (Int64Array.full inc n inc_values_2 )
  **  (Int64Array.full dec n dec_values_2 )
  **  (Int64Array.seg pre 0 (i + 1 ) pre_values_2 )
  **  (Int64Array.undef_seg pre (i + 1 ) n )
  **  (Int64Array.undef_full suf n )
) \/
(
forall (values: (@list Z)) (n: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (pre_values: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH6 : (((@Zlength Z) (inc_values)) = n)) (PreH7 : (LeftProfilePrefix values inc_values )) (PreH8 : (((@Zlength Z) (dec_values)) = n)) (PreH9 : (RightProfileSuffix values dec_values )) (PreH10 : (1 <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Z) (pre_values)) = i)) (PreH13 : (PartialPrefixCosts values inc_values pre_values )) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= 100010000000000)))),
  TT && emp 
|--
  “ forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((0 <= (Znth k ((@app Z) (pre_values) (((@cons Z) (((Znth ((i - 1 ) - 0 ) pre_values 0) + ((Znth i inc_values 0) - (Znth i values 0) ) )) ((@nil Z))))) 0)) /\ ((Znth k ((@app Z) (pre_values) (((@cons Z) (((Znth ((i - 1 ) - 0 ) pre_values 0) + ((Znth i inc_values 0) - (Znth i values 0) ) )) ((@nil Z))))) 0) <= 100010000000000))) ”
  &&  “ (PartialPrefixCosts values inc_values ((@app Z) (pre_values) (((@cons Z) (((Znth ((i - 1 ) - 0 ) pre_values 0) + ((Znth i inc_values 0) - (Znth i values 0) ) )) ((@nil Z))))) ) ”
  &&  “ (((@Zlength Z) (((@app Z) (pre_values) (((@cons Z) (((Znth ((i - 1 ) - 0 ) pre_values 0) + ((Znth i inc_values 0) - (Znth i values 0) ) )) ((@nil Z))))))) = (i + 1 )) ”
  &&  emp
).

Definition solver_entail_wit_8_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (pre_values: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH6 : (((@Zlength Z) (inc_values)) = n)) (PreH7 : (LeftProfilePrefix values inc_values )) (PreH8 : (((@Zlength Z) (dec_values)) = n)) (PreH9 : (RightProfileSuffix values dec_values )) (PreH10 : (1 <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Z) (pre_values)) = i)) (PreH13 : (PartialPrefixCosts values inc_values pre_values )) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= 100010000000000)))),
  forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((0 <= (Znth k ((@app Z) (pre_values) (((@cons Z) (((Znth ((i - 1 ) - 0 ) pre_values 0) + ((Znth i inc_values 0) - (Znth i values 0) ) )) ((@nil Z))))) 0)) /\ ((Znth k ((@app Z) (pre_values) (((@cons Z) (((Znth ((i - 1 ) - 0 ) pre_values 0) + ((Znth i inc_values 0) - (Znth i values 0) ) )) ((@nil Z))))) 0) <= 100010000000000)))
.

Definition solver_entail_wit_8_split_goal_2 :=
forall (values: (@list Z)) (n: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (pre_values: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH6 : (((@Zlength Z) (inc_values)) = n)) (PreH7 : (LeftProfilePrefix values inc_values )) (PreH8 : (((@Zlength Z) (dec_values)) = n)) (PreH9 : (RightProfileSuffix values dec_values )) (PreH10 : (1 <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Z) (pre_values)) = i)) (PreH13 : (PartialPrefixCosts values inc_values pre_values )) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= 100010000000000)))),
  (PartialPrefixCosts values inc_values ((@app Z) (pre_values) (((@cons Z) (((Znth ((i - 1 ) - 0 ) pre_values 0) + ((Znth i inc_values 0) - (Znth i values 0) ) )) ((@nil Z))))) )
.

Definition solver_entail_wit_8_split_goal_3 :=
forall (values: (@list Z)) (n: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (pre_values: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH6 : (((@Zlength Z) (inc_values)) = n)) (PreH7 : (LeftProfilePrefix values inc_values )) (PreH8 : (((@Zlength Z) (dec_values)) = n)) (PreH9 : (RightProfileSuffix values dec_values )) (PreH10 : (1 <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Z) (pre_values)) = i)) (PreH13 : (PartialPrefixCosts values inc_values pre_values )) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= 100010000000000)))),
  (((@Zlength Z) (((@app Z) (pre_values) (((@cons Z) (((Znth ((i - 1 ) - 0 ) pre_values 0) + ((Znth i inc_values 0) - (Znth i values 0) ) )) ((@nil Z))))))) = (i + 1 ))
.

Definition solver_entail_wit_9 :=
(
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (pre_values: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH6 : (((@Zlength Z) (inc_values)) = n)) (PreH7 : (LeftProfilePrefix values inc_values )) (PreH8 : (((@Zlength Z) (dec_values)) = n)) (PreH9 : (RightProfileSuffix values dec_values )) (PreH10 : (1 <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Z) (pre_values)) = i)) (PreH13 : (PartialPrefixCosts values inc_values pre_values )) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= 100010000000000)))),
  (Int64Array.full a n values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.full dec n dec_values )
  **  (Int64Array.seg pre 0 i pre_values )
  **  (Int64Array.undef_seg pre i n )
  **  (Int64Array.undef_full suf n )
|--
  EX (inc_values_2: (@list Z))  (dec_values_2: (@list Z))  (pre_values_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (((@Zlength Z) (inc_values_2)) = n) ”
  &&  “ (LeftProfilePrefix values inc_values_2 ) ”
  &&  “ (((@Zlength Z) (dec_values_2)) = n) ”
  &&  “ (RightProfileSuffix values dec_values_2 ) ”
  &&  “ (((@Zlength Z) (pre_values_2)) = n) ”
  &&  “ (PrefixCosts values inc_values_2 pre_values_2 ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= (Znth k inc_values_2 0)) /\ ((Znth k inc_values_2 0) <= 1000100000)) /\ (1 <= (Znth k dec_values_2 0))) /\ ((Znth k dec_values_2 0) <= 1000100000)) /\ (0 <= (Znth k pre_values_2 0))) /\ ((Znth k pre_values_2 0) <= 100010000000000))) ”
  &&  (Int64Array.full a n values )
  **  (Int64Array.full inc n inc_values_2 )
  **  (Int64Array.full dec n dec_values_2 )
  **  (Int64Array.full pre n pre_values_2 )
  **  (Int64Array.undef_full suf n )
) \/
(
forall (values: (@list Z)) (n: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (pre_values: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH6 : (((@Zlength Z) (inc_values)) = n)) (PreH7 : (LeftProfilePrefix values inc_values )) (PreH8 : (((@Zlength Z) (dec_values)) = n)) (PreH9 : (RightProfileSuffix values dec_values )) (PreH10 : (1 <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Z) (pre_values)) = i)) (PreH13 : (PartialPrefixCosts values inc_values pre_values )) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= 100010000000000)))),
  TT && emp 
|--
  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000))) ”
  &&  “ (PrefixCosts values inc_values pre_values ) ”
  &&  emp
).

Definition solver_entail_wit_9_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (pre_values: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH6 : (((@Zlength Z) (inc_values)) = n)) (PreH7 : (LeftProfilePrefix values inc_values )) (PreH8 : (((@Zlength Z) (dec_values)) = n)) (PreH9 : (RightProfileSuffix values dec_values )) (PreH10 : (1 <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Z) (pre_values)) = i)) (PreH13 : (PartialPrefixCosts values inc_values pre_values )) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= 100010000000000)))),
  forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000)))
.

Definition solver_entail_wit_9_split_goal_2 :=
forall (values: (@list Z)) (n: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (pre_values: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH6 : (((@Zlength Z) (inc_values)) = n)) (PreH7 : (LeftProfilePrefix values inc_values )) (PreH8 : (((@Zlength Z) (dec_values)) = n)) (PreH9 : (RightProfileSuffix values dec_values )) (PreH10 : (1 <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Z) (pre_values)) = i)) (PreH13 : (PartialPrefixCosts values inc_values pre_values )) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= 100010000000000)))),
  (PrefixCosts values inc_values pre_values )
.

Definition solver_entail_wit_10 :=
(
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (pre_values: (@list Z))  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH5 : (((@Zlength Z) (inc_values)) = n)) (PreH6 : (LeftProfilePrefix values inc_values )) (PreH7 : (((@Zlength Z) (dec_values)) = n)) (PreH8 : (RightProfileSuffix values dec_values )) (PreH9 : (((@Zlength Z) (pre_values)) = n)) (PreH10 : (PrefixCosts values inc_values pre_values )) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000)))),
  (Int64Array.undef_seg suf 0 (n - 1 ) )
  **  (((suf + ((n - 1 ) * sizeof(INT64)))) # Int64  |-> ((Znth (n - 1 ) dec_values 0) - (Znth (n - 1 ) values 0) ))
  **  (Int64Array.full a n values )
  **  (Int64Array.full dec n dec_values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.full pre n pre_values )
|--
  EX (inc_values_2: (@list Z))  (dec_values_2: (@list Z))  (pre_values_2: (@list Z))  (suf_values: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (((@Zlength Z) (inc_values_2)) = n) ”
  &&  “ (LeftProfilePrefix values inc_values_2 ) ”
  &&  “ (((@Zlength Z) (dec_values_2)) = n) ”
  &&  “ (RightProfileSuffix values dec_values_2 ) ”
  &&  “ (((@Zlength Z) (pre_values_2)) = n) ”
  &&  “ (PrefixCosts values inc_values_2 pre_values_2 ) ”
  &&  “ ((-1) <= (n - 2 )) ”
  &&  “ ((n - 2 ) <= (n - 2 )) ”
  &&  “ (((@Zlength Z) (suf_values)) = ((n - (n - 2 ) ) - 1 )) ”
  &&  “ (PartialSuffixCosts values dec_values_2 suf_values ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= (Znth k inc_values_2 0)) /\ ((Znth k inc_values_2 0) <= 1000100000)) /\ (1 <= (Znth k dec_values_2 0))) /\ ((Znth k dec_values_2 0) <= 1000100000)) /\ (0 <= (Znth k pre_values_2 0))) /\ ((Znth k pre_values_2 0) <= 100010000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (suf_values)))) -> ((0 <= (Znth k suf_values 0)) /\ ((Znth k suf_values 0) <= 100010000000000))) ”
  &&  (Int64Array.full a n values )
  **  (Int64Array.full inc n inc_values_2 )
  **  (Int64Array.full dec n dec_values_2 )
  **  (Int64Array.full pre n pre_values_2 )
  **  (Int64Array.undef_seg suf 0 ((n - 2 ) + 1 ) )
  **  (Int64Array.seg suf ((n - 2 ) + 1 ) n suf_values )
) \/
(
forall (values: (@list Z)) (n: Z) (suf: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (pre_values: (@list Z))  (PreH1 : (((Znth (n - 1 ) dec_values 0) - (Znth (n - 1 ) values 0) ) <= INT64_MAX)) (PreH2 : (((Znth (n - 1 ) dec_values 0) - (Znth (n - 1 ) values 0) ) >= INT64_MIN)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH7 : (((@Zlength Z) (inc_values)) = n)) (PreH8 : (LeftProfilePrefix values inc_values )) (PreH9 : (((@Zlength Z) (dec_values)) = n)) (PreH10 : (RightProfileSuffix values dec_values )) (PreH11 : (((@Zlength Z) (pre_values)) = n)) (PreH12 : (PrefixCosts values inc_values pre_values )) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000)))),
  (((suf + ((n - 1 ) * sizeof(INT64)))) # Int64  |-> ((Znth (n - 1 ) dec_values 0) - (Znth (n - 1 ) values 0) ))
|--
  EX (suf_values: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (((@Zlength Z) (inc_values)) = n) ”
  &&  “ (LeftProfilePrefix values inc_values ) ”
  &&  “ (((@Zlength Z) (dec_values)) = n) ”
  &&  “ (RightProfileSuffix values dec_values ) ”
  &&  “ (((@Zlength Z) (pre_values)) = n) ”
  &&  “ (PrefixCosts values inc_values pre_values ) ”
  &&  “ ((-1) <= (n - 2 )) ”
  &&  “ ((n - 2 ) <= (n - 2 )) ”
  &&  “ (((@Zlength Z) (suf_values)) = ((n - (n - 2 ) ) - 1 )) ”
  &&  “ (PartialSuffixCosts values dec_values suf_values ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (suf_values)))) -> ((0 <= (Znth k suf_values 0)) /\ ((Znth k suf_values 0) <= 100010000000000))) ”
  &&  (Int64Array.seg suf ((n - 2 ) + 1 ) n suf_values )
).

Definition solver_entail_wit_11 :=
(
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (pre_values: (@list Z)) (suf_values: (@list Z)) (i: Z)  (PreH1 : (i >= 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH6 : (((@Zlength Z) (inc_values)) = n)) (PreH7 : (LeftProfilePrefix values inc_values )) (PreH8 : (((@Zlength Z) (dec_values)) = n)) (PreH9 : (RightProfileSuffix values dec_values )) (PreH10 : (((@Zlength Z) (pre_values)) = n)) (PreH11 : (PrefixCosts values inc_values pre_values )) (PreH12 : ((-1) <= i)) (PreH13 : (i <= (n - 2 ))) (PreH14 : (((@Zlength Z) (suf_values)) = ((n - i ) - 1 ))) (PreH15 : (PartialSuffixCosts values dec_values suf_values )) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000)))) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (suf_values)))) -> ((0 <= (Znth k suf_values 0)) /\ ((Znth k suf_values 0) <= 100010000000000)))),
  (Int64Array.undef_seg suf 0 i )
  **  (((suf + (i * sizeof(INT64)))) # Int64  |-> ((Znth ((i + 1 ) - (i + 1 ) ) suf_values 0) + ((Znth i dec_values 0) - (Znth i values 0) ) ))
  **  (Int64Array.full a n values )
  **  (Int64Array.full dec n dec_values )
  **  (Int64Array.seg suf (i + 1 ) n suf_values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.full pre n pre_values )
|--
  EX (inc_values_2: (@list Z))  (dec_values_2: (@list Z))  (pre_values_2: (@list Z))  (suf_values_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (((@Zlength Z) (inc_values_2)) = n) ”
  &&  “ (LeftProfilePrefix values inc_values_2 ) ”
  &&  “ (((@Zlength Z) (dec_values_2)) = n) ”
  &&  “ (RightProfileSuffix values dec_values_2 ) ”
  &&  “ (((@Zlength Z) (pre_values_2)) = n) ”
  &&  “ (PrefixCosts values inc_values_2 pre_values_2 ) ”
  &&  “ ((-1) <= (i - 1 )) ”
  &&  “ ((i - 1 ) <= (n - 2 )) ”
  &&  “ (((@Zlength Z) (suf_values_2)) = ((n - (i - 1 ) ) - 1 )) ”
  &&  “ (PartialSuffixCosts values dec_values_2 suf_values_2 ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= (Znth k inc_values_2 0)) /\ ((Znth k inc_values_2 0) <= 1000100000)) /\ (1 <= (Znth k dec_values_2 0))) /\ ((Znth k dec_values_2 0) <= 1000100000)) /\ (0 <= (Znth k pre_values_2 0))) /\ ((Znth k pre_values_2 0) <= 100010000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (suf_values_2)))) -> ((0 <= (Znth k suf_values_2 0)) /\ ((Znth k suf_values_2 0) <= 100010000000000))) ”
  &&  (Int64Array.full a n values )
  **  (Int64Array.full inc n inc_values_2 )
  **  (Int64Array.full dec n dec_values_2 )
  **  (Int64Array.full pre n pre_values_2 )
  **  (Int64Array.undef_seg suf 0 ((i - 1 ) + 1 ) )
  **  (Int64Array.seg suf ((i - 1 ) + 1 ) n suf_values_2 )
) \/
(
forall (values: (@list Z)) (n: Z) (suf: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (pre_values: (@list Z)) (suf_values: (@list Z)) (i: Z)  (PreH1 : (((Znth ((i + 1 ) - (i + 1 ) ) suf_values 0) + ((Znth i dec_values 0) - (Znth i values 0) ) ) <= INT64_MAX)) (PreH2 : (((Znth ((i + 1 ) - (i + 1 ) ) suf_values 0) + ((Znth i dec_values 0) - (Znth i values 0) ) ) >= INT64_MIN)) (PreH3 : (i >= 0)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH8 : (((@Zlength Z) (inc_values)) = n)) (PreH9 : (LeftProfilePrefix values inc_values )) (PreH10 : (((@Zlength Z) (dec_values)) = n)) (PreH11 : (RightProfileSuffix values dec_values )) (PreH12 : (((@Zlength Z) (pre_values)) = n)) (PreH13 : (PrefixCosts values inc_values pre_values )) (PreH14 : ((-1) <= i)) (PreH15 : (i <= (n - 2 ))) (PreH16 : (((@Zlength Z) (suf_values)) = ((n - i ) - 1 ))) (PreH17 : (PartialSuffixCosts values dec_values suf_values )) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000)))) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (suf_values)))) -> ((0 <= (Znth k suf_values 0)) /\ ((Znth k suf_values 0) <= 100010000000000)))),
  (((suf + (i * sizeof(INT64)))) # Int64  |-> ((Znth ((i + 1 ) - (i + 1 ) ) suf_values 0) + ((Znth i dec_values 0) - (Znth i values 0) ) ))
  **  (Int64Array.seg suf (i + 1 ) n suf_values )
|--
  EX (suf_values_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (((@Zlength Z) (inc_values)) = n) ”
  &&  “ (LeftProfilePrefix values inc_values ) ”
  &&  “ (((@Zlength Z) (dec_values)) = n) ”
  &&  “ (RightProfileSuffix values dec_values ) ”
  &&  “ (((@Zlength Z) (pre_values)) = n) ”
  &&  “ (PrefixCosts values inc_values pre_values ) ”
  &&  “ ((-1) <= (i - 1 )) ”
  &&  “ ((i - 1 ) <= (n - 2 )) ”
  &&  “ (((@Zlength Z) (suf_values_2)) = ((n - (i - 1 ) ) - 1 )) ”
  &&  “ (PartialSuffixCosts values dec_values suf_values_2 ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (suf_values_2)))) -> ((0 <= (Znth k suf_values_2 0)) /\ ((Znth k suf_values_2 0) <= 100010000000000))) ”
  &&  (Int64Array.seg suf ((i - 1 ) + 1 ) n suf_values_2 )
).

Definition solver_entail_wit_12 :=
(
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (pre_values: (@list Z)) (suf_values: (@list Z)) (i: Z)  (PreH1 : (i < 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH6 : (((@Zlength Z) (inc_values)) = n)) (PreH7 : (LeftProfilePrefix values inc_values )) (PreH8 : (((@Zlength Z) (dec_values)) = n)) (PreH9 : (RightProfileSuffix values dec_values )) (PreH10 : (((@Zlength Z) (pre_values)) = n)) (PreH11 : (PrefixCosts values inc_values pre_values )) (PreH12 : ((-1) <= i)) (PreH13 : (i <= (n - 2 ))) (PreH14 : (((@Zlength Z) (suf_values)) = ((n - i ) - 1 ))) (PreH15 : (PartialSuffixCosts values dec_values suf_values )) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000)))) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (suf_values)))) -> ((0 <= (Znth k suf_values 0)) /\ ((Znth k suf_values 0) <= 100010000000000)))),
  (Int64Array.full a n values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.full dec n dec_values )
  **  (Int64Array.full pre n pre_values )
  **  (Int64Array.undef_seg suf 0 (i + 1 ) )
  **  (Int64Array.seg suf (i + 1 ) n suf_values )
|--
  EX (inc_values_2: (@list Z))  (dec_values_2: (@list Z))  (pre_values_2: (@list Z))  (suf_values_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (((@Zlength Z) (inc_values_2)) = n) ”
  &&  “ (LeftProfilePrefix values inc_values_2 ) ”
  &&  “ (((@Zlength Z) (dec_values_2)) = n) ”
  &&  “ (RightProfileSuffix values dec_values_2 ) ”
  &&  “ (((@Zlength Z) (pre_values_2)) = n) ”
  &&  “ (PrefixCosts values inc_values_2 pre_values_2 ) ”
  &&  “ (((@Zlength Z) (suf_values_2)) = n) ”
  &&  “ (SuffixCosts values dec_values_2 suf_values_2 ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((((1 <= (Znth k inc_values_2 0)) /\ ((Znth k inc_values_2 0) <= 1000100000)) /\ (1 <= (Znth k dec_values_2 0))) /\ ((Znth k dec_values_2 0) <= 1000100000)) /\ (0 <= (Znth k pre_values_2 0))) /\ ((Znth k pre_values_2 0) <= 100010000000000)) /\ (0 <= (Znth k suf_values_2 0))) /\ ((Znth k suf_values_2 0) <= 100010000000000))) ”
  &&  (Int64Array.full a n values )
  **  (Int64Array.full inc n inc_values_2 )
  **  (Int64Array.full dec n dec_values_2 )
  **  (Int64Array.full pre n pre_values_2 )
  **  (Int64Array.full suf n suf_values_2 )
) \/
(
forall (values: (@list Z)) (n: Z) (suf: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (pre_values: (@list Z)) (suf_values: (@list Z)) (i: Z)  (PreH1 : (i < 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH6 : (((@Zlength Z) (inc_values)) = n)) (PreH7 : (LeftProfilePrefix values inc_values )) (PreH8 : (((@Zlength Z) (dec_values)) = n)) (PreH9 : (RightProfileSuffix values dec_values )) (PreH10 : (((@Zlength Z) (pre_values)) = n)) (PreH11 : (PrefixCosts values inc_values pre_values )) (PreH12 : ((-1) <= i)) (PreH13 : (i <= (n - 2 ))) (PreH14 : (((@Zlength Z) (suf_values)) = ((n - i ) - 1 ))) (PreH15 : (PartialSuffixCosts values dec_values suf_values )) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000)))) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (suf_values)))) -> ((0 <= (Znth k suf_values 0)) /\ ((Znth k suf_values 0) <= 100010000000000)))),
  (Int64Array.seg suf (i + 1 ) n suf_values )
|--
  EX (suf_values_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (((@Zlength Z) (inc_values)) = n) ”
  &&  “ (LeftProfilePrefix values inc_values ) ”
  &&  “ (((@Zlength Z) (dec_values)) = n) ”
  &&  “ (RightProfileSuffix values dec_values ) ”
  &&  “ (((@Zlength Z) (pre_values)) = n) ”
  &&  “ (PrefixCosts values inc_values pre_values ) ”
  &&  “ (((@Zlength Z) (suf_values_2)) = n) ”
  &&  “ (SuffixCosts values dec_values suf_values_2 ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000)) /\ (0 <= (Znth k suf_values_2 0))) /\ ((Znth k suf_values_2 0) <= 100010000000000))) ”
  &&  (Int64Array.full suf n suf_values_2 )
).

Definition solver_entail_wit_13 :=
(
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (pre_values: (@list Z)) (suf_values: (@list Z))  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH5 : (((@Zlength Z) (inc_values)) = n)) (PreH6 : (LeftProfilePrefix values inc_values )) (PreH7 : (((@Zlength Z) (dec_values)) = n)) (PreH8 : (RightProfileSuffix values dec_values )) (PreH9 : (((@Zlength Z) (pre_values)) = n)) (PreH10 : (PrefixCosts values inc_values pre_values )) (PreH11 : (((@Zlength Z) (suf_values)) = n)) (PreH12 : (SuffixCosts values dec_values suf_values )) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000)) /\ (0 <= (Znth k suf_values 0))) /\ ((Znth k suf_values 0) <= 100010000000000)))),
  (Int64Array.full a n values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.full dec n dec_values )
  **  (Int64Array.full pre n pre_values )
  **  (Int64Array.full suf n suf_values )
|--
  EX (inc_values_2: (@list Z))  (dec_values_2: (@list Z))  (pre_values_2: (@list Z))  (suf_values_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (((@Zlength Z) (inc_values_2)) = n) ”
  &&  “ (LeftProfilePrefix values inc_values_2 ) ”
  &&  “ (((@Zlength Z) (dec_values_2)) = n) ”
  &&  “ (RightProfileSuffix values dec_values_2 ) ”
  &&  “ (((@Zlength Z) (pre_values_2)) = n) ”
  &&  “ (PrefixCosts values inc_values_2 pre_values_2 ) ”
  &&  “ (((@Zlength Z) (suf_values_2)) = n) ”
  &&  “ (SuffixCosts values dec_values_2 suf_values_2 ) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (BestPeakPrefix values inc_values_2 dec_values_2 pre_values_2 suf_values_2 0 (-1) ) ”
  &&  “ ((-1) <= (-1)) ”
  &&  “ ((-1) <= 200020000000000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((((1 <= (Znth k inc_values_2 0)) /\ ((Znth k inc_values_2 0) <= 1000100000)) /\ (1 <= (Znth k dec_values_2 0))) /\ ((Znth k dec_values_2 0) <= 1000100000)) /\ (0 <= (Znth k pre_values_2 0))) /\ ((Znth k pre_values_2 0) <= 100010000000000)) /\ (0 <= (Znth k suf_values_2 0))) /\ ((Znth k suf_values_2 0) <= 100010000000000))) ”
  &&  (Int64Array.full a n values )
  **  (Int64Array.full inc n inc_values_2 )
  **  (Int64Array.full dec n dec_values_2 )
  **  (Int64Array.full pre n pre_values_2 )
  **  (Int64Array.full suf n suf_values_2 )
) \/
(
forall (values: (@list Z)) (n: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (pre_values: (@list Z)) (suf_values: (@list Z))  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH5 : (((@Zlength Z) (inc_values)) = n)) (PreH6 : (LeftProfilePrefix values inc_values )) (PreH7 : (((@Zlength Z) (dec_values)) = n)) (PreH8 : (RightProfileSuffix values dec_values )) (PreH9 : (((@Zlength Z) (pre_values)) = n)) (PreH10 : (PrefixCosts values inc_values pre_values )) (PreH11 : (((@Zlength Z) (suf_values)) = n)) (PreH12 : (SuffixCosts values dec_values suf_values )) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000)) /\ (0 <= (Znth k suf_values 0))) /\ ((Znth k suf_values 0) <= 100010000000000)))),
  TT && emp 
|--
  “ (BestPeakPrefix values inc_values dec_values pre_values suf_values 0 (-1) ) ”
  &&  emp
).

Definition solver_entail_wit_13_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (pre_values: (@list Z)) (suf_values: (@list Z))  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH5 : (((@Zlength Z) (inc_values)) = n)) (PreH6 : (LeftProfilePrefix values inc_values )) (PreH7 : (((@Zlength Z) (dec_values)) = n)) (PreH8 : (RightProfileSuffix values dec_values )) (PreH9 : (((@Zlength Z) (pre_values)) = n)) (PreH10 : (PrefixCosts values inc_values pre_values )) (PreH11 : (((@Zlength Z) (suf_values)) = n)) (PreH12 : (SuffixCosts values dec_values suf_values )) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000)) /\ (0 <= (Znth k suf_values 0))) /\ ((Znth k suf_values 0) <= 100010000000000)))),
  (BestPeakPrefix values inc_values dec_values pre_values suf_values 0 (-1) )
.

Definition solver_entail_wit_14_1 :=
(
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (pre_values: (@list Z)) (suf_values: (@list Z)) (i: Z) (best: Z)  (PreH1 : (best < 0)) (PreH2 : ((Znth i inc_values 0) <= (Znth i dec_values 0))) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH8 : (((@Zlength Z) (inc_values)) = n)) (PreH9 : (LeftProfilePrefix values inc_values )) (PreH10 : (((@Zlength Z) (dec_values)) = n)) (PreH11 : (RightProfileSuffix values dec_values )) (PreH12 : (((@Zlength Z) (pre_values)) = n)) (PreH13 : (PrefixCosts values inc_values pre_values )) (PreH14 : (((@Zlength Z) (suf_values)) = n)) (PreH15 : (SuffixCosts values dec_values suf_values )) (PreH16 : (0 <= i)) (PreH17 : (i <= n)) (PreH18 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best )) (PreH19 : ((-1) <= best)) (PreH20 : (best <= 200020000000000)) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000)) /\ (0 <= (Znth k suf_values 0))) /\ ((Znth k suf_values 0) <= 100010000000000)))),
  (Int64Array.full a n values )
  **  (Int64Array.full dec n dec_values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.full suf n suf_values )
  **  (Int64Array.full pre n pre_values )
|--
  EX (inc_values_2: (@list Z))  (dec_values_2: (@list Z))  (pre_values_2: (@list Z))  (suf_values_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (((@Zlength Z) (inc_values_2)) = n) ”
  &&  “ (LeftProfilePrefix values inc_values_2 ) ”
  &&  “ (((@Zlength Z) (dec_values_2)) = n) ”
  &&  “ (RightProfileSuffix values dec_values_2 ) ”
  &&  “ (((@Zlength Z) (pre_values_2)) = n) ”
  &&  “ (PrefixCosts values inc_values_2 pre_values_2 ) ”
  &&  “ (((@Zlength Z) (suf_values_2)) = n) ”
  &&  “ (SuffixCosts values dec_values_2 suf_values_2 ) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (BestPeakPrefix values inc_values_2 dec_values_2 pre_values_2 suf_values_2 (i + 1 ) (((((Znth i pre_values 0) + (Znth i suf_values 0) ) - ((Znth i inc_values 0) - (Znth i values 0) ) ) - ((Znth i dec_values 0) - (Znth i values 0) ) ) + ((Znth i dec_values 0) - (Znth i values 0) ) ) ) ”
  &&  “ ((-1) <= (((((Znth i pre_values 0) + (Znth i suf_values 0) ) - ((Znth i inc_values 0) - (Znth i values 0) ) ) - ((Znth i dec_values 0) - (Znth i values 0) ) ) + ((Znth i dec_values 0) - (Znth i values 0) ) )) ”
  &&  “ ((((((Znth i pre_values 0) + (Znth i suf_values 0) ) - ((Znth i inc_values 0) - (Znth i values 0) ) ) - ((Znth i dec_values 0) - (Znth i values 0) ) ) + ((Znth i dec_values 0) - (Znth i values 0) ) ) <= 200020000000000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((((1 <= (Znth k inc_values_2 0)) /\ ((Znth k inc_values_2 0) <= 1000100000)) /\ (1 <= (Znth k dec_values_2 0))) /\ ((Znth k dec_values_2 0) <= 1000100000)) /\ (0 <= (Znth k pre_values_2 0))) /\ ((Znth k pre_values_2 0) <= 100010000000000)) /\ (0 <= (Znth k suf_values_2 0))) /\ ((Znth k suf_values_2 0) <= 100010000000000))) ”
  &&  (Int64Array.full a n values )
  **  (Int64Array.full inc n inc_values_2 )
  **  (Int64Array.full dec n dec_values_2 )
  **  (Int64Array.full pre n pre_values_2 )
  **  (Int64Array.full suf n suf_values_2 )
) \/
(
forall (values: (@list Z)) (n: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (pre_values: (@list Z)) (suf_values: (@list Z)) (i: Z) (best: Z)  (PreH1 : (best < 0)) (PreH2 : ((Znth i inc_values 0) <= (Znth i dec_values 0))) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH8 : (((@Zlength Z) (inc_values)) = n)) (PreH9 : (LeftProfilePrefix values inc_values )) (PreH10 : (((@Zlength Z) (dec_values)) = n)) (PreH11 : (RightProfileSuffix values dec_values )) (PreH12 : (((@Zlength Z) (pre_values)) = n)) (PreH13 : (PrefixCosts values inc_values pre_values )) (PreH14 : (((@Zlength Z) (suf_values)) = n)) (PreH15 : (SuffixCosts values dec_values suf_values )) (PreH16 : (0 <= i)) (PreH17 : (i <= n)) (PreH18 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best )) (PreH19 : ((-1) <= best)) (PreH20 : (best <= 200020000000000)) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000)) /\ (0 <= (Znth k suf_values 0))) /\ ((Znth k suf_values 0) <= 100010000000000)))),
  TT && emp 
|--
  “ ((((((Znth i pre_values 0) + (Znth i suf_values 0) ) - ((Znth i inc_values 0) - (Znth i values 0) ) ) - ((Znth i dec_values 0) - (Znth i values 0) ) ) + ((Znth i dec_values 0) - (Znth i values 0) ) ) <= 200020000000000) ”
  &&  “ ((-1) <= (((((Znth i pre_values 0) + (Znth i suf_values 0) ) - ((Znth i inc_values 0) - (Znth i values 0) ) ) - ((Znth i dec_values 0) - (Znth i values 0) ) ) + ((Znth i dec_values 0) - (Znth i values 0) ) )) ”
  &&  “ (BestPeakPrefix values inc_values dec_values pre_values suf_values (i + 1 ) (((((Znth i pre_values 0) + (Znth i suf_values 0) ) - ((Znth i inc_values 0) - (Znth i values 0) ) ) - ((Znth i dec_values 0) - (Znth i values 0) ) ) + ((Znth i dec_values 0) - (Znth i values 0) ) ) ) ”
  &&  emp
).

Definition solver_entail_wit_14_1_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (pre_values: (@list Z)) (suf_values: (@list Z)) (i: Z) (best: Z)  (PreH1 : (best < 0)) (PreH2 : ((Znth i inc_values 0) <= (Znth i dec_values 0))) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH8 : (((@Zlength Z) (inc_values)) = n)) (PreH9 : (LeftProfilePrefix values inc_values )) (PreH10 : (((@Zlength Z) (dec_values)) = n)) (PreH11 : (RightProfileSuffix values dec_values )) (PreH12 : (((@Zlength Z) (pre_values)) = n)) (PreH13 : (PrefixCosts values inc_values pre_values )) (PreH14 : (((@Zlength Z) (suf_values)) = n)) (PreH15 : (SuffixCosts values dec_values suf_values )) (PreH16 : (0 <= i)) (PreH17 : (i <= n)) (PreH18 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best )) (PreH19 : ((-1) <= best)) (PreH20 : (best <= 200020000000000)) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000)) /\ (0 <= (Znth k suf_values 0))) /\ ((Znth k suf_values 0) <= 100010000000000)))),
  ((((((Znth i pre_values 0) + (Znth i suf_values 0) ) - ((Znth i inc_values 0) - (Znth i values 0) ) ) - ((Znth i dec_values 0) - (Znth i values 0) ) ) + ((Znth i dec_values 0) - (Znth i values 0) ) ) <= 200020000000000)
.

Definition solver_entail_wit_14_1_split_goal_2 :=
forall (values: (@list Z)) (n: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (pre_values: (@list Z)) (suf_values: (@list Z)) (i: Z) (best: Z)  (PreH1 : (best < 0)) (PreH2 : ((Znth i inc_values 0) <= (Znth i dec_values 0))) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH8 : (((@Zlength Z) (inc_values)) = n)) (PreH9 : (LeftProfilePrefix values inc_values )) (PreH10 : (((@Zlength Z) (dec_values)) = n)) (PreH11 : (RightProfileSuffix values dec_values )) (PreH12 : (((@Zlength Z) (pre_values)) = n)) (PreH13 : (PrefixCosts values inc_values pre_values )) (PreH14 : (((@Zlength Z) (suf_values)) = n)) (PreH15 : (SuffixCosts values dec_values suf_values )) (PreH16 : (0 <= i)) (PreH17 : (i <= n)) (PreH18 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best )) (PreH19 : ((-1) <= best)) (PreH20 : (best <= 200020000000000)) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000)) /\ (0 <= (Znth k suf_values 0))) /\ ((Znth k suf_values 0) <= 100010000000000)))),
  ((-1) <= (((((Znth i pre_values 0) + (Znth i suf_values 0) ) - ((Znth i inc_values 0) - (Znth i values 0) ) ) - ((Znth i dec_values 0) - (Znth i values 0) ) ) + ((Znth i dec_values 0) - (Znth i values 0) ) ))
.

Definition solver_entail_wit_14_1_split_goal_3 :=
forall (values: (@list Z)) (n: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (pre_values: (@list Z)) (suf_values: (@list Z)) (i: Z) (best: Z)  (PreH1 : (best < 0)) (PreH2 : ((Znth i inc_values 0) <= (Znth i dec_values 0))) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH8 : (((@Zlength Z) (inc_values)) = n)) (PreH9 : (LeftProfilePrefix values inc_values )) (PreH10 : (((@Zlength Z) (dec_values)) = n)) (PreH11 : (RightProfileSuffix values dec_values )) (PreH12 : (((@Zlength Z) (pre_values)) = n)) (PreH13 : (PrefixCosts values inc_values pre_values )) (PreH14 : (((@Zlength Z) (suf_values)) = n)) (PreH15 : (SuffixCosts values dec_values suf_values )) (PreH16 : (0 <= i)) (PreH17 : (i <= n)) (PreH18 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best )) (PreH19 : ((-1) <= best)) (PreH20 : (best <= 200020000000000)) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000)) /\ (0 <= (Znth k suf_values 0))) /\ ((Znth k suf_values 0) <= 100010000000000)))),
  (BestPeakPrefix values inc_values dec_values pre_values suf_values (i + 1 ) (((((Znth i pre_values 0) + (Znth i suf_values 0) ) - ((Znth i inc_values 0) - (Znth i values 0) ) ) - ((Znth i dec_values 0) - (Znth i values 0) ) ) + ((Znth i dec_values 0) - (Znth i values 0) ) ) )
.

Definition solver_entail_wit_14_2 :=
(
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (pre_values: (@list Z)) (suf_values: (@list Z)) (i: Z) (best: Z)  (PreH1 : (best < 0)) (PreH2 : ((Znth i inc_values 0) > (Znth i dec_values 0))) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH8 : (((@Zlength Z) (inc_values)) = n)) (PreH9 : (LeftProfilePrefix values inc_values )) (PreH10 : (((@Zlength Z) (dec_values)) = n)) (PreH11 : (RightProfileSuffix values dec_values )) (PreH12 : (((@Zlength Z) (pre_values)) = n)) (PreH13 : (PrefixCosts values inc_values pre_values )) (PreH14 : (((@Zlength Z) (suf_values)) = n)) (PreH15 : (SuffixCosts values dec_values suf_values )) (PreH16 : (0 <= i)) (PreH17 : (i <= n)) (PreH18 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best )) (PreH19 : ((-1) <= best)) (PreH20 : (best <= 200020000000000)) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000)) /\ (0 <= (Znth k suf_values 0))) /\ ((Znth k suf_values 0) <= 100010000000000)))),
  (Int64Array.full a n values )
  **  (Int64Array.full dec n dec_values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.full suf n suf_values )
  **  (Int64Array.full pre n pre_values )
|--
  EX (inc_values_2: (@list Z))  (dec_values_2: (@list Z))  (pre_values_2: (@list Z))  (suf_values_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (((@Zlength Z) (inc_values_2)) = n) ”
  &&  “ (LeftProfilePrefix values inc_values_2 ) ”
  &&  “ (((@Zlength Z) (dec_values_2)) = n) ”
  &&  “ (RightProfileSuffix values dec_values_2 ) ”
  &&  “ (((@Zlength Z) (pre_values_2)) = n) ”
  &&  “ (PrefixCosts values inc_values_2 pre_values_2 ) ”
  &&  “ (((@Zlength Z) (suf_values_2)) = n) ”
  &&  “ (SuffixCosts values dec_values_2 suf_values_2 ) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (BestPeakPrefix values inc_values_2 dec_values_2 pre_values_2 suf_values_2 (i + 1 ) (((((Znth i pre_values 0) + (Znth i suf_values 0) ) - ((Znth i inc_values 0) - (Znth i values 0) ) ) - ((Znth i dec_values 0) - (Znth i values 0) ) ) + ((Znth i inc_values 0) - (Znth i values 0) ) ) ) ”
  &&  “ ((-1) <= (((((Znth i pre_values 0) + (Znth i suf_values 0) ) - ((Znth i inc_values 0) - (Znth i values 0) ) ) - ((Znth i dec_values 0) - (Znth i values 0) ) ) + ((Znth i inc_values 0) - (Znth i values 0) ) )) ”
  &&  “ ((((((Znth i pre_values 0) + (Znth i suf_values 0) ) - ((Znth i inc_values 0) - (Znth i values 0) ) ) - ((Znth i dec_values 0) - (Znth i values 0) ) ) + ((Znth i inc_values 0) - (Znth i values 0) ) ) <= 200020000000000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((((1 <= (Znth k inc_values_2 0)) /\ ((Znth k inc_values_2 0) <= 1000100000)) /\ (1 <= (Znth k dec_values_2 0))) /\ ((Znth k dec_values_2 0) <= 1000100000)) /\ (0 <= (Znth k pre_values_2 0))) /\ ((Znth k pre_values_2 0) <= 100010000000000)) /\ (0 <= (Znth k suf_values_2 0))) /\ ((Znth k suf_values_2 0) <= 100010000000000))) ”
  &&  (Int64Array.full a n values )
  **  (Int64Array.full inc n inc_values_2 )
  **  (Int64Array.full dec n dec_values_2 )
  **  (Int64Array.full pre n pre_values_2 )
  **  (Int64Array.full suf n suf_values_2 )
) \/
(
forall (values: (@list Z)) (n: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (pre_values: (@list Z)) (suf_values: (@list Z)) (i: Z) (best: Z)  (PreH1 : (best < 0)) (PreH2 : ((Znth i inc_values 0) > (Znth i dec_values 0))) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH8 : (((@Zlength Z) (inc_values)) = n)) (PreH9 : (LeftProfilePrefix values inc_values )) (PreH10 : (((@Zlength Z) (dec_values)) = n)) (PreH11 : (RightProfileSuffix values dec_values )) (PreH12 : (((@Zlength Z) (pre_values)) = n)) (PreH13 : (PrefixCosts values inc_values pre_values )) (PreH14 : (((@Zlength Z) (suf_values)) = n)) (PreH15 : (SuffixCosts values dec_values suf_values )) (PreH16 : (0 <= i)) (PreH17 : (i <= n)) (PreH18 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best )) (PreH19 : ((-1) <= best)) (PreH20 : (best <= 200020000000000)) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000)) /\ (0 <= (Znth k suf_values 0))) /\ ((Znth k suf_values 0) <= 100010000000000)))),
  TT && emp 
|--
  “ ((((((Znth i pre_values 0) + (Znth i suf_values 0) ) - ((Znth i inc_values 0) - (Znth i values 0) ) ) - ((Znth i dec_values 0) - (Znth i values 0) ) ) + ((Znth i inc_values 0) - (Znth i values 0) ) ) <= 200020000000000) ”
  &&  “ ((-1) <= (((((Znth i pre_values 0) + (Znth i suf_values 0) ) - ((Znth i inc_values 0) - (Znth i values 0) ) ) - ((Znth i dec_values 0) - (Znth i values 0) ) ) + ((Znth i inc_values 0) - (Znth i values 0) ) )) ”
  &&  “ (BestPeakPrefix values inc_values dec_values pre_values suf_values (i + 1 ) (((((Znth i pre_values 0) + (Znth i suf_values 0) ) - ((Znth i inc_values 0) - (Znth i values 0) ) ) - ((Znth i dec_values 0) - (Znth i values 0) ) ) + ((Znth i inc_values 0) - (Znth i values 0) ) ) ) ”
  &&  emp
).

Definition solver_entail_wit_14_2_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (pre_values: (@list Z)) (suf_values: (@list Z)) (i: Z) (best: Z)  (PreH1 : (best < 0)) (PreH2 : ((Znth i inc_values 0) > (Znth i dec_values 0))) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH8 : (((@Zlength Z) (inc_values)) = n)) (PreH9 : (LeftProfilePrefix values inc_values )) (PreH10 : (((@Zlength Z) (dec_values)) = n)) (PreH11 : (RightProfileSuffix values dec_values )) (PreH12 : (((@Zlength Z) (pre_values)) = n)) (PreH13 : (PrefixCosts values inc_values pre_values )) (PreH14 : (((@Zlength Z) (suf_values)) = n)) (PreH15 : (SuffixCosts values dec_values suf_values )) (PreH16 : (0 <= i)) (PreH17 : (i <= n)) (PreH18 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best )) (PreH19 : ((-1) <= best)) (PreH20 : (best <= 200020000000000)) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000)) /\ (0 <= (Znth k suf_values 0))) /\ ((Znth k suf_values 0) <= 100010000000000)))),
  ((((((Znth i pre_values 0) + (Znth i suf_values 0) ) - ((Znth i inc_values 0) - (Znth i values 0) ) ) - ((Znth i dec_values 0) - (Znth i values 0) ) ) + ((Znth i inc_values 0) - (Znth i values 0) ) ) <= 200020000000000)
.

Definition solver_entail_wit_14_2_split_goal_2 :=
forall (values: (@list Z)) (n: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (pre_values: (@list Z)) (suf_values: (@list Z)) (i: Z) (best: Z)  (PreH1 : (best < 0)) (PreH2 : ((Znth i inc_values 0) > (Znth i dec_values 0))) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH8 : (((@Zlength Z) (inc_values)) = n)) (PreH9 : (LeftProfilePrefix values inc_values )) (PreH10 : (((@Zlength Z) (dec_values)) = n)) (PreH11 : (RightProfileSuffix values dec_values )) (PreH12 : (((@Zlength Z) (pre_values)) = n)) (PreH13 : (PrefixCosts values inc_values pre_values )) (PreH14 : (((@Zlength Z) (suf_values)) = n)) (PreH15 : (SuffixCosts values dec_values suf_values )) (PreH16 : (0 <= i)) (PreH17 : (i <= n)) (PreH18 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best )) (PreH19 : ((-1) <= best)) (PreH20 : (best <= 200020000000000)) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000)) /\ (0 <= (Znth k suf_values 0))) /\ ((Znth k suf_values 0) <= 100010000000000)))),
  ((-1) <= (((((Znth i pre_values 0) + (Znth i suf_values 0) ) - ((Znth i inc_values 0) - (Znth i values 0) ) ) - ((Znth i dec_values 0) - (Znth i values 0) ) ) + ((Znth i inc_values 0) - (Znth i values 0) ) ))
.

Definition solver_entail_wit_14_2_split_goal_3 :=
forall (values: (@list Z)) (n: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (pre_values: (@list Z)) (suf_values: (@list Z)) (i: Z) (best: Z)  (PreH1 : (best < 0)) (PreH2 : ((Znth i inc_values 0) > (Znth i dec_values 0))) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH8 : (((@Zlength Z) (inc_values)) = n)) (PreH9 : (LeftProfilePrefix values inc_values )) (PreH10 : (((@Zlength Z) (dec_values)) = n)) (PreH11 : (RightProfileSuffix values dec_values )) (PreH12 : (((@Zlength Z) (pre_values)) = n)) (PreH13 : (PrefixCosts values inc_values pre_values )) (PreH14 : (((@Zlength Z) (suf_values)) = n)) (PreH15 : (SuffixCosts values dec_values suf_values )) (PreH16 : (0 <= i)) (PreH17 : (i <= n)) (PreH18 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best )) (PreH19 : ((-1) <= best)) (PreH20 : (best <= 200020000000000)) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000)) /\ (0 <= (Znth k suf_values 0))) /\ ((Znth k suf_values 0) <= 100010000000000)))),
  (BestPeakPrefix values inc_values dec_values pre_values suf_values (i + 1 ) (((((Znth i pre_values 0) + (Znth i suf_values 0) ) - ((Znth i inc_values 0) - (Znth i values 0) ) ) - ((Znth i dec_values 0) - (Znth i values 0) ) ) + ((Znth i inc_values 0) - (Znth i values 0) ) ) )
.

Definition solver_entail_wit_14_3 :=
(
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (pre_values: (@list Z)) (suf_values: (@list Z)) (i: Z) (best: Z)  (PreH1 : ((((((Znth i pre_values 0) + (Znth i suf_values 0) ) - ((Znth i inc_values 0) - (Znth i values 0) ) ) - ((Znth i dec_values 0) - (Znth i values 0) ) ) + ((Znth i inc_values 0) - (Znth i values 0) ) ) < best)) (PreH2 : (best >= 0)) (PreH3 : ((Znth i inc_values 0) > (Znth i dec_values 0))) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (n = ((@Zlength Z) (values)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH9 : (((@Zlength Z) (inc_values)) = n)) (PreH10 : (LeftProfilePrefix values inc_values )) (PreH11 : (((@Zlength Z) (dec_values)) = n)) (PreH12 : (RightProfileSuffix values dec_values )) (PreH13 : (((@Zlength Z) (pre_values)) = n)) (PreH14 : (PrefixCosts values inc_values pre_values )) (PreH15 : (((@Zlength Z) (suf_values)) = n)) (PreH16 : (SuffixCosts values dec_values suf_values )) (PreH17 : (0 <= i)) (PreH18 : (i <= n)) (PreH19 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best )) (PreH20 : ((-1) <= best)) (PreH21 : (best <= 200020000000000)) (PreH22 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000)) /\ (0 <= (Znth k suf_values 0))) /\ ((Znth k suf_values 0) <= 100010000000000)))),
  (Int64Array.full a n values )
  **  (Int64Array.full dec n dec_values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.full suf n suf_values )
  **  (Int64Array.full pre n pre_values )
|--
  EX (inc_values_2: (@list Z))  (dec_values_2: (@list Z))  (pre_values_2: (@list Z))  (suf_values_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (((@Zlength Z) (inc_values_2)) = n) ”
  &&  “ (LeftProfilePrefix values inc_values_2 ) ”
  &&  “ (((@Zlength Z) (dec_values_2)) = n) ”
  &&  “ (RightProfileSuffix values dec_values_2 ) ”
  &&  “ (((@Zlength Z) (pre_values_2)) = n) ”
  &&  “ (PrefixCosts values inc_values_2 pre_values_2 ) ”
  &&  “ (((@Zlength Z) (suf_values_2)) = n) ”
  &&  “ (SuffixCosts values dec_values_2 suf_values_2 ) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (BestPeakPrefix values inc_values_2 dec_values_2 pre_values_2 suf_values_2 (i + 1 ) (((((Znth i pre_values 0) + (Znth i suf_values 0) ) - ((Znth i inc_values 0) - (Znth i values 0) ) ) - ((Znth i dec_values 0) - (Znth i values 0) ) ) + ((Znth i inc_values 0) - (Znth i values 0) ) ) ) ”
  &&  “ ((-1) <= (((((Znth i pre_values 0) + (Znth i suf_values 0) ) - ((Znth i inc_values 0) - (Znth i values 0) ) ) - ((Znth i dec_values 0) - (Znth i values 0) ) ) + ((Znth i inc_values 0) - (Znth i values 0) ) )) ”
  &&  “ ((((((Znth i pre_values 0) + (Znth i suf_values 0) ) - ((Znth i inc_values 0) - (Znth i values 0) ) ) - ((Znth i dec_values 0) - (Znth i values 0) ) ) + ((Znth i inc_values 0) - (Znth i values 0) ) ) <= 200020000000000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((((1 <= (Znth k inc_values_2 0)) /\ ((Znth k inc_values_2 0) <= 1000100000)) /\ (1 <= (Znth k dec_values_2 0))) /\ ((Znth k dec_values_2 0) <= 1000100000)) /\ (0 <= (Znth k pre_values_2 0))) /\ ((Znth k pre_values_2 0) <= 100010000000000)) /\ (0 <= (Znth k suf_values_2 0))) /\ ((Znth k suf_values_2 0) <= 100010000000000))) ”
  &&  (Int64Array.full a n values )
  **  (Int64Array.full inc n inc_values_2 )
  **  (Int64Array.full dec n dec_values_2 )
  **  (Int64Array.full pre n pre_values_2 )
  **  (Int64Array.full suf n suf_values_2 )
) \/
(
forall (values: (@list Z)) (n: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (pre_values: (@list Z)) (suf_values: (@list Z)) (i: Z) (best: Z)  (PreH1 : ((((((Znth i pre_values 0) + (Znth i suf_values 0) ) - ((Znth i inc_values 0) - (Znth i values 0) ) ) - ((Znth i dec_values 0) - (Znth i values 0) ) ) + ((Znth i inc_values 0) - (Znth i values 0) ) ) < best)) (PreH2 : (best >= 0)) (PreH3 : ((Znth i inc_values 0) > (Znth i dec_values 0))) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (n = ((@Zlength Z) (values)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH9 : (((@Zlength Z) (inc_values)) = n)) (PreH10 : (LeftProfilePrefix values inc_values )) (PreH11 : (((@Zlength Z) (dec_values)) = n)) (PreH12 : (RightProfileSuffix values dec_values )) (PreH13 : (((@Zlength Z) (pre_values)) = n)) (PreH14 : (PrefixCosts values inc_values pre_values )) (PreH15 : (((@Zlength Z) (suf_values)) = n)) (PreH16 : (SuffixCosts values dec_values suf_values )) (PreH17 : (0 <= i)) (PreH18 : (i <= n)) (PreH19 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best )) (PreH20 : ((-1) <= best)) (PreH21 : (best <= 200020000000000)) (PreH22 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000)) /\ (0 <= (Znth k suf_values 0))) /\ ((Znth k suf_values 0) <= 100010000000000)))),
  TT && emp 
|--
  “ ((-1) <= (((((Znth i pre_values 0) + (Znth i suf_values 0) ) - ((Znth i inc_values 0) - (Znth i values 0) ) ) - ((Znth i dec_values 0) - (Znth i values 0) ) ) + ((Znth i inc_values 0) - (Znth i values 0) ) )) ”
  &&  “ (BestPeakPrefix values inc_values dec_values pre_values suf_values (i + 1 ) (((((Znth i pre_values 0) + (Znth i suf_values 0) ) - ((Znth i inc_values 0) - (Znth i values 0) ) ) - ((Znth i dec_values 0) - (Znth i values 0) ) ) + ((Znth i inc_values 0) - (Znth i values 0) ) ) ) ”
  &&  emp
).

Definition solver_entail_wit_14_3_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (pre_values: (@list Z)) (suf_values: (@list Z)) (i: Z) (best: Z)  (PreH1 : ((((((Znth i pre_values 0) + (Znth i suf_values 0) ) - ((Znth i inc_values 0) - (Znth i values 0) ) ) - ((Znth i dec_values 0) - (Znth i values 0) ) ) + ((Znth i inc_values 0) - (Znth i values 0) ) ) < best)) (PreH2 : (best >= 0)) (PreH3 : ((Znth i inc_values 0) > (Znth i dec_values 0))) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (n = ((@Zlength Z) (values)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH9 : (((@Zlength Z) (inc_values)) = n)) (PreH10 : (LeftProfilePrefix values inc_values )) (PreH11 : (((@Zlength Z) (dec_values)) = n)) (PreH12 : (RightProfileSuffix values dec_values )) (PreH13 : (((@Zlength Z) (pre_values)) = n)) (PreH14 : (PrefixCosts values inc_values pre_values )) (PreH15 : (((@Zlength Z) (suf_values)) = n)) (PreH16 : (SuffixCosts values dec_values suf_values )) (PreH17 : (0 <= i)) (PreH18 : (i <= n)) (PreH19 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best )) (PreH20 : ((-1) <= best)) (PreH21 : (best <= 200020000000000)) (PreH22 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000)) /\ (0 <= (Znth k suf_values 0))) /\ ((Znth k suf_values 0) <= 100010000000000)))),
  ((-1) <= (((((Znth i pre_values 0) + (Znth i suf_values 0) ) - ((Znth i inc_values 0) - (Znth i values 0) ) ) - ((Znth i dec_values 0) - (Znth i values 0) ) ) + ((Znth i inc_values 0) - (Znth i values 0) ) ))
.

Definition solver_entail_wit_14_3_split_goal_2 :=
forall (values: (@list Z)) (n: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (pre_values: (@list Z)) (suf_values: (@list Z)) (i: Z) (best: Z)  (PreH1 : ((((((Znth i pre_values 0) + (Znth i suf_values 0) ) - ((Znth i inc_values 0) - (Znth i values 0) ) ) - ((Znth i dec_values 0) - (Znth i values 0) ) ) + ((Znth i inc_values 0) - (Znth i values 0) ) ) < best)) (PreH2 : (best >= 0)) (PreH3 : ((Znth i inc_values 0) > (Znth i dec_values 0))) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (n = ((@Zlength Z) (values)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH9 : (((@Zlength Z) (inc_values)) = n)) (PreH10 : (LeftProfilePrefix values inc_values )) (PreH11 : (((@Zlength Z) (dec_values)) = n)) (PreH12 : (RightProfileSuffix values dec_values )) (PreH13 : (((@Zlength Z) (pre_values)) = n)) (PreH14 : (PrefixCosts values inc_values pre_values )) (PreH15 : (((@Zlength Z) (suf_values)) = n)) (PreH16 : (SuffixCosts values dec_values suf_values )) (PreH17 : (0 <= i)) (PreH18 : (i <= n)) (PreH19 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best )) (PreH20 : ((-1) <= best)) (PreH21 : (best <= 200020000000000)) (PreH22 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000)) /\ (0 <= (Znth k suf_values 0))) /\ ((Znth k suf_values 0) <= 100010000000000)))),
  (BestPeakPrefix values inc_values dec_values pre_values suf_values (i + 1 ) (((((Znth i pre_values 0) + (Znth i suf_values 0) ) - ((Znth i inc_values 0) - (Znth i values 0) ) ) - ((Znth i dec_values 0) - (Znth i values 0) ) ) + ((Znth i inc_values 0) - (Znth i values 0) ) ) )
.

Definition solver_entail_wit_14_4 :=
(
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (pre_values: (@list Z)) (suf_values: (@list Z)) (i: Z) (best: Z)  (PreH1 : ((((((Znth i pre_values 0) + (Znth i suf_values 0) ) - ((Znth i inc_values 0) - (Znth i values 0) ) ) - ((Znth i dec_values 0) - (Znth i values 0) ) ) + ((Znth i dec_values 0) - (Znth i values 0) ) ) < best)) (PreH2 : (best >= 0)) (PreH3 : ((Znth i inc_values 0) <= (Znth i dec_values 0))) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (n = ((@Zlength Z) (values)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH9 : (((@Zlength Z) (inc_values)) = n)) (PreH10 : (LeftProfilePrefix values inc_values )) (PreH11 : (((@Zlength Z) (dec_values)) = n)) (PreH12 : (RightProfileSuffix values dec_values )) (PreH13 : (((@Zlength Z) (pre_values)) = n)) (PreH14 : (PrefixCosts values inc_values pre_values )) (PreH15 : (((@Zlength Z) (suf_values)) = n)) (PreH16 : (SuffixCosts values dec_values suf_values )) (PreH17 : (0 <= i)) (PreH18 : (i <= n)) (PreH19 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best )) (PreH20 : ((-1) <= best)) (PreH21 : (best <= 200020000000000)) (PreH22 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000)) /\ (0 <= (Znth k suf_values 0))) /\ ((Znth k suf_values 0) <= 100010000000000)))),
  (Int64Array.full a n values )
  **  (Int64Array.full dec n dec_values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.full suf n suf_values )
  **  (Int64Array.full pre n pre_values )
|--
  EX (inc_values_2: (@list Z))  (dec_values_2: (@list Z))  (pre_values_2: (@list Z))  (suf_values_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (((@Zlength Z) (inc_values_2)) = n) ”
  &&  “ (LeftProfilePrefix values inc_values_2 ) ”
  &&  “ (((@Zlength Z) (dec_values_2)) = n) ”
  &&  “ (RightProfileSuffix values dec_values_2 ) ”
  &&  “ (((@Zlength Z) (pre_values_2)) = n) ”
  &&  “ (PrefixCosts values inc_values_2 pre_values_2 ) ”
  &&  “ (((@Zlength Z) (suf_values_2)) = n) ”
  &&  “ (SuffixCosts values dec_values_2 suf_values_2 ) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (BestPeakPrefix values inc_values_2 dec_values_2 pre_values_2 suf_values_2 (i + 1 ) (((((Znth i pre_values 0) + (Znth i suf_values 0) ) - ((Znth i inc_values 0) - (Znth i values 0) ) ) - ((Znth i dec_values 0) - (Znth i values 0) ) ) + ((Znth i dec_values 0) - (Znth i values 0) ) ) ) ”
  &&  “ ((-1) <= (((((Znth i pre_values 0) + (Znth i suf_values 0) ) - ((Znth i inc_values 0) - (Znth i values 0) ) ) - ((Znth i dec_values 0) - (Znth i values 0) ) ) + ((Znth i dec_values 0) - (Znth i values 0) ) )) ”
  &&  “ ((((((Znth i pre_values 0) + (Znth i suf_values 0) ) - ((Znth i inc_values 0) - (Znth i values 0) ) ) - ((Znth i dec_values 0) - (Znth i values 0) ) ) + ((Znth i dec_values 0) - (Znth i values 0) ) ) <= 200020000000000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((((1 <= (Znth k inc_values_2 0)) /\ ((Znth k inc_values_2 0) <= 1000100000)) /\ (1 <= (Znth k dec_values_2 0))) /\ ((Znth k dec_values_2 0) <= 1000100000)) /\ (0 <= (Znth k pre_values_2 0))) /\ ((Znth k pre_values_2 0) <= 100010000000000)) /\ (0 <= (Znth k suf_values_2 0))) /\ ((Znth k suf_values_2 0) <= 100010000000000))) ”
  &&  (Int64Array.full a n values )
  **  (Int64Array.full inc n inc_values_2 )
  **  (Int64Array.full dec n dec_values_2 )
  **  (Int64Array.full pre n pre_values_2 )
  **  (Int64Array.full suf n suf_values_2 )
) \/
(
forall (values: (@list Z)) (n: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (pre_values: (@list Z)) (suf_values: (@list Z)) (i: Z) (best: Z)  (PreH1 : ((((((Znth i pre_values 0) + (Znth i suf_values 0) ) - ((Znth i inc_values 0) - (Znth i values 0) ) ) - ((Znth i dec_values 0) - (Znth i values 0) ) ) + ((Znth i dec_values 0) - (Znth i values 0) ) ) < best)) (PreH2 : (best >= 0)) (PreH3 : ((Znth i inc_values 0) <= (Znth i dec_values 0))) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (n = ((@Zlength Z) (values)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH9 : (((@Zlength Z) (inc_values)) = n)) (PreH10 : (LeftProfilePrefix values inc_values )) (PreH11 : (((@Zlength Z) (dec_values)) = n)) (PreH12 : (RightProfileSuffix values dec_values )) (PreH13 : (((@Zlength Z) (pre_values)) = n)) (PreH14 : (PrefixCosts values inc_values pre_values )) (PreH15 : (((@Zlength Z) (suf_values)) = n)) (PreH16 : (SuffixCosts values dec_values suf_values )) (PreH17 : (0 <= i)) (PreH18 : (i <= n)) (PreH19 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best )) (PreH20 : ((-1) <= best)) (PreH21 : (best <= 200020000000000)) (PreH22 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000)) /\ (0 <= (Znth k suf_values 0))) /\ ((Znth k suf_values 0) <= 100010000000000)))),
  TT && emp 
|--
  “ ((-1) <= (((((Znth i pre_values 0) + (Znth i suf_values 0) ) - ((Znth i inc_values 0) - (Znth i values 0) ) ) - ((Znth i dec_values 0) - (Znth i values 0) ) ) + ((Znth i dec_values 0) - (Znth i values 0) ) )) ”
  &&  “ (BestPeakPrefix values inc_values dec_values pre_values suf_values (i + 1 ) (((((Znth i pre_values 0) + (Znth i suf_values 0) ) - ((Znth i inc_values 0) - (Znth i values 0) ) ) - ((Znth i dec_values 0) - (Znth i values 0) ) ) + ((Znth i dec_values 0) - (Znth i values 0) ) ) ) ”
  &&  emp
).

Definition solver_entail_wit_14_4_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (pre_values: (@list Z)) (suf_values: (@list Z)) (i: Z) (best: Z)  (PreH1 : ((((((Znth i pre_values 0) + (Znth i suf_values 0) ) - ((Znth i inc_values 0) - (Znth i values 0) ) ) - ((Znth i dec_values 0) - (Znth i values 0) ) ) + ((Znth i dec_values 0) - (Znth i values 0) ) ) < best)) (PreH2 : (best >= 0)) (PreH3 : ((Znth i inc_values 0) <= (Znth i dec_values 0))) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (n = ((@Zlength Z) (values)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH9 : (((@Zlength Z) (inc_values)) = n)) (PreH10 : (LeftProfilePrefix values inc_values )) (PreH11 : (((@Zlength Z) (dec_values)) = n)) (PreH12 : (RightProfileSuffix values dec_values )) (PreH13 : (((@Zlength Z) (pre_values)) = n)) (PreH14 : (PrefixCosts values inc_values pre_values )) (PreH15 : (((@Zlength Z) (suf_values)) = n)) (PreH16 : (SuffixCosts values dec_values suf_values )) (PreH17 : (0 <= i)) (PreH18 : (i <= n)) (PreH19 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best )) (PreH20 : ((-1) <= best)) (PreH21 : (best <= 200020000000000)) (PreH22 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000)) /\ (0 <= (Znth k suf_values 0))) /\ ((Znth k suf_values 0) <= 100010000000000)))),
  ((-1) <= (((((Znth i pre_values 0) + (Znth i suf_values 0) ) - ((Znth i inc_values 0) - (Znth i values 0) ) ) - ((Znth i dec_values 0) - (Znth i values 0) ) ) + ((Znth i dec_values 0) - (Znth i values 0) ) ))
.

Definition solver_entail_wit_14_4_split_goal_2 :=
forall (values: (@list Z)) (n: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (pre_values: (@list Z)) (suf_values: (@list Z)) (i: Z) (best: Z)  (PreH1 : ((((((Znth i pre_values 0) + (Znth i suf_values 0) ) - ((Znth i inc_values 0) - (Znth i values 0) ) ) - ((Znth i dec_values 0) - (Znth i values 0) ) ) + ((Znth i dec_values 0) - (Znth i values 0) ) ) < best)) (PreH2 : (best >= 0)) (PreH3 : ((Znth i inc_values 0) <= (Znth i dec_values 0))) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (n = ((@Zlength Z) (values)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH9 : (((@Zlength Z) (inc_values)) = n)) (PreH10 : (LeftProfilePrefix values inc_values )) (PreH11 : (((@Zlength Z) (dec_values)) = n)) (PreH12 : (RightProfileSuffix values dec_values )) (PreH13 : (((@Zlength Z) (pre_values)) = n)) (PreH14 : (PrefixCosts values inc_values pre_values )) (PreH15 : (((@Zlength Z) (suf_values)) = n)) (PreH16 : (SuffixCosts values dec_values suf_values )) (PreH17 : (0 <= i)) (PreH18 : (i <= n)) (PreH19 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best )) (PreH20 : ((-1) <= best)) (PreH21 : (best <= 200020000000000)) (PreH22 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000)) /\ (0 <= (Znth k suf_values 0))) /\ ((Znth k suf_values 0) <= 100010000000000)))),
  (BestPeakPrefix values inc_values dec_values pre_values suf_values (i + 1 ) (((((Znth i pre_values 0) + (Znth i suf_values 0) ) - ((Znth i inc_values 0) - (Znth i values 0) ) ) - ((Znth i dec_values 0) - (Znth i values 0) ) ) + ((Znth i dec_values 0) - (Znth i values 0) ) ) )
.

Definition solver_entail_wit_14_5 :=
(
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (pre_values: (@list Z)) (suf_values: (@list Z)) (i: Z) (best: Z)  (PreH1 : ((((((Znth i pre_values 0) + (Znth i suf_values 0) ) - ((Znth i inc_values 0) - (Znth i values 0) ) ) - ((Znth i dec_values 0) - (Znth i values 0) ) ) + ((Znth i inc_values 0) - (Znth i values 0) ) ) >= best)) (PreH2 : (best >= 0)) (PreH3 : ((Znth i inc_values 0) > (Znth i dec_values 0))) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (n = ((@Zlength Z) (values)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH9 : (((@Zlength Z) (inc_values)) = n)) (PreH10 : (LeftProfilePrefix values inc_values )) (PreH11 : (((@Zlength Z) (dec_values)) = n)) (PreH12 : (RightProfileSuffix values dec_values )) (PreH13 : (((@Zlength Z) (pre_values)) = n)) (PreH14 : (PrefixCosts values inc_values pre_values )) (PreH15 : (((@Zlength Z) (suf_values)) = n)) (PreH16 : (SuffixCosts values dec_values suf_values )) (PreH17 : (0 <= i)) (PreH18 : (i <= n)) (PreH19 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best )) (PreH20 : ((-1) <= best)) (PreH21 : (best <= 200020000000000)) (PreH22 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000)) /\ (0 <= (Znth k suf_values 0))) /\ ((Znth k suf_values 0) <= 100010000000000)))),
  (Int64Array.full a n values )
  **  (Int64Array.full dec n dec_values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.full suf n suf_values )
  **  (Int64Array.full pre n pre_values )
|--
  EX (inc_values_2: (@list Z))  (dec_values_2: (@list Z))  (pre_values_2: (@list Z))  (suf_values_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (((@Zlength Z) (inc_values_2)) = n) ”
  &&  “ (LeftProfilePrefix values inc_values_2 ) ”
  &&  “ (((@Zlength Z) (dec_values_2)) = n) ”
  &&  “ (RightProfileSuffix values dec_values_2 ) ”
  &&  “ (((@Zlength Z) (pre_values_2)) = n) ”
  &&  “ (PrefixCosts values inc_values_2 pre_values_2 ) ”
  &&  “ (((@Zlength Z) (suf_values_2)) = n) ”
  &&  “ (SuffixCosts values dec_values_2 suf_values_2 ) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (BestPeakPrefix values inc_values_2 dec_values_2 pre_values_2 suf_values_2 (i + 1 ) best ) ”
  &&  “ ((-1) <= best) ”
  &&  “ (best <= 200020000000000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((((1 <= (Znth k inc_values_2 0)) /\ ((Znth k inc_values_2 0) <= 1000100000)) /\ (1 <= (Znth k dec_values_2 0))) /\ ((Znth k dec_values_2 0) <= 1000100000)) /\ (0 <= (Znth k pre_values_2 0))) /\ ((Znth k pre_values_2 0) <= 100010000000000)) /\ (0 <= (Znth k suf_values_2 0))) /\ ((Znth k suf_values_2 0) <= 100010000000000))) ”
  &&  (Int64Array.full a n values )
  **  (Int64Array.full inc n inc_values_2 )
  **  (Int64Array.full dec n dec_values_2 )
  **  (Int64Array.full pre n pre_values_2 )
  **  (Int64Array.full suf n suf_values_2 )
) \/
(
forall (values: (@list Z)) (n: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (pre_values: (@list Z)) (suf_values: (@list Z)) (i: Z) (best: Z)  (PreH1 : ((((((Znth i pre_values 0) + (Znth i suf_values 0) ) - ((Znth i inc_values 0) - (Znth i values 0) ) ) - ((Znth i dec_values 0) - (Znth i values 0) ) ) + ((Znth i inc_values 0) - (Znth i values 0) ) ) >= best)) (PreH2 : (best >= 0)) (PreH3 : ((Znth i inc_values 0) > (Znth i dec_values 0))) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (n = ((@Zlength Z) (values)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH9 : (((@Zlength Z) (inc_values)) = n)) (PreH10 : (LeftProfilePrefix values inc_values )) (PreH11 : (((@Zlength Z) (dec_values)) = n)) (PreH12 : (RightProfileSuffix values dec_values )) (PreH13 : (((@Zlength Z) (pre_values)) = n)) (PreH14 : (PrefixCosts values inc_values pre_values )) (PreH15 : (((@Zlength Z) (suf_values)) = n)) (PreH16 : (SuffixCosts values dec_values suf_values )) (PreH17 : (0 <= i)) (PreH18 : (i <= n)) (PreH19 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best )) (PreH20 : ((-1) <= best)) (PreH21 : (best <= 200020000000000)) (PreH22 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000)) /\ (0 <= (Znth k suf_values 0))) /\ ((Znth k suf_values 0) <= 100010000000000)))),
  TT && emp 
|--
  “ (BestPeakPrefix values inc_values dec_values pre_values suf_values (i + 1 ) best ) ”
  &&  emp
).

Definition solver_entail_wit_14_5_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (pre_values: (@list Z)) (suf_values: (@list Z)) (i: Z) (best: Z)  (PreH1 : ((((((Znth i pre_values 0) + (Znth i suf_values 0) ) - ((Znth i inc_values 0) - (Znth i values 0) ) ) - ((Znth i dec_values 0) - (Znth i values 0) ) ) + ((Znth i inc_values 0) - (Znth i values 0) ) ) >= best)) (PreH2 : (best >= 0)) (PreH3 : ((Znth i inc_values 0) > (Znth i dec_values 0))) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (n = ((@Zlength Z) (values)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH9 : (((@Zlength Z) (inc_values)) = n)) (PreH10 : (LeftProfilePrefix values inc_values )) (PreH11 : (((@Zlength Z) (dec_values)) = n)) (PreH12 : (RightProfileSuffix values dec_values )) (PreH13 : (((@Zlength Z) (pre_values)) = n)) (PreH14 : (PrefixCosts values inc_values pre_values )) (PreH15 : (((@Zlength Z) (suf_values)) = n)) (PreH16 : (SuffixCosts values dec_values suf_values )) (PreH17 : (0 <= i)) (PreH18 : (i <= n)) (PreH19 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best )) (PreH20 : ((-1) <= best)) (PreH21 : (best <= 200020000000000)) (PreH22 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000)) /\ (0 <= (Znth k suf_values 0))) /\ ((Znth k suf_values 0) <= 100010000000000)))),
  (BestPeakPrefix values inc_values dec_values pre_values suf_values (i + 1 ) best )
.

Definition solver_entail_wit_14_6 :=
(
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (pre_values: (@list Z)) (suf_values: (@list Z)) (i: Z) (best: Z)  (PreH1 : ((((((Znth i pre_values 0) + (Znth i suf_values 0) ) - ((Znth i inc_values 0) - (Znth i values 0) ) ) - ((Znth i dec_values 0) - (Znth i values 0) ) ) + ((Znth i dec_values 0) - (Znth i values 0) ) ) >= best)) (PreH2 : (best >= 0)) (PreH3 : ((Znth i inc_values 0) <= (Znth i dec_values 0))) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (n = ((@Zlength Z) (values)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH9 : (((@Zlength Z) (inc_values)) = n)) (PreH10 : (LeftProfilePrefix values inc_values )) (PreH11 : (((@Zlength Z) (dec_values)) = n)) (PreH12 : (RightProfileSuffix values dec_values )) (PreH13 : (((@Zlength Z) (pre_values)) = n)) (PreH14 : (PrefixCosts values inc_values pre_values )) (PreH15 : (((@Zlength Z) (suf_values)) = n)) (PreH16 : (SuffixCosts values dec_values suf_values )) (PreH17 : (0 <= i)) (PreH18 : (i <= n)) (PreH19 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best )) (PreH20 : ((-1) <= best)) (PreH21 : (best <= 200020000000000)) (PreH22 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000)) /\ (0 <= (Znth k suf_values 0))) /\ ((Znth k suf_values 0) <= 100010000000000)))),
  (Int64Array.full a n values )
  **  (Int64Array.full dec n dec_values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.full suf n suf_values )
  **  (Int64Array.full pre n pre_values )
|--
  EX (inc_values_2: (@list Z))  (dec_values_2: (@list Z))  (pre_values_2: (@list Z))  (suf_values_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (((@Zlength Z) (inc_values_2)) = n) ”
  &&  “ (LeftProfilePrefix values inc_values_2 ) ”
  &&  “ (((@Zlength Z) (dec_values_2)) = n) ”
  &&  “ (RightProfileSuffix values dec_values_2 ) ”
  &&  “ (((@Zlength Z) (pre_values_2)) = n) ”
  &&  “ (PrefixCosts values inc_values_2 pre_values_2 ) ”
  &&  “ (((@Zlength Z) (suf_values_2)) = n) ”
  &&  “ (SuffixCosts values dec_values_2 suf_values_2 ) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (BestPeakPrefix values inc_values_2 dec_values_2 pre_values_2 suf_values_2 (i + 1 ) best ) ”
  &&  “ ((-1) <= best) ”
  &&  “ (best <= 200020000000000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((((1 <= (Znth k inc_values_2 0)) /\ ((Znth k inc_values_2 0) <= 1000100000)) /\ (1 <= (Znth k dec_values_2 0))) /\ ((Znth k dec_values_2 0) <= 1000100000)) /\ (0 <= (Znth k pre_values_2 0))) /\ ((Znth k pre_values_2 0) <= 100010000000000)) /\ (0 <= (Znth k suf_values_2 0))) /\ ((Znth k suf_values_2 0) <= 100010000000000))) ”
  &&  (Int64Array.full a n values )
  **  (Int64Array.full inc n inc_values_2 )
  **  (Int64Array.full dec n dec_values_2 )
  **  (Int64Array.full pre n pre_values_2 )
  **  (Int64Array.full suf n suf_values_2 )
) \/
(
forall (values: (@list Z)) (n: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (pre_values: (@list Z)) (suf_values: (@list Z)) (i: Z) (best: Z)  (PreH1 : ((((((Znth i pre_values 0) + (Znth i suf_values 0) ) - ((Znth i inc_values 0) - (Znth i values 0) ) ) - ((Znth i dec_values 0) - (Znth i values 0) ) ) + ((Znth i dec_values 0) - (Znth i values 0) ) ) >= best)) (PreH2 : (best >= 0)) (PreH3 : ((Znth i inc_values 0) <= (Znth i dec_values 0))) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (n = ((@Zlength Z) (values)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH9 : (((@Zlength Z) (inc_values)) = n)) (PreH10 : (LeftProfilePrefix values inc_values )) (PreH11 : (((@Zlength Z) (dec_values)) = n)) (PreH12 : (RightProfileSuffix values dec_values )) (PreH13 : (((@Zlength Z) (pre_values)) = n)) (PreH14 : (PrefixCosts values inc_values pre_values )) (PreH15 : (((@Zlength Z) (suf_values)) = n)) (PreH16 : (SuffixCosts values dec_values suf_values )) (PreH17 : (0 <= i)) (PreH18 : (i <= n)) (PreH19 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best )) (PreH20 : ((-1) <= best)) (PreH21 : (best <= 200020000000000)) (PreH22 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000)) /\ (0 <= (Znth k suf_values 0))) /\ ((Znth k suf_values 0) <= 100010000000000)))),
  TT && emp 
|--
  “ (BestPeakPrefix values inc_values dec_values pre_values suf_values (i + 1 ) best ) ”
  &&  emp
).

Definition solver_entail_wit_14_6_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (pre_values: (@list Z)) (suf_values: (@list Z)) (i: Z) (best: Z)  (PreH1 : ((((((Znth i pre_values 0) + (Znth i suf_values 0) ) - ((Znth i inc_values 0) - (Znth i values 0) ) ) - ((Znth i dec_values 0) - (Znth i values 0) ) ) + ((Znth i dec_values 0) - (Znth i values 0) ) ) >= best)) (PreH2 : (best >= 0)) (PreH3 : ((Znth i inc_values 0) <= (Znth i dec_values 0))) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (n = ((@Zlength Z) (values)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH9 : (((@Zlength Z) (inc_values)) = n)) (PreH10 : (LeftProfilePrefix values inc_values )) (PreH11 : (((@Zlength Z) (dec_values)) = n)) (PreH12 : (RightProfileSuffix values dec_values )) (PreH13 : (((@Zlength Z) (pre_values)) = n)) (PreH14 : (PrefixCosts values inc_values pre_values )) (PreH15 : (((@Zlength Z) (suf_values)) = n)) (PreH16 : (SuffixCosts values dec_values suf_values )) (PreH17 : (0 <= i)) (PreH18 : (i <= n)) (PreH19 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best )) (PreH20 : ((-1) <= best)) (PreH21 : (best <= 200020000000000)) (PreH22 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000)) /\ (0 <= (Znth k suf_values 0))) /\ ((Znth k suf_values 0) <= 100010000000000)))),
  (BestPeakPrefix values inc_values dec_values pre_values suf_values (i + 1 ) best )
.

Definition solver_return_wit_1 :=
(
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (pre_values: (@list Z)) (suf_values: (@list Z)) (i: Z) (best: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH6 : (((@Zlength Z) (inc_values)) = n)) (PreH7 : (LeftProfilePrefix values inc_values )) (PreH8 : (((@Zlength Z) (dec_values)) = n)) (PreH9 : (RightProfileSuffix values dec_values )) (PreH10 : (((@Zlength Z) (pre_values)) = n)) (PreH11 : (PrefixCosts values inc_values pre_values )) (PreH12 : (((@Zlength Z) (suf_values)) = n)) (PreH13 : (SuffixCosts values dec_values suf_values )) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best )) (PreH17 : ((-1) <= best)) (PreH18 : (best <= 200020000000000)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000)) /\ (0 <= (Znth k suf_values 0))) /\ ((Znth k suf_values 0) <= 100010000000000)))),
  (Int64Array.full a n values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.full dec n dec_values )
  **  (Int64Array.full pre n pre_values )
  **  (Int64Array.full suf n suf_values )
|--
  “ (Spec values best ) ”
  &&  (Int64Array.full a n values )
  **  (Int64Array.full_shape inc n )
  **  (Int64Array.full_shape dec n )
  **  (Int64Array.full_shape pre n )
  **  (Int64Array.full_shape suf n )
) \/
(
forall (values: (@list Z)) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (pre_values: (@list Z)) (suf_values: (@list Z)) (i: Z) (best: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH6 : (((@Zlength Z) (inc_values)) = n)) (PreH7 : (LeftProfilePrefix values inc_values )) (PreH8 : (((@Zlength Z) (dec_values)) = n)) (PreH9 : (RightProfileSuffix values dec_values )) (PreH10 : (((@Zlength Z) (pre_values)) = n)) (PreH11 : (PrefixCosts values inc_values pre_values )) (PreH12 : (((@Zlength Z) (suf_values)) = n)) (PreH13 : (SuffixCosts values dec_values suf_values )) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best )) (PreH17 : ((-1) <= best)) (PreH18 : (best <= 200020000000000)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000)) /\ (0 <= (Znth k suf_values 0))) /\ ((Znth k suf_values 0) <= 100010000000000)))),
  (Int64Array.full inc n inc_values )
  **  (Int64Array.full dec n dec_values )
  **  (Int64Array.full pre n pre_values )
  **  (Int64Array.full suf n suf_values )
|--
  “ (Spec values best ) ”
  &&  (Int64Array.full_shape inc n )
  **  (Int64Array.full_shape dec n )
  **  (Int64Array.full_shape pre n )
  **  (Int64Array.full_shape suf n )
).

Definition solver_return_wit_1_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (pre_values: (@list Z)) (suf_values: (@list Z)) (i: Z) (best: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH6 : (((@Zlength Z) (inc_values)) = n)) (PreH7 : (LeftProfilePrefix values inc_values )) (PreH8 : (((@Zlength Z) (dec_values)) = n)) (PreH9 : (RightProfileSuffix values dec_values )) (PreH10 : (((@Zlength Z) (pre_values)) = n)) (PreH11 : (PrefixCosts values inc_values pre_values )) (PreH12 : (((@Zlength Z) (suf_values)) = n)) (PreH13 : (SuffixCosts values dec_values suf_values )) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best )) (PreH17 : ((-1) <= best)) (PreH18 : (best <= 200020000000000)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000)) /\ (0 <= (Znth k suf_values 0))) /\ ((Znth k suf_values 0) <= 100010000000000)))),
  (Int64Array.full inc n inc_values )
  **  (Int64Array.full dec n dec_values )
  **  (Int64Array.full pre n pre_values )
  **  (Int64Array.full suf n suf_values )
|--
  “ (Spec values best ) ”
.

Definition solver_return_wit_1_split_goal_spatial :=
forall (values: (@list Z)) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (pre_values: (@list Z)) (suf_values: (@list Z)) (i: Z) (best: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH6 : (((@Zlength Z) (inc_values)) = n)) (PreH7 : (LeftProfilePrefix values inc_values )) (PreH8 : (((@Zlength Z) (dec_values)) = n)) (PreH9 : (RightProfileSuffix values dec_values )) (PreH10 : (((@Zlength Z) (pre_values)) = n)) (PreH11 : (PrefixCosts values inc_values pre_values )) (PreH12 : (((@Zlength Z) (suf_values)) = n)) (PreH13 : (SuffixCosts values dec_values suf_values )) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best )) (PreH17 : ((-1) <= best)) (PreH18 : (best <= 200020000000000)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000)) /\ (0 <= (Znth k suf_values 0))) /\ ((Znth k suf_values 0) <= 100010000000000)))),
  (Int64Array.full inc n inc_values )
  **  (Int64Array.full dec n dec_values )
  **  (Int64Array.full pre n pre_values )
  **  (Int64Array.full suf n suf_values )
|--
  (Int64Array.full_shape inc n )
  **  (Int64Array.full_shape dec n )
  **  (Int64Array.full_shape pre n )
  **  (Int64Array.full_shape suf n )
.

Definition solver_partial_solve_wit_1 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i values 0)) /\ ((Znth i values 0) <= 1000000000)))) (PreH4 : (n = ((@Zlength Z) (values)))),
  (Int64Array.full a n values )
  **  (Int64Array.undef_full inc n )
  **  (Int64Array.undef_full dec n )
  **  (Int64Array.undef_full pre n )
  **  (Int64Array.undef_full suf n )
|--
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i values 0)) /\ ((Znth i values 0) <= 1000000000))) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  (((a + (0 * sizeof(INT64)))) # Int64  |-> (Znth 0 values 0))
  **  (Int64Array.missing_i a 0 0 n values )
  **  (Int64Array.undef_full inc n )
  **  (Int64Array.undef_full dec n )
  **  (Int64Array.undef_full pre n )
  **  (Int64Array.undef_full suf n )
.

Definition solver_partial_solve_wit_2 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i values 0)) /\ ((Znth i values 0) <= 1000000000)))) (PreH4 : (n = ((@Zlength Z) (values)))),
  (Int64Array.full a n values )
  **  (Int64Array.undef_full inc n )
  **  (Int64Array.undef_full dec n )
  **  (Int64Array.undef_full pre n )
  **  (Int64Array.undef_full suf n )
|--
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i values 0)) /\ ((Znth i values 0) <= 1000000000))) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  (((inc + (0 * sizeof(INT64)))) # Int64  |->_)
  **  (Int64Array.undef_seg inc 1 n )
  **  (Int64Array.full a n values )
  **  (Int64Array.undef_full dec n )
  **  (Int64Array.undef_full pre n )
  **  (Int64Array.undef_full suf n )
.

Definition solver_partial_solve_wit_3 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Z) (inc_values)) = i)) (PreH9 : (LeftProfilePrefix values inc_values )) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)))),
  (Int64Array.full a n values )
  **  (Int64Array.seg inc 0 i inc_values )
  **  (Int64Array.undef_seg inc i n )
  **  (Int64Array.undef_full dec n )
  **  (Int64Array.undef_full pre n )
  **  (Int64Array.undef_full suf n )
|--
  “ (i < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (((@Zlength Z) (inc_values)) = i) ”
  &&  “ (LeftProfilePrefix values inc_values ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < i)) -> ((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000))) ”
  &&  (((a + (i * sizeof(INT64)))) # Int64  |-> (Znth i values 0))
  **  (Int64Array.missing_i a i 0 n values )
  **  (Int64Array.seg inc 0 i inc_values )
  **  (Int64Array.undef_seg inc i n )
  **  (Int64Array.undef_full dec n )
  **  (Int64Array.undef_full pre n )
  **  (Int64Array.undef_full suf n )
.

Definition solver_partial_solve_wit_4 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Z) (inc_values)) = i)) (PreH9 : (LeftProfilePrefix values inc_values )) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)))),
  (Int64Array.full a n values )
  **  (Int64Array.seg inc 0 i inc_values )
  **  (Int64Array.undef_seg inc i n )
  **  (Int64Array.undef_full dec n )
  **  (Int64Array.undef_full pre n )
  **  (Int64Array.undef_full suf n )
|--
  “ (i < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (((@Zlength Z) (inc_values)) = i) ”
  &&  “ (LeftProfilePrefix values inc_values ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < i)) -> ((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000))) ”
  &&  (((inc + ((i - 1 ) * sizeof(INT64)))) # Int64  |-> (Znth ((i - 1 ) - 0 ) inc_values 0))
  **  (Int64Array.missing_i inc (i - 1 ) 0 i inc_values )
  **  (Int64Array.full a n values )
  **  (Int64Array.undef_seg inc i n )
  **  (Int64Array.undef_full dec n )
  **  (Int64Array.undef_full pre n )
  **  (Int64Array.undef_full suf n )
.

Definition solver_partial_solve_wit_5 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (i: Z)  (PreH1 : ((Znth i values 0) > ((Znth ((i - 1 ) - 0 ) inc_values 0) + 1 ))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Z) (inc_values)) = i)) (PreH10 : (LeftProfilePrefix values inc_values )) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)))),
  (Int64Array.seg inc 0 i inc_values )
  **  (Int64Array.full a n values )
  **  (Int64Array.undef_seg inc i n )
  **  (Int64Array.undef_full dec n )
  **  (Int64Array.undef_full pre n )
  **  (Int64Array.undef_full suf n )
|--
  “ ((Znth i values 0) > ((Znth ((i - 1 ) - 0 ) inc_values 0) + 1 )) ”
  &&  “ (i < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (((@Zlength Z) (inc_values)) = i) ”
  &&  “ (LeftProfilePrefix values inc_values ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < i)) -> ((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000))) ”
  &&  (((a + (i * sizeof(INT64)))) # Int64  |-> (Znth i values 0))
  **  (Int64Array.missing_i a i 0 n values )
  **  (Int64Array.seg inc 0 i inc_values )
  **  (Int64Array.undef_seg inc i n )
  **  (Int64Array.undef_full dec n )
  **  (Int64Array.undef_full pre n )
  **  (Int64Array.undef_full suf n )
.

Definition solver_partial_solve_wit_6 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (i: Z)  (PreH1 : ((Znth i values 0) <= ((Znth ((i - 1 ) - 0 ) inc_values 0) + 1 ))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Z) (inc_values)) = i)) (PreH10 : (LeftProfilePrefix values inc_values )) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)))),
  (Int64Array.seg inc 0 i inc_values )
  **  (Int64Array.full a n values )
  **  (Int64Array.undef_seg inc i n )
  **  (Int64Array.undef_full dec n )
  **  (Int64Array.undef_full pre n )
  **  (Int64Array.undef_full suf n )
|--
  “ ((Znth i values 0) <= ((Znth ((i - 1 ) - 0 ) inc_values 0) + 1 )) ”
  &&  “ (i < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (((@Zlength Z) (inc_values)) = i) ”
  &&  “ (LeftProfilePrefix values inc_values ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < i)) -> ((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000))) ”
  &&  (((inc + ((i - 1 ) * sizeof(INT64)))) # Int64  |-> (Znth ((i - 1 ) - 0 ) inc_values 0))
  **  (Int64Array.missing_i inc (i - 1 ) 0 i inc_values )
  **  (Int64Array.full a n values )
  **  (Int64Array.undef_seg inc i n )
  **  (Int64Array.undef_full dec n )
  **  (Int64Array.undef_full pre n )
  **  (Int64Array.undef_full suf n )
.

Definition solver_partial_solve_wit_7 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (i: Z)  (PreH1 : ((Znth i values 0) > ((Znth ((i - 1 ) - 0 ) inc_values 0) + 1 ))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Z) (inc_values)) = i)) (PreH10 : (LeftProfilePrefix values inc_values )) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)))),
  (Int64Array.full a n values )
  **  (Int64Array.seg inc 0 i inc_values )
  **  (Int64Array.undef_seg inc i n )
  **  (Int64Array.undef_full dec n )
  **  (Int64Array.undef_full pre n )
  **  (Int64Array.undef_full suf n )
|--
  “ ((Znth i values 0) > ((Znth ((i - 1 ) - 0 ) inc_values 0) + 1 )) ”
  &&  “ (i < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (((@Zlength Z) (inc_values)) = i) ”
  &&  “ (LeftProfilePrefix values inc_values ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < i)) -> ((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000))) ”
  &&  (((inc + (i * sizeof(INT64)))) # Int64  |->_)
  **  (Int64Array.undef_seg inc (i + 1 ) n )
  **  (Int64Array.full a n values )
  **  (Int64Array.seg inc 0 i inc_values )
  **  (Int64Array.undef_full dec n )
  **  (Int64Array.undef_full pre n )
  **  (Int64Array.undef_full suf n )
.

Definition solver_partial_solve_wit_8 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (i: Z)  (PreH1 : ((Znth i values 0) <= ((Znth ((i - 1 ) - 0 ) inc_values 0) + 1 ))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Z) (inc_values)) = i)) (PreH10 : (LeftProfilePrefix values inc_values )) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)))),
  (Int64Array.seg inc 0 i inc_values )
  **  (Int64Array.full a n values )
  **  (Int64Array.undef_seg inc i n )
  **  (Int64Array.undef_full dec n )
  **  (Int64Array.undef_full pre n )
  **  (Int64Array.undef_full suf n )
|--
  “ ((Znth i values 0) <= ((Znth ((i - 1 ) - 0 ) inc_values 0) + 1 )) ”
  &&  “ (i < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (((@Zlength Z) (inc_values)) = i) ”
  &&  “ (LeftProfilePrefix values inc_values ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < i)) -> ((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000))) ”
  &&  (((inc + (i * sizeof(INT64)))) # Int64  |->_)
  **  (Int64Array.undef_seg inc (i + 1 ) n )
  **  (Int64Array.seg inc 0 i inc_values )
  **  (Int64Array.full a n values )
  **  (Int64Array.undef_full dec n )
  **  (Int64Array.undef_full pre n )
  **  (Int64Array.undef_full suf n )
.

Definition solver_partial_solve_wit_9 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z))  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH5 : (((@Zlength Z) (inc_values)) = n)) (PreH6 : (LeftProfilePrefix values inc_values )) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)))),
  (Int64Array.full a n values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.undef_full dec n )
  **  (Int64Array.undef_full pre n )
  **  (Int64Array.undef_full suf n )
|--
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (((@Zlength Z) (inc_values)) = n) ”
  &&  “ (LeftProfilePrefix values inc_values ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000))) ”
  &&  (((a + ((n - 1 ) * sizeof(INT64)))) # Int64  |-> (Znth (n - 1 ) values 0))
  **  (Int64Array.missing_i a (n - 1 ) 0 n values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.undef_full dec n )
  **  (Int64Array.undef_full pre n )
  **  (Int64Array.undef_full suf n )
.

Definition solver_partial_solve_wit_10 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z))  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH5 : (((@Zlength Z) (inc_values)) = n)) (PreH6 : (LeftProfilePrefix values inc_values )) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)))),
  (Int64Array.full a n values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.undef_full dec n )
  **  (Int64Array.undef_full pre n )
  **  (Int64Array.undef_full suf n )
|--
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (((@Zlength Z) (inc_values)) = n) ”
  &&  “ (LeftProfilePrefix values inc_values ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000))) ”
  &&  (((dec + ((n - 1 ) * sizeof(INT64)))) # Int64  |->_)
  **  (Int64Array.undef_missing_i dec (n - 1 ) 0 n )
  **  (Int64Array.full a n values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.undef_full pre n )
  **  (Int64Array.undef_full suf n )
.

Definition solver_partial_solve_wit_11 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (i: Z)  (PreH1 : (i >= 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH6 : (((@Zlength Z) (inc_values)) = n)) (PreH7 : (LeftProfilePrefix values inc_values )) (PreH8 : ((-1) <= i)) (PreH9 : (i <= (n - 2 ))) (PreH10 : (((@Zlength Z) (dec_values)) = ((n - i ) - 1 ))) (PreH11 : (RightProfileSuffix values dec_values )) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (dec_values)))) -> ((1 <= (Znth k dec_values 0)) /\ ((Znth k dec_values 0) <= 1000100000)))),
  (Int64Array.full a n values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.undef_seg dec 0 (i + 1 ) )
  **  (Int64Array.seg dec (i + 1 ) n dec_values )
  **  (Int64Array.undef_full pre n )
  **  (Int64Array.undef_full suf n )
|--
  “ (i >= 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (((@Zlength Z) (inc_values)) = n) ”
  &&  “ (LeftProfilePrefix values inc_values ) ”
  &&  “ ((-1) <= i) ”
  &&  “ (i <= (n - 2 )) ”
  &&  “ (((@Zlength Z) (dec_values)) = ((n - i ) - 1 )) ”
  &&  “ (RightProfileSuffix values dec_values ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (dec_values)))) -> ((1 <= (Znth k dec_values 0)) /\ ((Znth k dec_values 0) <= 1000100000))) ”
  &&  (((a + (i * sizeof(INT64)))) # Int64  |-> (Znth i values 0))
  **  (Int64Array.missing_i a i 0 n values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.undef_seg dec 0 (i + 1 ) )
  **  (Int64Array.seg dec (i + 1 ) n dec_values )
  **  (Int64Array.undef_full pre n )
  **  (Int64Array.undef_full suf n )
.

Definition solver_partial_solve_wit_12 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (i: Z)  (PreH1 : (i >= 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH6 : (((@Zlength Z) (inc_values)) = n)) (PreH7 : (LeftProfilePrefix values inc_values )) (PreH8 : ((-1) <= i)) (PreH9 : (i <= (n - 2 ))) (PreH10 : (((@Zlength Z) (dec_values)) = ((n - i ) - 1 ))) (PreH11 : (RightProfileSuffix values dec_values )) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (dec_values)))) -> ((1 <= (Znth k dec_values 0)) /\ ((Znth k dec_values 0) <= 1000100000)))),
  (Int64Array.full a n values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.undef_seg dec 0 (i + 1 ) )
  **  (Int64Array.seg dec (i + 1 ) n dec_values )
  **  (Int64Array.undef_full pre n )
  **  (Int64Array.undef_full suf n )
|--
  “ (i >= 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (((@Zlength Z) (inc_values)) = n) ”
  &&  “ (LeftProfilePrefix values inc_values ) ”
  &&  “ ((-1) <= i) ”
  &&  “ (i <= (n - 2 )) ”
  &&  “ (((@Zlength Z) (dec_values)) = ((n - i ) - 1 )) ”
  &&  “ (RightProfileSuffix values dec_values ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (dec_values)))) -> ((1 <= (Znth k dec_values 0)) /\ ((Znth k dec_values 0) <= 1000100000))) ”
  &&  (((dec + ((i + 1 ) * sizeof(INT64)))) # Int64  |-> (Znth ((i + 1 ) - (i + 1 ) ) dec_values 0))
  **  (Int64Array.missing_i dec (i + 1 ) (i + 1 ) n dec_values )
  **  (Int64Array.full a n values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.undef_seg dec 0 (i + 1 ) )
  **  (Int64Array.undef_full pre n )
  **  (Int64Array.undef_full suf n )
.

Definition solver_partial_solve_wit_13 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (i: Z)  (PreH1 : ((Znth i values 0) > ((Znth ((i + 1 ) - (i + 1 ) ) dec_values 0) + 1 ))) (PreH2 : (i >= 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH7 : (((@Zlength Z) (inc_values)) = n)) (PreH8 : (LeftProfilePrefix values inc_values )) (PreH9 : ((-1) <= i)) (PreH10 : (i <= (n - 2 ))) (PreH11 : (((@Zlength Z) (dec_values)) = ((n - i ) - 1 ))) (PreH12 : (RightProfileSuffix values dec_values )) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (dec_values)))) -> ((1 <= (Znth k dec_values 0)) /\ ((Znth k dec_values 0) <= 1000100000)))),
  (Int64Array.seg dec (i + 1 ) n dec_values )
  **  (Int64Array.full a n values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.undef_seg dec 0 (i + 1 ) )
  **  (Int64Array.undef_full pre n )
  **  (Int64Array.undef_full suf n )
|--
  “ ((Znth i values 0) > ((Znth ((i + 1 ) - (i + 1 ) ) dec_values 0) + 1 )) ”
  &&  “ (i >= 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (((@Zlength Z) (inc_values)) = n) ”
  &&  “ (LeftProfilePrefix values inc_values ) ”
  &&  “ ((-1) <= i) ”
  &&  “ (i <= (n - 2 )) ”
  &&  “ (((@Zlength Z) (dec_values)) = ((n - i ) - 1 )) ”
  &&  “ (RightProfileSuffix values dec_values ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (dec_values)))) -> ((1 <= (Znth k dec_values 0)) /\ ((Znth k dec_values 0) <= 1000100000))) ”
  &&  (((a + (i * sizeof(INT64)))) # Int64  |-> (Znth i values 0))
  **  (Int64Array.missing_i a i 0 n values )
  **  (Int64Array.seg dec (i + 1 ) n dec_values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.undef_seg dec 0 (i + 1 ) )
  **  (Int64Array.undef_full pre n )
  **  (Int64Array.undef_full suf n )
.

Definition solver_partial_solve_wit_14 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (i: Z)  (PreH1 : ((Znth i values 0) <= ((Znth ((i + 1 ) - (i + 1 ) ) dec_values 0) + 1 ))) (PreH2 : (i >= 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH7 : (((@Zlength Z) (inc_values)) = n)) (PreH8 : (LeftProfilePrefix values inc_values )) (PreH9 : ((-1) <= i)) (PreH10 : (i <= (n - 2 ))) (PreH11 : (((@Zlength Z) (dec_values)) = ((n - i ) - 1 ))) (PreH12 : (RightProfileSuffix values dec_values )) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (dec_values)))) -> ((1 <= (Znth k dec_values 0)) /\ ((Znth k dec_values 0) <= 1000100000)))),
  (Int64Array.seg dec (i + 1 ) n dec_values )
  **  (Int64Array.full a n values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.undef_seg dec 0 (i + 1 ) )
  **  (Int64Array.undef_full pre n )
  **  (Int64Array.undef_full suf n )
|--
  “ ((Znth i values 0) <= ((Znth ((i + 1 ) - (i + 1 ) ) dec_values 0) + 1 )) ”
  &&  “ (i >= 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (((@Zlength Z) (inc_values)) = n) ”
  &&  “ (LeftProfilePrefix values inc_values ) ”
  &&  “ ((-1) <= i) ”
  &&  “ (i <= (n - 2 )) ”
  &&  “ (((@Zlength Z) (dec_values)) = ((n - i ) - 1 )) ”
  &&  “ (RightProfileSuffix values dec_values ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (dec_values)))) -> ((1 <= (Znth k dec_values 0)) /\ ((Znth k dec_values 0) <= 1000100000))) ”
  &&  (((dec + ((i + 1 ) * sizeof(INT64)))) # Int64  |-> (Znth ((i + 1 ) - (i + 1 ) ) dec_values 0))
  **  (Int64Array.missing_i dec (i + 1 ) (i + 1 ) n dec_values )
  **  (Int64Array.full a n values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.undef_seg dec 0 (i + 1 ) )
  **  (Int64Array.undef_full pre n )
  **  (Int64Array.undef_full suf n )
.

Definition solver_partial_solve_wit_15 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (i: Z)  (PreH1 : ((Znth i values 0) > ((Znth ((i + 1 ) - (i + 1 ) ) dec_values 0) + 1 ))) (PreH2 : (i >= 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH7 : (((@Zlength Z) (inc_values)) = n)) (PreH8 : (LeftProfilePrefix values inc_values )) (PreH9 : ((-1) <= i)) (PreH10 : (i <= (n - 2 ))) (PreH11 : (((@Zlength Z) (dec_values)) = ((n - i ) - 1 ))) (PreH12 : (RightProfileSuffix values dec_values )) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (dec_values)))) -> ((1 <= (Znth k dec_values 0)) /\ ((Znth k dec_values 0) <= 1000100000)))),
  (Int64Array.full a n values )
  **  (Int64Array.seg dec (i + 1 ) n dec_values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.undef_seg dec 0 (i + 1 ) )
  **  (Int64Array.undef_full pre n )
  **  (Int64Array.undef_full suf n )
|--
  “ ((Znth i values 0) > ((Znth ((i + 1 ) - (i + 1 ) ) dec_values 0) + 1 )) ”
  &&  “ (i >= 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (((@Zlength Z) (inc_values)) = n) ”
  &&  “ (LeftProfilePrefix values inc_values ) ”
  &&  “ ((-1) <= i) ”
  &&  “ (i <= (n - 2 )) ”
  &&  “ (((@Zlength Z) (dec_values)) = ((n - i ) - 1 )) ”
  &&  “ (RightProfileSuffix values dec_values ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (dec_values)))) -> ((1 <= (Znth k dec_values 0)) /\ ((Znth k dec_values 0) <= 1000100000))) ”
  &&  (((dec + (i * sizeof(INT64)))) # Int64  |->_)
  **  (Int64Array.undef_missing_i dec i 0 (i + 1 ) )
  **  (Int64Array.full a n values )
  **  (Int64Array.seg dec (i + 1 ) n dec_values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.undef_full pre n )
  **  (Int64Array.undef_full suf n )
.

Definition solver_partial_solve_wit_16 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (i: Z)  (PreH1 : ((Znth i values 0) <= ((Znth ((i + 1 ) - (i + 1 ) ) dec_values 0) + 1 ))) (PreH2 : (i >= 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH7 : (((@Zlength Z) (inc_values)) = n)) (PreH8 : (LeftProfilePrefix values inc_values )) (PreH9 : ((-1) <= i)) (PreH10 : (i <= (n - 2 ))) (PreH11 : (((@Zlength Z) (dec_values)) = ((n - i ) - 1 ))) (PreH12 : (RightProfileSuffix values dec_values )) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (dec_values)))) -> ((1 <= (Znth k dec_values 0)) /\ ((Znth k dec_values 0) <= 1000100000)))),
  (Int64Array.seg dec (i + 1 ) n dec_values )
  **  (Int64Array.full a n values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.undef_seg dec 0 (i + 1 ) )
  **  (Int64Array.undef_full pre n )
  **  (Int64Array.undef_full suf n )
|--
  “ ((Znth i values 0) <= ((Znth ((i + 1 ) - (i + 1 ) ) dec_values 0) + 1 )) ”
  &&  “ (i >= 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (((@Zlength Z) (inc_values)) = n) ”
  &&  “ (LeftProfilePrefix values inc_values ) ”
  &&  “ ((-1) <= i) ”
  &&  “ (i <= (n - 2 )) ”
  &&  “ (((@Zlength Z) (dec_values)) = ((n - i ) - 1 )) ”
  &&  “ (RightProfileSuffix values dec_values ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (dec_values)))) -> ((1 <= (Znth k dec_values 0)) /\ ((Znth k dec_values 0) <= 1000100000))) ”
  &&  (((dec + (i * sizeof(INT64)))) # Int64  |->_)
  **  (Int64Array.undef_missing_i dec i 0 (i + 1 ) )
  **  (Int64Array.seg dec (i + 1 ) n dec_values )
  **  (Int64Array.full a n values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.undef_full pre n )
  **  (Int64Array.undef_full suf n )
.

Definition solver_partial_solve_wit_17 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (dec_values: (@list Z))  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH5 : (((@Zlength Z) (inc_values)) = n)) (PreH6 : (LeftProfilePrefix values inc_values )) (PreH7 : (((@Zlength Z) (dec_values)) = n)) (PreH8 : (RightProfileSuffix values dec_values )) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k dec_values 0)) /\ ((Znth k dec_values 0) <= 1000100000)))),
  (Int64Array.full a n values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.full dec n dec_values )
  **  (Int64Array.undef_full pre n )
  **  (Int64Array.undef_full suf n )
|--
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (((@Zlength Z) (inc_values)) = n) ”
  &&  “ (LeftProfilePrefix values inc_values ) ”
  &&  “ (((@Zlength Z) (dec_values)) = n) ”
  &&  “ (RightProfileSuffix values dec_values ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k dec_values 0)) /\ ((Znth k dec_values 0) <= 1000100000))) ”
  &&  (((inc + (0 * sizeof(INT64)))) # Int64  |-> (Znth 0 inc_values 0))
  **  (Int64Array.missing_i inc 0 0 n inc_values )
  **  (Int64Array.full a n values )
  **  (Int64Array.full dec n dec_values )
  **  (Int64Array.undef_full pre n )
  **  (Int64Array.undef_full suf n )
.

Definition solver_partial_solve_wit_18 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (dec_values: (@list Z))  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH5 : (((@Zlength Z) (inc_values)) = n)) (PreH6 : (LeftProfilePrefix values inc_values )) (PreH7 : (((@Zlength Z) (dec_values)) = n)) (PreH8 : (RightProfileSuffix values dec_values )) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k dec_values 0)) /\ ((Znth k dec_values 0) <= 1000100000)))),
  (Int64Array.full inc n inc_values )
  **  (Int64Array.full a n values )
  **  (Int64Array.full dec n dec_values )
  **  (Int64Array.undef_full pre n )
  **  (Int64Array.undef_full suf n )
|--
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (((@Zlength Z) (inc_values)) = n) ”
  &&  “ (LeftProfilePrefix values inc_values ) ”
  &&  “ (((@Zlength Z) (dec_values)) = n) ”
  &&  “ (RightProfileSuffix values dec_values ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k dec_values 0)) /\ ((Znth k dec_values 0) <= 1000100000))) ”
  &&  (((a + (0 * sizeof(INT64)))) # Int64  |-> (Znth 0 values 0))
  **  (Int64Array.missing_i a 0 0 n values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.full dec n dec_values )
  **  (Int64Array.undef_full pre n )
  **  (Int64Array.undef_full suf n )
.

Definition solver_partial_solve_wit_19 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (dec_values: (@list Z))  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH5 : (((@Zlength Z) (inc_values)) = n)) (PreH6 : (LeftProfilePrefix values inc_values )) (PreH7 : (((@Zlength Z) (dec_values)) = n)) (PreH8 : (RightProfileSuffix values dec_values )) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k dec_values 0)) /\ ((Znth k dec_values 0) <= 1000100000)))),
  (Int64Array.full a n values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.full dec n dec_values )
  **  (Int64Array.undef_full pre n )
  **  (Int64Array.undef_full suf n )
|--
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (((@Zlength Z) (inc_values)) = n) ”
  &&  “ (LeftProfilePrefix values inc_values ) ”
  &&  “ (((@Zlength Z) (dec_values)) = n) ”
  &&  “ (RightProfileSuffix values dec_values ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k dec_values 0)) /\ ((Znth k dec_values 0) <= 1000100000))) ”
  &&  (((pre + (0 * sizeof(INT64)))) # Int64  |->_)
  **  (Int64Array.undef_seg pre 1 n )
  **  (Int64Array.full a n values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.full dec n dec_values )
  **  (Int64Array.undef_full suf n )
.

Definition solver_partial_solve_wit_20 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (pre_values: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH6 : (((@Zlength Z) (inc_values)) = n)) (PreH7 : (LeftProfilePrefix values inc_values )) (PreH8 : (((@Zlength Z) (dec_values)) = n)) (PreH9 : (RightProfileSuffix values dec_values )) (PreH10 : (1 <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Z) (pre_values)) = i)) (PreH13 : (PartialPrefixCosts values inc_values pre_values )) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= 100010000000000)))),
  (Int64Array.full a n values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.full dec n dec_values )
  **  (Int64Array.seg pre 0 i pre_values )
  **  (Int64Array.undef_seg pre i n )
  **  (Int64Array.undef_full suf n )
|--
  “ (i < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (((@Zlength Z) (inc_values)) = n) ”
  &&  “ (LeftProfilePrefix values inc_values ) ”
  &&  “ (((@Zlength Z) (dec_values)) = n) ”
  &&  “ (RightProfileSuffix values dec_values ) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (((@Zlength Z) (pre_values)) = i) ”
  &&  “ (PartialPrefixCosts values inc_values pre_values ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < i)) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= 100010000000000))) ”
  &&  (((pre + ((i - 1 ) * sizeof(INT64)))) # Int64  |-> (Znth ((i - 1 ) - 0 ) pre_values 0))
  **  (Int64Array.missing_i pre (i - 1 ) 0 i pre_values )
  **  (Int64Array.full a n values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.full dec n dec_values )
  **  (Int64Array.undef_seg pre i n )
  **  (Int64Array.undef_full suf n )
.

Definition solver_partial_solve_wit_21 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (pre_values: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH6 : (((@Zlength Z) (inc_values)) = n)) (PreH7 : (LeftProfilePrefix values inc_values )) (PreH8 : (((@Zlength Z) (dec_values)) = n)) (PreH9 : (RightProfileSuffix values dec_values )) (PreH10 : (1 <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Z) (pre_values)) = i)) (PreH13 : (PartialPrefixCosts values inc_values pre_values )) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= 100010000000000)))),
  (Int64Array.seg pre 0 i pre_values )
  **  (Int64Array.full a n values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.full dec n dec_values )
  **  (Int64Array.undef_seg pre i n )
  **  (Int64Array.undef_full suf n )
|--
  “ (i < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (((@Zlength Z) (inc_values)) = n) ”
  &&  “ (LeftProfilePrefix values inc_values ) ”
  &&  “ (((@Zlength Z) (dec_values)) = n) ”
  &&  “ (RightProfileSuffix values dec_values ) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (((@Zlength Z) (pre_values)) = i) ”
  &&  “ (PartialPrefixCosts values inc_values pre_values ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < i)) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= 100010000000000))) ”
  &&  (((inc + (i * sizeof(INT64)))) # Int64  |-> (Znth i inc_values 0))
  **  (Int64Array.missing_i inc i 0 n inc_values )
  **  (Int64Array.seg pre 0 i pre_values )
  **  (Int64Array.full a n values )
  **  (Int64Array.full dec n dec_values )
  **  (Int64Array.undef_seg pre i n )
  **  (Int64Array.undef_full suf n )
.

Definition solver_partial_solve_wit_22 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (pre_values: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH6 : (((@Zlength Z) (inc_values)) = n)) (PreH7 : (LeftProfilePrefix values inc_values )) (PreH8 : (((@Zlength Z) (dec_values)) = n)) (PreH9 : (RightProfileSuffix values dec_values )) (PreH10 : (1 <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Z) (pre_values)) = i)) (PreH13 : (PartialPrefixCosts values inc_values pre_values )) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= 100010000000000)))),
  (Int64Array.full inc n inc_values )
  **  (Int64Array.seg pre 0 i pre_values )
  **  (Int64Array.full a n values )
  **  (Int64Array.full dec n dec_values )
  **  (Int64Array.undef_seg pre i n )
  **  (Int64Array.undef_full suf n )
|--
  “ (i < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (((@Zlength Z) (inc_values)) = n) ”
  &&  “ (LeftProfilePrefix values inc_values ) ”
  &&  “ (((@Zlength Z) (dec_values)) = n) ”
  &&  “ (RightProfileSuffix values dec_values ) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (((@Zlength Z) (pre_values)) = i) ”
  &&  “ (PartialPrefixCosts values inc_values pre_values ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < i)) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= 100010000000000))) ”
  &&  (((a + (i * sizeof(INT64)))) # Int64  |-> (Znth i values 0))
  **  (Int64Array.missing_i a i 0 n values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.seg pre 0 i pre_values )
  **  (Int64Array.full dec n dec_values )
  **  (Int64Array.undef_seg pre i n )
  **  (Int64Array.undef_full suf n )
.

Definition solver_partial_solve_wit_23 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (pre_values: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH6 : (((@Zlength Z) (inc_values)) = n)) (PreH7 : (LeftProfilePrefix values inc_values )) (PreH8 : (((@Zlength Z) (dec_values)) = n)) (PreH9 : (RightProfileSuffix values dec_values )) (PreH10 : (1 <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Z) (pre_values)) = i)) (PreH13 : (PartialPrefixCosts values inc_values pre_values )) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= 100010000000000)))),
  (Int64Array.full a n values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.seg pre 0 i pre_values )
  **  (Int64Array.full dec n dec_values )
  **  (Int64Array.undef_seg pre i n )
  **  (Int64Array.undef_full suf n )
|--
  “ (i < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (((@Zlength Z) (inc_values)) = n) ”
  &&  “ (LeftProfilePrefix values inc_values ) ”
  &&  “ (((@Zlength Z) (dec_values)) = n) ”
  &&  “ (RightProfileSuffix values dec_values ) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (((@Zlength Z) (pre_values)) = i) ”
  &&  “ (PartialPrefixCosts values inc_values pre_values ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < i)) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= 100010000000000))) ”
  &&  (((pre + (i * sizeof(INT64)))) # Int64  |->_)
  **  (Int64Array.undef_seg pre (i + 1 ) n )
  **  (Int64Array.full a n values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.seg pre 0 i pre_values )
  **  (Int64Array.full dec n dec_values )
  **  (Int64Array.undef_full suf n )
.

Definition solver_partial_solve_wit_24 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (pre_values: (@list Z))  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH5 : (((@Zlength Z) (inc_values)) = n)) (PreH6 : (LeftProfilePrefix values inc_values )) (PreH7 : (((@Zlength Z) (dec_values)) = n)) (PreH8 : (RightProfileSuffix values dec_values )) (PreH9 : (((@Zlength Z) (pre_values)) = n)) (PreH10 : (PrefixCosts values inc_values pre_values )) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000)))),
  (Int64Array.full a n values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.full dec n dec_values )
  **  (Int64Array.full pre n pre_values )
  **  (Int64Array.undef_full suf n )
|--
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (((@Zlength Z) (inc_values)) = n) ”
  &&  “ (LeftProfilePrefix values inc_values ) ”
  &&  “ (((@Zlength Z) (dec_values)) = n) ”
  &&  “ (RightProfileSuffix values dec_values ) ”
  &&  “ (((@Zlength Z) (pre_values)) = n) ”
  &&  “ (PrefixCosts values inc_values pre_values ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000))) ”
  &&  (((dec + ((n - 1 ) * sizeof(INT64)))) # Int64  |-> (Znth (n - 1 ) dec_values 0))
  **  (Int64Array.missing_i dec (n - 1 ) 0 n dec_values )
  **  (Int64Array.full a n values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.full pre n pre_values )
  **  (Int64Array.undef_full suf n )
.

Definition solver_partial_solve_wit_25 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (pre_values: (@list Z))  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH5 : (((@Zlength Z) (inc_values)) = n)) (PreH6 : (LeftProfilePrefix values inc_values )) (PreH7 : (((@Zlength Z) (dec_values)) = n)) (PreH8 : (RightProfileSuffix values dec_values )) (PreH9 : (((@Zlength Z) (pre_values)) = n)) (PreH10 : (PrefixCosts values inc_values pre_values )) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000)))),
  (Int64Array.full dec n dec_values )
  **  (Int64Array.full a n values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.full pre n pre_values )
  **  (Int64Array.undef_full suf n )
|--
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (((@Zlength Z) (inc_values)) = n) ”
  &&  “ (LeftProfilePrefix values inc_values ) ”
  &&  “ (((@Zlength Z) (dec_values)) = n) ”
  &&  “ (RightProfileSuffix values dec_values ) ”
  &&  “ (((@Zlength Z) (pre_values)) = n) ”
  &&  “ (PrefixCosts values inc_values pre_values ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000))) ”
  &&  (((a + ((n - 1 ) * sizeof(INT64)))) # Int64  |-> (Znth (n - 1 ) values 0))
  **  (Int64Array.missing_i a (n - 1 ) 0 n values )
  **  (Int64Array.full dec n dec_values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.full pre n pre_values )
  **  (Int64Array.undef_full suf n )
.

Definition solver_partial_solve_wit_26 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (pre_values: (@list Z))  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH5 : (((@Zlength Z) (inc_values)) = n)) (PreH6 : (LeftProfilePrefix values inc_values )) (PreH7 : (((@Zlength Z) (dec_values)) = n)) (PreH8 : (RightProfileSuffix values dec_values )) (PreH9 : (((@Zlength Z) (pre_values)) = n)) (PreH10 : (PrefixCosts values inc_values pre_values )) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000)))),
  (Int64Array.full a n values )
  **  (Int64Array.full dec n dec_values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.full pre n pre_values )
  **  (Int64Array.undef_full suf n )
|--
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (((@Zlength Z) (inc_values)) = n) ”
  &&  “ (LeftProfilePrefix values inc_values ) ”
  &&  “ (((@Zlength Z) (dec_values)) = n) ”
  &&  “ (RightProfileSuffix values dec_values ) ”
  &&  “ (((@Zlength Z) (pre_values)) = n) ”
  &&  “ (PrefixCosts values inc_values pre_values ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000))) ”
  &&  (((suf + ((n - 1 ) * sizeof(INT64)))) # Int64  |->_)
  **  (Int64Array.undef_missing_i suf (n - 1 ) 0 n )
  **  (Int64Array.full a n values )
  **  (Int64Array.full dec n dec_values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.full pre n pre_values )
.

Definition solver_partial_solve_wit_27 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (pre_values: (@list Z)) (suf_values: (@list Z)) (i: Z)  (PreH1 : (i >= 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH6 : (((@Zlength Z) (inc_values)) = n)) (PreH7 : (LeftProfilePrefix values inc_values )) (PreH8 : (((@Zlength Z) (dec_values)) = n)) (PreH9 : (RightProfileSuffix values dec_values )) (PreH10 : (((@Zlength Z) (pre_values)) = n)) (PreH11 : (PrefixCosts values inc_values pre_values )) (PreH12 : ((-1) <= i)) (PreH13 : (i <= (n - 2 ))) (PreH14 : (((@Zlength Z) (suf_values)) = ((n - i ) - 1 ))) (PreH15 : (PartialSuffixCosts values dec_values suf_values )) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000)))) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (suf_values)))) -> ((0 <= (Znth k suf_values 0)) /\ ((Znth k suf_values 0) <= 100010000000000)))),
  (Int64Array.full a n values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.full dec n dec_values )
  **  (Int64Array.full pre n pre_values )
  **  (Int64Array.undef_seg suf 0 (i + 1 ) )
  **  (Int64Array.seg suf (i + 1 ) n suf_values )
|--
  “ (i >= 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (((@Zlength Z) (inc_values)) = n) ”
  &&  “ (LeftProfilePrefix values inc_values ) ”
  &&  “ (((@Zlength Z) (dec_values)) = n) ”
  &&  “ (RightProfileSuffix values dec_values ) ”
  &&  “ (((@Zlength Z) (pre_values)) = n) ”
  &&  “ (PrefixCosts values inc_values pre_values ) ”
  &&  “ ((-1) <= i) ”
  &&  “ (i <= (n - 2 )) ”
  &&  “ (((@Zlength Z) (suf_values)) = ((n - i ) - 1 )) ”
  &&  “ (PartialSuffixCosts values dec_values suf_values ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (suf_values)))) -> ((0 <= (Znth k suf_values 0)) /\ ((Znth k suf_values 0) <= 100010000000000))) ”
  &&  (((suf + ((i + 1 ) * sizeof(INT64)))) # Int64  |-> (Znth ((i + 1 ) - (i + 1 ) ) suf_values 0))
  **  (Int64Array.missing_i suf (i + 1 ) (i + 1 ) n suf_values )
  **  (Int64Array.full a n values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.full dec n dec_values )
  **  (Int64Array.full pre n pre_values )
  **  (Int64Array.undef_seg suf 0 (i + 1 ) )
.

Definition solver_partial_solve_wit_28 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (pre_values: (@list Z)) (suf_values: (@list Z)) (i: Z)  (PreH1 : (i >= 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH6 : (((@Zlength Z) (inc_values)) = n)) (PreH7 : (LeftProfilePrefix values inc_values )) (PreH8 : (((@Zlength Z) (dec_values)) = n)) (PreH9 : (RightProfileSuffix values dec_values )) (PreH10 : (((@Zlength Z) (pre_values)) = n)) (PreH11 : (PrefixCosts values inc_values pre_values )) (PreH12 : ((-1) <= i)) (PreH13 : (i <= (n - 2 ))) (PreH14 : (((@Zlength Z) (suf_values)) = ((n - i ) - 1 ))) (PreH15 : (PartialSuffixCosts values dec_values suf_values )) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000)))) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (suf_values)))) -> ((0 <= (Znth k suf_values 0)) /\ ((Znth k suf_values 0) <= 100010000000000)))),
  (Int64Array.seg suf (i + 1 ) n suf_values )
  **  (Int64Array.full a n values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.full dec n dec_values )
  **  (Int64Array.full pre n pre_values )
  **  (Int64Array.undef_seg suf 0 (i + 1 ) )
|--
  “ (i >= 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (((@Zlength Z) (inc_values)) = n) ”
  &&  “ (LeftProfilePrefix values inc_values ) ”
  &&  “ (((@Zlength Z) (dec_values)) = n) ”
  &&  “ (RightProfileSuffix values dec_values ) ”
  &&  “ (((@Zlength Z) (pre_values)) = n) ”
  &&  “ (PrefixCosts values inc_values pre_values ) ”
  &&  “ ((-1) <= i) ”
  &&  “ (i <= (n - 2 )) ”
  &&  “ (((@Zlength Z) (suf_values)) = ((n - i ) - 1 )) ”
  &&  “ (PartialSuffixCosts values dec_values suf_values ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (suf_values)))) -> ((0 <= (Znth k suf_values 0)) /\ ((Znth k suf_values 0) <= 100010000000000))) ”
  &&  (((dec + (i * sizeof(INT64)))) # Int64  |-> (Znth i dec_values 0))
  **  (Int64Array.missing_i dec i 0 n dec_values )
  **  (Int64Array.seg suf (i + 1 ) n suf_values )
  **  (Int64Array.full a n values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.full pre n pre_values )
  **  (Int64Array.undef_seg suf 0 (i + 1 ) )
.

Definition solver_partial_solve_wit_29 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (pre_values: (@list Z)) (suf_values: (@list Z)) (i: Z)  (PreH1 : (i >= 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH6 : (((@Zlength Z) (inc_values)) = n)) (PreH7 : (LeftProfilePrefix values inc_values )) (PreH8 : (((@Zlength Z) (dec_values)) = n)) (PreH9 : (RightProfileSuffix values dec_values )) (PreH10 : (((@Zlength Z) (pre_values)) = n)) (PreH11 : (PrefixCosts values inc_values pre_values )) (PreH12 : ((-1) <= i)) (PreH13 : (i <= (n - 2 ))) (PreH14 : (((@Zlength Z) (suf_values)) = ((n - i ) - 1 ))) (PreH15 : (PartialSuffixCosts values dec_values suf_values )) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000)))) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (suf_values)))) -> ((0 <= (Znth k suf_values 0)) /\ ((Znth k suf_values 0) <= 100010000000000)))),
  (Int64Array.full dec n dec_values )
  **  (Int64Array.seg suf (i + 1 ) n suf_values )
  **  (Int64Array.full a n values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.full pre n pre_values )
  **  (Int64Array.undef_seg suf 0 (i + 1 ) )
|--
  “ (i >= 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (((@Zlength Z) (inc_values)) = n) ”
  &&  “ (LeftProfilePrefix values inc_values ) ”
  &&  “ (((@Zlength Z) (dec_values)) = n) ”
  &&  “ (RightProfileSuffix values dec_values ) ”
  &&  “ (((@Zlength Z) (pre_values)) = n) ”
  &&  “ (PrefixCosts values inc_values pre_values ) ”
  &&  “ ((-1) <= i) ”
  &&  “ (i <= (n - 2 )) ”
  &&  “ (((@Zlength Z) (suf_values)) = ((n - i ) - 1 )) ”
  &&  “ (PartialSuffixCosts values dec_values suf_values ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (suf_values)))) -> ((0 <= (Znth k suf_values 0)) /\ ((Znth k suf_values 0) <= 100010000000000))) ”
  &&  (((a + (i * sizeof(INT64)))) # Int64  |-> (Znth i values 0))
  **  (Int64Array.missing_i a i 0 n values )
  **  (Int64Array.full dec n dec_values )
  **  (Int64Array.seg suf (i + 1 ) n suf_values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.full pre n pre_values )
  **  (Int64Array.undef_seg suf 0 (i + 1 ) )
.

Definition solver_partial_solve_wit_30 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (pre_values: (@list Z)) (suf_values: (@list Z)) (i: Z)  (PreH1 : (i >= 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH6 : (((@Zlength Z) (inc_values)) = n)) (PreH7 : (LeftProfilePrefix values inc_values )) (PreH8 : (((@Zlength Z) (dec_values)) = n)) (PreH9 : (RightProfileSuffix values dec_values )) (PreH10 : (((@Zlength Z) (pre_values)) = n)) (PreH11 : (PrefixCosts values inc_values pre_values )) (PreH12 : ((-1) <= i)) (PreH13 : (i <= (n - 2 ))) (PreH14 : (((@Zlength Z) (suf_values)) = ((n - i ) - 1 ))) (PreH15 : (PartialSuffixCosts values dec_values suf_values )) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000)))) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (suf_values)))) -> ((0 <= (Znth k suf_values 0)) /\ ((Znth k suf_values 0) <= 100010000000000)))),
  (Int64Array.full a n values )
  **  (Int64Array.full dec n dec_values )
  **  (Int64Array.seg suf (i + 1 ) n suf_values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.full pre n pre_values )
  **  (Int64Array.undef_seg suf 0 (i + 1 ) )
|--
  “ (i >= 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (((@Zlength Z) (inc_values)) = n) ”
  &&  “ (LeftProfilePrefix values inc_values ) ”
  &&  “ (((@Zlength Z) (dec_values)) = n) ”
  &&  “ (RightProfileSuffix values dec_values ) ”
  &&  “ (((@Zlength Z) (pre_values)) = n) ”
  &&  “ (PrefixCosts values inc_values pre_values ) ”
  &&  “ ((-1) <= i) ”
  &&  “ (i <= (n - 2 )) ”
  &&  “ (((@Zlength Z) (suf_values)) = ((n - i ) - 1 )) ”
  &&  “ (PartialSuffixCosts values dec_values suf_values ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (suf_values)))) -> ((0 <= (Znth k suf_values 0)) /\ ((Znth k suf_values 0) <= 100010000000000))) ”
  &&  (((suf + (i * sizeof(INT64)))) # Int64  |->_)
  **  (Int64Array.undef_missing_i suf i 0 (i + 1 ) )
  **  (Int64Array.full a n values )
  **  (Int64Array.full dec n dec_values )
  **  (Int64Array.seg suf (i + 1 ) n suf_values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.full pre n pre_values )
.

Definition solver_partial_solve_wit_31 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (pre_values: (@list Z)) (suf_values: (@list Z)) (i: Z) (best: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH6 : (((@Zlength Z) (inc_values)) = n)) (PreH7 : (LeftProfilePrefix values inc_values )) (PreH8 : (((@Zlength Z) (dec_values)) = n)) (PreH9 : (RightProfileSuffix values dec_values )) (PreH10 : (((@Zlength Z) (pre_values)) = n)) (PreH11 : (PrefixCosts values inc_values pre_values )) (PreH12 : (((@Zlength Z) (suf_values)) = n)) (PreH13 : (SuffixCosts values dec_values suf_values )) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best )) (PreH17 : ((-1) <= best)) (PreH18 : (best <= 200020000000000)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000)) /\ (0 <= (Znth k suf_values 0))) /\ ((Znth k suf_values 0) <= 100010000000000)))),
  (Int64Array.full a n values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.full dec n dec_values )
  **  (Int64Array.full pre n pre_values )
  **  (Int64Array.full suf n suf_values )
|--
  “ (i < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (((@Zlength Z) (inc_values)) = n) ”
  &&  “ (LeftProfilePrefix values inc_values ) ”
  &&  “ (((@Zlength Z) (dec_values)) = n) ”
  &&  “ (RightProfileSuffix values dec_values ) ”
  &&  “ (((@Zlength Z) (pre_values)) = n) ”
  &&  “ (PrefixCosts values inc_values pre_values ) ”
  &&  “ (((@Zlength Z) (suf_values)) = n) ”
  &&  “ (SuffixCosts values dec_values suf_values ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (BestPeakPrefix values inc_values dec_values pre_values suf_values i best ) ”
  &&  “ ((-1) <= best) ”
  &&  “ (best <= 200020000000000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000)) /\ (0 <= (Znth k suf_values 0))) /\ ((Znth k suf_values 0) <= 100010000000000))) ”
  &&  (((inc + (i * sizeof(INT64)))) # Int64  |-> (Znth i inc_values 0))
  **  (Int64Array.missing_i inc i 0 n inc_values )
  **  (Int64Array.full a n values )
  **  (Int64Array.full dec n dec_values )
  **  (Int64Array.full pre n pre_values )
  **  (Int64Array.full suf n suf_values )
.

Definition solver_partial_solve_wit_32 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (pre_values: (@list Z)) (suf_values: (@list Z)) (i: Z) (best: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH6 : (((@Zlength Z) (inc_values)) = n)) (PreH7 : (LeftProfilePrefix values inc_values )) (PreH8 : (((@Zlength Z) (dec_values)) = n)) (PreH9 : (RightProfileSuffix values dec_values )) (PreH10 : (((@Zlength Z) (pre_values)) = n)) (PreH11 : (PrefixCosts values inc_values pre_values )) (PreH12 : (((@Zlength Z) (suf_values)) = n)) (PreH13 : (SuffixCosts values dec_values suf_values )) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best )) (PreH17 : ((-1) <= best)) (PreH18 : (best <= 200020000000000)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000)) /\ (0 <= (Znth k suf_values 0))) /\ ((Znth k suf_values 0) <= 100010000000000)))),
  (Int64Array.full inc n inc_values )
  **  (Int64Array.full a n values )
  **  (Int64Array.full dec n dec_values )
  **  (Int64Array.full pre n pre_values )
  **  (Int64Array.full suf n suf_values )
|--
  “ (i < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (((@Zlength Z) (inc_values)) = n) ”
  &&  “ (LeftProfilePrefix values inc_values ) ”
  &&  “ (((@Zlength Z) (dec_values)) = n) ”
  &&  “ (RightProfileSuffix values dec_values ) ”
  &&  “ (((@Zlength Z) (pre_values)) = n) ”
  &&  “ (PrefixCosts values inc_values pre_values ) ”
  &&  “ (((@Zlength Z) (suf_values)) = n) ”
  &&  “ (SuffixCosts values dec_values suf_values ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (BestPeakPrefix values inc_values dec_values pre_values suf_values i best ) ”
  &&  “ ((-1) <= best) ”
  &&  “ (best <= 200020000000000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000)) /\ (0 <= (Znth k suf_values 0))) /\ ((Znth k suf_values 0) <= 100010000000000))) ”
  &&  (((dec + (i * sizeof(INT64)))) # Int64  |-> (Znth i dec_values 0))
  **  (Int64Array.missing_i dec i 0 n dec_values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.full a n values )
  **  (Int64Array.full pre n pre_values )
  **  (Int64Array.full suf n suf_values )
.

Definition solver_partial_solve_wit_33 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (pre_values: (@list Z)) (suf_values: (@list Z)) (i: Z) (best: Z)  (PreH1 : ((Znth i inc_values 0) > (Znth i dec_values 0))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH7 : (((@Zlength Z) (inc_values)) = n)) (PreH8 : (LeftProfilePrefix values inc_values )) (PreH9 : (((@Zlength Z) (dec_values)) = n)) (PreH10 : (RightProfileSuffix values dec_values )) (PreH11 : (((@Zlength Z) (pre_values)) = n)) (PreH12 : (PrefixCosts values inc_values pre_values )) (PreH13 : (((@Zlength Z) (suf_values)) = n)) (PreH14 : (SuffixCosts values dec_values suf_values )) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best )) (PreH18 : ((-1) <= best)) (PreH19 : (best <= 200020000000000)) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000)) /\ (0 <= (Znth k suf_values 0))) /\ ((Znth k suf_values 0) <= 100010000000000)))),
  (Int64Array.full dec n dec_values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.full a n values )
  **  (Int64Array.full pre n pre_values )
  **  (Int64Array.full suf n suf_values )
|--
  “ ((Znth i inc_values 0) > (Znth i dec_values 0)) ”
  &&  “ (i < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (((@Zlength Z) (inc_values)) = n) ”
  &&  “ (LeftProfilePrefix values inc_values ) ”
  &&  “ (((@Zlength Z) (dec_values)) = n) ”
  &&  “ (RightProfileSuffix values dec_values ) ”
  &&  “ (((@Zlength Z) (pre_values)) = n) ”
  &&  “ (PrefixCosts values inc_values pre_values ) ”
  &&  “ (((@Zlength Z) (suf_values)) = n) ”
  &&  “ (SuffixCosts values dec_values suf_values ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (BestPeakPrefix values inc_values dec_values pre_values suf_values i best ) ”
  &&  “ ((-1) <= best) ”
  &&  “ (best <= 200020000000000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000)) /\ (0 <= (Znth k suf_values 0))) /\ ((Znth k suf_values 0) <= 100010000000000))) ”
  &&  (((inc + (i * sizeof(INT64)))) # Int64  |-> (Znth i inc_values 0))
  **  (Int64Array.missing_i inc i 0 n inc_values )
  **  (Int64Array.full dec n dec_values )
  **  (Int64Array.full a n values )
  **  (Int64Array.full pre n pre_values )
  **  (Int64Array.full suf n suf_values )
.

Definition solver_partial_solve_wit_34 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (pre_values: (@list Z)) (suf_values: (@list Z)) (i: Z) (best: Z)  (PreH1 : ((Znth i inc_values 0) <= (Znth i dec_values 0))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH7 : (((@Zlength Z) (inc_values)) = n)) (PreH8 : (LeftProfilePrefix values inc_values )) (PreH9 : (((@Zlength Z) (dec_values)) = n)) (PreH10 : (RightProfileSuffix values dec_values )) (PreH11 : (((@Zlength Z) (pre_values)) = n)) (PreH12 : (PrefixCosts values inc_values pre_values )) (PreH13 : (((@Zlength Z) (suf_values)) = n)) (PreH14 : (SuffixCosts values dec_values suf_values )) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best )) (PreH18 : ((-1) <= best)) (PreH19 : (best <= 200020000000000)) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000)) /\ (0 <= (Znth k suf_values 0))) /\ ((Znth k suf_values 0) <= 100010000000000)))),
  (Int64Array.full dec n dec_values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.full a n values )
  **  (Int64Array.full pre n pre_values )
  **  (Int64Array.full suf n suf_values )
|--
  “ ((Znth i inc_values 0) <= (Znth i dec_values 0)) ”
  &&  “ (i < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (((@Zlength Z) (inc_values)) = n) ”
  &&  “ (LeftProfilePrefix values inc_values ) ”
  &&  “ (((@Zlength Z) (dec_values)) = n) ”
  &&  “ (RightProfileSuffix values dec_values ) ”
  &&  “ (((@Zlength Z) (pre_values)) = n) ”
  &&  “ (PrefixCosts values inc_values pre_values ) ”
  &&  “ (((@Zlength Z) (suf_values)) = n) ”
  &&  “ (SuffixCosts values dec_values suf_values ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (BestPeakPrefix values inc_values dec_values pre_values suf_values i best ) ”
  &&  “ ((-1) <= best) ”
  &&  “ (best <= 200020000000000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000)) /\ (0 <= (Znth k suf_values 0))) /\ ((Znth k suf_values 0) <= 100010000000000))) ”
  &&  (((dec + (i * sizeof(INT64)))) # Int64  |-> (Znth i dec_values 0))
  **  (Int64Array.missing_i dec i 0 n dec_values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.full a n values )
  **  (Int64Array.full pre n pre_values )
  **  (Int64Array.full suf n suf_values )
.

Definition solver_partial_solve_wit_35 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (pre_values: (@list Z)) (suf_values: (@list Z)) (i: Z) (best: Z)  (PreH1 : ((Znth i inc_values 0) > (Znth i dec_values 0))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH7 : (((@Zlength Z) (inc_values)) = n)) (PreH8 : (LeftProfilePrefix values inc_values )) (PreH9 : (((@Zlength Z) (dec_values)) = n)) (PreH10 : (RightProfileSuffix values dec_values )) (PreH11 : (((@Zlength Z) (pre_values)) = n)) (PreH12 : (PrefixCosts values inc_values pre_values )) (PreH13 : (((@Zlength Z) (suf_values)) = n)) (PreH14 : (SuffixCosts values dec_values suf_values )) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best )) (PreH18 : ((-1) <= best)) (PreH19 : (best <= 200020000000000)) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000)) /\ (0 <= (Znth k suf_values 0))) /\ ((Znth k suf_values 0) <= 100010000000000)))),
  (Int64Array.full inc n inc_values )
  **  (Int64Array.full dec n dec_values )
  **  (Int64Array.full a n values )
  **  (Int64Array.full pre n pre_values )
  **  (Int64Array.full suf n suf_values )
|--
  “ ((Znth i inc_values 0) > (Znth i dec_values 0)) ”
  &&  “ (i < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (((@Zlength Z) (inc_values)) = n) ”
  &&  “ (LeftProfilePrefix values inc_values ) ”
  &&  “ (((@Zlength Z) (dec_values)) = n) ”
  &&  “ (RightProfileSuffix values dec_values ) ”
  &&  “ (((@Zlength Z) (pre_values)) = n) ”
  &&  “ (PrefixCosts values inc_values pre_values ) ”
  &&  “ (((@Zlength Z) (suf_values)) = n) ”
  &&  “ (SuffixCosts values dec_values suf_values ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (BestPeakPrefix values inc_values dec_values pre_values suf_values i best ) ”
  &&  “ ((-1) <= best) ”
  &&  “ (best <= 200020000000000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000)) /\ (0 <= (Znth k suf_values 0))) /\ ((Znth k suf_values 0) <= 100010000000000))) ”
  &&  (((pre + (i * sizeof(INT64)))) # Int64  |-> (Znth i pre_values 0))
  **  (Int64Array.missing_i pre i 0 n pre_values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.full dec n dec_values )
  **  (Int64Array.full a n values )
  **  (Int64Array.full suf n suf_values )
.

Definition solver_partial_solve_wit_36 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (pre_values: (@list Z)) (suf_values: (@list Z)) (i: Z) (best: Z)  (PreH1 : ((Znth i inc_values 0) > (Znth i dec_values 0))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH7 : (((@Zlength Z) (inc_values)) = n)) (PreH8 : (LeftProfilePrefix values inc_values )) (PreH9 : (((@Zlength Z) (dec_values)) = n)) (PreH10 : (RightProfileSuffix values dec_values )) (PreH11 : (((@Zlength Z) (pre_values)) = n)) (PreH12 : (PrefixCosts values inc_values pre_values )) (PreH13 : (((@Zlength Z) (suf_values)) = n)) (PreH14 : (SuffixCosts values dec_values suf_values )) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best )) (PreH18 : ((-1) <= best)) (PreH19 : (best <= 200020000000000)) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000)) /\ (0 <= (Znth k suf_values 0))) /\ ((Znth k suf_values 0) <= 100010000000000)))),
  (Int64Array.full pre n pre_values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.full dec n dec_values )
  **  (Int64Array.full a n values )
  **  (Int64Array.full suf n suf_values )
|--
  “ ((Znth i inc_values 0) > (Znth i dec_values 0)) ”
  &&  “ (i < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (((@Zlength Z) (inc_values)) = n) ”
  &&  “ (LeftProfilePrefix values inc_values ) ”
  &&  “ (((@Zlength Z) (dec_values)) = n) ”
  &&  “ (RightProfileSuffix values dec_values ) ”
  &&  “ (((@Zlength Z) (pre_values)) = n) ”
  &&  “ (PrefixCosts values inc_values pre_values ) ”
  &&  “ (((@Zlength Z) (suf_values)) = n) ”
  &&  “ (SuffixCosts values dec_values suf_values ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (BestPeakPrefix values inc_values dec_values pre_values suf_values i best ) ”
  &&  “ ((-1) <= best) ”
  &&  “ (best <= 200020000000000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000)) /\ (0 <= (Znth k suf_values 0))) /\ ((Znth k suf_values 0) <= 100010000000000))) ”
  &&  (((suf + (i * sizeof(INT64)))) # Int64  |-> (Znth i suf_values 0))
  **  (Int64Array.missing_i suf i 0 n suf_values )
  **  (Int64Array.full pre n pre_values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.full dec n dec_values )
  **  (Int64Array.full a n values )
.

Definition solver_partial_solve_wit_37 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (pre_values: (@list Z)) (suf_values: (@list Z)) (i: Z) (best: Z)  (PreH1 : ((Znth i inc_values 0) > (Znth i dec_values 0))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH7 : (((@Zlength Z) (inc_values)) = n)) (PreH8 : (LeftProfilePrefix values inc_values )) (PreH9 : (((@Zlength Z) (dec_values)) = n)) (PreH10 : (RightProfileSuffix values dec_values )) (PreH11 : (((@Zlength Z) (pre_values)) = n)) (PreH12 : (PrefixCosts values inc_values pre_values )) (PreH13 : (((@Zlength Z) (suf_values)) = n)) (PreH14 : (SuffixCosts values dec_values suf_values )) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best )) (PreH18 : ((-1) <= best)) (PreH19 : (best <= 200020000000000)) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000)) /\ (0 <= (Znth k suf_values 0))) /\ ((Znth k suf_values 0) <= 100010000000000)))),
  (Int64Array.full suf n suf_values )
  **  (Int64Array.full pre n pre_values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.full dec n dec_values )
  **  (Int64Array.full a n values )
|--
  “ ((Znth i inc_values 0) > (Znth i dec_values 0)) ”
  &&  “ (i < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (((@Zlength Z) (inc_values)) = n) ”
  &&  “ (LeftProfilePrefix values inc_values ) ”
  &&  “ (((@Zlength Z) (dec_values)) = n) ”
  &&  “ (RightProfileSuffix values dec_values ) ”
  &&  “ (((@Zlength Z) (pre_values)) = n) ”
  &&  “ (PrefixCosts values inc_values pre_values ) ”
  &&  “ (((@Zlength Z) (suf_values)) = n) ”
  &&  “ (SuffixCosts values dec_values suf_values ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (BestPeakPrefix values inc_values dec_values pre_values suf_values i best ) ”
  &&  “ ((-1) <= best) ”
  &&  “ (best <= 200020000000000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000)) /\ (0 <= (Znth k suf_values 0))) /\ ((Znth k suf_values 0) <= 100010000000000))) ”
  &&  (((inc + (i * sizeof(INT64)))) # Int64  |-> (Znth i inc_values 0))
  **  (Int64Array.missing_i inc i 0 n inc_values )
  **  (Int64Array.full suf n suf_values )
  **  (Int64Array.full pre n pre_values )
  **  (Int64Array.full dec n dec_values )
  **  (Int64Array.full a n values )
.

Definition solver_partial_solve_wit_38 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (pre_values: (@list Z)) (suf_values: (@list Z)) (i: Z) (best: Z)  (PreH1 : ((Znth i inc_values 0) > (Znth i dec_values 0))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH7 : (((@Zlength Z) (inc_values)) = n)) (PreH8 : (LeftProfilePrefix values inc_values )) (PreH9 : (((@Zlength Z) (dec_values)) = n)) (PreH10 : (RightProfileSuffix values dec_values )) (PreH11 : (((@Zlength Z) (pre_values)) = n)) (PreH12 : (PrefixCosts values inc_values pre_values )) (PreH13 : (((@Zlength Z) (suf_values)) = n)) (PreH14 : (SuffixCosts values dec_values suf_values )) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best )) (PreH18 : ((-1) <= best)) (PreH19 : (best <= 200020000000000)) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000)) /\ (0 <= (Znth k suf_values 0))) /\ ((Znth k suf_values 0) <= 100010000000000)))),
  (Int64Array.full inc n inc_values )
  **  (Int64Array.full suf n suf_values )
  **  (Int64Array.full pre n pre_values )
  **  (Int64Array.full dec n dec_values )
  **  (Int64Array.full a n values )
|--
  “ ((Znth i inc_values 0) > (Znth i dec_values 0)) ”
  &&  “ (i < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (((@Zlength Z) (inc_values)) = n) ”
  &&  “ (LeftProfilePrefix values inc_values ) ”
  &&  “ (((@Zlength Z) (dec_values)) = n) ”
  &&  “ (RightProfileSuffix values dec_values ) ”
  &&  “ (((@Zlength Z) (pre_values)) = n) ”
  &&  “ (PrefixCosts values inc_values pre_values ) ”
  &&  “ (((@Zlength Z) (suf_values)) = n) ”
  &&  “ (SuffixCosts values dec_values suf_values ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (BestPeakPrefix values inc_values dec_values pre_values suf_values i best ) ”
  &&  “ ((-1) <= best) ”
  &&  “ (best <= 200020000000000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000)) /\ (0 <= (Znth k suf_values 0))) /\ ((Znth k suf_values 0) <= 100010000000000))) ”
  &&  (((a + (i * sizeof(INT64)))) # Int64  |-> (Znth i values 0))
  **  (Int64Array.missing_i a i 0 n values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.full suf n suf_values )
  **  (Int64Array.full pre n pre_values )
  **  (Int64Array.full dec n dec_values )
.

Definition solver_partial_solve_wit_39 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (pre_values: (@list Z)) (suf_values: (@list Z)) (i: Z) (best: Z)  (PreH1 : ((Znth i inc_values 0) > (Znth i dec_values 0))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH7 : (((@Zlength Z) (inc_values)) = n)) (PreH8 : (LeftProfilePrefix values inc_values )) (PreH9 : (((@Zlength Z) (dec_values)) = n)) (PreH10 : (RightProfileSuffix values dec_values )) (PreH11 : (((@Zlength Z) (pre_values)) = n)) (PreH12 : (PrefixCosts values inc_values pre_values )) (PreH13 : (((@Zlength Z) (suf_values)) = n)) (PreH14 : (SuffixCosts values dec_values suf_values )) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best )) (PreH18 : ((-1) <= best)) (PreH19 : (best <= 200020000000000)) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000)) /\ (0 <= (Znth k suf_values 0))) /\ ((Znth k suf_values 0) <= 100010000000000)))),
  (Int64Array.full a n values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.full suf n suf_values )
  **  (Int64Array.full pre n pre_values )
  **  (Int64Array.full dec n dec_values )
|--
  “ ((Znth i inc_values 0) > (Znth i dec_values 0)) ”
  &&  “ (i < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (((@Zlength Z) (inc_values)) = n) ”
  &&  “ (LeftProfilePrefix values inc_values ) ”
  &&  “ (((@Zlength Z) (dec_values)) = n) ”
  &&  “ (RightProfileSuffix values dec_values ) ”
  &&  “ (((@Zlength Z) (pre_values)) = n) ”
  &&  “ (PrefixCosts values inc_values pre_values ) ”
  &&  “ (((@Zlength Z) (suf_values)) = n) ”
  &&  “ (SuffixCosts values dec_values suf_values ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (BestPeakPrefix values inc_values dec_values pre_values suf_values i best ) ”
  &&  “ ((-1) <= best) ”
  &&  “ (best <= 200020000000000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000)) /\ (0 <= (Znth k suf_values 0))) /\ ((Znth k suf_values 0) <= 100010000000000))) ”
  &&  (((dec + (i * sizeof(INT64)))) # Int64  |-> (Znth i dec_values 0))
  **  (Int64Array.missing_i dec i 0 n dec_values )
  **  (Int64Array.full a n values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.full suf n suf_values )
  **  (Int64Array.full pre n pre_values )
.

Definition solver_partial_solve_wit_40 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (pre_values: (@list Z)) (suf_values: (@list Z)) (i: Z) (best: Z)  (PreH1 : ((Znth i inc_values 0) > (Znth i dec_values 0))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH7 : (((@Zlength Z) (inc_values)) = n)) (PreH8 : (LeftProfilePrefix values inc_values )) (PreH9 : (((@Zlength Z) (dec_values)) = n)) (PreH10 : (RightProfileSuffix values dec_values )) (PreH11 : (((@Zlength Z) (pre_values)) = n)) (PreH12 : (PrefixCosts values inc_values pre_values )) (PreH13 : (((@Zlength Z) (suf_values)) = n)) (PreH14 : (SuffixCosts values dec_values suf_values )) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best )) (PreH18 : ((-1) <= best)) (PreH19 : (best <= 200020000000000)) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000)) /\ (0 <= (Znth k suf_values 0))) /\ ((Znth k suf_values 0) <= 100010000000000)))),
  (Int64Array.full dec n dec_values )
  **  (Int64Array.full a n values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.full suf n suf_values )
  **  (Int64Array.full pre n pre_values )
|--
  “ ((Znth i inc_values 0) > (Znth i dec_values 0)) ”
  &&  “ (i < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (((@Zlength Z) (inc_values)) = n) ”
  &&  “ (LeftProfilePrefix values inc_values ) ”
  &&  “ (((@Zlength Z) (dec_values)) = n) ”
  &&  “ (RightProfileSuffix values dec_values ) ”
  &&  “ (((@Zlength Z) (pre_values)) = n) ”
  &&  “ (PrefixCosts values inc_values pre_values ) ”
  &&  “ (((@Zlength Z) (suf_values)) = n) ”
  &&  “ (SuffixCosts values dec_values suf_values ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (BestPeakPrefix values inc_values dec_values pre_values suf_values i best ) ”
  &&  “ ((-1) <= best) ”
  &&  “ (best <= 200020000000000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000)) /\ (0 <= (Znth k suf_values 0))) /\ ((Znth k suf_values 0) <= 100010000000000))) ”
  &&  (((a + (i * sizeof(INT64)))) # Int64  |-> (Znth i values 0))
  **  (Int64Array.missing_i a i 0 n values )
  **  (Int64Array.full dec n dec_values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.full suf n suf_values )
  **  (Int64Array.full pre n pre_values )
.

Definition solver_partial_solve_wit_41 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (pre_values: (@list Z)) (suf_values: (@list Z)) (i: Z) (best: Z)  (PreH1 : ((Znth i inc_values 0) > (Znth i dec_values 0))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH7 : (((@Zlength Z) (inc_values)) = n)) (PreH8 : (LeftProfilePrefix values inc_values )) (PreH9 : (((@Zlength Z) (dec_values)) = n)) (PreH10 : (RightProfileSuffix values dec_values )) (PreH11 : (((@Zlength Z) (pre_values)) = n)) (PreH12 : (PrefixCosts values inc_values pre_values )) (PreH13 : (((@Zlength Z) (suf_values)) = n)) (PreH14 : (SuffixCosts values dec_values suf_values )) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best )) (PreH18 : ((-1) <= best)) (PreH19 : (best <= 200020000000000)) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000)) /\ (0 <= (Znth k suf_values 0))) /\ ((Znth k suf_values 0) <= 100010000000000)))),
  (Int64Array.full a n values )
  **  (Int64Array.full dec n dec_values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.full suf n suf_values )
  **  (Int64Array.full pre n pre_values )
|--
  “ ((Znth i inc_values 0) > (Znth i dec_values 0)) ”
  &&  “ (i < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (((@Zlength Z) (inc_values)) = n) ”
  &&  “ (LeftProfilePrefix values inc_values ) ”
  &&  “ (((@Zlength Z) (dec_values)) = n) ”
  &&  “ (RightProfileSuffix values dec_values ) ”
  &&  “ (((@Zlength Z) (pre_values)) = n) ”
  &&  “ (PrefixCosts values inc_values pre_values ) ”
  &&  “ (((@Zlength Z) (suf_values)) = n) ”
  &&  “ (SuffixCosts values dec_values suf_values ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (BestPeakPrefix values inc_values dec_values pre_values suf_values i best ) ”
  &&  “ ((-1) <= best) ”
  &&  “ (best <= 200020000000000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000)) /\ (0 <= (Znth k suf_values 0))) /\ ((Znth k suf_values 0) <= 100010000000000))) ”
  &&  (((a + (i * sizeof(INT64)))) # Int64  |-> (Znth i values 0))
  **  (Int64Array.missing_i a i 0 n values )
  **  (Int64Array.full dec n dec_values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.full suf n suf_values )
  **  (Int64Array.full pre n pre_values )
.

Definition solver_partial_solve_wit_42 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (pre_values: (@list Z)) (suf_values: (@list Z)) (i: Z) (best: Z)  (PreH1 : ((Znth i inc_values 0) <= (Znth i dec_values 0))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH7 : (((@Zlength Z) (inc_values)) = n)) (PreH8 : (LeftProfilePrefix values inc_values )) (PreH9 : (((@Zlength Z) (dec_values)) = n)) (PreH10 : (RightProfileSuffix values dec_values )) (PreH11 : (((@Zlength Z) (pre_values)) = n)) (PreH12 : (PrefixCosts values inc_values pre_values )) (PreH13 : (((@Zlength Z) (suf_values)) = n)) (PreH14 : (SuffixCosts values dec_values suf_values )) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best )) (PreH18 : ((-1) <= best)) (PreH19 : (best <= 200020000000000)) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000)) /\ (0 <= (Znth k suf_values 0))) /\ ((Znth k suf_values 0) <= 100010000000000)))),
  (Int64Array.full dec n dec_values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.full a n values )
  **  (Int64Array.full pre n pre_values )
  **  (Int64Array.full suf n suf_values )
|--
  “ ((Znth i inc_values 0) <= (Znth i dec_values 0)) ”
  &&  “ (i < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (((@Zlength Z) (inc_values)) = n) ”
  &&  “ (LeftProfilePrefix values inc_values ) ”
  &&  “ (((@Zlength Z) (dec_values)) = n) ”
  &&  “ (RightProfileSuffix values dec_values ) ”
  &&  “ (((@Zlength Z) (pre_values)) = n) ”
  &&  “ (PrefixCosts values inc_values pre_values ) ”
  &&  “ (((@Zlength Z) (suf_values)) = n) ”
  &&  “ (SuffixCosts values dec_values suf_values ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (BestPeakPrefix values inc_values dec_values pre_values suf_values i best ) ”
  &&  “ ((-1) <= best) ”
  &&  “ (best <= 200020000000000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000)) /\ (0 <= (Znth k suf_values 0))) /\ ((Znth k suf_values 0) <= 100010000000000))) ”
  &&  (((pre + (i * sizeof(INT64)))) # Int64  |-> (Znth i pre_values 0))
  **  (Int64Array.missing_i pre i 0 n pre_values )
  **  (Int64Array.full dec n dec_values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.full a n values )
  **  (Int64Array.full suf n suf_values )
.

Definition solver_partial_solve_wit_43 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (pre_values: (@list Z)) (suf_values: (@list Z)) (i: Z) (best: Z)  (PreH1 : ((Znth i inc_values 0) <= (Znth i dec_values 0))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH7 : (((@Zlength Z) (inc_values)) = n)) (PreH8 : (LeftProfilePrefix values inc_values )) (PreH9 : (((@Zlength Z) (dec_values)) = n)) (PreH10 : (RightProfileSuffix values dec_values )) (PreH11 : (((@Zlength Z) (pre_values)) = n)) (PreH12 : (PrefixCosts values inc_values pre_values )) (PreH13 : (((@Zlength Z) (suf_values)) = n)) (PreH14 : (SuffixCosts values dec_values suf_values )) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best )) (PreH18 : ((-1) <= best)) (PreH19 : (best <= 200020000000000)) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000)) /\ (0 <= (Znth k suf_values 0))) /\ ((Znth k suf_values 0) <= 100010000000000)))),
  (Int64Array.full pre n pre_values )
  **  (Int64Array.full dec n dec_values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.full a n values )
  **  (Int64Array.full suf n suf_values )
|--
  “ ((Znth i inc_values 0) <= (Znth i dec_values 0)) ”
  &&  “ (i < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (((@Zlength Z) (inc_values)) = n) ”
  &&  “ (LeftProfilePrefix values inc_values ) ”
  &&  “ (((@Zlength Z) (dec_values)) = n) ”
  &&  “ (RightProfileSuffix values dec_values ) ”
  &&  “ (((@Zlength Z) (pre_values)) = n) ”
  &&  “ (PrefixCosts values inc_values pre_values ) ”
  &&  “ (((@Zlength Z) (suf_values)) = n) ”
  &&  “ (SuffixCosts values dec_values suf_values ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (BestPeakPrefix values inc_values dec_values pre_values suf_values i best ) ”
  &&  “ ((-1) <= best) ”
  &&  “ (best <= 200020000000000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000)) /\ (0 <= (Znth k suf_values 0))) /\ ((Znth k suf_values 0) <= 100010000000000))) ”
  &&  (((suf + (i * sizeof(INT64)))) # Int64  |-> (Znth i suf_values 0))
  **  (Int64Array.missing_i suf i 0 n suf_values )
  **  (Int64Array.full pre n pre_values )
  **  (Int64Array.full dec n dec_values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.full a n values )
.

Definition solver_partial_solve_wit_44 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (pre_values: (@list Z)) (suf_values: (@list Z)) (i: Z) (best: Z)  (PreH1 : ((Znth i inc_values 0) <= (Znth i dec_values 0))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH7 : (((@Zlength Z) (inc_values)) = n)) (PreH8 : (LeftProfilePrefix values inc_values )) (PreH9 : (((@Zlength Z) (dec_values)) = n)) (PreH10 : (RightProfileSuffix values dec_values )) (PreH11 : (((@Zlength Z) (pre_values)) = n)) (PreH12 : (PrefixCosts values inc_values pre_values )) (PreH13 : (((@Zlength Z) (suf_values)) = n)) (PreH14 : (SuffixCosts values dec_values suf_values )) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best )) (PreH18 : ((-1) <= best)) (PreH19 : (best <= 200020000000000)) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000)) /\ (0 <= (Znth k suf_values 0))) /\ ((Znth k suf_values 0) <= 100010000000000)))),
  (Int64Array.full suf n suf_values )
  **  (Int64Array.full pre n pre_values )
  **  (Int64Array.full dec n dec_values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.full a n values )
|--
  “ ((Znth i inc_values 0) <= (Znth i dec_values 0)) ”
  &&  “ (i < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (((@Zlength Z) (inc_values)) = n) ”
  &&  “ (LeftProfilePrefix values inc_values ) ”
  &&  “ (((@Zlength Z) (dec_values)) = n) ”
  &&  “ (RightProfileSuffix values dec_values ) ”
  &&  “ (((@Zlength Z) (pre_values)) = n) ”
  &&  “ (PrefixCosts values inc_values pre_values ) ”
  &&  “ (((@Zlength Z) (suf_values)) = n) ”
  &&  “ (SuffixCosts values dec_values suf_values ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (BestPeakPrefix values inc_values dec_values pre_values suf_values i best ) ”
  &&  “ ((-1) <= best) ”
  &&  “ (best <= 200020000000000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000)) /\ (0 <= (Znth k suf_values 0))) /\ ((Znth k suf_values 0) <= 100010000000000))) ”
  &&  (((inc + (i * sizeof(INT64)))) # Int64  |-> (Znth i inc_values 0))
  **  (Int64Array.missing_i inc i 0 n inc_values )
  **  (Int64Array.full suf n suf_values )
  **  (Int64Array.full pre n pre_values )
  **  (Int64Array.full dec n dec_values )
  **  (Int64Array.full a n values )
.

Definition solver_partial_solve_wit_45 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (pre_values: (@list Z)) (suf_values: (@list Z)) (i: Z) (best: Z)  (PreH1 : ((Znth i inc_values 0) <= (Znth i dec_values 0))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH7 : (((@Zlength Z) (inc_values)) = n)) (PreH8 : (LeftProfilePrefix values inc_values )) (PreH9 : (((@Zlength Z) (dec_values)) = n)) (PreH10 : (RightProfileSuffix values dec_values )) (PreH11 : (((@Zlength Z) (pre_values)) = n)) (PreH12 : (PrefixCosts values inc_values pre_values )) (PreH13 : (((@Zlength Z) (suf_values)) = n)) (PreH14 : (SuffixCosts values dec_values suf_values )) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best )) (PreH18 : ((-1) <= best)) (PreH19 : (best <= 200020000000000)) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000)) /\ (0 <= (Znth k suf_values 0))) /\ ((Znth k suf_values 0) <= 100010000000000)))),
  (Int64Array.full inc n inc_values )
  **  (Int64Array.full suf n suf_values )
  **  (Int64Array.full pre n pre_values )
  **  (Int64Array.full dec n dec_values )
  **  (Int64Array.full a n values )
|--
  “ ((Znth i inc_values 0) <= (Znth i dec_values 0)) ”
  &&  “ (i < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (((@Zlength Z) (inc_values)) = n) ”
  &&  “ (LeftProfilePrefix values inc_values ) ”
  &&  “ (((@Zlength Z) (dec_values)) = n) ”
  &&  “ (RightProfileSuffix values dec_values ) ”
  &&  “ (((@Zlength Z) (pre_values)) = n) ”
  &&  “ (PrefixCosts values inc_values pre_values ) ”
  &&  “ (((@Zlength Z) (suf_values)) = n) ”
  &&  “ (SuffixCosts values dec_values suf_values ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (BestPeakPrefix values inc_values dec_values pre_values suf_values i best ) ”
  &&  “ ((-1) <= best) ”
  &&  “ (best <= 200020000000000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000)) /\ (0 <= (Znth k suf_values 0))) /\ ((Znth k suf_values 0) <= 100010000000000))) ”
  &&  (((a + (i * sizeof(INT64)))) # Int64  |-> (Znth i values 0))
  **  (Int64Array.missing_i a i 0 n values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.full suf n suf_values )
  **  (Int64Array.full pre n pre_values )
  **  (Int64Array.full dec n dec_values )
.

Definition solver_partial_solve_wit_46 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (pre_values: (@list Z)) (suf_values: (@list Z)) (i: Z) (best: Z)  (PreH1 : ((Znth i inc_values 0) <= (Znth i dec_values 0))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH7 : (((@Zlength Z) (inc_values)) = n)) (PreH8 : (LeftProfilePrefix values inc_values )) (PreH9 : (((@Zlength Z) (dec_values)) = n)) (PreH10 : (RightProfileSuffix values dec_values )) (PreH11 : (((@Zlength Z) (pre_values)) = n)) (PreH12 : (PrefixCosts values inc_values pre_values )) (PreH13 : (((@Zlength Z) (suf_values)) = n)) (PreH14 : (SuffixCosts values dec_values suf_values )) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best )) (PreH18 : ((-1) <= best)) (PreH19 : (best <= 200020000000000)) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000)) /\ (0 <= (Znth k suf_values 0))) /\ ((Znth k suf_values 0) <= 100010000000000)))),
  (Int64Array.full a n values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.full suf n suf_values )
  **  (Int64Array.full pre n pre_values )
  **  (Int64Array.full dec n dec_values )
|--
  “ ((Znth i inc_values 0) <= (Znth i dec_values 0)) ”
  &&  “ (i < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (((@Zlength Z) (inc_values)) = n) ”
  &&  “ (LeftProfilePrefix values inc_values ) ”
  &&  “ (((@Zlength Z) (dec_values)) = n) ”
  &&  “ (RightProfileSuffix values dec_values ) ”
  &&  “ (((@Zlength Z) (pre_values)) = n) ”
  &&  “ (PrefixCosts values inc_values pre_values ) ”
  &&  “ (((@Zlength Z) (suf_values)) = n) ”
  &&  “ (SuffixCosts values dec_values suf_values ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (BestPeakPrefix values inc_values dec_values pre_values suf_values i best ) ”
  &&  “ ((-1) <= best) ”
  &&  “ (best <= 200020000000000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000)) /\ (0 <= (Znth k suf_values 0))) /\ ((Znth k suf_values 0) <= 100010000000000))) ”
  &&  (((dec + (i * sizeof(INT64)))) # Int64  |-> (Znth i dec_values 0))
  **  (Int64Array.missing_i dec i 0 n dec_values )
  **  (Int64Array.full a n values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.full suf n suf_values )
  **  (Int64Array.full pre n pre_values )
.

Definition solver_partial_solve_wit_47 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (pre_values: (@list Z)) (suf_values: (@list Z)) (i: Z) (best: Z)  (PreH1 : ((Znth i inc_values 0) <= (Znth i dec_values 0))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH7 : (((@Zlength Z) (inc_values)) = n)) (PreH8 : (LeftProfilePrefix values inc_values )) (PreH9 : (((@Zlength Z) (dec_values)) = n)) (PreH10 : (RightProfileSuffix values dec_values )) (PreH11 : (((@Zlength Z) (pre_values)) = n)) (PreH12 : (PrefixCosts values inc_values pre_values )) (PreH13 : (((@Zlength Z) (suf_values)) = n)) (PreH14 : (SuffixCosts values dec_values suf_values )) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best )) (PreH18 : ((-1) <= best)) (PreH19 : (best <= 200020000000000)) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000)) /\ (0 <= (Znth k suf_values 0))) /\ ((Znth k suf_values 0) <= 100010000000000)))),
  (Int64Array.full dec n dec_values )
  **  (Int64Array.full a n values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.full suf n suf_values )
  **  (Int64Array.full pre n pre_values )
|--
  “ ((Znth i inc_values 0) <= (Znth i dec_values 0)) ”
  &&  “ (i < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (((@Zlength Z) (inc_values)) = n) ”
  &&  “ (LeftProfilePrefix values inc_values ) ”
  &&  “ (((@Zlength Z) (dec_values)) = n) ”
  &&  “ (RightProfileSuffix values dec_values ) ”
  &&  “ (((@Zlength Z) (pre_values)) = n) ”
  &&  “ (PrefixCosts values inc_values pre_values ) ”
  &&  “ (((@Zlength Z) (suf_values)) = n) ”
  &&  “ (SuffixCosts values dec_values suf_values ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (BestPeakPrefix values inc_values dec_values pre_values suf_values i best ) ”
  &&  “ ((-1) <= best) ”
  &&  “ (best <= 200020000000000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000)) /\ (0 <= (Znth k suf_values 0))) /\ ((Znth k suf_values 0) <= 100010000000000))) ”
  &&  (((a + (i * sizeof(INT64)))) # Int64  |-> (Znth i values 0))
  **  (Int64Array.missing_i a i 0 n values )
  **  (Int64Array.full dec n dec_values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.full suf n suf_values )
  **  (Int64Array.full pre n pre_values )
.

Definition solver_partial_solve_wit_48 :=
forall (values: (@list Z)) (a: Z) (n: Z) (inc: Z) (dec: Z) (pre: Z) (suf: Z) (inc_values: (@list Z)) (dec_values: (@list Z)) (pre_values: (@list Z)) (suf_values: (@list Z)) (i: Z) (best: Z)  (PreH1 : ((Znth i inc_values 0) <= (Znth i dec_values 0))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH7 : (((@Zlength Z) (inc_values)) = n)) (PreH8 : (LeftProfilePrefix values inc_values )) (PreH9 : (((@Zlength Z) (dec_values)) = n)) (PreH10 : (RightProfileSuffix values dec_values )) (PreH11 : (((@Zlength Z) (pre_values)) = n)) (PreH12 : (PrefixCosts values inc_values pre_values )) (PreH13 : (((@Zlength Z) (suf_values)) = n)) (PreH14 : (SuffixCosts values dec_values suf_values )) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best )) (PreH18 : ((-1) <= best)) (PreH19 : (best <= 200020000000000)) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000)) /\ (0 <= (Znth k suf_values 0))) /\ ((Znth k suf_values 0) <= 100010000000000)))),
  (Int64Array.full a n values )
  **  (Int64Array.full dec n dec_values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.full suf n suf_values )
  **  (Int64Array.full pre n pre_values )
|--
  “ ((Znth i inc_values 0) <= (Znth i dec_values 0)) ”
  &&  “ (i < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (((@Zlength Z) (inc_values)) = n) ”
  &&  “ (LeftProfilePrefix values inc_values ) ”
  &&  “ (((@Zlength Z) (dec_values)) = n) ”
  &&  “ (RightProfileSuffix values dec_values ) ”
  &&  “ (((@Zlength Z) (pre_values)) = n) ”
  &&  “ (PrefixCosts values inc_values pre_values ) ”
  &&  “ (((@Zlength Z) (suf_values)) = n) ”
  &&  “ (SuffixCosts values dec_values suf_values ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (BestPeakPrefix values inc_values dec_values pre_values suf_values i best ) ”
  &&  “ ((-1) <= best) ”
  &&  “ (best <= 200020000000000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((((1 <= (Znth k inc_values 0)) /\ ((Znth k inc_values 0) <= 1000100000)) /\ (1 <= (Znth k dec_values 0))) /\ ((Znth k dec_values 0) <= 1000100000)) /\ (0 <= (Znth k pre_values 0))) /\ ((Znth k pre_values 0) <= 100010000000000)) /\ (0 <= (Znth k suf_values 0))) /\ ((Znth k suf_values 0) <= 100010000000000))) ”
  &&  (((a + (i * sizeof(INT64)))) # Int64  |-> (Znth i values 0))
  **  (Int64Array.missing_i a i 0 n values )
  **  (Int64Array.full dec n dec_values )
  **  (Int64Array.full inc n inc_values )
  **  (Int64Array.full suf n suf_values )
  **  (Int64Array.full pre n pre_values )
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
Axiom proof_of_solver_safety_wit_11 : solver_safety_wit_11.
Axiom proof_of_solver_safety_wit_12 : solver_safety_wit_12.
Axiom proof_of_solver_safety_wit_13 : solver_safety_wit_13.
Axiom proof_of_solver_safety_wit_14 : solver_safety_wit_14.
Axiom proof_of_solver_safety_wit_15 : solver_safety_wit_15.
Axiom proof_of_solver_safety_wit_16 : solver_safety_wit_16.
Axiom proof_of_solver_safety_wit_17 : solver_safety_wit_17.
Axiom proof_of_solver_safety_wit_18 : solver_safety_wit_18.
Axiom proof_of_solver_safety_wit_19 : solver_safety_wit_19.
Axiom proof_of_solver_safety_wit_20 : solver_safety_wit_20.
Axiom proof_of_solver_safety_wit_21 : solver_safety_wit_21.
Axiom proof_of_solver_safety_wit_22 : solver_safety_wit_22.
Axiom proof_of_solver_safety_wit_23 : solver_safety_wit_23.
Axiom proof_of_solver_safety_wit_24 : solver_safety_wit_24.
Axiom proof_of_solver_safety_wit_25 : solver_safety_wit_25.
Axiom proof_of_solver_safety_wit_26 : solver_safety_wit_26.
Axiom proof_of_solver_safety_wit_27 : solver_safety_wit_27.
Axiom proof_of_solver_safety_wit_28 : solver_safety_wit_28.
Axiom proof_of_solver_safety_wit_29 : solver_safety_wit_29.
Axiom proof_of_solver_safety_wit_30 : solver_safety_wit_30.
Axiom proof_of_solver_safety_wit_31 : solver_safety_wit_31.
Axiom proof_of_solver_safety_wit_32 : solver_safety_wit_32.
Axiom proof_of_solver_safety_wit_33 : solver_safety_wit_33.
Axiom proof_of_solver_safety_wit_34 : solver_safety_wit_34.
Axiom proof_of_solver_safety_wit_35 : solver_safety_wit_35.
Axiom proof_of_solver_safety_wit_36 : solver_safety_wit_36.
Axiom proof_of_solver_safety_wit_37 : solver_safety_wit_37.
Axiom proof_of_solver_safety_wit_38 : solver_safety_wit_38.
Axiom proof_of_solver_safety_wit_39 : solver_safety_wit_39.
Axiom proof_of_solver_safety_wit_40 : solver_safety_wit_40.
Axiom proof_of_solver_safety_wit_41 : solver_safety_wit_41.
Axiom proof_of_solver_safety_wit_42 : solver_safety_wit_42.
Axiom proof_of_solver_safety_wit_43 : solver_safety_wit_43.
Axiom proof_of_solver_safety_wit_44 : solver_safety_wit_44.
Axiom proof_of_solver_safety_wit_45 : solver_safety_wit_45.
Axiom proof_of_solver_safety_wit_46 : solver_safety_wit_46.
Axiom proof_of_solver_safety_wit_47 : solver_safety_wit_47.
Axiom proof_of_solver_safety_wit_48 : solver_safety_wit_48.
Axiom proof_of_solver_safety_wit_49 : solver_safety_wit_49.
Axiom proof_of_solver_safety_wit_50 : solver_safety_wit_50.
Axiom proof_of_solver_safety_wit_51 : solver_safety_wit_51.
Axiom proof_of_solver_safety_wit_52 : solver_safety_wit_52.
Axiom proof_of_solver_safety_wit_53 : solver_safety_wit_53.
Axiom proof_of_solver_safety_wit_54 : solver_safety_wit_54.
Axiom proof_of_solver_safety_wit_55 : solver_safety_wit_55.
Axiom proof_of_solver_safety_wit_56 : solver_safety_wit_56.
Axiom proof_of_solver_safety_wit_57 : solver_safety_wit_57.
Axiom proof_of_solver_safety_wit_58 : solver_safety_wit_58.
Axiom proof_of_solver_safety_wit_59 : solver_safety_wit_59.
Axiom proof_of_solver_safety_wit_60 : solver_safety_wit_60.
Axiom proof_of_solver_safety_wit_61 : solver_safety_wit_61.
Axiom proof_of_solver_safety_wit_62 : solver_safety_wit_62.
Axiom proof_of_solver_safety_wit_63 : solver_safety_wit_63.
Axiom proof_of_solver_safety_wit_64 : solver_safety_wit_64.
Axiom proof_of_solver_safety_wit_65 : solver_safety_wit_65.
Axiom proof_of_solver_safety_wit_66 : solver_safety_wit_66.
Axiom proof_of_solver_safety_wit_67 : solver_safety_wit_67.
Axiom proof_of_solver_safety_wit_68 : solver_safety_wit_68.
Axiom proof_of_solver_safety_wit_69 : solver_safety_wit_69.
Axiom proof_of_solver_safety_wit_70 : solver_safety_wit_70.
Axiom proof_of_solver_safety_wit_71 : solver_safety_wit_71.
Axiom proof_of_solver_safety_wit_72 : solver_safety_wit_72.
Axiom proof_of_solver_safety_wit_73 : solver_safety_wit_73.
Axiom proof_of_solver_safety_wit_74 : solver_safety_wit_74.
Axiom proof_of_solver_safety_wit_75 : solver_safety_wit_75.
Axiom proof_of_solver_safety_wit_76 : solver_safety_wit_76.
Axiom proof_of_solver_safety_wit_77 : solver_safety_wit_77.
Axiom proof_of_solver_safety_wit_78 : solver_safety_wit_78.
Axiom proof_of_solver_safety_wit_79 : solver_safety_wit_79.
Axiom proof_of_solver_safety_wit_80 : solver_safety_wit_80.
Axiom proof_of_solver_safety_wit_81 : solver_safety_wit_81.
Axiom proof_of_solver_safety_wit_82 : solver_safety_wit_82.
Axiom proof_of_solver_safety_wit_83 : solver_safety_wit_83.
Axiom proof_of_solver_safety_wit_84 : solver_safety_wit_84.
Axiom proof_of_solver_safety_wit_85 : solver_safety_wit_85.
Axiom proof_of_solver_safety_wit_86 : solver_safety_wit_86.
Axiom proof_of_solver_safety_wit_87 : solver_safety_wit_87.
Axiom proof_of_solver_safety_wit_88 : solver_safety_wit_88.
Axiom proof_of_solver_safety_wit_89 : solver_safety_wit_89.
Axiom proof_of_solver_safety_wit_90 : solver_safety_wit_90.
Axiom proof_of_solver_safety_wit_91 : solver_safety_wit_91.
Axiom proof_of_solver_safety_wit_92 : solver_safety_wit_92.
Axiom proof_of_solver_entail_wit_1 : solver_entail_wit_1.
Axiom proof_of_solver_entail_wit_2_1 : solver_entail_wit_2_1.
Axiom proof_of_solver_entail_wit_2_2 : solver_entail_wit_2_2.
Axiom proof_of_solver_entail_wit_3 : solver_entail_wit_3.
Axiom proof_of_solver_entail_wit_4 : solver_entail_wit_4.
Axiom proof_of_solver_entail_wit_5_1 : solver_entail_wit_5_1.
Axiom proof_of_solver_entail_wit_5_2 : solver_entail_wit_5_2.
Axiom proof_of_solver_entail_wit_6 : solver_entail_wit_6.
Axiom proof_of_solver_entail_wit_7 : solver_entail_wit_7.
Axiom proof_of_solver_entail_wit_8 : solver_entail_wit_8.
Axiom proof_of_solver_entail_wit_9 : solver_entail_wit_9.
Axiom proof_of_solver_entail_wit_10 : solver_entail_wit_10.
Axiom proof_of_solver_entail_wit_11 : solver_entail_wit_11.
Axiom proof_of_solver_entail_wit_12 : solver_entail_wit_12.
Axiom proof_of_solver_entail_wit_13 : solver_entail_wit_13.
Axiom proof_of_solver_entail_wit_14_1 : solver_entail_wit_14_1.
Axiom proof_of_solver_entail_wit_14_2 : solver_entail_wit_14_2.
Axiom proof_of_solver_entail_wit_14_3 : solver_entail_wit_14_3.
Axiom proof_of_solver_entail_wit_14_4 : solver_entail_wit_14_4.
Axiom proof_of_solver_entail_wit_14_5 : solver_entail_wit_14_5.
Axiom proof_of_solver_entail_wit_14_6 : solver_entail_wit_14_6.
Axiom proof_of_solver_return_wit_1 : solver_return_wit_1.
Axiom proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1.
Axiom proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2.
Axiom proof_of_solver_partial_solve_wit_3 : solver_partial_solve_wit_3.
Axiom proof_of_solver_partial_solve_wit_4 : solver_partial_solve_wit_4.
Axiom proof_of_solver_partial_solve_wit_5 : solver_partial_solve_wit_5.
Axiom proof_of_solver_partial_solve_wit_6 : solver_partial_solve_wit_6.
Axiom proof_of_solver_partial_solve_wit_7 : solver_partial_solve_wit_7.
Axiom proof_of_solver_partial_solve_wit_8 : solver_partial_solve_wit_8.
Axiom proof_of_solver_partial_solve_wit_9 : solver_partial_solve_wit_9.
Axiom proof_of_solver_partial_solve_wit_10 : solver_partial_solve_wit_10.
Axiom proof_of_solver_partial_solve_wit_11 : solver_partial_solve_wit_11.
Axiom proof_of_solver_partial_solve_wit_12 : solver_partial_solve_wit_12.
Axiom proof_of_solver_partial_solve_wit_13 : solver_partial_solve_wit_13.
Axiom proof_of_solver_partial_solve_wit_14 : solver_partial_solve_wit_14.
Axiom proof_of_solver_partial_solve_wit_15 : solver_partial_solve_wit_15.
Axiom proof_of_solver_partial_solve_wit_16 : solver_partial_solve_wit_16.
Axiom proof_of_solver_partial_solve_wit_17 : solver_partial_solve_wit_17.
Axiom proof_of_solver_partial_solve_wit_18 : solver_partial_solve_wit_18.
Axiom proof_of_solver_partial_solve_wit_19 : solver_partial_solve_wit_19.
Axiom proof_of_solver_partial_solve_wit_20 : solver_partial_solve_wit_20.
Axiom proof_of_solver_partial_solve_wit_21 : solver_partial_solve_wit_21.
Axiom proof_of_solver_partial_solve_wit_22 : solver_partial_solve_wit_22.
Axiom proof_of_solver_partial_solve_wit_23 : solver_partial_solve_wit_23.
Axiom proof_of_solver_partial_solve_wit_24 : solver_partial_solve_wit_24.
Axiom proof_of_solver_partial_solve_wit_25 : solver_partial_solve_wit_25.
Axiom proof_of_solver_partial_solve_wit_26 : solver_partial_solve_wit_26.
Axiom proof_of_solver_partial_solve_wit_27 : solver_partial_solve_wit_27.
Axiom proof_of_solver_partial_solve_wit_28 : solver_partial_solve_wit_28.
Axiom proof_of_solver_partial_solve_wit_29 : solver_partial_solve_wit_29.
Axiom proof_of_solver_partial_solve_wit_30 : solver_partial_solve_wit_30.
Axiom proof_of_solver_partial_solve_wit_31 : solver_partial_solve_wit_31.
Axiom proof_of_solver_partial_solve_wit_32 : solver_partial_solve_wit_32.
Axiom proof_of_solver_partial_solve_wit_33 : solver_partial_solve_wit_33.
Axiom proof_of_solver_partial_solve_wit_34 : solver_partial_solve_wit_34.
Axiom proof_of_solver_partial_solve_wit_35 : solver_partial_solve_wit_35.
Axiom proof_of_solver_partial_solve_wit_36 : solver_partial_solve_wit_36.
Axiom proof_of_solver_partial_solve_wit_37 : solver_partial_solve_wit_37.
Axiom proof_of_solver_partial_solve_wit_38 : solver_partial_solve_wit_38.
Axiom proof_of_solver_partial_solve_wit_39 : solver_partial_solve_wit_39.
Axiom proof_of_solver_partial_solve_wit_40 : solver_partial_solve_wit_40.
Axiom proof_of_solver_partial_solve_wit_41 : solver_partial_solve_wit_41.
Axiom proof_of_solver_partial_solve_wit_42 : solver_partial_solve_wit_42.
Axiom proof_of_solver_partial_solve_wit_43 : solver_partial_solve_wit_43.
Axiom proof_of_solver_partial_solve_wit_44 : solver_partial_solve_wit_44.
Axiom proof_of_solver_partial_solve_wit_45 : solver_partial_solve_wit_45.
Axiom proof_of_solver_partial_solve_wit_46 : solver_partial_solve_wit_46.
Axiom proof_of_solver_partial_solve_wit_47 : solver_partial_solve_wit_47.
Axiom proof_of_solver_partial_solve_wit_48 : solver_partial_solve_wit_48.

End VC_Correct.
