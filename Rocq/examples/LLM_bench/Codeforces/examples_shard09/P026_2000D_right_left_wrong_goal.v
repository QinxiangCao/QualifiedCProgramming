From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P026_2000D_right_left_wrong_lib.
Local Open Scope sac.

Module Specs.
Module solver.
Definition default : naive_C_Rules.Spec ([ * i32;  * i8; i32;  * i64], i64)%ctype :=
  fun F =>
ALL (values: (@list Z)),
ALL (directions: (@list Z)),
HoareFun ([ * i32;  * i8; i32;  * i64], i64)%ctype
  (fun '((_ as a), ((_ as s), ((_ as n), (_ as pre)))) =>
  (“ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i values 0)) /\ ((Znth i values 0) <= 100000))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> (((Znth i directions 0) = 76) \/ ((Znth i directions 0) = 82))) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (directions)) = n) ”
  &&  (IntArray.full a n values )
  **  (CharArray.full s n directions )
  **  (Int64Array.undef_full pre (n + 1 ) )))
  (fun '((_ as a), ((_ as s), ((_ as n), (_ as pre)))) retval =>
  (“ (Spec values directions retval ) ”
  &&  (IntArray.full a n values )
  **  (CharArray.full s n directions )
  **  (Int64Array.full_shape pre (n + 1 ) )))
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
forall (values: (@list Z)) (directions: (@list Z)) (a: Z) (s: Z) (n: Z) (pre: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i values 0)) /\ ((Znth i values 0) <= 100000)))) (PreH4 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((Znth i directions 0) = 76) \/ ((Znth i directions 0) = 82)))) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (((@Zlength Z) (directions)) = n)),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  (IntArray.full a n values )
  **  (CharArray.full s n directions )
  **  (Int64Array.undef_full pre (n + 1 ) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_2 :=
forall (values: (@list Z)) (directions: (@list Z)) (a: Z) (s: Z) (n: Z) (pre: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i values 0)) /\ ((Znth i values 0) <= 100000)))) (PreH4 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((Znth i directions 0) = 76) \/ ((Znth i directions 0) = 82)))) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (((@Zlength Z) (directions)) = n)),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  (IntArray.full a n values )
  **  (CharArray.full s n directions )
  **  (Int64Array.undef_full pre (n + 1 ) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_3 :=
forall (values: (@list Z)) (directions: (@list Z)) (a: Z) (s: Z) (n: Z) (pre: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i values 0)) /\ ((Znth i values 0) <= 100000)))) (PreH4 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((Znth i directions 0) = 76) \/ ((Znth i directions 0) = 82)))) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (((@Zlength Z) (directions)) = n)),
  ((( &( "i" ) )) # Int  |->_)
  **  (((pre + (0 * sizeof(INT64)))) # Int64  |-> 0)
  **  (Int64Array.undef_seg pre 1 (n + 1 ) )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  (IntArray.full a n values )
  **  (CharArray.full s n directions )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_4 :=
forall (values: (@list Z)) (directions: (@list Z)) (a: Z) (s: Z) (n: Z) (pre: Z) (prefix: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100000)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth k directions 0) = 76) \/ ((Znth k directions 0) = 82)))) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : (((@Zlength Z) (directions)) = n)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (prefix)) = (i + 1 ))) (PreH11 : (PrefixSumsPrefix values prefix )),
  (Int64Array.seg pre 0 ((i + 1 ) + 1 ) ((@app Z) (prefix) (((@cons Z) (((Znth (i - 0 ) prefix 0) + (Znth i values 0) )) ((@nil Z))))) )
  **  (Int64Array.undef_seg pre ((i + 1 ) + 1 ) (n + 1 ) )
  **  (IntArray.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full s n directions )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_5 :=
forall (values: (@list Z)) (directions: (@list Z)) (a: Z) (s: Z) (n: Z) (pre: Z) (prefix: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100000)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth k directions 0) = 76) \/ ((Znth k directions 0) = 82)))) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : (((@Zlength Z) (directions)) = n)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (prefix)) = (i + 1 ))) (PreH11 : (PrefixSumsPrefix values prefix )),
  (Int64Array.seg pre 0 ((i + 1 ) + 1 ) ((@app Z) (prefix) (((@cons Z) (((Znth (i - 0 ) prefix 0) + (Znth i values 0) )) ((@nil Z))))) )
  **  (Int64Array.undef_seg pre ((i + 1 ) + 1 ) (n + 1 ) )
  **  (IntArray.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full s n directions )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_6 :=
forall (values: (@list Z)) (directions: (@list Z)) (a: Z) (s: Z) (n: Z) (pre: Z) (prefix: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100000)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth k directions 0) = 76) \/ ((Znth k directions 0) = 82)))) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : (((@Zlength Z) (directions)) = n)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (prefix)) = (i + 1 ))) (PreH11 : (PrefixSumsPrefix values prefix )),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full a n values )
  **  (CharArray.full s n directions )
  **  (Int64Array.seg pre 0 (i + 1 ) prefix )
  **  (Int64Array.undef_seg pre (i + 1 ) (n + 1 ) )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_7 :=
forall (values: (@list Z)) (directions: (@list Z)) (a: Z) (s: Z) (n: Z) (pre: Z) (prefix: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100000)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth k directions 0) = 76) \/ ((Znth k directions 0) = 82)))) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : (((@Zlength Z) (directions)) = n)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (prefix)) = (i + 1 ))) (PreH11 : (PrefixSumsPrefix values prefix )),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full a n values )
  **  (CharArray.full s n directions )
  **  (Int64Array.seg pre 0 (i + 1 ) prefix )
  **  (Int64Array.undef_seg pre (i + 1 ) (n + 1 ) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_8 :=
(
forall (values: (@list Z)) (directions: (@list Z)) (a: Z) (s: Z) (n: Z) (pre: Z) (prefix: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100000)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth k directions 0) = 76) \/ ((Znth k directions 0) = 82)))) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : (((@Zlength Z) (directions)) = n)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (prefix)) = (i + 1 ))) (PreH11 : (PrefixSumsPrefix values prefix )),
  (IntArray.full a n values )
  **  (Int64Array.seg pre 0 (i + 1 ) prefix )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full s n directions )
  **  (Int64Array.undef_seg pre (i + 1 ) (n + 1 ) )
|--
  “ (((Znth (i - 0 ) prefix 0) + (Znth i values 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth (i - 0 ) prefix 0) + (Znth i values 0) )) ”
) \/
(
forall (values: (@list Z)) (directions: (@list Z)) (a: Z) (s: Z) (n: Z) (pre: Z) (prefix: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100000)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth k directions 0) = 76) \/ ((Znth k directions 0) = 82)))) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : (((@Zlength Z) (directions)) = n)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (prefix)) = (i + 1 ))) (PreH11 : (PrefixSumsPrefix values prefix )),
  (IntArray.full a n values )
  **  (Int64Array.seg pre 0 (i + 1 ) prefix )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full s n directions )
  **  (Int64Array.undef_seg pre (i + 1 ) (n + 1 ) )
|--
  “ (((Znth (i - 0 ) prefix 0) + (Znth i values 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth (i - 0 ) prefix 0) + (Znth i values 0) )) ”
).

Definition solver_safety_wit_8_split_goal_1 :=
forall (values: (@list Z)) (directions: (@list Z)) (a: Z) (s: Z) (n: Z) (pre: Z) (prefix: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100000)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth k directions 0) = 76) \/ ((Znth k directions 0) = 82)))) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : (((@Zlength Z) (directions)) = n)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (prefix)) = (i + 1 ))) (PreH11 : (PrefixSumsPrefix values prefix )),
  (IntArray.full a n values )
  **  (Int64Array.seg pre 0 (i + 1 ) prefix )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full s n directions )
  **  (Int64Array.undef_seg pre (i + 1 ) (n + 1 ) )
|--
  “ (((Znth (i - 0 ) prefix 0) + (Znth i values 0) ) <= INT64_MAX) ”
.

Definition solver_safety_wit_8_split_goal_2 :=
forall (values: (@list Z)) (directions: (@list Z)) (a: Z) (s: Z) (n: Z) (pre: Z) (prefix: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100000)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth k directions 0) = 76) \/ ((Znth k directions 0) = 82)))) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : (((@Zlength Z) (directions)) = n)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (prefix)) = (i + 1 ))) (PreH11 : (PrefixSumsPrefix values prefix )),
  (IntArray.full a n values )
  **  (Int64Array.seg pre 0 (i + 1 ) prefix )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full s n directions )
  **  (Int64Array.undef_seg pre (i + 1 ) (n + 1 ) )
|--
  “ ((INT64_MIN) <= ((Znth (i - 0 ) prefix 0) + (Znth i values 0) )) ”
.

Definition solver_safety_wit_9 :=
forall (values: (@list Z)) (directions: (@list Z)) (a: Z) (s: Z) (n: Z) (pre: Z) (prefix: (@list Z))  (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100000)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth k directions 0) = 76) \/ ((Znth k directions 0) = 82)))) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (((@Zlength Z) (directions)) = n)) (PreH7 : (PrefixSums values prefix )),
  ((( &( "score" ) )) # Int64  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  (IntArray.full a n values )
  **  (CharArray.full s n directions )
  **  (Int64Array.full pre (n + 1 ) prefix )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_10 :=
forall (values: (@list Z)) (directions: (@list Z)) (a: Z) (s: Z) (n: Z) (pre: Z) (prefix: (@list Z))  (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100000)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth k directions 0) = 76) \/ ((Znth k directions 0) = 82)))) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (((@Zlength Z) (directions)) = n)) (PreH7 : (PrefixSums values prefix )),
  ((( &( "r" ) )) # Int  |->_)
  **  ((( &( "l" ) )) # Int  |-> 0)
  **  ((( &( "score" ) )) # Int64  |-> 0)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  (IntArray.full a n values )
  **  (CharArray.full s n directions )
  **  (Int64Array.full pre (n + 1 ) prefix )
|--
  “ ((n - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n - 1 )) ”
.

Definition solver_safety_wit_11 :=
forall (values: (@list Z)) (directions: (@list Z)) (a: Z) (s: Z) (n: Z) (pre: Z) (prefix: (@list Z))  (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100000)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth k directions 0) = 76) \/ ((Znth k directions 0) = 82)))) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (((@Zlength Z) (directions)) = n)) (PreH7 : (PrefixSums values prefix )),
  ((( &( "r" ) )) # Int  |->_)
  **  ((( &( "l" ) )) # Int  |-> 0)
  **  ((( &( "score" ) )) # Int64  |-> 0)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  (IntArray.full a n values )
  **  (CharArray.full s n directions )
  **  (Int64Array.full pre (n + 1 ) prefix )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_12 :=
forall (values: (@list Z)) (directions: (@list Z)) (a: Z) (s: Z) (n: Z) (pre: Z) (prefix: (@list Z))  (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100000)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth k directions 0) = 76) \/ ((Znth k directions 0) = 82)))) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (((@Zlength Z) (directions)) = n)) (PreH7 : (PrefixSums values prefix )),
  ((( &( "l" ) )) # Int  |->_)
  **  ((( &( "score" ) )) # Int64  |-> 0)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  (IntArray.full a n values )
  **  (CharArray.full s n directions )
  **  (Int64Array.full pre (n + 1 ) prefix )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_13 :=
forall (values: (@list Z)) (directions: (@list Z)) (a: Z) (s: Z) (n: Z) (pre: Z) (prefix: (@list Z)) (l: Z) (r: Z) (score: Z)  (PreH1 : (l < r)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100000)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth k directions 0) = 76) \/ ((Znth k directions 0) = 82)))) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : (((@Zlength Z) (directions)) = n)) (PreH8 : (PrefixSums values prefix )) (PreH9 : (0 <= l)) (PreH10 : (l < n)) (PreH11 : (0 <= r)) (PreH12 : (r < n)) (PreH13 : (l <= r)) (PreH14 : (0 <= score)) (PreH15 : (score <= 2000000000000000)) (PreH16 : (GreedyProgress values directions l r score )),
  (CharArray.full s n directions )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "score" ) )) # Int64  |-> score)
  **  (IntArray.full a n values )
  **  (Int64Array.full pre (n + 1 ) prefix )
|--
  “ (76 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 76) ”
.

Definition solver_safety_wit_14 :=
forall (values: (@list Z)) (directions: (@list Z)) (a: Z) (s: Z) (n: Z) (pre: Z) (prefix: (@list Z)) (l: Z) (r: Z) (score: Z)  (PreH1 : ((Znth l directions 0) <> 76)) (PreH2 : (l < r)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100000)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth k directions 0) = 76) \/ ((Znth k directions 0) = 82)))) (PreH7 : (n = ((@Zlength Z) (values)))) (PreH8 : (((@Zlength Z) (directions)) = n)) (PreH9 : (PrefixSums values prefix )) (PreH10 : (0 <= l)) (PreH11 : (l < n)) (PreH12 : (0 <= r)) (PreH13 : (r < n)) (PreH14 : (l <= r)) (PreH15 : (0 <= score)) (PreH16 : (score <= 2000000000000000)) (PreH17 : (GreedyProgress values directions l r score )),
  (CharArray.full s n directions )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "score" ) )) # Int64  |-> score)
  **  (IntArray.full a n values )
  **  (Int64Array.full pre (n + 1 ) prefix )
|--
  “ ((l + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (l + 1 )) ”
.

Definition solver_safety_wit_15 :=
forall (values: (@list Z)) (directions: (@list Z)) (a: Z) (s: Z) (n: Z) (pre: Z) (prefix: (@list Z)) (l: Z) (r: Z) (score: Z)  (PreH1 : ((Znth l directions 0) <> 76)) (PreH2 : (l < r)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100000)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth k directions 0) = 76) \/ ((Znth k directions 0) = 82)))) (PreH7 : (n = ((@Zlength Z) (values)))) (PreH8 : (((@Zlength Z) (directions)) = n)) (PreH9 : (PrefixSums values prefix )) (PreH10 : (0 <= l)) (PreH11 : (l < n)) (PreH12 : (0 <= r)) (PreH13 : (r < n)) (PreH14 : (l <= r)) (PreH15 : (0 <= score)) (PreH16 : (score <= 2000000000000000)) (PreH17 : (GreedyProgress values directions l r score )),
  (CharArray.full s n directions )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "score" ) )) # Int64  |-> score)
  **  (IntArray.full a n values )
  **  (Int64Array.full pre (n + 1 ) prefix )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_16 :=
forall (values: (@list Z)) (directions: (@list Z)) (a: Z) (s: Z) (n: Z) (pre: Z) (prefix: (@list Z)) (l: Z) (r: Z) (score: Z)  (PreH1 : (l < r)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100000)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth k directions 0) = 76) \/ ((Znth k directions 0) = 82)))) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : (((@Zlength Z) (directions)) = n)) (PreH8 : (PrefixSums values prefix )) (PreH9 : (0 <= l)) (PreH10 : (l < n)) (PreH11 : (0 <= r)) (PreH12 : (r < n)) (PreH13 : (l <= r)) (PreH14 : ((l < r) -> ((Znth l directions 0) = 76))) (PreH15 : (0 <= score)) (PreH16 : (score <= 2000000000000000)) (PreH17 : (GreedyProgress values directions l r score )),
  (CharArray.full s n directions )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "score" ) )) # Int64  |-> score)
  **  (IntArray.full a n values )
  **  (Int64Array.full pre (n + 1 ) prefix )
|--
  “ (82 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 82) ”
.

Definition solver_safety_wit_17 :=
forall (values: (@list Z)) (directions: (@list Z)) (a: Z) (s: Z) (n: Z) (pre: Z) (prefix: (@list Z)) (l: Z) (r: Z) (score: Z)  (PreH1 : ((Znth r directions 0) <> 82)) (PreH2 : (l < r)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100000)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth k directions 0) = 76) \/ ((Znth k directions 0) = 82)))) (PreH7 : (n = ((@Zlength Z) (values)))) (PreH8 : (((@Zlength Z) (directions)) = n)) (PreH9 : (PrefixSums values prefix )) (PreH10 : (0 <= l)) (PreH11 : (l < n)) (PreH12 : (0 <= r)) (PreH13 : (r < n)) (PreH14 : (l <= r)) (PreH15 : ((l < r) -> ((Znth l directions 0) = 76))) (PreH16 : (0 <= score)) (PreH17 : (score <= 2000000000000000)) (PreH18 : (GreedyProgress values directions l r score )),
  (CharArray.full s n directions )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "score" ) )) # Int64  |-> score)
  **  (IntArray.full a n values )
  **  (Int64Array.full pre (n + 1 ) prefix )
|--
  “ ((r - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (r - 1 )) ”
.

Definition solver_safety_wit_18 :=
forall (values: (@list Z)) (directions: (@list Z)) (a: Z) (s: Z) (n: Z) (pre: Z) (prefix: (@list Z)) (l: Z) (r: Z) (score: Z)  (PreH1 : ((Znth r directions 0) <> 82)) (PreH2 : (l < r)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100000)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth k directions 0) = 76) \/ ((Znth k directions 0) = 82)))) (PreH7 : (n = ((@Zlength Z) (values)))) (PreH8 : (((@Zlength Z) (directions)) = n)) (PreH9 : (PrefixSums values prefix )) (PreH10 : (0 <= l)) (PreH11 : (l < n)) (PreH12 : (0 <= r)) (PreH13 : (r < n)) (PreH14 : (l <= r)) (PreH15 : ((l < r) -> ((Znth l directions 0) = 76))) (PreH16 : (0 <= score)) (PreH17 : (score <= 2000000000000000)) (PreH18 : (GreedyProgress values directions l r score )),
  (CharArray.full s n directions )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "score" ) )) # Int64  |-> score)
  **  (IntArray.full a n values )
  **  (Int64Array.full pre (n + 1 ) prefix )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_19 :=
forall (values: (@list Z)) (directions: (@list Z)) (a: Z) (s: Z) (n: Z) (pre: Z) (prefix: (@list Z)) (l: Z) (r: Z) (score: Z)  (PreH1 : (l < r)) (PreH2 : (l >= r)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100000)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth k directions 0) = 76) \/ ((Znth k directions 0) = 82)))) (PreH7 : (n = ((@Zlength Z) (values)))) (PreH8 : (((@Zlength Z) (directions)) = n)) (PreH9 : (PrefixSums values prefix )) (PreH10 : (0 <= l)) (PreH11 : (l < n)) (PreH12 : (0 <= r)) (PreH13 : (r < n)) (PreH14 : (l <= r)) (PreH15 : ((l < r) -> ((Znth l directions 0) = 76))) (PreH16 : (0 <= score)) (PreH17 : (score <= 2000000000000000)) (PreH18 : (GreedyProgress values directions l r score )),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "score" ) )) # Int64  |-> score)
  **  (IntArray.full a n values )
  **  (CharArray.full s n directions )
  **  (Int64Array.full pre (n + 1 ) prefix )
|--
  “ False ”
.

Definition solver_safety_wit_20 :=
forall (values: (@list Z)) (directions: (@list Z)) (a: Z) (s: Z) (n: Z) (pre: Z) (prefix: (@list Z)) (l: Z) (r: Z) (score: Z)  (PreH1 : (l >= r)) (PreH2 : ((Znth r directions 0) = 82)) (PreH3 : (l < r)) (PreH4 : (2 <= n)) (PreH5 : (n <= 200000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100000)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth k directions 0) = 76) \/ ((Znth k directions 0) = 82)))) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : (((@Zlength Z) (directions)) = n)) (PreH10 : (PrefixSums values prefix )) (PreH11 : (0 <= l)) (PreH12 : (l < n)) (PreH13 : (0 <= r)) (PreH14 : (r < n)) (PreH15 : (l <= r)) (PreH16 : ((l < r) -> ((Znth l directions 0) = 76))) (PreH17 : (0 <= score)) (PreH18 : (score <= 2000000000000000)) (PreH19 : (GreedyProgress values directions l r score )),
  (CharArray.full s n directions )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "score" ) )) # Int64  |-> score)
  **  (IntArray.full a n values )
  **  (Int64Array.full pre (n + 1 ) prefix )
|--
  “ False ”
.

Definition solver_safety_wit_21 :=
(
forall (values: (@list Z)) (directions: (@list Z)) (a: Z) (s: Z) (n: Z) (pre: Z) (prefix: (@list Z)) (l: Z) (r: Z) (score: Z)  (PreH1 : (l < r)) (PreH2 : ((Znth r directions 0) = 82)) (PreH3 : (l < r)) (PreH4 : (2 <= n)) (PreH5 : (n <= 200000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100000)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth k directions 0) = 76) \/ ((Znth k directions 0) = 82)))) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : (((@Zlength Z) (directions)) = n)) (PreH10 : (PrefixSums values prefix )) (PreH11 : (0 <= l)) (PreH12 : (l < n)) (PreH13 : (0 <= r)) (PreH14 : (r < n)) (PreH15 : (l <= r)) (PreH16 : ((l < r) -> ((Znth l directions 0) = 76))) (PreH17 : (0 <= score)) (PreH18 : (score <= 2000000000000000)) (PreH19 : (GreedyProgress values directions l r score )),
  (Int64Array.full pre (n + 1 ) prefix )
  **  (CharArray.full s n directions )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "score" ) )) # Int64  |-> score)
  **  (IntArray.full a n values )
|--
  “ ((score + ((Znth (r + 1 ) prefix 0) - (Znth l prefix 0) ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (score + ((Znth (r + 1 ) prefix 0) - (Znth l prefix 0) ) )) ”
) \/
(
forall (values: (@list Z)) (directions: (@list Z)) (a: Z) (s: Z) (n: Z) (pre: Z) (prefix: (@list Z)) (l: Z) (r: Z) (score: Z)  (PreH1 : (l < r)) (PreH2 : ((Znth r directions 0) = 82)) (PreH3 : (l < r)) (PreH4 : (2 <= n)) (PreH5 : (n <= 200000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100000)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth k directions 0) = 76) \/ ((Znth k directions 0) = 82)))) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : (((@Zlength Z) (directions)) = n)) (PreH10 : (PrefixSums values prefix )) (PreH11 : (0 <= l)) (PreH12 : (l < n)) (PreH13 : (0 <= r)) (PreH14 : (r < n)) (PreH15 : (l <= r)) (PreH16 : ((l < r) -> ((Znth l directions 0) = 76))) (PreH17 : (0 <= score)) (PreH18 : (score <= 2000000000000000)) (PreH19 : (GreedyProgress values directions l r score )),
  (Int64Array.full pre (n + 1 ) prefix )
  **  (CharArray.full s n directions )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "score" ) )) # Int64  |-> score)
  **  (IntArray.full a n values )
|--
  “ ((score + ((Znth (r + 1 ) prefix 0) - (Znth l prefix 0) ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (score + ((Znth (r + 1 ) prefix 0) - (Znth l prefix 0) ) )) ”
).

Definition solver_safety_wit_21_split_goal_1 :=
forall (values: (@list Z)) (directions: (@list Z)) (a: Z) (s: Z) (n: Z) (pre: Z) (prefix: (@list Z)) (l: Z) (r: Z) (score: Z)  (PreH1 : (l < r)) (PreH2 : ((Znth r directions 0) = 82)) (PreH3 : (l < r)) (PreH4 : (2 <= n)) (PreH5 : (n <= 200000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100000)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth k directions 0) = 76) \/ ((Znth k directions 0) = 82)))) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : (((@Zlength Z) (directions)) = n)) (PreH10 : (PrefixSums values prefix )) (PreH11 : (0 <= l)) (PreH12 : (l < n)) (PreH13 : (0 <= r)) (PreH14 : (r < n)) (PreH15 : (l <= r)) (PreH16 : ((l < r) -> ((Znth l directions 0) = 76))) (PreH17 : (0 <= score)) (PreH18 : (score <= 2000000000000000)) (PreH19 : (GreedyProgress values directions l r score )),
  (Int64Array.full pre (n + 1 ) prefix )
  **  (CharArray.full s n directions )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "score" ) )) # Int64  |-> score)
  **  (IntArray.full a n values )
|--
  “ ((score + ((Znth (r + 1 ) prefix 0) - (Znth l prefix 0) ) ) <= INT64_MAX) ”
.

Definition solver_safety_wit_21_split_goal_2 :=
forall (values: (@list Z)) (directions: (@list Z)) (a: Z) (s: Z) (n: Z) (pre: Z) (prefix: (@list Z)) (l: Z) (r: Z) (score: Z)  (PreH1 : (l < r)) (PreH2 : ((Znth r directions 0) = 82)) (PreH3 : (l < r)) (PreH4 : (2 <= n)) (PreH5 : (n <= 200000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100000)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth k directions 0) = 76) \/ ((Znth k directions 0) = 82)))) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : (((@Zlength Z) (directions)) = n)) (PreH10 : (PrefixSums values prefix )) (PreH11 : (0 <= l)) (PreH12 : (l < n)) (PreH13 : (0 <= r)) (PreH14 : (r < n)) (PreH15 : (l <= r)) (PreH16 : ((l < r) -> ((Znth l directions 0) = 76))) (PreH17 : (0 <= score)) (PreH18 : (score <= 2000000000000000)) (PreH19 : (GreedyProgress values directions l r score )),
  (Int64Array.full pre (n + 1 ) prefix )
  **  (CharArray.full s n directions )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "score" ) )) # Int64  |-> score)
  **  (IntArray.full a n values )
|--
  “ ((INT64_MIN) <= (score + ((Znth (r + 1 ) prefix 0) - (Znth l prefix 0) ) )) ”
.

Definition solver_safety_wit_22 :=
(
forall (values: (@list Z)) (directions: (@list Z)) (a: Z) (s: Z) (n: Z) (pre: Z) (prefix: (@list Z)) (l: Z) (r: Z) (score: Z)  (PreH1 : (l < r)) (PreH2 : ((Znth r directions 0) = 82)) (PreH3 : (l < r)) (PreH4 : (2 <= n)) (PreH5 : (n <= 200000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100000)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth k directions 0) = 76) \/ ((Znth k directions 0) = 82)))) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : (((@Zlength Z) (directions)) = n)) (PreH10 : (PrefixSums values prefix )) (PreH11 : (0 <= l)) (PreH12 : (l < n)) (PreH13 : (0 <= r)) (PreH14 : (r < n)) (PreH15 : (l <= r)) (PreH16 : ((l < r) -> ((Znth l directions 0) = 76))) (PreH17 : (0 <= score)) (PreH18 : (score <= 2000000000000000)) (PreH19 : (GreedyProgress values directions l r score )),
  (Int64Array.full pre (n + 1 ) prefix )
  **  (CharArray.full s n directions )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "score" ) )) # Int64  |-> score)
  **  (IntArray.full a n values )
|--
  “ (((Znth (r + 1 ) prefix 0) - (Znth l prefix 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth (r + 1 ) prefix 0) - (Znth l prefix 0) )) ”
) \/
(
forall (values: (@list Z)) (directions: (@list Z)) (a: Z) (s: Z) (n: Z) (pre: Z) (prefix: (@list Z)) (l: Z) (r: Z) (score: Z)  (PreH1 : (l < r)) (PreH2 : ((Znth r directions 0) = 82)) (PreH3 : (l < r)) (PreH4 : (2 <= n)) (PreH5 : (n <= 200000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100000)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth k directions 0) = 76) \/ ((Znth k directions 0) = 82)))) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : (((@Zlength Z) (directions)) = n)) (PreH10 : (PrefixSums values prefix )) (PreH11 : (0 <= l)) (PreH12 : (l < n)) (PreH13 : (0 <= r)) (PreH14 : (r < n)) (PreH15 : (l <= r)) (PreH16 : ((l < r) -> ((Znth l directions 0) = 76))) (PreH17 : (0 <= score)) (PreH18 : (score <= 2000000000000000)) (PreH19 : (GreedyProgress values directions l r score )),
  (Int64Array.full pre (n + 1 ) prefix )
  **  (CharArray.full s n directions )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "score" ) )) # Int64  |-> score)
  **  (IntArray.full a n values )
|--
  “ (((Znth (r + 1 ) prefix 0) - (Znth l prefix 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth (r + 1 ) prefix 0) - (Znth l prefix 0) )) ”
).

Definition solver_safety_wit_22_split_goal_1 :=
forall (values: (@list Z)) (directions: (@list Z)) (a: Z) (s: Z) (n: Z) (pre: Z) (prefix: (@list Z)) (l: Z) (r: Z) (score: Z)  (PreH1 : (l < r)) (PreH2 : ((Znth r directions 0) = 82)) (PreH3 : (l < r)) (PreH4 : (2 <= n)) (PreH5 : (n <= 200000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100000)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth k directions 0) = 76) \/ ((Znth k directions 0) = 82)))) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : (((@Zlength Z) (directions)) = n)) (PreH10 : (PrefixSums values prefix )) (PreH11 : (0 <= l)) (PreH12 : (l < n)) (PreH13 : (0 <= r)) (PreH14 : (r < n)) (PreH15 : (l <= r)) (PreH16 : ((l < r) -> ((Znth l directions 0) = 76))) (PreH17 : (0 <= score)) (PreH18 : (score <= 2000000000000000)) (PreH19 : (GreedyProgress values directions l r score )),
  (Int64Array.full pre (n + 1 ) prefix )
  **  (CharArray.full s n directions )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "score" ) )) # Int64  |-> score)
  **  (IntArray.full a n values )
|--
  “ (((Znth (r + 1 ) prefix 0) - (Znth l prefix 0) ) <= INT64_MAX) ”
.

Definition solver_safety_wit_22_split_goal_2 :=
forall (values: (@list Z)) (directions: (@list Z)) (a: Z) (s: Z) (n: Z) (pre: Z) (prefix: (@list Z)) (l: Z) (r: Z) (score: Z)  (PreH1 : (l < r)) (PreH2 : ((Znth r directions 0) = 82)) (PreH3 : (l < r)) (PreH4 : (2 <= n)) (PreH5 : (n <= 200000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100000)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth k directions 0) = 76) \/ ((Znth k directions 0) = 82)))) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : (((@Zlength Z) (directions)) = n)) (PreH10 : (PrefixSums values prefix )) (PreH11 : (0 <= l)) (PreH12 : (l < n)) (PreH13 : (0 <= r)) (PreH14 : (r < n)) (PreH15 : (l <= r)) (PreH16 : ((l < r) -> ((Znth l directions 0) = 76))) (PreH17 : (0 <= score)) (PreH18 : (score <= 2000000000000000)) (PreH19 : (GreedyProgress values directions l r score )),
  (Int64Array.full pre (n + 1 ) prefix )
  **  (CharArray.full s n directions )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "score" ) )) # Int64  |-> score)
  **  (IntArray.full a n values )
|--
  “ ((INT64_MIN) <= ((Znth (r + 1 ) prefix 0) - (Znth l prefix 0) )) ”
.

Definition solver_safety_wit_23 :=
forall (values: (@list Z)) (directions: (@list Z)) (a: Z) (s: Z) (n: Z) (pre: Z) (prefix: (@list Z)) (l: Z) (r: Z) (score: Z)  (PreH1 : (l < r)) (PreH2 : ((Znth r directions 0) = 82)) (PreH3 : (l < r)) (PreH4 : (2 <= n)) (PreH5 : (n <= 200000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100000)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth k directions 0) = 76) \/ ((Znth k directions 0) = 82)))) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : (((@Zlength Z) (directions)) = n)) (PreH10 : (PrefixSums values prefix )) (PreH11 : (0 <= l)) (PreH12 : (l < n)) (PreH13 : (0 <= r)) (PreH14 : (r < n)) (PreH15 : (l <= r)) (PreH16 : ((l < r) -> ((Znth l directions 0) = 76))) (PreH17 : (0 <= score)) (PreH18 : (score <= 2000000000000000)) (PreH19 : (GreedyProgress values directions l r score )),
  (CharArray.full s n directions )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "score" ) )) # Int64  |-> score)
  **  (IntArray.full a n values )
  **  (Int64Array.full pre (n + 1 ) prefix )
|--
  “ ((r + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (r + 1 )) ”
.

Definition solver_safety_wit_24 :=
forall (values: (@list Z)) (directions: (@list Z)) (a: Z) (s: Z) (n: Z) (pre: Z) (prefix: (@list Z)) (l: Z) (r: Z) (score: Z)  (PreH1 : (l < r)) (PreH2 : ((Znth r directions 0) = 82)) (PreH3 : (l < r)) (PreH4 : (2 <= n)) (PreH5 : (n <= 200000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100000)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth k directions 0) = 76) \/ ((Znth k directions 0) = 82)))) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : (((@Zlength Z) (directions)) = n)) (PreH10 : (PrefixSums values prefix )) (PreH11 : (0 <= l)) (PreH12 : (l < n)) (PreH13 : (0 <= r)) (PreH14 : (r < n)) (PreH15 : (l <= r)) (PreH16 : ((l < r) -> ((Znth l directions 0) = 76))) (PreH17 : (0 <= score)) (PreH18 : (score <= 2000000000000000)) (PreH19 : (GreedyProgress values directions l r score )),
  (CharArray.full s n directions )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "score" ) )) # Int64  |-> score)
  **  (IntArray.full a n values )
  **  (Int64Array.full pre (n + 1 ) prefix )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_25 :=
forall (values: (@list Z)) (directions: (@list Z)) (a: Z) (s: Z) (n: Z) (pre: Z) (prefix: (@list Z)) (l: Z) (r: Z) (score: Z)  (PreH1 : (l < r)) (PreH2 : ((Znth r directions 0) = 82)) (PreH3 : (l < r)) (PreH4 : (2 <= n)) (PreH5 : (n <= 200000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100000)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth k directions 0) = 76) \/ ((Znth k directions 0) = 82)))) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : (((@Zlength Z) (directions)) = n)) (PreH10 : (PrefixSums values prefix )) (PreH11 : (0 <= l)) (PreH12 : (l < n)) (PreH13 : (0 <= r)) (PreH14 : (r < n)) (PreH15 : (l <= r)) (PreH16 : ((l < r) -> ((Znth l directions 0) = 76))) (PreH17 : (0 <= score)) (PreH18 : (score <= 2000000000000000)) (PreH19 : (GreedyProgress values directions l r score )),
  (Int64Array.full pre (n + 1 ) prefix )
  **  (CharArray.full s n directions )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "score" ) )) # Int64  |-> (score + ((Znth (r + 1 ) prefix 0) - (Znth l prefix 0) ) ))
  **  (IntArray.full a n values )
|--
  “ ((l + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (l + 1 )) ”
.

Definition solver_safety_wit_26 :=
forall (values: (@list Z)) (directions: (@list Z)) (a: Z) (s: Z) (n: Z) (pre: Z) (prefix: (@list Z)) (l: Z) (r: Z) (score: Z)  (PreH1 : (l < r)) (PreH2 : ((Znth r directions 0) = 82)) (PreH3 : (l < r)) (PreH4 : (2 <= n)) (PreH5 : (n <= 200000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100000)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth k directions 0) = 76) \/ ((Znth k directions 0) = 82)))) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : (((@Zlength Z) (directions)) = n)) (PreH10 : (PrefixSums values prefix )) (PreH11 : (0 <= l)) (PreH12 : (l < n)) (PreH13 : (0 <= r)) (PreH14 : (r < n)) (PreH15 : (l <= r)) (PreH16 : ((l < r) -> ((Znth l directions 0) = 76))) (PreH17 : (0 <= score)) (PreH18 : (score <= 2000000000000000)) (PreH19 : (GreedyProgress values directions l r score )),
  (Int64Array.full pre (n + 1 ) prefix )
  **  (CharArray.full s n directions )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "score" ) )) # Int64  |-> (score + ((Znth (r + 1 ) prefix 0) - (Znth l prefix 0) ) ))
  **  (IntArray.full a n values )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_27 :=
forall (values: (@list Z)) (directions: (@list Z)) (a: Z) (s: Z) (n: Z) (pre: Z) (prefix: (@list Z)) (l: Z) (r: Z) (score: Z)  (PreH1 : (l < r)) (PreH2 : ((Znth r directions 0) = 82)) (PreH3 : (l < r)) (PreH4 : (2 <= n)) (PreH5 : (n <= 200000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100000)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth k directions 0) = 76) \/ ((Znth k directions 0) = 82)))) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : (((@Zlength Z) (directions)) = n)) (PreH10 : (PrefixSums values prefix )) (PreH11 : (0 <= l)) (PreH12 : (l < n)) (PreH13 : (0 <= r)) (PreH14 : (r < n)) (PreH15 : (l <= r)) (PreH16 : ((l < r) -> ((Znth l directions 0) = 76))) (PreH17 : (0 <= score)) (PreH18 : (score <= 2000000000000000)) (PreH19 : (GreedyProgress values directions l r score )),
  (Int64Array.full pre (n + 1 ) prefix )
  **  (CharArray.full s n directions )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "l" ) )) # Int  |-> (l + 1 ))
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "score" ) )) # Int64  |-> (score + ((Znth (r + 1 ) prefix 0) - (Znth l prefix 0) ) ))
  **  (IntArray.full a n values )
|--
  “ ((r - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (r - 1 )) ”
.

Definition solver_safety_wit_28 :=
forall (values: (@list Z)) (directions: (@list Z)) (a: Z) (s: Z) (n: Z) (pre: Z) (prefix: (@list Z)) (l: Z) (r: Z) (score: Z)  (PreH1 : (l < r)) (PreH2 : ((Znth r directions 0) = 82)) (PreH3 : (l < r)) (PreH4 : (2 <= n)) (PreH5 : (n <= 200000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100000)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth k directions 0) = 76) \/ ((Znth k directions 0) = 82)))) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : (((@Zlength Z) (directions)) = n)) (PreH10 : (PrefixSums values prefix )) (PreH11 : (0 <= l)) (PreH12 : (l < n)) (PreH13 : (0 <= r)) (PreH14 : (r < n)) (PreH15 : (l <= r)) (PreH16 : ((l < r) -> ((Znth l directions 0) = 76))) (PreH17 : (0 <= score)) (PreH18 : (score <= 2000000000000000)) (PreH19 : (GreedyProgress values directions l r score )),
  (Int64Array.full pre (n + 1 ) prefix )
  **  (CharArray.full s n directions )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "l" ) )) # Int  |-> (l + 1 ))
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "score" ) )) # Int64  |-> (score + ((Znth (r + 1 ) prefix 0) - (Znth l prefix 0) ) ))
  **  (IntArray.full a n values )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_entail_wit_1 :=
(
forall (values: (@list Z)) (directions: (@list Z)) (a: Z) (s: Z) (n: Z) (pre: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i values 0)) /\ ((Znth i values 0) <= 100000)))) (PreH4 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((Znth i directions 0) = 76) \/ ((Znth i directions 0) = 82)))) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (((@Zlength Z) (directions)) = n)),
  (((pre + (0 * sizeof(INT64)))) # Int64  |-> 0)
  **  (Int64Array.undef_seg pre 1 (n + 1 ) )
  **  (IntArray.full a n values )
  **  (CharArray.full s n directions )
|--
  EX (prefix: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth k directions 0) = 76) \/ ((Znth k directions 0) = 82))) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (directions)) = n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (((@Zlength Z) (prefix)) = (0 + 1 )) ”
  &&  “ (PrefixSumsPrefix values prefix ) ”
  &&  (IntArray.full a n values )
  **  (CharArray.full s n directions )
  **  (Int64Array.seg pre 0 (0 + 1 ) prefix )
  **  (Int64Array.undef_seg pre (0 + 1 ) (n + 1 ) )
) \/
(
forall (values: (@list Z)) (directions: (@list Z)) (n: Z) (pre: Z)  (PreH1 : (0 <= INT64_MAX)) (PreH2 : (0 >= INT64_MIN)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i values 0)) /\ ((Znth i values 0) <= 100000)))) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((Znth i directions 0) = 76) \/ ((Znth i directions 0) = 82)))) (PreH7 : (n = ((@Zlength Z) (values)))) (PreH8 : (((@Zlength Z) (directions)) = n)),
  (((pre + (0 * sizeof(INT64)))) # Int64  |-> 0)
|--
  EX (prefix: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth k directions 0) = 76) \/ ((Znth k directions 0) = 82))) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (directions)) = n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (((@Zlength Z) (prefix)) = (0 + 1 )) ”
  &&  “ (PrefixSumsPrefix values prefix ) ”
  &&  (Int64Array.seg pre 0 (0 + 1 ) prefix )
).

Definition solver_entail_wit_2 :=
(
forall (values: (@list Z)) (directions: (@list Z)) (a: Z) (s: Z) (n: Z) (pre: Z) (prefix: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100000)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth k directions 0) = 76) \/ ((Znth k directions 0) = 82)))) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : (((@Zlength Z) (directions)) = n)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (prefix)) = (i + 1 ))) (PreH11 : (PrefixSumsPrefix values prefix )),
  (Int64Array.seg pre 0 ((i + 1 ) + 1 ) ((@app Z) (prefix) (((@cons Z) (((Znth (i - 0 ) prefix 0) + (Znth i values 0) )) ((@nil Z))))) )
  **  (Int64Array.undef_seg pre ((i + 1 ) + 1 ) (n + 1 ) )
  **  (IntArray.full a n values )
  **  (CharArray.full s n directions )
|--
  EX (prefix_2: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth k directions 0) = 76) \/ ((Znth k directions 0) = 82))) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (directions)) = n) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (((@Zlength Z) (prefix_2)) = ((i + 1 ) + 1 )) ”
  &&  “ (PrefixSumsPrefix values prefix_2 ) ”
  &&  (IntArray.full a n values )
  **  (CharArray.full s n directions )
  **  (Int64Array.seg pre 0 ((i + 1 ) + 1 ) prefix_2 )
  **  (Int64Array.undef_seg pre ((i + 1 ) + 1 ) (n + 1 ) )
) \/
(
forall (values: (@list Z)) (directions: (@list Z)) (n: Z) (prefix: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100000)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth k directions 0) = 76) \/ ((Znth k directions 0) = 82)))) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : (((@Zlength Z) (directions)) = n)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (prefix)) = (i + 1 ))) (PreH11 : (PrefixSumsPrefix values prefix )),
  TT && emp 
|--
  “ (PrefixSumsPrefix values ((@app Z) (prefix) (((@cons Z) (((Znth (i - 0 ) prefix 0) + (Znth i values 0) )) ((@nil Z))))) ) ”
  &&  “ (((@Zlength Z) (((@app Z) (prefix) (((@cons Z) (((Znth (i - 0 ) prefix 0) + (Znth i values 0) )) ((@nil Z))))))) = ((i + 1 ) + 1 )) ”
  &&  emp
).

Definition solver_entail_wit_2_split_goal_1 :=
forall (values: (@list Z)) (directions: (@list Z)) (n: Z) (prefix: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100000)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth k directions 0) = 76) \/ ((Znth k directions 0) = 82)))) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : (((@Zlength Z) (directions)) = n)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (prefix)) = (i + 1 ))) (PreH11 : (PrefixSumsPrefix values prefix )),
  (PrefixSumsPrefix values ((@app Z) (prefix) (((@cons Z) (((Znth (i - 0 ) prefix 0) + (Znth i values 0) )) ((@nil Z))))) )
.

Definition solver_entail_wit_2_split_goal_2 :=
forall (values: (@list Z)) (directions: (@list Z)) (n: Z) (prefix: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100000)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth k directions 0) = 76) \/ ((Znth k directions 0) = 82)))) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : (((@Zlength Z) (directions)) = n)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (prefix)) = (i + 1 ))) (PreH11 : (PrefixSumsPrefix values prefix )),
  (((@Zlength Z) (((@app Z) (prefix) (((@cons Z) (((Znth (i - 0 ) prefix 0) + (Znth i values 0) )) ((@nil Z))))))) = ((i + 1 ) + 1 ))
.

Definition solver_entail_wit_3 :=
(
forall (values: (@list Z)) (directions: (@list Z)) (a: Z) (s: Z) (n: Z) (pre: Z) (prefix: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100000)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth k directions 0) = 76) \/ ((Znth k directions 0) = 82)))) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : (((@Zlength Z) (directions)) = n)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (prefix)) = (i + 1 ))) (PreH11 : (PrefixSumsPrefix values prefix )),
  (IntArray.full a n values )
  **  (CharArray.full s n directions )
  **  (Int64Array.seg pre 0 (i + 1 ) prefix )
  **  (Int64Array.undef_seg pre (i + 1 ) (n + 1 ) )
|--
  EX (prefix_2: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth k directions 0) = 76) \/ ((Znth k directions 0) = 82))) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (directions)) = n) ”
  &&  “ (PrefixSums values prefix_2 ) ”
  &&  (IntArray.full a n values )
  **  (CharArray.full s n directions )
  **  (Int64Array.full pre (n + 1 ) prefix_2 )
) \/
(
forall (values: (@list Z)) (directions: (@list Z)) (n: Z) (prefix: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100000)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth k directions 0) = 76) \/ ((Znth k directions 0) = 82)))) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : (((@Zlength Z) (directions)) = n)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (prefix)) = (i + 1 ))) (PreH11 : (PrefixSumsPrefix values prefix )),
  TT && emp 
|--
  “ (PrefixSums values prefix ) ”
  &&  emp
).

Definition solver_entail_wit_3_split_goal_1 :=
forall (values: (@list Z)) (directions: (@list Z)) (n: Z) (prefix: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100000)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth k directions 0) = 76) \/ ((Znth k directions 0) = 82)))) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : (((@Zlength Z) (directions)) = n)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (prefix)) = (i + 1 ))) (PreH11 : (PrefixSumsPrefix values prefix )),
  (PrefixSums values prefix )
.

Definition solver_entail_wit_4 :=
(
forall (values: (@list Z)) (directions: (@list Z)) (a: Z) (s: Z) (n: Z) (pre: Z) (prefix: (@list Z))  (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100000)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth k directions 0) = 76) \/ ((Znth k directions 0) = 82)))) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (((@Zlength Z) (directions)) = n)) (PreH7 : (PrefixSums values prefix )),
  (IntArray.full a n values )
  **  (CharArray.full s n directions )
  **  (Int64Array.full pre (n + 1 ) prefix )
|--
  EX (prefix_2: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth k directions 0) = 76) \/ ((Znth k directions 0) = 82))) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (directions)) = n) ”
  &&  “ (PrefixSums values prefix_2 ) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 < n) ”
  &&  “ (0 <= (n - 1 )) ”
  &&  “ ((n - 1 ) < n) ”
  &&  “ (0 <= ((n - 1 ) + 1 )) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 2000000000000000) ”
  &&  “ (GreedyProgress values directions 0 (n - 1 ) 0 ) ”
  &&  (IntArray.full a n values )
  **  (CharArray.full s n directions )
  **  (Int64Array.full pre (n + 1 ) prefix_2 )
) \/
(
forall (values: (@list Z)) (directions: (@list Z)) (n: Z) (prefix: (@list Z))  (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100000)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth k directions 0) = 76) \/ ((Znth k directions 0) = 82)))) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (((@Zlength Z) (directions)) = n)) (PreH7 : (PrefixSums values prefix )),
  TT && emp 
|--
  “ (GreedyProgress values directions 0 (n - 1 ) 0 ) ”
  &&  emp
).

Definition solver_entail_wit_4_split_goal_1 :=
forall (values: (@list Z)) (directions: (@list Z)) (n: Z) (prefix: (@list Z))  (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100000)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth k directions 0) = 76) \/ ((Znth k directions 0) = 82)))) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (((@Zlength Z) (directions)) = n)) (PreH7 : (PrefixSums values prefix )),
  (GreedyProgress values directions 0 (n - 1 ) 0 )
.

Definition solver_entail_wit_5 :=
forall (values: (@list Z)) (directions: (@list Z)) (a: Z) (s: Z) (n: Z) (pre: Z) (prefix: (@list Z)) (l: Z) (r: Z) (score: Z)  (PreH1 : (l < r)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100000)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth k directions 0) = 76) \/ ((Znth k directions 0) = 82)))) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : (((@Zlength Z) (directions)) = n)) (PreH8 : (PrefixSums values prefix )) (PreH9 : (0 <= l)) (PreH10 : (l < n)) (PreH11 : (0 <= r)) (PreH12 : (r < n)) (PreH13 : (l <= (r + 1 ))) (PreH14 : (0 <= score)) (PreH15 : (score <= 2000000000000000)) (PreH16 : (GreedyProgress values directions l r score )),
  (IntArray.full a n values )
  **  (CharArray.full s n directions )
  **  (Int64Array.full pre (n + 1 ) prefix )
|--
  EX (prefix_2: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth k directions 0) = 76) \/ ((Znth k directions 0) = 82))) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (directions)) = n) ”
  &&  “ (PrefixSums values prefix_2 ) ”
  &&  “ (0 <= l) ”
  &&  “ (l < n) ”
  &&  “ (0 <= r) ”
  &&  “ (r < n) ”
  &&  “ (l <= r) ”
  &&  “ (0 <= score) ”
  &&  “ (score <= 2000000000000000) ”
  &&  “ (GreedyProgress values directions l r score ) ”
  &&  (IntArray.full a n values )
  **  (CharArray.full s n directions )
  **  (Int64Array.full pre (n + 1 ) prefix_2 )
.

Definition solver_entail_wit_6 :=
(
forall (values: (@list Z)) (directions: (@list Z)) (a: Z) (s: Z) (n: Z) (pre: Z) (prefix: (@list Z)) (l: Z) (r: Z) (score: Z)  (PreH1 : ((Znth l directions 0) <> 76)) (PreH2 : (l < r)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100000)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth k directions 0) = 76) \/ ((Znth k directions 0) = 82)))) (PreH7 : (n = ((@Zlength Z) (values)))) (PreH8 : (((@Zlength Z) (directions)) = n)) (PreH9 : (PrefixSums values prefix )) (PreH10 : (0 <= l)) (PreH11 : (l < n)) (PreH12 : (0 <= r)) (PreH13 : (r < n)) (PreH14 : (l <= r)) (PreH15 : (0 <= score)) (PreH16 : (score <= 2000000000000000)) (PreH17 : (GreedyProgress values directions l r score )),
  (CharArray.full s n directions )
  **  (IntArray.full a n values )
  **  (Int64Array.full pre (n + 1 ) prefix )
|--
  EX (prefix_2: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth k directions 0) = 76) \/ ((Znth k directions 0) = 82))) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (directions)) = n) ”
  &&  “ (PrefixSums values prefix_2 ) ”
  &&  “ (0 <= (l + 1 )) ”
  &&  “ ((l + 1 ) < n) ”
  &&  “ (0 <= r) ”
  &&  “ (r < n) ”
  &&  “ ((l + 1 ) <= r) ”
  &&  “ (0 <= score) ”
  &&  “ (score <= 2000000000000000) ”
  &&  “ (GreedyProgress values directions (l + 1 ) r score ) ”
  &&  (IntArray.full a n values )
  **  (CharArray.full s n directions )
  **  (Int64Array.full pre (n + 1 ) prefix_2 )
) \/
(
forall (values: (@list Z)) (directions: (@list Z)) (n: Z) (prefix: (@list Z)) (l: Z) (r: Z) (score: Z)  (PreH1 : ((Znth l directions 0) <> 76)) (PreH2 : (l < r)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100000)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth k directions 0) = 76) \/ ((Znth k directions 0) = 82)))) (PreH7 : (n = ((@Zlength Z) (values)))) (PreH8 : (((@Zlength Z) (directions)) = n)) (PreH9 : (PrefixSums values prefix )) (PreH10 : (0 <= l)) (PreH11 : (l < n)) (PreH12 : (0 <= r)) (PreH13 : (r < n)) (PreH14 : (l <= r)) (PreH15 : (0 <= score)) (PreH16 : (score <= 2000000000000000)) (PreH17 : (GreedyProgress values directions l r score )),
  TT && emp 
|--
  “ (GreedyProgress values directions (l + 1 ) r score ) ”
  &&  emp
).

Definition solver_entail_wit_6_split_goal_1 :=
forall (values: (@list Z)) (directions: (@list Z)) (n: Z) (prefix: (@list Z)) (l: Z) (r: Z) (score: Z)  (PreH1 : ((Znth l directions 0) <> 76)) (PreH2 : (l < r)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100000)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth k directions 0) = 76) \/ ((Znth k directions 0) = 82)))) (PreH7 : (n = ((@Zlength Z) (values)))) (PreH8 : (((@Zlength Z) (directions)) = n)) (PreH9 : (PrefixSums values prefix )) (PreH10 : (0 <= l)) (PreH11 : (l < n)) (PreH12 : (0 <= r)) (PreH13 : (r < n)) (PreH14 : (l <= r)) (PreH15 : (0 <= score)) (PreH16 : (score <= 2000000000000000)) (PreH17 : (GreedyProgress values directions l r score )),
  (GreedyProgress values directions (l + 1 ) r score )
.

Definition solver_entail_wit_7_1 :=
forall (values: (@list Z)) (directions: (@list Z)) (a: Z) (s: Z) (n: Z) (pre: Z) (prefix: (@list Z)) (l: Z) (r: Z) (score: Z)  (PreH1 : (l >= r)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100000)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth k directions 0) = 76) \/ ((Znth k directions 0) = 82)))) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : (((@Zlength Z) (directions)) = n)) (PreH8 : (PrefixSums values prefix )) (PreH9 : (0 <= l)) (PreH10 : (l < n)) (PreH11 : (0 <= r)) (PreH12 : (r < n)) (PreH13 : (l <= r)) (PreH14 : (0 <= score)) (PreH15 : (score <= 2000000000000000)) (PreH16 : (GreedyProgress values directions l r score )),
  (IntArray.full a n values )
  **  (CharArray.full s n directions )
  **  (Int64Array.full pre (n + 1 ) prefix )
|--
  EX (prefix_2: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth k directions 0) = 76) \/ ((Znth k directions 0) = 82))) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (directions)) = n) ”
  &&  “ (PrefixSums values prefix_2 ) ”
  &&  “ (0 <= l) ”
  &&  “ (l < n) ”
  &&  “ (0 <= r) ”
  &&  “ (r < n) ”
  &&  “ (l <= r) ”
  &&  “ ((l < r) -> ((Znth l directions 0) = 76)) ”
  &&  “ (0 <= score) ”
  &&  “ (score <= 2000000000000000) ”
  &&  “ (GreedyProgress values directions l r score ) ”
  &&  (IntArray.full a n values )
  **  (CharArray.full s n directions )
  **  (Int64Array.full pre (n + 1 ) prefix_2 )
.

Definition solver_entail_wit_7_2 :=
forall (values: (@list Z)) (directions: (@list Z)) (a: Z) (s: Z) (n: Z) (pre: Z) (prefix: (@list Z)) (l: Z) (r: Z) (score: Z)  (PreH1 : ((Znth l directions 0) = 76)) (PreH2 : (l < r)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100000)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth k directions 0) = 76) \/ ((Znth k directions 0) = 82)))) (PreH7 : (n = ((@Zlength Z) (values)))) (PreH8 : (((@Zlength Z) (directions)) = n)) (PreH9 : (PrefixSums values prefix )) (PreH10 : (0 <= l)) (PreH11 : (l < n)) (PreH12 : (0 <= r)) (PreH13 : (r < n)) (PreH14 : (l <= r)) (PreH15 : (0 <= score)) (PreH16 : (score <= 2000000000000000)) (PreH17 : (GreedyProgress values directions l r score )),
  (CharArray.full s n directions )
  **  (IntArray.full a n values )
  **  (Int64Array.full pre (n + 1 ) prefix )
|--
  EX (prefix_2: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth k directions 0) = 76) \/ ((Znth k directions 0) = 82))) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (directions)) = n) ”
  &&  “ (PrefixSums values prefix_2 ) ”
  &&  “ (0 <= l) ”
  &&  “ (l < n) ”
  &&  “ (0 <= r) ”
  &&  “ (r < n) ”
  &&  “ (l <= r) ”
  &&  “ ((l < r) -> ((Znth l directions 0) = 76)) ”
  &&  “ (0 <= score) ”
  &&  “ (score <= 2000000000000000) ”
  &&  “ (GreedyProgress values directions l r score ) ”
  &&  (IntArray.full a n values )
  **  (CharArray.full s n directions )
  **  (Int64Array.full pre (n + 1 ) prefix_2 )
.

Definition solver_entail_wit_8 :=
(
forall (values: (@list Z)) (directions: (@list Z)) (a: Z) (s: Z) (n: Z) (pre: Z) (prefix: (@list Z)) (l: Z) (r: Z) (score: Z)  (PreH1 : ((Znth r directions 0) <> 82)) (PreH2 : (l < r)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100000)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth k directions 0) = 76) \/ ((Znth k directions 0) = 82)))) (PreH7 : (n = ((@Zlength Z) (values)))) (PreH8 : (((@Zlength Z) (directions)) = n)) (PreH9 : (PrefixSums values prefix )) (PreH10 : (0 <= l)) (PreH11 : (l < n)) (PreH12 : (0 <= r)) (PreH13 : (r < n)) (PreH14 : (l <= r)) (PreH15 : ((l < r) -> ((Znth l directions 0) = 76))) (PreH16 : (0 <= score)) (PreH17 : (score <= 2000000000000000)) (PreH18 : (GreedyProgress values directions l r score )),
  (CharArray.full s n directions )
  **  (IntArray.full a n values )
  **  (Int64Array.full pre (n + 1 ) prefix )
|--
  EX (prefix_2: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth k directions 0) = 76) \/ ((Znth k directions 0) = 82))) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (directions)) = n) ”
  &&  “ (PrefixSums values prefix_2 ) ”
  &&  “ (0 <= l) ”
  &&  “ (l < n) ”
  &&  “ (0 <= (r - 1 )) ”
  &&  “ ((r - 1 ) < n) ”
  &&  “ (l <= (r - 1 )) ”
  &&  “ ((l < (r - 1 )) -> ((Znth l directions 0) = 76)) ”
  &&  “ (0 <= score) ”
  &&  “ (score <= 2000000000000000) ”
  &&  “ (GreedyProgress values directions l (r - 1 ) score ) ”
  &&  (IntArray.full a n values )
  **  (CharArray.full s n directions )
  **  (Int64Array.full pre (n + 1 ) prefix_2 )
) \/
(
forall (values: (@list Z)) (directions: (@list Z)) (n: Z) (prefix: (@list Z)) (l: Z) (r: Z) (score: Z)  (PreH1 : ((Znth r directions 0) <> 82)) (PreH2 : (l < r)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100000)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth k directions 0) = 76) \/ ((Znth k directions 0) = 82)))) (PreH7 : (n = ((@Zlength Z) (values)))) (PreH8 : (((@Zlength Z) (directions)) = n)) (PreH9 : (PrefixSums values prefix )) (PreH10 : (0 <= l)) (PreH11 : (l < n)) (PreH12 : (0 <= r)) (PreH13 : (r < n)) (PreH14 : (l <= r)) (PreH15 : ((l < r) -> ((Znth l directions 0) = 76))) (PreH16 : (0 <= score)) (PreH17 : (score <= 2000000000000000)) (PreH18 : (GreedyProgress values directions l r score )),
  TT && emp 
|--
  “ (GreedyProgress values directions l (r - 1 ) score ) ”
  &&  emp
).

Definition solver_entail_wit_8_split_goal_1 :=
forall (values: (@list Z)) (directions: (@list Z)) (n: Z) (prefix: (@list Z)) (l: Z) (r: Z) (score: Z)  (PreH1 : ((Znth r directions 0) <> 82)) (PreH2 : (l < r)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100000)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth k directions 0) = 76) \/ ((Znth k directions 0) = 82)))) (PreH7 : (n = ((@Zlength Z) (values)))) (PreH8 : (((@Zlength Z) (directions)) = n)) (PreH9 : (PrefixSums values prefix )) (PreH10 : (0 <= l)) (PreH11 : (l < n)) (PreH12 : (0 <= r)) (PreH13 : (r < n)) (PreH14 : (l <= r)) (PreH15 : ((l < r) -> ((Znth l directions 0) = 76))) (PreH16 : (0 <= score)) (PreH17 : (score <= 2000000000000000)) (PreH18 : (GreedyProgress values directions l r score )),
  (GreedyProgress values directions l (r - 1 ) score )
.

Definition solver_entail_wit_9_1 :=
(
forall (values: (@list Z)) (directions: (@list Z)) (a: Z) (s: Z) (n: Z) (pre: Z) (prefix: (@list Z)) (l: Z) (r: Z) (score: Z)  (PreH1 : (l < r)) (PreH2 : ((Znth r directions 0) = 82)) (PreH3 : (l < r)) (PreH4 : (2 <= n)) (PreH5 : (n <= 200000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100000)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth k directions 0) = 76) \/ ((Znth k directions 0) = 82)))) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : (((@Zlength Z) (directions)) = n)) (PreH10 : (PrefixSums values prefix )) (PreH11 : (0 <= l)) (PreH12 : (l < n)) (PreH13 : (0 <= r)) (PreH14 : (r < n)) (PreH15 : (l <= r)) (PreH16 : ((l < r) -> ((Znth l directions 0) = 76))) (PreH17 : (0 <= score)) (PreH18 : (score <= 2000000000000000)) (PreH19 : (GreedyProgress values directions l r score )),
  (Int64Array.full pre (n + 1 ) prefix )
  **  (CharArray.full s n directions )
  **  (IntArray.full a n values )
|--
  EX (prefix_2: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth k directions 0) = 76) \/ ((Znth k directions 0) = 82))) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (directions)) = n) ”
  &&  “ (PrefixSums values prefix_2 ) ”
  &&  “ (0 <= (l + 1 )) ”
  &&  “ ((l + 1 ) < n) ”
  &&  “ (0 <= (r - 1 )) ”
  &&  “ ((r - 1 ) < n) ”
  &&  “ ((l + 1 ) <= ((r - 1 ) + 1 )) ”
  &&  “ (0 <= (score + ((Znth (r + 1 ) prefix 0) - (Znth l prefix 0) ) )) ”
  &&  “ ((score + ((Znth (r + 1 ) prefix 0) - (Znth l prefix 0) ) ) <= 2000000000000000) ”
  &&  “ (GreedyProgress values directions (l + 1 ) (r - 1 ) (score + ((Znth (r + 1 ) prefix 0) - (Znth l prefix 0) ) ) ) ”
  &&  (IntArray.full a n values )
  **  (CharArray.full s n directions )
  **  (Int64Array.full pre (n + 1 ) prefix_2 )
) \/
(
forall (values: (@list Z)) (directions: (@list Z)) (n: Z) (prefix: (@list Z)) (l: Z) (r: Z) (score: Z)  (PreH1 : (l < r)) (PreH2 : ((Znth r directions 0) = 82)) (PreH3 : (l < r)) (PreH4 : (2 <= n)) (PreH5 : (n <= 200000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100000)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth k directions 0) = 76) \/ ((Znth k directions 0) = 82)))) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : (((@Zlength Z) (directions)) = n)) (PreH10 : (PrefixSums values prefix )) (PreH11 : (0 <= l)) (PreH12 : (l < n)) (PreH13 : (0 <= r)) (PreH14 : (r < n)) (PreH15 : (l <= r)) (PreH16 : ((l < r) -> ((Znth l directions 0) = 76))) (PreH17 : (0 <= score)) (PreH18 : (score <= 2000000000000000)) (PreH19 : (GreedyProgress values directions l r score )),
  TT && emp 
|--
  “ (GreedyProgress values directions (l + 1 ) (r - 1 ) (score + ((Znth (r + 1 ) prefix 0) - (Znth l prefix 0) ) ) ) ”
  &&  “ ((score + ((Znth (r + 1 ) prefix 0) - (Znth l prefix 0) ) ) <= 2000000000000000) ”
  &&  “ (0 <= (score + ((Znth (r + 1 ) prefix 0) - (Znth l prefix 0) ) )) ”
  &&  emp
).

Definition solver_entail_wit_9_1_split_goal_1 :=
forall (values: (@list Z)) (directions: (@list Z)) (n: Z) (prefix: (@list Z)) (l: Z) (r: Z) (score: Z)  (PreH1 : (l < r)) (PreH2 : ((Znth r directions 0) = 82)) (PreH3 : (l < r)) (PreH4 : (2 <= n)) (PreH5 : (n <= 200000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100000)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth k directions 0) = 76) \/ ((Znth k directions 0) = 82)))) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : (((@Zlength Z) (directions)) = n)) (PreH10 : (PrefixSums values prefix )) (PreH11 : (0 <= l)) (PreH12 : (l < n)) (PreH13 : (0 <= r)) (PreH14 : (r < n)) (PreH15 : (l <= r)) (PreH16 : ((l < r) -> ((Znth l directions 0) = 76))) (PreH17 : (0 <= score)) (PreH18 : (score <= 2000000000000000)) (PreH19 : (GreedyProgress values directions l r score )),
  (GreedyProgress values directions (l + 1 ) (r - 1 ) (score + ((Znth (r + 1 ) prefix 0) - (Znth l prefix 0) ) ) )
.

Definition solver_entail_wit_9_1_split_goal_2 :=
forall (values: (@list Z)) (directions: (@list Z)) (n: Z) (prefix: (@list Z)) (l: Z) (r: Z) (score: Z)  (PreH1 : (l < r)) (PreH2 : ((Znth r directions 0) = 82)) (PreH3 : (l < r)) (PreH4 : (2 <= n)) (PreH5 : (n <= 200000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100000)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth k directions 0) = 76) \/ ((Znth k directions 0) = 82)))) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : (((@Zlength Z) (directions)) = n)) (PreH10 : (PrefixSums values prefix )) (PreH11 : (0 <= l)) (PreH12 : (l < n)) (PreH13 : (0 <= r)) (PreH14 : (r < n)) (PreH15 : (l <= r)) (PreH16 : ((l < r) -> ((Znth l directions 0) = 76))) (PreH17 : (0 <= score)) (PreH18 : (score <= 2000000000000000)) (PreH19 : (GreedyProgress values directions l r score )),
  ((score + ((Znth (r + 1 ) prefix 0) - (Znth l prefix 0) ) ) <= 2000000000000000)
.

Definition solver_entail_wit_9_1_split_goal_3 :=
forall (values: (@list Z)) (directions: (@list Z)) (n: Z) (prefix: (@list Z)) (l: Z) (r: Z) (score: Z)  (PreH1 : (l < r)) (PreH2 : ((Znth r directions 0) = 82)) (PreH3 : (l < r)) (PreH4 : (2 <= n)) (PreH5 : (n <= 200000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100000)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth k directions 0) = 76) \/ ((Znth k directions 0) = 82)))) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : (((@Zlength Z) (directions)) = n)) (PreH10 : (PrefixSums values prefix )) (PreH11 : (0 <= l)) (PreH12 : (l < n)) (PreH13 : (0 <= r)) (PreH14 : (r < n)) (PreH15 : (l <= r)) (PreH16 : ((l < r) -> ((Znth l directions 0) = 76))) (PreH17 : (0 <= score)) (PreH18 : (score <= 2000000000000000)) (PreH19 : (GreedyProgress values directions l r score )),
  (0 <= (score + ((Znth (r + 1 ) prefix 0) - (Znth l prefix 0) ) ))
.

Definition solver_entail_wit_9_2 :=
forall (values: (@list Z)) (directions: (@list Z)) (a: Z) (s: Z) (n: Z) (pre: Z) (prefix: (@list Z)) (l: Z) (r: Z) (score: Z)  (PreH1 : (l >= r)) (PreH2 : (l >= r)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100000)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth k directions 0) = 76) \/ ((Znth k directions 0) = 82)))) (PreH7 : (n = ((@Zlength Z) (values)))) (PreH8 : (((@Zlength Z) (directions)) = n)) (PreH9 : (PrefixSums values prefix )) (PreH10 : (0 <= l)) (PreH11 : (l < n)) (PreH12 : (0 <= r)) (PreH13 : (r < n)) (PreH14 : (l <= r)) (PreH15 : ((l < r) -> ((Znth l directions 0) = 76))) (PreH16 : (0 <= score)) (PreH17 : (score <= 2000000000000000)) (PreH18 : (GreedyProgress values directions l r score )),
  (IntArray.full a n values )
  **  (CharArray.full s n directions )
  **  (Int64Array.full pre (n + 1 ) prefix )
|--
  EX (prefix_2: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth k directions 0) = 76) \/ ((Znth k directions 0) = 82))) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (directions)) = n) ”
  &&  “ (PrefixSums values prefix_2 ) ”
  &&  “ (0 <= l) ”
  &&  “ (l < n) ”
  &&  “ (0 <= r) ”
  &&  “ (r < n) ”
  &&  “ (l <= (r + 1 )) ”
  &&  “ (0 <= score) ”
  &&  “ (score <= 2000000000000000) ”
  &&  “ (GreedyProgress values directions l r score ) ”
  &&  (IntArray.full a n values )
  **  (CharArray.full s n directions )
  **  (Int64Array.full pre (n + 1 ) prefix_2 )
.

Definition solver_return_wit_1 :=
(
forall (values: (@list Z)) (directions: (@list Z)) (a: Z) (s: Z) (n: Z) (pre: Z) (prefix: (@list Z)) (l: Z) (r: Z) (score: Z)  (PreH1 : (l >= r)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100000)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth k directions 0) = 76) \/ ((Znth k directions 0) = 82)))) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : (((@Zlength Z) (directions)) = n)) (PreH8 : (PrefixSums values prefix )) (PreH9 : (0 <= l)) (PreH10 : (l < n)) (PreH11 : (0 <= r)) (PreH12 : (r < n)) (PreH13 : (l <= (r + 1 ))) (PreH14 : (0 <= score)) (PreH15 : (score <= 2000000000000000)) (PreH16 : (GreedyProgress values directions l r score )),
  (IntArray.full a n values )
  **  (CharArray.full s n directions )
  **  (Int64Array.full pre (n + 1 ) prefix )
|--
  “ (Spec values directions score ) ”
  &&  (IntArray.full a n values )
  **  (CharArray.full s n directions )
  **  (Int64Array.full_shape pre (n + 1 ) )
) \/
(
forall (values: (@list Z)) (directions: (@list Z)) (n: Z) (pre: Z) (prefix: (@list Z)) (l: Z) (r: Z) (score: Z)  (PreH1 : (l >= r)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100000)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth k directions 0) = 76) \/ ((Znth k directions 0) = 82)))) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : (((@Zlength Z) (directions)) = n)) (PreH8 : (PrefixSums values prefix )) (PreH9 : (0 <= l)) (PreH10 : (l < n)) (PreH11 : (0 <= r)) (PreH12 : (r < n)) (PreH13 : (l <= (r + 1 ))) (PreH14 : (0 <= score)) (PreH15 : (score <= 2000000000000000)) (PreH16 : (GreedyProgress values directions l r score )),
  (Int64Array.full pre (n + 1 ) prefix )
|--
  “ (Spec values directions score ) ”
  &&  (Int64Array.full_shape pre (n + 1 ) )
).

Definition solver_return_wit_1_split_goal_1 :=
forall (values: (@list Z)) (directions: (@list Z)) (n: Z) (pre: Z) (prefix: (@list Z)) (l: Z) (r: Z) (score: Z)  (PreH1 : (l >= r)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100000)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth k directions 0) = 76) \/ ((Znth k directions 0) = 82)))) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : (((@Zlength Z) (directions)) = n)) (PreH8 : (PrefixSums values prefix )) (PreH9 : (0 <= l)) (PreH10 : (l < n)) (PreH11 : (0 <= r)) (PreH12 : (r < n)) (PreH13 : (l <= (r + 1 ))) (PreH14 : (0 <= score)) (PreH15 : (score <= 2000000000000000)) (PreH16 : (GreedyProgress values directions l r score )),
  (Int64Array.full pre (n + 1 ) prefix )
|--
  “ (Spec values directions score ) ”
.

Definition solver_return_wit_1_split_goal_spatial :=
forall (values: (@list Z)) (directions: (@list Z)) (n: Z) (pre: Z) (prefix: (@list Z)) (l: Z) (r: Z) (score: Z)  (PreH1 : (l >= r)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100000)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth k directions 0) = 76) \/ ((Znth k directions 0) = 82)))) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : (((@Zlength Z) (directions)) = n)) (PreH8 : (PrefixSums values prefix )) (PreH9 : (0 <= l)) (PreH10 : (l < n)) (PreH11 : (0 <= r)) (PreH12 : (r < n)) (PreH13 : (l <= (r + 1 ))) (PreH14 : (0 <= score)) (PreH15 : (score <= 2000000000000000)) (PreH16 : (GreedyProgress values directions l r score )),
  (Int64Array.full pre (n + 1 ) prefix )
|--
  (Int64Array.full_shape pre (n + 1 ) )
.

Definition solver_partial_solve_wit_1 :=
forall (values: (@list Z)) (directions: (@list Z)) (a: Z) (s: Z) (n: Z) (pre: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i values 0)) /\ ((Znth i values 0) <= 100000)))) (PreH4 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((Znth i directions 0) = 76) \/ ((Znth i directions 0) = 82)))) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (((@Zlength Z) (directions)) = n)),
  (IntArray.full a n values )
  **  (CharArray.full s n directions )
  **  (Int64Array.undef_full pre (n + 1 ) )
|--
  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i values 0)) /\ ((Znth i values 0) <= 100000))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> (((Znth i directions 0) = 76) \/ ((Znth i directions 0) = 82))) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (directions)) = n) ”
  &&  (((pre + (0 * sizeof(INT64)))) # Int64  |->_)
  **  (Int64Array.undef_seg pre 1 (n + 1 ) )
  **  (IntArray.full a n values )
  **  (CharArray.full s n directions )
.

Definition solver_partial_solve_wit_2 :=
forall (values: (@list Z)) (directions: (@list Z)) (a: Z) (s: Z) (n: Z) (pre: Z) (prefix: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100000)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth k directions 0) = 76) \/ ((Znth k directions 0) = 82)))) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : (((@Zlength Z) (directions)) = n)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (prefix)) = (i + 1 ))) (PreH11 : (PrefixSumsPrefix values prefix )),
  (IntArray.full a n values )
  **  (CharArray.full s n directions )
  **  (Int64Array.seg pre 0 (i + 1 ) prefix )
  **  (Int64Array.undef_seg pre (i + 1 ) (n + 1 ) )
|--
  “ (i < n) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth k directions 0) = 76) \/ ((Znth k directions 0) = 82))) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (directions)) = n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (((@Zlength Z) (prefix)) = (i + 1 )) ”
  &&  “ (PrefixSumsPrefix values prefix ) ”
  &&  (((pre + (i * sizeof(INT64)))) # Int64  |-> (Znth (i - 0 ) prefix 0))
  **  (Int64Array.missing_i pre i 0 (i + 1 ) prefix )
  **  (IntArray.full a n values )
  **  (CharArray.full s n directions )
  **  (Int64Array.undef_seg pre (i + 1 ) (n + 1 ) )
.

Definition solver_partial_solve_wit_3 :=
forall (values: (@list Z)) (directions: (@list Z)) (a: Z) (s: Z) (n: Z) (pre: Z) (prefix: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100000)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth k directions 0) = 76) \/ ((Znth k directions 0) = 82)))) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : (((@Zlength Z) (directions)) = n)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (prefix)) = (i + 1 ))) (PreH11 : (PrefixSumsPrefix values prefix )),
  (Int64Array.seg pre 0 (i + 1 ) prefix )
  **  (IntArray.full a n values )
  **  (CharArray.full s n directions )
  **  (Int64Array.undef_seg pre (i + 1 ) (n + 1 ) )
|--
  “ (i < n) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth k directions 0) = 76) \/ ((Znth k directions 0) = 82))) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (directions)) = n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (((@Zlength Z) (prefix)) = (i + 1 )) ”
  &&  “ (PrefixSumsPrefix values prefix ) ”
  &&  (((a + (i * sizeof(INT)))) # Int  |-> (Znth i values 0))
  **  (IntArray.missing_i a i 0 n values )
  **  (Int64Array.seg pre 0 (i + 1 ) prefix )
  **  (CharArray.full s n directions )
  **  (Int64Array.undef_seg pre (i + 1 ) (n + 1 ) )
.

Definition solver_partial_solve_wit_4 :=
forall (values: (@list Z)) (directions: (@list Z)) (a: Z) (s: Z) (n: Z) (pre: Z) (prefix: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100000)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth k directions 0) = 76) \/ ((Znth k directions 0) = 82)))) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : (((@Zlength Z) (directions)) = n)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (prefix)) = (i + 1 ))) (PreH11 : (PrefixSumsPrefix values prefix )),
  (IntArray.full a n values )
  **  (Int64Array.seg pre 0 (i + 1 ) prefix )
  **  (CharArray.full s n directions )
  **  (Int64Array.undef_seg pre (i + 1 ) (n + 1 ) )
|--
  “ (i < n) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth k directions 0) = 76) \/ ((Znth k directions 0) = 82))) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (directions)) = n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (((@Zlength Z) (prefix)) = (i + 1 )) ”
  &&  “ (PrefixSumsPrefix values prefix ) ”
  &&  (((pre + ((i + 1 ) * sizeof(INT64)))) # Int64  |->_)
  **  (Int64Array.undef_seg pre ((i + 1 ) + 1 ) (n + 1 ) )
  **  (IntArray.full a n values )
  **  (Int64Array.seg pre 0 (i + 1 ) prefix )
  **  (CharArray.full s n directions )
.

Definition solver_partial_solve_wit_5 :=
forall (values: (@list Z)) (directions: (@list Z)) (a: Z) (s: Z) (n: Z) (pre: Z) (prefix: (@list Z)) (l: Z) (r: Z) (score: Z)  (PreH1 : (l < r)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100000)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth k directions 0) = 76) \/ ((Znth k directions 0) = 82)))) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : (((@Zlength Z) (directions)) = n)) (PreH8 : (PrefixSums values prefix )) (PreH9 : (0 <= l)) (PreH10 : (l < n)) (PreH11 : (0 <= r)) (PreH12 : (r < n)) (PreH13 : (l <= r)) (PreH14 : (0 <= score)) (PreH15 : (score <= 2000000000000000)) (PreH16 : (GreedyProgress values directions l r score )),
  (IntArray.full a n values )
  **  (CharArray.full s n directions )
  **  (Int64Array.full pre (n + 1 ) prefix )
|--
  “ (l < r) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth k directions 0) = 76) \/ ((Znth k directions 0) = 82))) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (directions)) = n) ”
  &&  “ (PrefixSums values prefix ) ”
  &&  “ (0 <= l) ”
  &&  “ (l < n) ”
  &&  “ (0 <= r) ”
  &&  “ (r < n) ”
  &&  “ (l <= r) ”
  &&  “ (0 <= score) ”
  &&  “ (score <= 2000000000000000) ”
  &&  “ (GreedyProgress values directions l r score ) ”
  &&  (((s + (l * sizeof(CHAR)))) # Char  |-> (Znth l directions 0))
  **  (CharArray.missing_i s l 0 n directions )
  **  (IntArray.full a n values )
  **  (Int64Array.full pre (n + 1 ) prefix )
.

Definition solver_partial_solve_wit_6 :=
forall (values: (@list Z)) (directions: (@list Z)) (a: Z) (s: Z) (n: Z) (pre: Z) (prefix: (@list Z)) (l: Z) (r: Z) (score: Z)  (PreH1 : (l < r)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100000)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth k directions 0) = 76) \/ ((Znth k directions 0) = 82)))) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : (((@Zlength Z) (directions)) = n)) (PreH8 : (PrefixSums values prefix )) (PreH9 : (0 <= l)) (PreH10 : (l < n)) (PreH11 : (0 <= r)) (PreH12 : (r < n)) (PreH13 : (l <= r)) (PreH14 : ((l < r) -> ((Znth l directions 0) = 76))) (PreH15 : (0 <= score)) (PreH16 : (score <= 2000000000000000)) (PreH17 : (GreedyProgress values directions l r score )),
  (IntArray.full a n values )
  **  (CharArray.full s n directions )
  **  (Int64Array.full pre (n + 1 ) prefix )
|--
  “ (l < r) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth k directions 0) = 76) \/ ((Znth k directions 0) = 82))) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (directions)) = n) ”
  &&  “ (PrefixSums values prefix ) ”
  &&  “ (0 <= l) ”
  &&  “ (l < n) ”
  &&  “ (0 <= r) ”
  &&  “ (r < n) ”
  &&  “ (l <= r) ”
  &&  “ ((l < r) -> ((Znth l directions 0) = 76)) ”
  &&  “ (0 <= score) ”
  &&  “ (score <= 2000000000000000) ”
  &&  “ (GreedyProgress values directions l r score ) ”
  &&  (((s + (r * sizeof(CHAR)))) # Char  |-> (Znth r directions 0))
  **  (CharArray.missing_i s r 0 n directions )
  **  (IntArray.full a n values )
  **  (Int64Array.full pre (n + 1 ) prefix )
.

Definition solver_partial_solve_wit_7 :=
forall (values: (@list Z)) (directions: (@list Z)) (a: Z) (s: Z) (n: Z) (pre: Z) (prefix: (@list Z)) (l: Z) (r: Z) (score: Z)  (PreH1 : (l < r)) (PreH2 : ((Znth r directions 0) = 82)) (PreH3 : (l < r)) (PreH4 : (2 <= n)) (PreH5 : (n <= 200000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100000)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth k directions 0) = 76) \/ ((Znth k directions 0) = 82)))) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : (((@Zlength Z) (directions)) = n)) (PreH10 : (PrefixSums values prefix )) (PreH11 : (0 <= l)) (PreH12 : (l < n)) (PreH13 : (0 <= r)) (PreH14 : (r < n)) (PreH15 : (l <= r)) (PreH16 : ((l < r) -> ((Znth l directions 0) = 76))) (PreH17 : (0 <= score)) (PreH18 : (score <= 2000000000000000)) (PreH19 : (GreedyProgress values directions l r score )),
  (CharArray.full s n directions )
  **  (IntArray.full a n values )
  **  (Int64Array.full pre (n + 1 ) prefix )
|--
  “ (l < r) ”
  &&  “ ((Znth r directions 0) = 82) ”
  &&  “ (l < r) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth k directions 0) = 76) \/ ((Znth k directions 0) = 82))) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (directions)) = n) ”
  &&  “ (PrefixSums values prefix ) ”
  &&  “ (0 <= l) ”
  &&  “ (l < n) ”
  &&  “ (0 <= r) ”
  &&  “ (r < n) ”
  &&  “ (l <= r) ”
  &&  “ ((l < r) -> ((Znth l directions 0) = 76)) ”
  &&  “ (0 <= score) ”
  &&  “ (score <= 2000000000000000) ”
  &&  “ (GreedyProgress values directions l r score ) ”
  &&  (((pre + ((r + 1 ) * sizeof(INT64)))) # Int64  |-> (Znth (r + 1 ) prefix 0))
  **  (Int64Array.missing_i pre (r + 1 ) 0 (n + 1 ) prefix )
  **  (CharArray.full s n directions )
  **  (IntArray.full a n values )
.

Definition solver_partial_solve_wit_8 :=
forall (values: (@list Z)) (directions: (@list Z)) (a: Z) (s: Z) (n: Z) (pre: Z) (prefix: (@list Z)) (l: Z) (r: Z) (score: Z)  (PreH1 : (l < r)) (PreH2 : ((Znth r directions 0) = 82)) (PreH3 : (l < r)) (PreH4 : (2 <= n)) (PreH5 : (n <= 200000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100000)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth k directions 0) = 76) \/ ((Znth k directions 0) = 82)))) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : (((@Zlength Z) (directions)) = n)) (PreH10 : (PrefixSums values prefix )) (PreH11 : (0 <= l)) (PreH12 : (l < n)) (PreH13 : (0 <= r)) (PreH14 : (r < n)) (PreH15 : (l <= r)) (PreH16 : ((l < r) -> ((Znth l directions 0) = 76))) (PreH17 : (0 <= score)) (PreH18 : (score <= 2000000000000000)) (PreH19 : (GreedyProgress values directions l r score )),
  (Int64Array.full pre (n + 1 ) prefix )
  **  (CharArray.full s n directions )
  **  (IntArray.full a n values )
|--
  “ (l < r) ”
  &&  “ ((Znth r directions 0) = 82) ”
  &&  “ (l < r) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth k directions 0) = 76) \/ ((Znth k directions 0) = 82))) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (directions)) = n) ”
  &&  “ (PrefixSums values prefix ) ”
  &&  “ (0 <= l) ”
  &&  “ (l < n) ”
  &&  “ (0 <= r) ”
  &&  “ (r < n) ”
  &&  “ (l <= r) ”
  &&  “ ((l < r) -> ((Znth l directions 0) = 76)) ”
  &&  “ (0 <= score) ”
  &&  “ (score <= 2000000000000000) ”
  &&  “ (GreedyProgress values directions l r score ) ”
  &&  (((pre + (l * sizeof(INT64)))) # Int64  |-> (Znth l prefix 0))
  **  (Int64Array.missing_i pre l 0 (n + 1 ) prefix )
  **  (CharArray.full s n directions )
  **  (IntArray.full a n values )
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
Axiom proof_of_solver_entail_wit_1 : solver_entail_wit_1.
Axiom proof_of_solver_entail_wit_2 : solver_entail_wit_2.
Axiom proof_of_solver_entail_wit_3 : solver_entail_wit_3.
Axiom proof_of_solver_entail_wit_4 : solver_entail_wit_4.
Axiom proof_of_solver_entail_wit_5 : solver_entail_wit_5.
Axiom proof_of_solver_entail_wit_6 : solver_entail_wit_6.
Axiom proof_of_solver_entail_wit_7_1 : solver_entail_wit_7_1.
Axiom proof_of_solver_entail_wit_7_2 : solver_entail_wit_7_2.
Axiom proof_of_solver_entail_wit_8 : solver_entail_wit_8.
Axiom proof_of_solver_entail_wit_9_1 : solver_entail_wit_9_1.
Axiom proof_of_solver_entail_wit_9_2 : solver_entail_wit_9_2.
Axiom proof_of_solver_return_wit_1 : solver_return_wit_1.
Axiom proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1.
Axiom proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2.
Axiom proof_of_solver_partial_solve_wit_3 : solver_partial_solve_wit_3.
Axiom proof_of_solver_partial_solve_wit_4 : solver_partial_solve_wit_4.
Axiom proof_of_solver_partial_solve_wit_5 : solver_partial_solve_wit_5.
Axiom proof_of_solver_partial_solve_wit_6 : solver_partial_solve_wit_6.
Axiom proof_of_solver_partial_solve_wit_7 : solver_partial_solve_wit_7.
Axiom proof_of_solver_partial_solve_wit_8 : solver_partial_solve_wit_8.

End VC_Correct.
