From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_lib.
Local Open Scope sac.

Module Specs.
Module solver.
Definition default : naive_C_Rules.Spec ([ * i8; i32;  * i32; i32;  * i64], void)%ctype :=
  fun F =>
ALL (text: (@list Z)),
ALL (tries: (@list Z)),
HoareFun ([ * i8; i32;  * i32; i32;  * i64], void)%ctype
  (fun '((_ as s), ((_ as n), ((_ as p), ((_ as m), (_ as cnt))))) =>
  (“ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 200000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((97 <= (Znth i text 0)) /\ ((Znth i text 0) <= 122))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < m)) -> ((1 <= (Znth i tries 0)) /\ ((Znth i tries 0) < n))) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ (m = ((@Zlength Z) (tries))) ”
  &&  (CharArray.full s n text )
  **  (IntArray.full p m tries )
  **  (Int64Array.undef_full cnt 26 )
  **  (Int64Array.undef_full ( &( "diff" ) ) (n + 1 ) )))
  (fun '((_ as s), ((_ as n), ((_ as p), ((_ as m), (_ as cnt))))) (_ : unit) =>
  (EX (out: (@list Z))  (diff_after: (@list Z)) ,
  “ (Spec text tries out ) ”
  &&  “ (((@Zlength Z) (diff_after)) = (n + 1 )) ”
  &&  (CharArray.full s n text )
  **  (IntArray.full p m tries )
  **  (Int64Array.full cnt 26 out )
  **  (Int64Array.full ( &( "diff" ) ) (n + 1 ) diff_after )))
  F.
End solver.
Module memset.
Definition default : naive_C_Rules.Spec ([ * void; i32; u32],  * void)%ctype :=
  fun F =>
HoareFun ([ * void; i32; u32],  * void)%ctype
  (fun '((_ as dst), ((_ as c), (_ as n))) =>
  (“ (0 <= n) ”
  &&  “ (c = 0) ”
  &&  “ (aligned_4 dst ) ”
  &&  (UCharArray.undef_full dst n )))
  (fun '((_ as dst), ((_ as c), (_ as n))) retval =>
  (“ (retval = dst) ”
  &&  “ (aligned_4 dst ) ”
  &&  (UCharArray.full dst n ((@repeat_Z Z) (0) (n)) )))
  F.
End memset.
End Specs.

Module FnPtrSpec.
Module solver.
Definition default : Assertion :=
  func_ptr_spec ( &( "solver" ) ) Specs.solver.default.
End solver.
Module memset.
Definition default : Assertion :=
  func_ptr_spec ( &( "memset" ) ) Specs.memset.default.
End memset.
End FnPtrSpec.

(*----- Function memset -----*)

Definition memset_safety_wit_1 :=
forall (dst: Z) (c: Z) (n: Z)  (PreH1 : (0 <= n)) (PreH2 : (c = 0)) (PreH3 : (aligned_4 dst )),
  ((( &( "i" ) )) # UInt  |->_)
  **  ((( &( "p" ) )) # Ptr  |-> dst)
  **  ((( &( "dst" ) )) # Ptr  |-> dst)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "n" ) )) # UInt  |-> n)
  **  (UCharArray.undef_full dst n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition memset_safety_wit_2 :=
forall (dst: Z) (c: Z) (n: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= n)) (PreH3 : (c = 0)) (PreH4 : (aligned_4 dst )) (PreH5 : (0 <= i)) (PreH6 : (i <= n)),
  (UCharArray.full dst (i + 1 ) ((@app Z) (((@repeat_Z Z) (0) (i))) (((@cons Z) (c) ((@nil Z))))) )
  **  (UCharArray.undef_seg dst (i + 1 ) n )
  **  ((( &( "dst" ) )) # Ptr  |-> dst)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "n" ) )) # UInt  |-> n)
  **  ((( &( "p" ) )) # Ptr  |-> dst)
  **  ((( &( "i" ) )) # UInt  |-> i)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition memset_entail_wit_1 :=
(
forall (dst: Z) (c: Z) (n: Z)  (PreH1 : (0 <= n)) (PreH2 : (c = 0)) (PreH3 : (aligned_4 dst )),
  (UCharArray.undef_full dst n )
|--
  “ (0 <= n) ”
  &&  “ (c = 0) ”
  &&  “ (aligned_4 dst ) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  (UCharArray.full dst 0 ((@repeat_Z Z) (0) (0)) )
  **  (UCharArray.undef_seg dst 0 n )
) \/
(
forall (dst: Z) (c: Z) (n: Z)  (PreH1 : (0 <= n)) (PreH2 : (c = 0)) (PreH3 : (aligned_4 dst )),
  TT && emp 
|--
  “ (((@repeat_Z Z) (0) (0)) = (@nil Z)) ”
  &&  emp
).

Definition memset_entail_wit_1_split_goal_1 :=
forall (dst: Z) (c: Z) (n: Z)  (PreH1 : (0 <= n)) (PreH2 : (c = 0)) (PreH3 : (aligned_4 dst )),
  (((@repeat_Z Z) (0) (0)) = (@nil Z))
.

Definition memset_entail_wit_2 :=
(
forall (dst: Z) (c: Z) (n: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= n)) (PreH3 : (c = 0)) (PreH4 : (aligned_4 dst )) (PreH5 : (0 <= i)) (PreH6 : (i <= n)),
  (UCharArray.full dst (i + 1 ) ((@app Z) (((@repeat_Z Z) (0) (i))) (((@cons Z) (c) ((@nil Z))))) )
  **  (UCharArray.undef_seg dst (i + 1 ) n )
|--
  “ (0 <= n) ”
  &&  “ (c = 0) ”
  &&  “ (aligned_4 dst ) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  (UCharArray.full dst (i + 1 ) ((@repeat_Z Z) (0) ((i + 1 ))) )
  **  (UCharArray.undef_seg dst (i + 1 ) n )
) \/
(
forall (dst: Z) (c: Z) (n: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= n)) (PreH3 : (c = 0)) (PreH4 : (aligned_4 dst )) (PreH5 : (0 <= i)) (PreH6 : (i <= n)),
  TT && emp 
|--
  “ (((@app Z) (((@repeat_Z Z) (0) (i))) (((@cons Z) (0) ((@nil Z))))) = ((@repeat_Z Z) (0) ((i + 1 )))) ”
  &&  emp
).

Definition memset_entail_wit_2_split_goal_1 :=
forall (dst: Z) (c: Z) (n: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= n)) (PreH3 : (c = 0)) (PreH4 : (aligned_4 dst )) (PreH5 : (0 <= i)) (PreH6 : (i <= n)),
  (((@app Z) (((@repeat_Z Z) (0) (i))) (((@cons Z) (0) ((@nil Z))))) = ((@repeat_Z Z) (0) ((i + 1 ))))
.

Definition memset_return_wit_1 :=
(
forall (dst: Z) (c: Z) (n: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= n)) (PreH3 : (c = 0)) (PreH4 : (aligned_4 dst )) (PreH5 : (0 <= i)) (PreH6 : (i <= n)),
  (UCharArray.full dst i ((@repeat_Z Z) (0) (i)) )
  **  (UCharArray.undef_seg dst i n )
|--
  “ (dst = dst) ”
  &&  “ (aligned_4 dst ) ”
  &&  (UCharArray.full dst n ((@repeat_Z Z) (0) (n)) )
) \/
(
forall (dst: Z) (c: Z) (n: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= n)) (PreH3 : (c = 0)) (PreH4 : (aligned_4 dst )) (PreH5 : (0 <= i)) (PreH6 : (i <= n)),
  (UCharArray.full dst i ((@repeat_Z Z) (0) (i)) )
|--
  (UCharArray.full dst n ((@repeat_Z Z) (0) (n)) )
).

Definition memset_return_wit_1_split_goal_spatial :=
forall (dst: Z) (c: Z) (n: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= n)) (PreH3 : (c = 0)) (PreH4 : (aligned_4 dst )) (PreH5 : (0 <= i)) (PreH6 : (i <= n)),
  (UCharArray.full dst i ((@repeat_Z Z) (0) (i)) )
|--
  (UCharArray.full dst n ((@repeat_Z Z) (0) (n)) )
.

Definition memset_partial_solve_wit_1 :=
forall (dst: Z) (c: Z) (n: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= n)) (PreH3 : (c = 0)) (PreH4 : (aligned_4 dst )) (PreH5 : (0 <= i)) (PreH6 : (i <= n)),
  (UCharArray.full dst i ((@repeat_Z Z) (0) (i)) )
  **  (UCharArray.undef_seg dst i n )
|--
  “ (i < n) ”
  &&  “ (0 <= n) ”
  &&  “ (c = 0) ”
  &&  “ (aligned_4 dst ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  (((dst + (i * sizeof(UCHAR)))) # UChar  |->_)
  **  (UCharArray.undef_seg dst (i + 1 ) n )
  **  (UCharArray.full dst i ((@repeat_Z Z) (0) (i)) )
.

(*----- Function solver -----*)

Definition solver_safety_wit_1 :=
forall (text: (@list Z)) (tries: (@list Z)) (s: Z) (n: Z) (p: Z) (m: Z) (cnt: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 200000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k tries 0)) /\ ((Znth k tries 0) < n)))) (PreH7 : (n = ((@Zlength Z) (text)))) (PreH8 : (m = ((@Zlength Z) (tries)))) (PreH9 : (aligned_4 (( &( "diff" ) ) + (0 * sizeof(INT64))) )),
  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "cnt" ) )) # Ptr  |-> cnt)
  **  (CharArray.full s n text )
  **  (IntArray.full p m tries )
  **  (Int64Array.undef_full cnt 26 )
  **  (UCharArray.undef_full (( &( "diff" ) ) + (0 * sizeof(INT64))) (sizeof(INT64) * (n + 1 ) ) )
|--
  “ ((n + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n + 1 )) ”
.

Definition solver_safety_wit_2 :=
forall (text: (@list Z)) (tries: (@list Z)) (s: Z) (n: Z) (p: Z) (m: Z) (cnt: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 200000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k tries 0)) /\ ((Znth k tries 0) < n)))) (PreH7 : (n = ((@Zlength Z) (text)))) (PreH8 : (m = ((@Zlength Z) (tries)))) (PreH9 : (aligned_4 (( &( "diff" ) ) + (0 * sizeof(INT64))) )),
  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "cnt" ) )) # Ptr  |-> cnt)
  **  (CharArray.full s n text )
  **  (IntArray.full p m tries )
  **  (Int64Array.undef_full cnt 26 )
  **  (UCharArray.undef_full (( &( "diff" ) ) + (0 * sizeof(INT64))) (sizeof(INT64) * (n + 1 ) ) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_3 :=
forall (text: (@list Z)) (tries: (@list Z)) (s: Z) (n: Z) (p: Z) (m: Z) (cnt: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 200000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k tries 0)) /\ ((Znth k tries 0) < n)))) (PreH7 : (n = ((@Zlength Z) (text)))) (PreH8 : (m = ((@Zlength Z) (tries)))) (PreH9 : (aligned_4 (( &( "diff" ) ) + (0 * sizeof(INT64))) )),
  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "cnt" ) )) # Ptr  |-> cnt)
  **  (CharArray.full s n text )
  **  (IntArray.full p m tries )
  **  (Int64Array.undef_full cnt 26 )
  **  (UCharArray.undef_full (( &( "diff" ) ) + (0 * sizeof(INT64))) (sizeof(INT64) * (n + 1 ) ) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_4 :=
forall (text: (@list Z)) (tries: (@list Z)) (s: Z) (n: Z) (p: Z) (m: Z) (cnt: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 200000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k tries 0)) /\ ((Znth k tries 0) < n)))) (PreH7 : (n = ((@Zlength Z) (text)))) (PreH8 : (m = ((@Zlength Z) (tries)))) (PreH9 : (aligned_4 (( &( "diff" ) ) + (0 * sizeof(INT64))) )),
  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "cnt" ) )) # Ptr  |-> cnt)
  **  (CharArray.full s n text )
  **  (IntArray.full p m tries )
  **  (Int64Array.undef_full cnt 26 )
  **  (UCharArray.undef_full (( &( "diff" ) ) + (0 * sizeof(INT64))) (sizeof(INT64) * (n + 1 ) ) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_5 :=
forall (text: (@list Z)) (tries: (@list Z)) (s: Z) (n: Z) (p: Z) (m: Z) (cnt: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 200000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k tries 0)) /\ ((Znth k tries 0) < n)))) (PreH7 : (n = ((@Zlength Z) (text)))) (PreH8 : (m = ((@Zlength Z) (tries)))) (PreH9 : (aligned_4 (( &( "diff" ) ) + (0 * sizeof(INT64))) )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "cnt" ) )) # Ptr  |-> cnt)
  **  (CharArray.full s n text )
  **  (IntArray.full p m tries )
  **  (Int64Array.undef_full cnt 26 )
  **  (Int64Array.full ( &( "diff" ) ) (n + 1 ) ((@repeat_Z Z) (0) ((n + 1 ))) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_6 :=
forall (text: (@list Z)) (tries: (@list Z)) (s: Z) (n: Z) (p: Z) (m: Z) (cnt: Z) (diff_l: (@list Z)) (i: Z)  (PreH1 : (i < m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 200000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k tries 0)) /\ ((Znth k tries 0) < n)))) (PreH8 : (n = ((@Zlength Z) (text)))) (PreH9 : (m = ((@Zlength Z) (tries)))) (PreH10 : (0 <= i)) (PreH11 : (i <= m)) (PreH12 : (DifferencePrefix tries n i diff_l )) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-i) <= (Znth k diff_l 0)) /\ ((Znth k diff_l 0) <= i)))),
  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "cnt" ) )) # Ptr  |-> cnt)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full s n text )
  **  (IntArray.full p m tries )
  **  (Int64Array.undef_full cnt 26 )
  **  (Int64Array.full ( &( "diff" ) ) (n + 1 ) diff_l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_7 :=
forall (text: (@list Z)) (tries: (@list Z)) (s: Z) (n: Z) (p: Z) (m: Z) (cnt: Z) (diff_l: (@list Z)) (i: Z)  (PreH1 : (i < m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 200000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k tries 0)) /\ ((Znth k tries 0) < n)))) (PreH8 : (n = ((@Zlength Z) (text)))) (PreH9 : (m = ((@Zlength Z) (tries)))) (PreH10 : (0 <= i)) (PreH11 : (i <= m)) (PreH12 : (DifferencePrefix tries n i diff_l )) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-i) <= (Znth k diff_l 0)) /\ ((Znth k diff_l 0) <= i)))),
  (Int64Array.full ( &( "diff" ) ) (n + 1 ) diff_l )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "cnt" ) )) # Ptr  |-> cnt)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full s n text )
  **  (IntArray.full p m tries )
  **  (Int64Array.undef_full cnt 26 )
|--
  “ (((Znth 0 diff_l 0) + 1 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth 0 diff_l 0) + 1 )) ”
.

Definition solver_safety_wit_8 :=
forall (text: (@list Z)) (tries: (@list Z)) (s: Z) (n: Z) (p: Z) (m: Z) (cnt: Z) (diff_l: (@list Z)) (i: Z)  (PreH1 : (i < m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 200000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k tries 0)) /\ ((Znth k tries 0) < n)))) (PreH8 : (n = ((@Zlength Z) (text)))) (PreH9 : (m = ((@Zlength Z) (tries)))) (PreH10 : (0 <= i)) (PreH11 : (i <= m)) (PreH12 : (DifferencePrefix tries n i diff_l )) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-i) <= (Znth k diff_l 0)) /\ ((Znth k diff_l 0) <= i)))),
  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "cnt" ) )) # Ptr  |-> cnt)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full s n text )
  **  (IntArray.full p m tries )
  **  (Int64Array.undef_full cnt 26 )
  **  (Int64Array.full ( &( "diff" ) ) (n + 1 ) diff_l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_9 :=
forall (text: (@list Z)) (tries: (@list Z)) (s: Z) (n: Z) (p: Z) (m: Z) (cnt: Z) (diff_l: (@list Z)) (i: Z)  (PreH1 : (i < m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 200000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k tries 0)) /\ ((Znth k tries 0) < n)))) (PreH8 : (n = ((@Zlength Z) (text)))) (PreH9 : (m = ((@Zlength Z) (tries)))) (PreH10 : (0 <= i)) (PreH11 : (i <= m)) (PreH12 : (DifferencePrefix tries n i diff_l )) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-i) <= (Znth k diff_l 0)) /\ ((Znth k diff_l 0) <= i)))),
  (Int64Array.full ( &( "diff" ) ) (n + 1 ) diff_l )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "cnt" ) )) # Ptr  |-> cnt)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full s n text )
  **  (IntArray.full p m tries )
  **  (Int64Array.undef_full cnt 26 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_10 :=
(
forall (text: (@list Z)) (tries: (@list Z)) (s: Z) (n: Z) (p: Z) (m: Z) (cnt: Z) (diff_l: (@list Z)) (i: Z)  (PreH1 : (i < m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 200000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k tries 0)) /\ ((Znth k tries 0) < n)))) (PreH8 : (n = ((@Zlength Z) (text)))) (PreH9 : (m = ((@Zlength Z) (tries)))) (PreH10 : (0 <= i)) (PreH11 : (i <= m)) (PreH12 : (DifferencePrefix tries n i diff_l )) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-i) <= (Znth k diff_l 0)) /\ ((Znth k diff_l 0) <= i)))),
  (Int64Array.full ( &( "diff" ) ) (n + 1 ) ((@replace_Znth Z) (0) (((Znth 0 diff_l 0) + 1 )) (diff_l)) )
  **  (IntArray.full p m tries )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "cnt" ) )) # Ptr  |-> cnt)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full s n text )
  **  (Int64Array.undef_full cnt 26 )
|--
  “ (((Znth (Znth i tries 0) ((@replace_Znth Z) (0) (((Znth 0 diff_l 0) + 1 )) (diff_l)) 0) - 1 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth (Znth i tries 0) ((@replace_Znth Z) (0) (((Znth 0 diff_l 0) + 1 )) (diff_l)) 0) - 1 )) ”
) \/
(
forall (text: (@list Z)) (tries: (@list Z)) (s: Z) (n: Z) (p: Z) (m: Z) (cnt: Z) (diff_l: (@list Z)) (i: Z)  (PreH1 : (i < m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 200000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k tries 0)) /\ ((Znth k tries 0) < n)))) (PreH8 : (n = ((@Zlength Z) (text)))) (PreH9 : (m = ((@Zlength Z) (tries)))) (PreH10 : (0 <= i)) (PreH11 : (i <= m)) (PreH12 : (DifferencePrefix tries n i diff_l )) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-i) <= (Znth k diff_l 0)) /\ ((Znth k diff_l 0) <= i)))),
  (Int64Array.full ( &( "diff" ) ) (n + 1 ) ((@replace_Znth Z) (0) (((Znth 0 diff_l 0) + 1 )) (diff_l)) )
  **  (IntArray.full p m tries )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "cnt" ) )) # Ptr  |-> cnt)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full s n text )
  **  (Int64Array.undef_full cnt 26 )
|--
  “ (((Znth (Znth i tries 0) ((@replace_Znth Z) (0) (((Znth 0 diff_l 0) + 1 )) (diff_l)) 0) - 1 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth (Znth i tries 0) ((@replace_Znth Z) (0) (((Znth 0 diff_l 0) + 1 )) (diff_l)) 0) - 1 )) ”
).

Definition solver_safety_wit_10_split_goal_1 :=
forall (text: (@list Z)) (tries: (@list Z)) (s: Z) (n: Z) (p: Z) (m: Z) (cnt: Z) (diff_l: (@list Z)) (i: Z)  (PreH1 : (i < m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 200000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k tries 0)) /\ ((Znth k tries 0) < n)))) (PreH8 : (n = ((@Zlength Z) (text)))) (PreH9 : (m = ((@Zlength Z) (tries)))) (PreH10 : (0 <= i)) (PreH11 : (i <= m)) (PreH12 : (DifferencePrefix tries n i diff_l )) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-i) <= (Znth k diff_l 0)) /\ ((Znth k diff_l 0) <= i)))),
  (Int64Array.full ( &( "diff" ) ) (n + 1 ) ((@replace_Znth Z) (0) (((Znth 0 diff_l 0) + 1 )) (diff_l)) )
  **  (IntArray.full p m tries )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "cnt" ) )) # Ptr  |-> cnt)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full s n text )
  **  (Int64Array.undef_full cnt 26 )
|--
  “ (((Znth (Znth i tries 0) ((@replace_Znth Z) (0) (((Znth 0 diff_l 0) + 1 )) (diff_l)) 0) - 1 ) <= INT64_MAX) ”
.

Definition solver_safety_wit_10_split_goal_2 :=
forall (text: (@list Z)) (tries: (@list Z)) (s: Z) (n: Z) (p: Z) (m: Z) (cnt: Z) (diff_l: (@list Z)) (i: Z)  (PreH1 : (i < m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 200000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k tries 0)) /\ ((Znth k tries 0) < n)))) (PreH8 : (n = ((@Zlength Z) (text)))) (PreH9 : (m = ((@Zlength Z) (tries)))) (PreH10 : (0 <= i)) (PreH11 : (i <= m)) (PreH12 : (DifferencePrefix tries n i diff_l )) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-i) <= (Znth k diff_l 0)) /\ ((Znth k diff_l 0) <= i)))),
  (Int64Array.full ( &( "diff" ) ) (n + 1 ) ((@replace_Znth Z) (0) (((Znth 0 diff_l 0) + 1 )) (diff_l)) )
  **  (IntArray.full p m tries )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "cnt" ) )) # Ptr  |-> cnt)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full s n text )
  **  (Int64Array.undef_full cnt 26 )
|--
  “ ((INT64_MIN) <= ((Znth (Znth i tries 0) ((@replace_Znth Z) (0) (((Znth 0 diff_l 0) + 1 )) (diff_l)) 0) - 1 )) ”
.

Definition solver_safety_wit_11 :=
forall (text: (@list Z)) (tries: (@list Z)) (s: Z) (n: Z) (p: Z) (m: Z) (cnt: Z) (diff_l: (@list Z)) (i: Z)  (PreH1 : (i < m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 200000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k tries 0)) /\ ((Znth k tries 0) < n)))) (PreH8 : (n = ((@Zlength Z) (text)))) (PreH9 : (m = ((@Zlength Z) (tries)))) (PreH10 : (0 <= i)) (PreH11 : (i <= m)) (PreH12 : (DifferencePrefix tries n i diff_l )) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-i) <= (Znth k diff_l 0)) /\ ((Znth k diff_l 0) <= i)))),
  (Int64Array.full ( &( "diff" ) ) (n + 1 ) ((@replace_Znth Z) (0) (((Znth 0 diff_l 0) + 1 )) (diff_l)) )
  **  (IntArray.full p m tries )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "cnt" ) )) # Ptr  |-> cnt)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full s n text )
  **  (Int64Array.undef_full cnt 26 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_12 :=
forall (text: (@list Z)) (tries: (@list Z)) (s: Z) (n: Z) (p: Z) (m: Z) (cnt: Z) (diff_l: (@list Z)) (i: Z)  (PreH1 : (i < m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 200000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k tries 0)) /\ ((Znth k tries 0) < n)))) (PreH8 : (n = ((@Zlength Z) (text)))) (PreH9 : (m = ((@Zlength Z) (tries)))) (PreH10 : (0 <= i)) (PreH11 : (i <= m)) (PreH12 : (DifferencePrefix tries n i diff_l )) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-i) <= (Znth k diff_l 0)) /\ ((Znth k diff_l 0) <= i)))),
  (Int64Array.full ( &( "diff" ) ) (n + 1 ) ((@replace_Znth Z) ((Znth i tries 0)) (((Znth (Znth i tries 0) ((@replace_Znth Z) (0) (((Znth 0 diff_l 0) + 1 )) (diff_l)) 0) - 1 )) (((@replace_Znth Z) (0) (((Znth 0 diff_l 0) + 1 )) (diff_l)))) )
  **  (IntArray.full p m tries )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "cnt" ) )) # Ptr  |-> cnt)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full s n text )
  **  (Int64Array.undef_full cnt 26 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_13 :=
forall (text: (@list Z)) (tries: (@list Z)) (s: Z) (n: Z) (p: Z) (m: Z) (cnt: Z) (diff_l: (@list Z)) (i: Z)  (PreH1 : (i < m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 200000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k tries 0)) /\ ((Znth k tries 0) < n)))) (PreH8 : (n = ((@Zlength Z) (text)))) (PreH9 : (m = ((@Zlength Z) (tries)))) (PreH10 : (0 <= i)) (PreH11 : (i <= m)) (PreH12 : (DifferencePrefix tries n i diff_l )) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-i) <= (Znth k diff_l 0)) /\ ((Znth k diff_l 0) <= i)))),
  (Int64Array.full ( &( "diff" ) ) (n + 1 ) ((@replace_Znth Z) ((Znth i tries 0)) (((Znth (Znth i tries 0) ((@replace_Znth Z) (0) (((Znth 0 diff_l 0) + 1 )) (diff_l)) 0) - 1 )) (((@replace_Znth Z) (0) (((Znth 0 diff_l 0) + 1 )) (diff_l)))) )
  **  (IntArray.full p m tries )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "cnt" ) )) # Ptr  |-> cnt)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full s n text )
  **  (Int64Array.undef_full cnt 26 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_14 :=
forall (text: (@list Z)) (tries: (@list Z)) (s: Z) (n: Z) (p: Z) (m: Z) (cnt: Z) (diff_l: (@list Z)) (i: Z)  (PreH1 : (i >= m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 200000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k tries 0)) /\ ((Znth k tries 0) < n)))) (PreH8 : (n = ((@Zlength Z) (text)))) (PreH9 : (m = ((@Zlength Z) (tries)))) (PreH10 : (0 <= i)) (PreH11 : (i <= m)) (PreH12 : (DifferencePrefix tries n i diff_l )) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-i) <= (Znth k diff_l 0)) /\ ((Znth k diff_l 0) <= i)))),
  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "cnt" ) )) # Ptr  |-> cnt)
  **  (CharArray.full s n text )
  **  (IntArray.full p m tries )
  **  (Int64Array.undef_full cnt 26 )
  **  (Int64Array.full ( &( "diff" ) ) (n + 1 ) diff_l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_15 :=
forall (text: (@list Z)) (tries: (@list Z)) (s: Z) (n: Z) (p: Z) (m: Z) (cnt: Z) (diff_l: (@list Z)) (i: Z)  (PreH1 : (i >= m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 200000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k tries 0)) /\ ((Znth k tries 0) < n)))) (PreH8 : (n = ((@Zlength Z) (text)))) (PreH9 : (m = ((@Zlength Z) (tries)))) (PreH10 : (0 <= i)) (PreH11 : (i <= m)) (PreH12 : (DifferencePrefix tries n i diff_l )) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-i) <= (Znth k diff_l 0)) /\ ((Znth k diff_l 0) <= i)))),
  (Int64Array.full ( &( "diff" ) ) (n + 1 ) diff_l )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "cnt" ) )) # Ptr  |-> cnt)
  **  (CharArray.full s n text )
  **  (IntArray.full p m tries )
  **  (Int64Array.undef_full cnt 26 )
|--
  “ (((Znth 0 diff_l 0) + 1 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth 0 diff_l 0) + 1 )) ”
.

Definition solver_safety_wit_16 :=
forall (text: (@list Z)) (tries: (@list Z)) (s: Z) (n: Z) (p: Z) (m: Z) (cnt: Z) (diff_l: (@list Z)) (i: Z)  (PreH1 : (i >= m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 200000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k tries 0)) /\ ((Znth k tries 0) < n)))) (PreH8 : (n = ((@Zlength Z) (text)))) (PreH9 : (m = ((@Zlength Z) (tries)))) (PreH10 : (0 <= i)) (PreH11 : (i <= m)) (PreH12 : (DifferencePrefix tries n i diff_l )) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-i) <= (Znth k diff_l 0)) /\ ((Znth k diff_l 0) <= i)))),
  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "cnt" ) )) # Ptr  |-> cnt)
  **  (CharArray.full s n text )
  **  (IntArray.full p m tries )
  **  (Int64Array.undef_full cnt 26 )
  **  (Int64Array.full ( &( "diff" ) ) (n + 1 ) diff_l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_17 :=
forall (text: (@list Z)) (tries: (@list Z)) (s: Z) (n: Z) (p: Z) (m: Z) (cnt: Z) (diff_l: (@list Z)) (i: Z)  (PreH1 : (i >= m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 200000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k tries 0)) /\ ((Znth k tries 0) < n)))) (PreH8 : (n = ((@Zlength Z) (text)))) (PreH9 : (m = ((@Zlength Z) (tries)))) (PreH10 : (0 <= i)) (PreH11 : (i <= m)) (PreH12 : (DifferencePrefix tries n i diff_l )) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-i) <= (Znth k diff_l 0)) /\ ((Znth k diff_l 0) <= i)))),
  (Int64Array.full ( &( "diff" ) ) (n + 1 ) diff_l )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "cnt" ) )) # Ptr  |-> cnt)
  **  (CharArray.full s n text )
  **  (IntArray.full p m tries )
  **  (Int64Array.undef_full cnt 26 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_18 :=
forall (text: (@list Z)) (tries: (@list Z)) (s: Z) (n: Z) (p: Z) (m: Z) (cnt: Z) (diff_l: (@list Z))  (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 200000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k tries 0)) /\ ((Znth k tries 0) < n)))) (PreH7 : (n = ((@Zlength Z) (text)))) (PreH8 : (m = ((@Zlength Z) (tries)))) (PreH9 : (DifferenceReady tries n diff_l )) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-m) <= (Znth k diff_l 0)) /\ ((Znth k diff_l 0) <= (m + 1 ))))) (PreH11 : (aligned_4 cnt )),
  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "cnt" ) )) # Ptr  |-> cnt)
  **  (CharArray.full s n text )
  **  (IntArray.full p m tries )
  **  (Int64Array.full ( &( "diff" ) ) (n + 1 ) diff_l )
  **  (UCharArray.undef_full cnt (sizeof(INT64) * 26 ) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_19 :=
forall (text: (@list Z)) (tries: (@list Z)) (s: Z) (n: Z) (p: Z) (m: Z) (cnt: Z) (diff_l: (@list Z))  (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 200000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k tries 0)) /\ ((Znth k tries 0) < n)))) (PreH7 : (n = ((@Zlength Z) (text)))) (PreH8 : (m = ((@Zlength Z) (tries)))) (PreH9 : (DifferenceReady tries n diff_l )) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-m) <= (Znth k diff_l 0)) /\ ((Znth k diff_l 0) <= (m + 1 ))))) (PreH11 : (aligned_4 cnt )),
  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "cnt" ) )) # Ptr  |-> cnt)
  **  (CharArray.full s n text )
  **  (IntArray.full p m tries )
  **  (Int64Array.full ( &( "diff" ) ) (n + 1 ) diff_l )
  **  (UCharArray.undef_full cnt (sizeof(INT64) * 26 ) )
|--
  “ (26 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 26) ”
.

Definition solver_safety_wit_20 :=
forall (text: (@list Z)) (tries: (@list Z)) (s: Z) (n: Z) (p: Z) (m: Z) (cnt: Z) (diff_l: (@list Z))  (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 200000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k tries 0)) /\ ((Znth k tries 0) < n)))) (PreH7 : (n = ((@Zlength Z) (text)))) (PreH8 : (m = ((@Zlength Z) (tries)))) (PreH9 : (DifferenceReady tries n diff_l )) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-m) <= (Znth k diff_l 0)) /\ ((Znth k diff_l 0) <= (m + 1 ))))) (PreH11 : (aligned_4 cnt )),
  ((( &( "cover" ) )) # Int64  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "cnt" ) )) # Ptr  |-> cnt)
  **  (CharArray.full s n text )
  **  (IntArray.full p m tries )
  **  (Int64Array.full ( &( "diff" ) ) (n + 1 ) diff_l )
  **  (Int64Array.full cnt 26 ((@repeat_Z Z) (0) (26)) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_21 :=
forall (text: (@list Z)) (tries: (@list Z)) (s: Z) (n: Z) (p: Z) (m: Z) (cnt: Z) (diff_l: (@list Z))  (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 200000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k tries 0)) /\ ((Znth k tries 0) < n)))) (PreH7 : (n = ((@Zlength Z) (text)))) (PreH8 : (m = ((@Zlength Z) (tries)))) (PreH9 : (DifferenceReady tries n diff_l )) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-m) <= (Znth k diff_l 0)) /\ ((Znth k diff_l 0) <= (m + 1 ))))) (PreH11 : (aligned_4 cnt )),
  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "cover" ) )) # Int64  |-> 0)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "cnt" ) )) # Ptr  |-> cnt)
  **  (CharArray.full s n text )
  **  (IntArray.full p m tries )
  **  (Int64Array.full ( &( "diff" ) ) (n + 1 ) diff_l )
  **  (Int64Array.full cnt 26 ((@repeat_Z Z) (0) (26)) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_22 :=
forall (text: (@list Z)) (tries: (@list Z)) (s: Z) (n: Z) (p: Z) (m: Z) (cnt: Z) (diff_l: (@list Z)) (out: (@list Z)) (j: Z) (cover: Z)  (PreH1 : (j < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 200000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k tries 0)) /\ ((Znth k tries 0) < n)))) (PreH8 : (n = ((@Zlength Z) (text)))) (PreH9 : (m = ((@Zlength Z) (tries)))) (PreH10 : (0 <= j)) (PreH11 : (j <= n)) (PreH12 : (DifferenceReady tries n diff_l )) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-m) <= (Znth k diff_l 0)) /\ ((Znth k diff_l 0) <= (m + 1 ))))) (PreH14 : (cover = (sum (((@sublist Z) (0) (j) (diff_l)))))) (PreH15 : (0 <= cover)) (PreH16 : (cover <= (m + 1 ))) (PreH17 : (PartialSpec text tries j out )) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> ((0 <= (Znth k out 0)) /\ ((Znth k out 0) <= (j * (m + 1 ) ))))),
  (Int64Array.full ( &( "diff" ) ) (n + 1 ) diff_l )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "cnt" ) )) # Ptr  |-> cnt)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "cover" ) )) # Int64  |-> cover)
  **  (CharArray.full s n text )
  **  (IntArray.full p m tries )
  **  (Int64Array.full cnt 26 out )
|--
  “ ((cover + (Znth j diff_l 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (cover + (Znth j diff_l 0) )) ”
.

Definition solver_safety_wit_23 :=
forall (text: (@list Z)) (tries: (@list Z)) (s: Z) (n: Z) (p: Z) (m: Z) (cnt: Z) (diff_l: (@list Z)) (out: (@list Z)) (j: Z) (cover: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 200000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k tries 0)) /\ ((Znth k tries 0) < n)))) (PreH7 : (n = ((@Zlength Z) (text)))) (PreH8 : (m = ((@Zlength Z) (tries)))) (PreH9 : (0 <= j)) (PreH10 : (j < n)) (PreH11 : (DifferenceReady tries n diff_l )) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-m) <= (Znth k diff_l 0)) /\ ((Znth k diff_l 0) <= (m + 1 ))))) (PreH13 : (cover = (sum (((@sublist Z) (0) ((j + 1 )) (diff_l)))))) (PreH14 : (0 <= cover)) (PreH15 : (cover <= (m + 1 ))) (PreH16 : (PartialSpec text tries j out )) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> ((0 <= (Znth k out 0)) /\ ((Znth k out 0) <= (j * (m + 1 ) ))))),
  (CharArray.full s n text )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "cnt" ) )) # Ptr  |-> cnt)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "cover" ) )) # Int64  |-> cover)
  **  (IntArray.full p m tries )
  **  (Int64Array.full ( &( "diff" ) ) (n + 1 ) diff_l )
  **  (Int64Array.full cnt 26 out )
|--
  “ (((Znth j text 0) - 97 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth j text 0) - 97 )) ”
.

Definition solver_safety_wit_24 :=
forall (text: (@list Z)) (tries: (@list Z)) (s: Z) (n: Z) (p: Z) (m: Z) (cnt: Z) (diff_l: (@list Z)) (out: (@list Z)) (j: Z) (cover: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 200000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k tries 0)) /\ ((Znth k tries 0) < n)))) (PreH7 : (n = ((@Zlength Z) (text)))) (PreH8 : (m = ((@Zlength Z) (tries)))) (PreH9 : (0 <= j)) (PreH10 : (j < n)) (PreH11 : (DifferenceReady tries n diff_l )) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-m) <= (Znth k diff_l 0)) /\ ((Znth k diff_l 0) <= (m + 1 ))))) (PreH13 : (cover = (sum (((@sublist Z) (0) ((j + 1 )) (diff_l)))))) (PreH14 : (0 <= cover)) (PreH15 : (cover <= (m + 1 ))) (PreH16 : (PartialSpec text tries j out )) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> ((0 <= (Znth k out 0)) /\ ((Znth k out 0) <= (j * (m + 1 ) ))))),
  (CharArray.full s n text )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "cnt" ) )) # Ptr  |-> cnt)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "cover" ) )) # Int64  |-> cover)
  **  (IntArray.full p m tries )
  **  (Int64Array.full ( &( "diff" ) ) (n + 1 ) diff_l )
  **  (Int64Array.full cnt 26 out )
|--
  “ (97 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 97) ”
.

Definition solver_safety_wit_25 :=
forall (text: (@list Z)) (tries: (@list Z)) (s: Z) (n: Z) (p: Z) (m: Z) (cnt: Z) (diff_l: (@list Z)) (out: (@list Z)) (j: Z) (cover: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 200000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k tries 0)) /\ ((Znth k tries 0) < n)))) (PreH7 : (n = ((@Zlength Z) (text)))) (PreH8 : (m = ((@Zlength Z) (tries)))) (PreH9 : (0 <= j)) (PreH10 : (j < n)) (PreH11 : (DifferenceReady tries n diff_l )) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-m) <= (Znth k diff_l 0)) /\ ((Znth k diff_l 0) <= (m + 1 ))))) (PreH13 : (cover = (sum (((@sublist Z) (0) ((j + 1 )) (diff_l)))))) (PreH14 : (0 <= cover)) (PreH15 : (cover <= (m + 1 ))) (PreH16 : (PartialSpec text tries j out )) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> ((0 <= (Znth k out 0)) /\ ((Znth k out 0) <= (j * (m + 1 ) ))))),
  (Int64Array.full cnt 26 out )
  **  (CharArray.full s n text )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "cnt" ) )) # Ptr  |-> cnt)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "cover" ) )) # Int64  |-> cover)
  **  (IntArray.full p m tries )
  **  (Int64Array.full ( &( "diff" ) ) (n + 1 ) diff_l )
|--
  “ (((Znth ((Znth j text 0) - 97 ) out 0) + cover ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth ((Znth j text 0) - 97 ) out 0) + cover )) ”
.

Definition solver_safety_wit_26 :=
forall (text: (@list Z)) (tries: (@list Z)) (s: Z) (n: Z) (p: Z) (m: Z) (cnt: Z) (diff_l: (@list Z)) (out: (@list Z)) (j: Z) (cover: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 200000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k tries 0)) /\ ((Znth k tries 0) < n)))) (PreH7 : (n = ((@Zlength Z) (text)))) (PreH8 : (m = ((@Zlength Z) (tries)))) (PreH9 : (0 <= j)) (PreH10 : (j < n)) (PreH11 : (DifferenceReady tries n diff_l )) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-m) <= (Znth k diff_l 0)) /\ ((Znth k diff_l 0) <= (m + 1 ))))) (PreH13 : (cover = (sum (((@sublist Z) (0) ((j + 1 )) (diff_l)))))) (PreH14 : (0 <= cover)) (PreH15 : (cover <= (m + 1 ))) (PreH16 : (PartialSpec text tries j out )) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> ((0 <= (Znth k out 0)) /\ ((Znth k out 0) <= (j * (m + 1 ) ))))),
  (Int64Array.full cnt 26 ((@replace_Znth Z) (((Znth j text 0) - 97 )) (((Znth ((Znth j text 0) - 97 ) out 0) + cover )) (out)) )
  **  (CharArray.full s n text )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "cnt" ) )) # Ptr  |-> cnt)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "cover" ) )) # Int64  |-> cover)
  **  (IntArray.full p m tries )
  **  (Int64Array.full ( &( "diff" ) ) (n + 1 ) diff_l )
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition solver_safety_wit_27 :=
forall (text: (@list Z)) (tries: (@list Z)) (s: Z) (n: Z) (p: Z) (m: Z) (cnt: Z) (diff_l: (@list Z)) (out: (@list Z)) (j: Z) (cover: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 200000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k tries 0)) /\ ((Znth k tries 0) < n)))) (PreH7 : (n = ((@Zlength Z) (text)))) (PreH8 : (m = ((@Zlength Z) (tries)))) (PreH9 : (0 <= j)) (PreH10 : (j < n)) (PreH11 : (DifferenceReady tries n diff_l )) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-m) <= (Znth k diff_l 0)) /\ ((Znth k diff_l 0) <= (m + 1 ))))) (PreH13 : (cover = (sum (((@sublist Z) (0) ((j + 1 )) (diff_l)))))) (PreH14 : (0 <= cover)) (PreH15 : (cover <= (m + 1 ))) (PreH16 : (PartialSpec text tries j out )) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> ((0 <= (Znth k out 0)) /\ ((Znth k out 0) <= (j * (m + 1 ) ))))),
  (Int64Array.full cnt 26 ((@replace_Znth Z) (((Znth j text 0) - 97 )) (((Znth ((Znth j text 0) - 97 ) out 0) + cover )) (out)) )
  **  (CharArray.full s n text )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "cnt" ) )) # Ptr  |-> cnt)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "cover" ) )) # Int64  |-> cover)
  **  (IntArray.full p m tries )
  **  (Int64Array.full ( &( "diff" ) ) (n + 1 ) diff_l )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_entail_wit_1 :=
(
forall (text: (@list Z)) (tries: (@list Z)) (s: Z) (n: Z) (p: Z) (m: Z) (cnt: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 200000)) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((97 <= (Znth i text 0)) /\ ((Znth i text 0) <= 122)))) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < m)) -> ((1 <= (Znth i tries 0)) /\ ((Znth i tries 0) < n)))) (PreH7 : (n = ((@Zlength Z) (text)))) (PreH8 : (m = ((@Zlength Z) (tries)))),
  (CharArray.full s n text )
  **  (IntArray.full p m tries )
  **  (Int64Array.undef_full cnt 26 )
  **  (Int64Array.undef_full ( &( "diff" ) ) (n + 1 ) )
|--
  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 200000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k tries 0)) /\ ((Znth k tries 0) < n))) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ (m = ((@Zlength Z) (tries))) ”
  &&  “ (aligned_4 (( &( "diff" ) ) + (0 * sizeof(INT64))) ) ”
  &&  (CharArray.full s n text )
  **  (IntArray.full p m tries )
  **  (Int64Array.undef_full cnt 26 )
  **  (UCharArray.undef_full (( &( "diff" ) ) + (0 * sizeof(INT64))) (sizeof(INT64) * (n + 1 ) ) )
) \/
(
forall (text: (@list Z)) (tries: (@list Z)) (n: Z) (m: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 200000)) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((97 <= (Znth i text 0)) /\ ((Znth i text 0) <= 122)))) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < m)) -> ((1 <= (Znth i tries 0)) /\ ((Znth i tries 0) < n)))) (PreH7 : (n = ((@Zlength Z) (text)))) (PreH8 : (m = ((@Zlength Z) (tries)))),
  (Int64Array.undef_full ( &( "diff" ) ) (n + 1 ) )
|--
  “ (aligned_4 (( &( "diff" ) ) + (0 * sizeof(INT64))) ) ”
  &&  (UCharArray.undef_full (( &( "diff" ) ) + (0 * sizeof(INT64))) (sizeof(INT64) * (n + 1 ) ) )
).

Definition solver_entail_wit_1_split_goal_1 :=
forall (text: (@list Z)) (tries: (@list Z)) (n: Z) (m: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 200000)) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((97 <= (Znth i text 0)) /\ ((Znth i text 0) <= 122)))) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < m)) -> ((1 <= (Znth i tries 0)) /\ ((Znth i tries 0) < n)))) (PreH7 : (n = ((@Zlength Z) (text)))) (PreH8 : (m = ((@Zlength Z) (tries)))),
  (Int64Array.undef_full ( &( "diff" ) ) (n + 1 ) )
|--
  “ (aligned_4 (( &( "diff" ) ) + (0 * sizeof(INT64))) ) ”
.

Definition solver_entail_wit_1_split_goal_spatial :=
forall (text: (@list Z)) (tries: (@list Z)) (n: Z) (m: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 200000)) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((97 <= (Znth i text 0)) /\ ((Znth i text 0) <= 122)))) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < m)) -> ((1 <= (Znth i tries 0)) /\ ((Znth i tries 0) < n)))) (PreH7 : (n = ((@Zlength Z) (text)))) (PreH8 : (m = ((@Zlength Z) (tries)))),
  (Int64Array.undef_full ( &( "diff" ) ) (n + 1 ) )
|--
  (UCharArray.undef_full (( &( "diff" ) ) + (0 * sizeof(INT64))) (sizeof(INT64) * (n + 1 ) ) )
.

Definition solver_entail_wit_2 :=
(
forall (text: (@list Z)) (tries: (@list Z)) (s: Z) (n: Z) (p: Z) (m: Z) (cnt: Z) (retval: Z)  (PreH1 : (retval = (( &( "diff" ) ) + (0 * sizeof(INT64))))) (PreH2 : (aligned_4 (( &( "diff" ) ) + (0 * sizeof(INT64))) )) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 200000)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k tries 0)) /\ ((Znth k tries 0) < n)))) (PreH9 : (n = ((@Zlength Z) (text)))) (PreH10 : (m = ((@Zlength Z) (tries)))) (PreH11 : (aligned_4 (( &( "diff" ) ) + (0 * sizeof(INT64))) )),
  (UCharArray.full (( &( "diff" ) ) + (0 * sizeof(INT64))) (sizeof(INT64) * (n + 1 ) ) ((@repeat_Z Z) (0) ((sizeof(INT64) * (n + 1 ) ))) )
  **  (CharArray.full s n text )
  **  (IntArray.full p m tries )
  **  (Int64Array.undef_full cnt 26 )
|--
  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 200000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k tries 0)) /\ ((Znth k tries 0) < n))) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ (m = ((@Zlength Z) (tries))) ”
  &&  “ (aligned_4 (( &( "diff" ) ) + (0 * sizeof(INT64))) ) ”
  &&  (CharArray.full s n text )
  **  (IntArray.full p m tries )
  **  (Int64Array.undef_full cnt 26 )
  **  (Int64Array.full ( &( "diff" ) ) (n + 1 ) ((@repeat_Z Z) (0) ((n + 1 ))) )
) \/
(
forall (text: (@list Z)) (tries: (@list Z)) (n: Z) (m: Z) (retval: Z)  (PreH1 : (retval = (( &( "diff" ) ) + (0 * sizeof(INT64))))) (PreH2 : (aligned_4 (( &( "diff" ) ) + (0 * sizeof(INT64))) )) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 200000)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k tries 0)) /\ ((Znth k tries 0) < n)))) (PreH9 : (n = ((@Zlength Z) (text)))) (PreH10 : (m = ((@Zlength Z) (tries)))) (PreH11 : (aligned_4 (( &( "diff" ) ) + (0 * sizeof(INT64))) )),
  (UCharArray.full (( &( "diff" ) ) + (0 * sizeof(INT64))) (sizeof(INT64) * (n + 1 ) ) ((@repeat_Z Z) (0) ((sizeof(INT64) * (n + 1 ) ))) )
|--
  (Int64Array.full ( &( "diff" ) ) (n + 1 ) ((@repeat_Z Z) (0) ((n + 1 ))) )
).

Definition solver_entail_wit_2_split_goal_spatial :=
forall (text: (@list Z)) (tries: (@list Z)) (n: Z) (m: Z) (retval: Z)  (PreH1 : (retval = (( &( "diff" ) ) + (0 * sizeof(INT64))))) (PreH2 : (aligned_4 (( &( "diff" ) ) + (0 * sizeof(INT64))) )) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 200000)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k tries 0)) /\ ((Znth k tries 0) < n)))) (PreH9 : (n = ((@Zlength Z) (text)))) (PreH10 : (m = ((@Zlength Z) (tries)))) (PreH11 : (aligned_4 (( &( "diff" ) ) + (0 * sizeof(INT64))) )),
  (UCharArray.full (( &( "diff" ) ) + (0 * sizeof(INT64))) (sizeof(INT64) * (n + 1 ) ) ((@repeat_Z Z) (0) ((sizeof(INT64) * (n + 1 ) ))) )
|--
  (Int64Array.full ( &( "diff" ) ) (n + 1 ) ((@repeat_Z Z) (0) ((n + 1 ))) )
.

Definition solver_entail_wit_3 :=
(
forall (text: (@list Z)) (tries: (@list Z)) (s: Z) (n: Z) (p: Z) (m: Z) (cnt: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 200000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k tries 0)) /\ ((Znth k tries 0) < n)))) (PreH7 : (n = ((@Zlength Z) (text)))) (PreH8 : (m = ((@Zlength Z) (tries)))) (PreH9 : (aligned_4 (( &( "diff" ) ) + (0 * sizeof(INT64))) )),
  (CharArray.full s n text )
  **  (IntArray.full p m tries )
  **  (Int64Array.undef_full cnt 26 )
  **  (Int64Array.full ( &( "diff" ) ) (n + 1 ) ((@repeat_Z Z) (0) ((n + 1 ))) )
|--
  EX (diff_l: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 200000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k tries 0)) /\ ((Znth k tries 0) < n))) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ (m = ((@Zlength Z) (tries))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= m) ”
  &&  “ (DifferencePrefix tries n 0 diff_l ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-0) <= (Znth k diff_l 0)) /\ ((Znth k diff_l 0) <= 0))) ”
  &&  (CharArray.full s n text )
  **  (IntArray.full p m tries )
  **  (Int64Array.undef_full cnt 26 )
  **  (Int64Array.full ( &( "diff" ) ) (n + 1 ) diff_l )
) \/
(
forall (text: (@list Z)) (tries: (@list Z)) (n: Z) (m: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 200000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k tries 0)) /\ ((Znth k tries 0) < n)))) (PreH7 : (n = ((@Zlength Z) (text)))) (PreH8 : (m = ((@Zlength Z) (tries)))) (PreH9 : (aligned_4 (( &( "diff" ) ) + (0 * sizeof(INT64))) )),
  TT && emp 
|--
  “ forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-0) <= (Znth k ((@repeat_Z Z) (0) ((n + 1 ))) 0)) /\ ((Znth k ((@repeat_Z Z) (0) ((n + 1 ))) 0) <= 0))) ”
  &&  “ (DifferencePrefix tries n 0 ((@repeat_Z Z) (0) ((n + 1 ))) ) ”
  &&  emp
).

Definition solver_entail_wit_3_split_goal_1 :=
forall (text: (@list Z)) (tries: (@list Z)) (n: Z) (m: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 200000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k tries 0)) /\ ((Znth k tries 0) < n)))) (PreH7 : (n = ((@Zlength Z) (text)))) (PreH8 : (m = ((@Zlength Z) (tries)))) (PreH9 : (aligned_4 (( &( "diff" ) ) + (0 * sizeof(INT64))) )),
  forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-0) <= (Znth k ((@repeat_Z Z) (0) ((n + 1 ))) 0)) /\ ((Znth k ((@repeat_Z Z) (0) ((n + 1 ))) 0) <= 0)))
.

Definition solver_entail_wit_3_split_goal_2 :=
forall (text: (@list Z)) (tries: (@list Z)) (n: Z) (m: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 200000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k tries 0)) /\ ((Znth k tries 0) < n)))) (PreH7 : (n = ((@Zlength Z) (text)))) (PreH8 : (m = ((@Zlength Z) (tries)))) (PreH9 : (aligned_4 (( &( "diff" ) ) + (0 * sizeof(INT64))) )),
  (DifferencePrefix tries n 0 ((@repeat_Z Z) (0) ((n + 1 ))) )
.

Definition solver_entail_wit_4 :=
(
forall (text: (@list Z)) (tries: (@list Z)) (s: Z) (n: Z) (p: Z) (m: Z) (cnt: Z) (diff_l: (@list Z)) (i: Z)  (PreH1 : (i < m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 200000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k tries 0)) /\ ((Znth k tries 0) < n)))) (PreH8 : (n = ((@Zlength Z) (text)))) (PreH9 : (m = ((@Zlength Z) (tries)))) (PreH10 : (0 <= i)) (PreH11 : (i <= m)) (PreH12 : (DifferencePrefix tries n i diff_l )) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-i) <= (Znth k diff_l 0)) /\ ((Znth k diff_l 0) <= i)))),
  (Int64Array.full ( &( "diff" ) ) (n + 1 ) ((@replace_Znth Z) ((Znth i tries 0)) (((Znth (Znth i tries 0) ((@replace_Znth Z) (0) (((Znth 0 diff_l 0) + 1 )) (diff_l)) 0) - 1 )) (((@replace_Znth Z) (0) (((Znth 0 diff_l 0) + 1 )) (diff_l)))) )
  **  (IntArray.full p m tries )
  **  (CharArray.full s n text )
  **  (Int64Array.undef_full cnt 26 )
|--
  EX (diff_l_2: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 200000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k tries 0)) /\ ((Znth k tries 0) < n))) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ (m = ((@Zlength Z) (tries))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= m) ”
  &&  “ (DifferencePrefix tries n (i + 1 ) diff_l_2 ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-(i + 1 )) <= (Znth k diff_l_2 0)) /\ ((Znth k diff_l_2 0) <= (i + 1 )))) ”
  &&  (CharArray.full s n text )
  **  (IntArray.full p m tries )
  **  (Int64Array.undef_full cnt 26 )
  **  (Int64Array.full ( &( "diff" ) ) (n + 1 ) diff_l_2 )
) \/
(
forall (text: (@list Z)) (tries: (@list Z)) (n: Z) (m: Z) (diff_l: (@list Z)) (i: Z)  (PreH1 : (i < m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 200000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k tries 0)) /\ ((Znth k tries 0) < n)))) (PreH8 : (n = ((@Zlength Z) (text)))) (PreH9 : (m = ((@Zlength Z) (tries)))) (PreH10 : (0 <= i)) (PreH11 : (i <= m)) (PreH12 : (DifferencePrefix tries n i diff_l )) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-i) <= (Znth k diff_l 0)) /\ ((Znth k diff_l 0) <= i)))),
  TT && emp 
|--
  “ forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-(i + 1 )) <= (Znth k ((@replace_Znth Z) ((Znth i tries 0)) (((Znth (Znth i tries 0) ((@replace_Znth Z) (0) (((Znth 0 diff_l 0) + 1 )) (diff_l)) 0) - 1 )) (((@replace_Znth Z) (0) (((Znth 0 diff_l 0) + 1 )) (diff_l)))) 0)) /\ ((Znth k ((@replace_Znth Z) ((Znth i tries 0)) (((Znth (Znth i tries 0) ((@replace_Znth Z) (0) (((Znth 0 diff_l 0) + 1 )) (diff_l)) 0) - 1 )) (((@replace_Znth Z) (0) (((Znth 0 diff_l 0) + 1 )) (diff_l)))) 0) <= (i + 1 )))) ”
  &&  “ (DifferencePrefix tries n (i + 1 ) ((@replace_Znth Z) ((Znth i tries 0)) (((Znth (Znth i tries 0) ((@replace_Znth Z) (0) (((Znth 0 diff_l 0) + 1 )) (diff_l)) 0) - 1 )) (((@replace_Znth Z) (0) (((Znth 0 diff_l 0) + 1 )) (diff_l)))) ) ”
  &&  emp
).

Definition solver_entail_wit_4_split_goal_1 :=
forall (text: (@list Z)) (tries: (@list Z)) (n: Z) (m: Z) (diff_l: (@list Z)) (i: Z)  (PreH1 : (i < m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 200000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k tries 0)) /\ ((Znth k tries 0) < n)))) (PreH8 : (n = ((@Zlength Z) (text)))) (PreH9 : (m = ((@Zlength Z) (tries)))) (PreH10 : (0 <= i)) (PreH11 : (i <= m)) (PreH12 : (DifferencePrefix tries n i diff_l )) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-i) <= (Znth k diff_l 0)) /\ ((Znth k diff_l 0) <= i)))),
  forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-(i + 1 )) <= (Znth k ((@replace_Znth Z) ((Znth i tries 0)) (((Znth (Znth i tries 0) ((@replace_Znth Z) (0) (((Znth 0 diff_l 0) + 1 )) (diff_l)) 0) - 1 )) (((@replace_Znth Z) (0) (((Znth 0 diff_l 0) + 1 )) (diff_l)))) 0)) /\ ((Znth k ((@replace_Znth Z) ((Znth i tries 0)) (((Znth (Znth i tries 0) ((@replace_Znth Z) (0) (((Znth 0 diff_l 0) + 1 )) (diff_l)) 0) - 1 )) (((@replace_Znth Z) (0) (((Znth 0 diff_l 0) + 1 )) (diff_l)))) 0) <= (i + 1 ))))
.

Definition solver_entail_wit_4_split_goal_2 :=
forall (text: (@list Z)) (tries: (@list Z)) (n: Z) (m: Z) (diff_l: (@list Z)) (i: Z)  (PreH1 : (i < m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 200000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k tries 0)) /\ ((Znth k tries 0) < n)))) (PreH8 : (n = ((@Zlength Z) (text)))) (PreH9 : (m = ((@Zlength Z) (tries)))) (PreH10 : (0 <= i)) (PreH11 : (i <= m)) (PreH12 : (DifferencePrefix tries n i diff_l )) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-i) <= (Znth k diff_l 0)) /\ ((Znth k diff_l 0) <= i)))),
  (DifferencePrefix tries n (i + 1 ) ((@replace_Znth Z) ((Znth i tries 0)) (((Znth (Znth i tries 0) ((@replace_Znth Z) (0) (((Znth 0 diff_l 0) + 1 )) (diff_l)) 0) - 1 )) (((@replace_Znth Z) (0) (((Znth 0 diff_l 0) + 1 )) (diff_l)))) )
.

Definition solver_entail_wit_5 :=
(
forall (text: (@list Z)) (tries: (@list Z)) (s: Z) (n: Z) (p: Z) (m: Z) (cnt: Z) (diff_l: (@list Z)) (i: Z)  (PreH1 : (i >= m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 200000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k tries 0)) /\ ((Znth k tries 0) < n)))) (PreH8 : (n = ((@Zlength Z) (text)))) (PreH9 : (m = ((@Zlength Z) (tries)))) (PreH10 : (0 <= i)) (PreH11 : (i <= m)) (PreH12 : (DifferencePrefix tries n i diff_l )) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-i) <= (Znth k diff_l 0)) /\ ((Znth k diff_l 0) <= i)))),
  (Int64Array.full ( &( "diff" ) ) (n + 1 ) ((@replace_Znth Z) (0) (((Znth 0 diff_l 0) + 1 )) (diff_l)) )
  **  (CharArray.full s n text )
  **  (IntArray.full p m tries )
  **  (Int64Array.undef_full cnt 26 )
|--
  EX (diff_l_2: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 200000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k tries 0)) /\ ((Znth k tries 0) < n))) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ (m = ((@Zlength Z) (tries))) ”
  &&  “ (DifferenceReady tries n diff_l_2 ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-m) <= (Znth k diff_l_2 0)) /\ ((Znth k diff_l_2 0) <= (m + 1 )))) ”
  &&  “ (aligned_4 cnt ) ”
  &&  (CharArray.full s n text )
  **  (IntArray.full p m tries )
  **  (Int64Array.full ( &( "diff" ) ) (n + 1 ) diff_l_2 )
  **  (UCharArray.undef_full cnt (sizeof(INT64) * 26 ) )
) \/
(
forall (text: (@list Z)) (tries: (@list Z)) (n: Z) (m: Z) (cnt: Z) (diff_l: (@list Z)) (i: Z)  (PreH1 : (i >= m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 200000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k tries 0)) /\ ((Znth k tries 0) < n)))) (PreH8 : (n = ((@Zlength Z) (text)))) (PreH9 : (m = ((@Zlength Z) (tries)))) (PreH10 : (0 <= i)) (PreH11 : (i <= m)) (PreH12 : (DifferencePrefix tries n i diff_l )) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-i) <= (Znth k diff_l 0)) /\ ((Znth k diff_l 0) <= i)))),
  (Int64Array.undef_full cnt 26 )
|--
  “ (aligned_4 cnt ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-m) <= (Znth k ((@replace_Znth Z) (0) (((Znth 0 diff_l 0) + 1 )) (diff_l)) 0)) /\ ((Znth k ((@replace_Znth Z) (0) (((Znth 0 diff_l 0) + 1 )) (diff_l)) 0) <= (m + 1 )))) ”
  &&  “ (DifferenceReady tries n ((@replace_Znth Z) (0) (((Znth 0 diff_l 0) + 1 )) (diff_l)) ) ”
  &&  (UCharArray.undef_full cnt (sizeof(INT64) * 26 ) )
).

Definition solver_entail_wit_5_split_goal_1 :=
forall (text: (@list Z)) (tries: (@list Z)) (n: Z) (m: Z) (cnt: Z) (diff_l: (@list Z)) (i: Z)  (PreH1 : (i >= m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 200000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k tries 0)) /\ ((Znth k tries 0) < n)))) (PreH8 : (n = ((@Zlength Z) (text)))) (PreH9 : (m = ((@Zlength Z) (tries)))) (PreH10 : (0 <= i)) (PreH11 : (i <= m)) (PreH12 : (DifferencePrefix tries n i diff_l )) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-i) <= (Znth k diff_l 0)) /\ ((Znth k diff_l 0) <= i)))),
  (Int64Array.undef_full cnt 26 )
|--
  “ (aligned_4 cnt ) ”
.

Definition solver_entail_wit_5_split_goal_2 :=
forall (text: (@list Z)) (tries: (@list Z)) (n: Z) (m: Z) (cnt: Z) (diff_l: (@list Z)) (i: Z)  (PreH1 : (i >= m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 200000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k tries 0)) /\ ((Znth k tries 0) < n)))) (PreH8 : (n = ((@Zlength Z) (text)))) (PreH9 : (m = ((@Zlength Z) (tries)))) (PreH10 : (0 <= i)) (PreH11 : (i <= m)) (PreH12 : (DifferencePrefix tries n i diff_l )) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-i) <= (Znth k diff_l 0)) /\ ((Znth k diff_l 0) <= i)))),
  (Int64Array.undef_full cnt 26 )
|--
  “ forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-m) <= (Znth k ((@replace_Znth Z) (0) (((Znth 0 diff_l 0) + 1 )) (diff_l)) 0)) /\ ((Znth k ((@replace_Znth Z) (0) (((Znth 0 diff_l 0) + 1 )) (diff_l)) 0) <= (m + 1 )))) ”
.

Definition solver_entail_wit_5_split_goal_3 :=
forall (text: (@list Z)) (tries: (@list Z)) (n: Z) (m: Z) (cnt: Z) (diff_l: (@list Z)) (i: Z)  (PreH1 : (i >= m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 200000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k tries 0)) /\ ((Znth k tries 0) < n)))) (PreH8 : (n = ((@Zlength Z) (text)))) (PreH9 : (m = ((@Zlength Z) (tries)))) (PreH10 : (0 <= i)) (PreH11 : (i <= m)) (PreH12 : (DifferencePrefix tries n i diff_l )) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-i) <= (Znth k diff_l 0)) /\ ((Znth k diff_l 0) <= i)))),
  (Int64Array.undef_full cnt 26 )
|--
  “ (DifferenceReady tries n ((@replace_Znth Z) (0) (((Znth 0 diff_l 0) + 1 )) (diff_l)) ) ”
.

Definition solver_entail_wit_5_split_goal_spatial :=
forall (text: (@list Z)) (tries: (@list Z)) (n: Z) (m: Z) (cnt: Z) (diff_l: (@list Z)) (i: Z)  (PreH1 : (i >= m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 200000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k tries 0)) /\ ((Znth k tries 0) < n)))) (PreH8 : (n = ((@Zlength Z) (text)))) (PreH9 : (m = ((@Zlength Z) (tries)))) (PreH10 : (0 <= i)) (PreH11 : (i <= m)) (PreH12 : (DifferencePrefix tries n i diff_l )) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-i) <= (Znth k diff_l 0)) /\ ((Znth k diff_l 0) <= i)))),
  (Int64Array.undef_full cnt 26 )
|--
  (UCharArray.undef_full cnt (sizeof(INT64) * 26 ) )
.

Definition solver_entail_wit_6 :=
(
forall (text: (@list Z)) (tries: (@list Z)) (s: Z) (n: Z) (p: Z) (m: Z) (cnt: Z) (diff_l: (@list Z))  (PreH1 : (aligned_4 cnt )) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 200000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k tries 0)) /\ ((Znth k tries 0) < n)))) (PreH8 : (n = ((@Zlength Z) (text)))) (PreH9 : (m = ((@Zlength Z) (tries)))) (PreH10 : (DifferenceReady tries n diff_l )) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-m) <= (Znth k diff_l 0)) /\ ((Znth k diff_l 0) <= (m + 1 ))))) (PreH12 : (aligned_4 cnt )),
  (UCharArray.full cnt (sizeof(INT64) * 26 ) ((@repeat_Z Z) (0) ((sizeof(INT64) * 26 ))) )
  **  (CharArray.full s n text )
  **  (IntArray.full p m tries )
  **  (Int64Array.full ( &( "diff" ) ) (n + 1 ) diff_l )
|--
  EX (diff_l_2: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 200000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k tries 0)) /\ ((Znth k tries 0) < n))) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ (m = ((@Zlength Z) (tries))) ”
  &&  “ (DifferenceReady tries n diff_l_2 ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-m) <= (Znth k diff_l_2 0)) /\ ((Znth k diff_l_2 0) <= (m + 1 )))) ”
  &&  “ (aligned_4 cnt ) ”
  &&  (CharArray.full s n text )
  **  (IntArray.full p m tries )
  **  (Int64Array.full ( &( "diff" ) ) (n + 1 ) diff_l_2 )
  **  (Int64Array.full cnt 26 ((@repeat_Z Z) (0) (26)) )
) \/
(
forall (text: (@list Z)) (tries: (@list Z)) (n: Z) (m: Z) (cnt: Z) (diff_l: (@list Z))  (PreH1 : (aligned_4 cnt )) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 200000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k tries 0)) /\ ((Znth k tries 0) < n)))) (PreH8 : (n = ((@Zlength Z) (text)))) (PreH9 : (m = ((@Zlength Z) (tries)))) (PreH10 : (DifferenceReady tries n diff_l )) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-m) <= (Znth k diff_l 0)) /\ ((Znth k diff_l 0) <= (m + 1 ))))) (PreH12 : (aligned_4 cnt )),
  (UCharArray.full cnt (sizeof(INT64) * 26 ) ((@repeat_Z Z) (0) ((sizeof(INT64) * 26 ))) )
|--
  (Int64Array.full cnt 26 ((@repeat_Z Z) (0) (26)) )
).

Definition solver_entail_wit_6_split_goal_spatial :=
forall (text: (@list Z)) (tries: (@list Z)) (n: Z) (m: Z) (cnt: Z) (diff_l: (@list Z))  (PreH1 : (aligned_4 cnt )) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 200000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k tries 0)) /\ ((Znth k tries 0) < n)))) (PreH8 : (n = ((@Zlength Z) (text)))) (PreH9 : (m = ((@Zlength Z) (tries)))) (PreH10 : (DifferenceReady tries n diff_l )) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-m) <= (Znth k diff_l 0)) /\ ((Znth k diff_l 0) <= (m + 1 ))))) (PreH12 : (aligned_4 cnt )),
  (UCharArray.full cnt (sizeof(INT64) * 26 ) ((@repeat_Z Z) (0) ((sizeof(INT64) * 26 ))) )
|--
  (Int64Array.full cnt 26 ((@repeat_Z Z) (0) (26)) )
.

Definition solver_entail_wit_7 :=
(
forall (text: (@list Z)) (tries: (@list Z)) (s: Z) (n: Z) (p: Z) (m: Z) (cnt: Z) (diff_l: (@list Z))  (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 200000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k tries 0)) /\ ((Znth k tries 0) < n)))) (PreH7 : (n = ((@Zlength Z) (text)))) (PreH8 : (m = ((@Zlength Z) (tries)))) (PreH9 : (DifferenceReady tries n diff_l )) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-m) <= (Znth k diff_l 0)) /\ ((Znth k diff_l 0) <= (m + 1 ))))) (PreH11 : (aligned_4 cnt )),
  (CharArray.full s n text )
  **  (IntArray.full p m tries )
  **  (Int64Array.full ( &( "diff" ) ) (n + 1 ) diff_l )
  **  (Int64Array.full cnt 26 ((@repeat_Z Z) (0) (26)) )
|--
  EX (diff_l_2: (@list Z))  (out: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 200000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k tries 0)) /\ ((Znth k tries 0) < n))) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ (m = ((@Zlength Z) (tries))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (DifferenceReady tries n diff_l_2 ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-m) <= (Znth k diff_l_2 0)) /\ ((Znth k diff_l_2 0) <= (m + 1 )))) ”
  &&  “ (0 = (sum (((@sublist Z) (0) (0) (diff_l_2))))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (m + 1 )) ”
  &&  “ (PartialSpec text tries 0 out ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 26)) -> ((0 <= (Znth k out 0)) /\ ((Znth k out 0) <= (0 * (m + 1 ) )))) ”
  &&  (CharArray.full s n text )
  **  (IntArray.full p m tries )
  **  (Int64Array.full ( &( "diff" ) ) (n + 1 ) diff_l_2 )
  **  (Int64Array.full cnt 26 out )
) \/
(
forall (text: (@list Z)) (tries: (@list Z)) (n: Z) (m: Z) (cnt: Z) (diff_l: (@list Z))  (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 200000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k tries 0)) /\ ((Znth k tries 0) < n)))) (PreH7 : (n = ((@Zlength Z) (text)))) (PreH8 : (m = ((@Zlength Z) (tries)))) (PreH9 : (DifferenceReady tries n diff_l )) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-m) <= (Znth k diff_l 0)) /\ ((Znth k diff_l 0) <= (m + 1 ))))) (PreH11 : (aligned_4 cnt )),
  TT && emp 
|--
  “ forall (k : Z), (((0 <= k) /\ (k < 26)) -> ((0 <= (Znth k ((@repeat_Z Z) (0) (26)) 0)) /\ ((Znth k ((@repeat_Z Z) (0) (26)) 0) <= (0 * (m + 1 ) )))) ”
  &&  “ (PartialSpec text tries 0 ((@repeat_Z Z) (0) (26)) ) ”
  &&  “ (0 = (sum (((@sublist Z) (0) (0) (diff_l))))) ”
  &&  emp
).

Definition solver_entail_wit_7_split_goal_1 :=
forall (text: (@list Z)) (tries: (@list Z)) (n: Z) (m: Z) (cnt: Z) (diff_l: (@list Z))  (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 200000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k tries 0)) /\ ((Znth k tries 0) < n)))) (PreH7 : (n = ((@Zlength Z) (text)))) (PreH8 : (m = ((@Zlength Z) (tries)))) (PreH9 : (DifferenceReady tries n diff_l )) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-m) <= (Znth k diff_l 0)) /\ ((Znth k diff_l 0) <= (m + 1 ))))) (PreH11 : (aligned_4 cnt )),
  forall (k : Z), (((0 <= k) /\ (k < 26)) -> ((0 <= (Znth k ((@repeat_Z Z) (0) (26)) 0)) /\ ((Znth k ((@repeat_Z Z) (0) (26)) 0) <= (0 * (m + 1 ) ))))
.

Definition solver_entail_wit_7_split_goal_2 :=
forall (text: (@list Z)) (tries: (@list Z)) (n: Z) (m: Z) (cnt: Z) (diff_l: (@list Z))  (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 200000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k tries 0)) /\ ((Znth k tries 0) < n)))) (PreH7 : (n = ((@Zlength Z) (text)))) (PreH8 : (m = ((@Zlength Z) (tries)))) (PreH9 : (DifferenceReady tries n diff_l )) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-m) <= (Znth k diff_l 0)) /\ ((Znth k diff_l 0) <= (m + 1 ))))) (PreH11 : (aligned_4 cnt )),
  (PartialSpec text tries 0 ((@repeat_Z Z) (0) (26)) )
.

Definition solver_entail_wit_7_split_goal_3 :=
forall (text: (@list Z)) (tries: (@list Z)) (n: Z) (m: Z) (cnt: Z) (diff_l: (@list Z))  (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 200000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k tries 0)) /\ ((Znth k tries 0) < n)))) (PreH7 : (n = ((@Zlength Z) (text)))) (PreH8 : (m = ((@Zlength Z) (tries)))) (PreH9 : (DifferenceReady tries n diff_l )) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-m) <= (Znth k diff_l 0)) /\ ((Znth k diff_l 0) <= (m + 1 ))))) (PreH11 : (aligned_4 cnt )),
  (0 = (sum (((@sublist Z) (0) (0) (diff_l)))))
.

Definition solver_entail_wit_8 :=
(
forall (text: (@list Z)) (tries: (@list Z)) (s: Z) (n: Z) (p: Z) (m: Z) (cnt: Z) (diff_l: (@list Z)) (out: (@list Z)) (j: Z) (cover: Z)  (PreH1 : (j < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 200000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k tries 0)) /\ ((Znth k tries 0) < n)))) (PreH8 : (n = ((@Zlength Z) (text)))) (PreH9 : (m = ((@Zlength Z) (tries)))) (PreH10 : (0 <= j)) (PreH11 : (j <= n)) (PreH12 : (DifferenceReady tries n diff_l )) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-m) <= (Znth k diff_l 0)) /\ ((Znth k diff_l 0) <= (m + 1 ))))) (PreH14 : (cover = (sum (((@sublist Z) (0) (j) (diff_l)))))) (PreH15 : (0 <= cover)) (PreH16 : (cover <= (m + 1 ))) (PreH17 : (PartialSpec text tries j out )) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> ((0 <= (Znth k out 0)) /\ ((Znth k out 0) <= (j * (m + 1 ) ))))),
  (Int64Array.full ( &( "diff" ) ) (n + 1 ) diff_l )
  **  (CharArray.full s n text )
  **  (IntArray.full p m tries )
  **  (Int64Array.full cnt 26 out )
|--
  EX (diff_l_2: (@list Z))  (out_2: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 200000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k tries 0)) /\ ((Znth k tries 0) < n))) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ (m = ((@Zlength Z) (tries))) ”
  &&  “ (0 <= j) ”
  &&  “ (j < n) ”
  &&  “ (DifferenceReady tries n diff_l_2 ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-m) <= (Znth k diff_l_2 0)) /\ ((Znth k diff_l_2 0) <= (m + 1 )))) ”
  &&  “ ((cover + (Znth j diff_l 0) ) = (sum (((@sublist Z) (0) ((j + 1 )) (diff_l_2))))) ”
  &&  “ (0 <= (cover + (Znth j diff_l 0) )) ”
  &&  “ ((cover + (Znth j diff_l 0) ) <= (m + 1 )) ”
  &&  “ (PartialSpec text tries j out_2 ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 26)) -> ((0 <= (Znth k out_2 0)) /\ ((Znth k out_2 0) <= (j * (m + 1 ) )))) ”
  &&  (CharArray.full s n text )
  **  (IntArray.full p m tries )
  **  (Int64Array.full ( &( "diff" ) ) (n + 1 ) diff_l_2 )
  **  (Int64Array.full cnt 26 out_2 )
) \/
(
forall (text: (@list Z)) (tries: (@list Z)) (n: Z) (m: Z) (diff_l: (@list Z)) (out: (@list Z)) (j: Z) (cover: Z)  (PreH1 : (j < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 200000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k tries 0)) /\ ((Znth k tries 0) < n)))) (PreH8 : (n = ((@Zlength Z) (text)))) (PreH9 : (m = ((@Zlength Z) (tries)))) (PreH10 : (0 <= j)) (PreH11 : (j <= n)) (PreH12 : (DifferenceReady tries n diff_l )) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-m) <= (Znth k diff_l 0)) /\ ((Znth k diff_l 0) <= (m + 1 ))))) (PreH14 : (cover = (sum (((@sublist Z) (0) (j) (diff_l)))))) (PreH15 : (0 <= cover)) (PreH16 : (cover <= (m + 1 ))) (PreH17 : (PartialSpec text tries j out )) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> ((0 <= (Znth k out 0)) /\ ((Znth k out 0) <= (j * (m + 1 ) ))))),
  TT && emp 
|--
  “ ((cover + (Znth j diff_l 0) ) <= (m + 1 )) ”
  &&  “ (0 <= (cover + (Znth j diff_l 0) )) ”
  &&  “ ((cover + (Znth j diff_l 0) ) = (sum (((@sublist Z) (0) ((j + 1 )) (diff_l))))) ”
  &&  emp
).

Definition solver_entail_wit_8_split_goal_1 :=
forall (text: (@list Z)) (tries: (@list Z)) (n: Z) (m: Z) (diff_l: (@list Z)) (out: (@list Z)) (j: Z) (cover: Z)  (PreH1 : (j < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 200000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k tries 0)) /\ ((Znth k tries 0) < n)))) (PreH8 : (n = ((@Zlength Z) (text)))) (PreH9 : (m = ((@Zlength Z) (tries)))) (PreH10 : (0 <= j)) (PreH11 : (j <= n)) (PreH12 : (DifferenceReady tries n diff_l )) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-m) <= (Znth k diff_l 0)) /\ ((Znth k diff_l 0) <= (m + 1 ))))) (PreH14 : (cover = (sum (((@sublist Z) (0) (j) (diff_l)))))) (PreH15 : (0 <= cover)) (PreH16 : (cover <= (m + 1 ))) (PreH17 : (PartialSpec text tries j out )) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> ((0 <= (Znth k out 0)) /\ ((Znth k out 0) <= (j * (m + 1 ) ))))),
  ((cover + (Znth j diff_l 0) ) <= (m + 1 ))
.

Definition solver_entail_wit_8_split_goal_2 :=
forall (text: (@list Z)) (tries: (@list Z)) (n: Z) (m: Z) (diff_l: (@list Z)) (out: (@list Z)) (j: Z) (cover: Z)  (PreH1 : (j < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 200000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k tries 0)) /\ ((Znth k tries 0) < n)))) (PreH8 : (n = ((@Zlength Z) (text)))) (PreH9 : (m = ((@Zlength Z) (tries)))) (PreH10 : (0 <= j)) (PreH11 : (j <= n)) (PreH12 : (DifferenceReady tries n diff_l )) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-m) <= (Znth k diff_l 0)) /\ ((Znth k diff_l 0) <= (m + 1 ))))) (PreH14 : (cover = (sum (((@sublist Z) (0) (j) (diff_l)))))) (PreH15 : (0 <= cover)) (PreH16 : (cover <= (m + 1 ))) (PreH17 : (PartialSpec text tries j out )) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> ((0 <= (Znth k out 0)) /\ ((Znth k out 0) <= (j * (m + 1 ) ))))),
  (0 <= (cover + (Znth j diff_l 0) ))
.

Definition solver_entail_wit_8_split_goal_3 :=
forall (text: (@list Z)) (tries: (@list Z)) (n: Z) (m: Z) (diff_l: (@list Z)) (out: (@list Z)) (j: Z) (cover: Z)  (PreH1 : (j < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 200000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k tries 0)) /\ ((Znth k tries 0) < n)))) (PreH8 : (n = ((@Zlength Z) (text)))) (PreH9 : (m = ((@Zlength Z) (tries)))) (PreH10 : (0 <= j)) (PreH11 : (j <= n)) (PreH12 : (DifferenceReady tries n diff_l )) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-m) <= (Znth k diff_l 0)) /\ ((Znth k diff_l 0) <= (m + 1 ))))) (PreH14 : (cover = (sum (((@sublist Z) (0) (j) (diff_l)))))) (PreH15 : (0 <= cover)) (PreH16 : (cover <= (m + 1 ))) (PreH17 : (PartialSpec text tries j out )) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> ((0 <= (Znth k out 0)) /\ ((Znth k out 0) <= (j * (m + 1 ) ))))),
  ((cover + (Znth j diff_l 0) ) = (sum (((@sublist Z) (0) ((j + 1 )) (diff_l)))))
.

Definition solver_entail_wit_9 :=
(
forall (text: (@list Z)) (tries: (@list Z)) (s: Z) (n: Z) (p: Z) (m: Z) (cnt: Z) (diff_l: (@list Z)) (out: (@list Z)) (j: Z) (cover: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 200000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k tries 0)) /\ ((Znth k tries 0) < n)))) (PreH7 : (n = ((@Zlength Z) (text)))) (PreH8 : (m = ((@Zlength Z) (tries)))) (PreH9 : (0 <= j)) (PreH10 : (j < n)) (PreH11 : (DifferenceReady tries n diff_l )) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-m) <= (Znth k diff_l 0)) /\ ((Znth k diff_l 0) <= (m + 1 ))))) (PreH13 : (cover = (sum (((@sublist Z) (0) ((j + 1 )) (diff_l)))))) (PreH14 : (0 <= cover)) (PreH15 : (cover <= (m + 1 ))) (PreH16 : (PartialSpec text tries j out )) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> ((0 <= (Znth k out 0)) /\ ((Znth k out 0) <= (j * (m + 1 ) ))))),
  (Int64Array.full cnt 26 ((@replace_Znth Z) (((Znth j text 0) - 97 )) (((Znth ((Znth j text 0) - 97 ) out 0) + cover )) (out)) )
  **  (CharArray.full s n text )
  **  (IntArray.full p m tries )
  **  (Int64Array.full ( &( "diff" ) ) (n + 1 ) diff_l )
|--
  EX (diff_l_2: (@list Z))  (out_2: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 200000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k tries 0)) /\ ((Znth k tries 0) < n))) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ (m = ((@Zlength Z) (tries))) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= n) ”
  &&  “ (DifferenceReady tries n diff_l_2 ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-m) <= (Znth k diff_l_2 0)) /\ ((Znth k diff_l_2 0) <= (m + 1 )))) ”
  &&  “ (cover = (sum (((@sublist Z) (0) ((j + 1 )) (diff_l_2))))) ”
  &&  “ (0 <= cover) ”
  &&  “ (cover <= (m + 1 )) ”
  &&  “ (PartialSpec text tries (j + 1 ) out_2 ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 26)) -> ((0 <= (Znth k out_2 0)) /\ ((Znth k out_2 0) <= ((j + 1 ) * (m + 1 ) )))) ”
  &&  (CharArray.full s n text )
  **  (IntArray.full p m tries )
  **  (Int64Array.full ( &( "diff" ) ) (n + 1 ) diff_l_2 )
  **  (Int64Array.full cnt 26 out_2 )
) \/
(
forall (text: (@list Z)) (tries: (@list Z)) (n: Z) (m: Z) (diff_l: (@list Z)) (out: (@list Z)) (j: Z) (cover: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 200000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k tries 0)) /\ ((Znth k tries 0) < n)))) (PreH7 : (n = ((@Zlength Z) (text)))) (PreH8 : (m = ((@Zlength Z) (tries)))) (PreH9 : (0 <= j)) (PreH10 : (j < n)) (PreH11 : (DifferenceReady tries n diff_l )) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-m) <= (Znth k diff_l 0)) /\ ((Znth k diff_l 0) <= (m + 1 ))))) (PreH13 : (cover = (sum (((@sublist Z) (0) ((j + 1 )) (diff_l)))))) (PreH14 : (0 <= cover)) (PreH15 : (cover <= (m + 1 ))) (PreH16 : (PartialSpec text tries j out )) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> ((0 <= (Znth k out 0)) /\ ((Znth k out 0) <= (j * (m + 1 ) ))))),
  TT && emp 
|--
  “ forall (k : Z), (((0 <= k) /\ (k < 26)) -> ((0 <= (Znth k ((@replace_Znth Z) (((Znth j text 0) - 97 )) (((Znth ((Znth j text 0) - 97 ) out 0) + cover )) (out)) 0)) /\ ((Znth k ((@replace_Znth Z) (((Znth j text 0) - 97 )) (((Znth ((Znth j text 0) - 97 ) out 0) + cover )) (out)) 0) <= ((j + 1 ) * (m + 1 ) )))) ”
  &&  “ (PartialSpec text tries (j + 1 ) ((@replace_Znth Z) (((Znth j text 0) - 97 )) (((Znth ((Znth j text 0) - 97 ) out 0) + cover )) (out)) ) ”
  &&  emp
).

Definition solver_entail_wit_9_split_goal_1 :=
forall (text: (@list Z)) (tries: (@list Z)) (n: Z) (m: Z) (diff_l: (@list Z)) (out: (@list Z)) (j: Z) (cover: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 200000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k tries 0)) /\ ((Znth k tries 0) < n)))) (PreH7 : (n = ((@Zlength Z) (text)))) (PreH8 : (m = ((@Zlength Z) (tries)))) (PreH9 : (0 <= j)) (PreH10 : (j < n)) (PreH11 : (DifferenceReady tries n diff_l )) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-m) <= (Znth k diff_l 0)) /\ ((Znth k diff_l 0) <= (m + 1 ))))) (PreH13 : (cover = (sum (((@sublist Z) (0) ((j + 1 )) (diff_l)))))) (PreH14 : (0 <= cover)) (PreH15 : (cover <= (m + 1 ))) (PreH16 : (PartialSpec text tries j out )) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> ((0 <= (Znth k out 0)) /\ ((Znth k out 0) <= (j * (m + 1 ) ))))),
  forall (k : Z), (((0 <= k) /\ (k < 26)) -> ((0 <= (Znth k ((@replace_Znth Z) (((Znth j text 0) - 97 )) (((Znth ((Znth j text 0) - 97 ) out 0) + cover )) (out)) 0)) /\ ((Znth k ((@replace_Znth Z) (((Znth j text 0) - 97 )) (((Znth ((Znth j text 0) - 97 ) out 0) + cover )) (out)) 0) <= ((j + 1 ) * (m + 1 ) ))))
.

Definition solver_entail_wit_9_split_goal_2 :=
forall (text: (@list Z)) (tries: (@list Z)) (n: Z) (m: Z) (diff_l: (@list Z)) (out: (@list Z)) (j: Z) (cover: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 200000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k tries 0)) /\ ((Znth k tries 0) < n)))) (PreH7 : (n = ((@Zlength Z) (text)))) (PreH8 : (m = ((@Zlength Z) (tries)))) (PreH9 : (0 <= j)) (PreH10 : (j < n)) (PreH11 : (DifferenceReady tries n diff_l )) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-m) <= (Znth k diff_l 0)) /\ ((Znth k diff_l 0) <= (m + 1 ))))) (PreH13 : (cover = (sum (((@sublist Z) (0) ((j + 1 )) (diff_l)))))) (PreH14 : (0 <= cover)) (PreH15 : (cover <= (m + 1 ))) (PreH16 : (PartialSpec text tries j out )) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> ((0 <= (Znth k out 0)) /\ ((Znth k out 0) <= (j * (m + 1 ) ))))),
  (PartialSpec text tries (j + 1 ) ((@replace_Znth Z) (((Znth j text 0) - 97 )) (((Znth ((Znth j text 0) - 97 ) out 0) + cover )) (out)) )
.

Definition solver_return_wit_1 :=
(
forall (text: (@list Z)) (tries: (@list Z)) (s: Z) (n: Z) (p: Z) (m: Z) (cnt: Z) (diff_l: (@list Z)) (out: (@list Z)) (j: Z) (cover: Z)  (PreH1 : (j >= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 200000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k tries 0)) /\ ((Znth k tries 0) < n)))) (PreH8 : (n = ((@Zlength Z) (text)))) (PreH9 : (m = ((@Zlength Z) (tries)))) (PreH10 : (0 <= j)) (PreH11 : (j <= n)) (PreH12 : (DifferenceReady tries n diff_l )) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-m) <= (Znth k diff_l 0)) /\ ((Znth k diff_l 0) <= (m + 1 ))))) (PreH14 : (cover = (sum (((@sublist Z) (0) (j) (diff_l)))))) (PreH15 : (0 <= cover)) (PreH16 : (cover <= (m + 1 ))) (PreH17 : (PartialSpec text tries j out )) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> ((0 <= (Znth k out 0)) /\ ((Znth k out 0) <= (j * (m + 1 ) ))))),
  (CharArray.full s n text )
  **  (IntArray.full p m tries )
  **  (Int64Array.full ( &( "diff" ) ) (n + 1 ) diff_l )
  **  (Int64Array.full cnt 26 out )
|--
  EX (out_2: (@list Z))  (diff_after: (@list Z)) ,
  “ (Spec text tries out_2 ) ”
  &&  “ (((@Zlength Z) (diff_after)) = (n + 1 )) ”
  &&  (CharArray.full s n text )
  **  (IntArray.full p m tries )
  **  (Int64Array.full cnt 26 out_2 )
  **  (Int64Array.full ( &( "diff" ) ) (n + 1 ) diff_after )
) \/
(
forall (text: (@list Z)) (tries: (@list Z)) (n: Z) (m: Z) (diff_l: (@list Z)) (out: (@list Z)) (j: Z) (cover: Z)  (PreH1 : (j >= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 200000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k tries 0)) /\ ((Znth k tries 0) < n)))) (PreH8 : (n = ((@Zlength Z) (text)))) (PreH9 : (m = ((@Zlength Z) (tries)))) (PreH10 : (0 <= j)) (PreH11 : (j <= n)) (PreH12 : (DifferenceReady tries n diff_l )) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-m) <= (Znth k diff_l 0)) /\ ((Znth k diff_l 0) <= (m + 1 ))))) (PreH14 : (cover = (sum (((@sublist Z) (0) (j) (diff_l)))))) (PreH15 : (0 <= cover)) (PreH16 : (cover <= (m + 1 ))) (PreH17 : (PartialSpec text tries j out )) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> ((0 <= (Znth k out 0)) /\ ((Znth k out 0) <= (j * (m + 1 ) ))))),
  TT && emp 
|--
  “ (((@Zlength Z) (diff_l)) = (n + 1 )) ”
  &&  “ (Spec text tries out ) ”
  &&  emp
).

Definition solver_return_wit_1_split_goal_1 :=
forall (text: (@list Z)) (tries: (@list Z)) (n: Z) (m: Z) (diff_l: (@list Z)) (out: (@list Z)) (j: Z) (cover: Z)  (PreH1 : (j >= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 200000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k tries 0)) /\ ((Znth k tries 0) < n)))) (PreH8 : (n = ((@Zlength Z) (text)))) (PreH9 : (m = ((@Zlength Z) (tries)))) (PreH10 : (0 <= j)) (PreH11 : (j <= n)) (PreH12 : (DifferenceReady tries n diff_l )) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-m) <= (Znth k diff_l 0)) /\ ((Znth k diff_l 0) <= (m + 1 ))))) (PreH14 : (cover = (sum (((@sublist Z) (0) (j) (diff_l)))))) (PreH15 : (0 <= cover)) (PreH16 : (cover <= (m + 1 ))) (PreH17 : (PartialSpec text tries j out )) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> ((0 <= (Znth k out 0)) /\ ((Znth k out 0) <= (j * (m + 1 ) ))))),
  (((@Zlength Z) (diff_l)) = (n + 1 ))
.

Definition solver_return_wit_1_split_goal_2 :=
forall (text: (@list Z)) (tries: (@list Z)) (n: Z) (m: Z) (diff_l: (@list Z)) (out: (@list Z)) (j: Z) (cover: Z)  (PreH1 : (j >= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 200000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k tries 0)) /\ ((Znth k tries 0) < n)))) (PreH8 : (n = ((@Zlength Z) (text)))) (PreH9 : (m = ((@Zlength Z) (tries)))) (PreH10 : (0 <= j)) (PreH11 : (j <= n)) (PreH12 : (DifferenceReady tries n diff_l )) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-m) <= (Znth k diff_l 0)) /\ ((Znth k diff_l 0) <= (m + 1 ))))) (PreH14 : (cover = (sum (((@sublist Z) (0) (j) (diff_l)))))) (PreH15 : (0 <= cover)) (PreH16 : (cover <= (m + 1 ))) (PreH17 : (PartialSpec text tries j out )) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> ((0 <= (Znth k out 0)) /\ ((Znth k out 0) <= (j * (m + 1 ) ))))),
  (Spec text tries out )
.

Definition solver_partial_solve_wit_1 :=
forall (text: (@list Z)) (tries: (@list Z)) (s: Z) (n: Z) (p: Z) (m: Z) (cnt: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 200000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k tries 0)) /\ ((Znth k tries 0) < n)))) (PreH7 : (n = ((@Zlength Z) (text)))) (PreH8 : (m = ((@Zlength Z) (tries)))) (PreH9 : (aligned_4 (( &( "diff" ) ) + (0 * sizeof(INT64))) )),
  (CharArray.full s n text )
  **  (IntArray.full p m tries )
  **  (Int64Array.undef_full cnt 26 )
  **  (UCharArray.undef_full (( &( "diff" ) ) + (0 * sizeof(INT64))) (sizeof(INT64) * (n + 1 ) ) )
|--
  “ (0 <= (sizeof(INT64) * (n + 1 ) )) ”
  &&  “ (0 = 0) ”
  &&  “ (aligned_4 (( &( "diff" ) ) + (0 * sizeof(INT64))) ) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 200000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k tries 0)) /\ ((Znth k tries 0) < n))) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ (m = ((@Zlength Z) (tries))) ”
  &&  “ (aligned_4 (( &( "diff" ) ) + (0 * sizeof(INT64))) ) ”
  &&  (UCharArray.undef_full (( &( "diff" ) ) + (0 * sizeof(INT64))) (sizeof(INT64) * (n + 1 ) ) )
  **  (CharArray.full s n text )
  **  (IntArray.full p m tries )
  **  (Int64Array.undef_full cnt 26 )
.

Definition solver_partial_solve_wit_2 :=
forall (text: (@list Z)) (tries: (@list Z)) (s: Z) (n: Z) (p: Z) (m: Z) (cnt: Z) (diff_l: (@list Z)) (i: Z)  (PreH1 : (i < m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 200000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k tries 0)) /\ ((Znth k tries 0) < n)))) (PreH8 : (n = ((@Zlength Z) (text)))) (PreH9 : (m = ((@Zlength Z) (tries)))) (PreH10 : (0 <= i)) (PreH11 : (i <= m)) (PreH12 : (DifferencePrefix tries n i diff_l )) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-i) <= (Znth k diff_l 0)) /\ ((Znth k diff_l 0) <= i)))),
  (CharArray.full s n text )
  **  (IntArray.full p m tries )
  **  (Int64Array.undef_full cnt 26 )
  **  (Int64Array.full ( &( "diff" ) ) (n + 1 ) diff_l )
|--
  “ (i < m) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 200000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k tries 0)) /\ ((Znth k tries 0) < n))) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ (m = ((@Zlength Z) (tries))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= m) ”
  &&  “ (DifferencePrefix tries n i diff_l ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-i) <= (Znth k diff_l 0)) /\ ((Znth k diff_l 0) <= i))) ”
  &&  (((( &( "diff" ) ) + (0 * sizeof(INT64)))) # Int64  |-> (Znth 0 diff_l 0))
  **  (Int64Array.missing_i ( &( "diff" ) ) 0 0 (n + 1 ) diff_l )
  **  (CharArray.full s n text )
  **  (IntArray.full p m tries )
  **  (Int64Array.undef_full cnt 26 )
.

Definition solver_partial_solve_wit_3 :=
forall (text: (@list Z)) (tries: (@list Z)) (s: Z) (n: Z) (p: Z) (m: Z) (cnt: Z) (diff_l: (@list Z)) (i: Z)  (PreH1 : (i < m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 200000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k tries 0)) /\ ((Znth k tries 0) < n)))) (PreH8 : (n = ((@Zlength Z) (text)))) (PreH9 : (m = ((@Zlength Z) (tries)))) (PreH10 : (0 <= i)) (PreH11 : (i <= m)) (PreH12 : (DifferencePrefix tries n i diff_l )) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-i) <= (Znth k diff_l 0)) /\ ((Znth k diff_l 0) <= i)))),
  (Int64Array.full ( &( "diff" ) ) (n + 1 ) diff_l )
  **  (CharArray.full s n text )
  **  (IntArray.full p m tries )
  **  (Int64Array.undef_full cnt 26 )
|--
  “ (i < m) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 200000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k tries 0)) /\ ((Znth k tries 0) < n))) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ (m = ((@Zlength Z) (tries))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= m) ”
  &&  “ (DifferencePrefix tries n i diff_l ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-i) <= (Znth k diff_l 0)) /\ ((Znth k diff_l 0) <= i))) ”
  &&  (((( &( "diff" ) ) + (0 * sizeof(INT64)))) # Int64  |->_)
  **  (Int64Array.missing_i ( &( "diff" ) ) 0 0 (n + 1 ) diff_l )
  **  (CharArray.full s n text )
  **  (IntArray.full p m tries )
  **  (Int64Array.undef_full cnt 26 )
.

Definition solver_partial_solve_wit_4 :=
forall (text: (@list Z)) (tries: (@list Z)) (s: Z) (n: Z) (p: Z) (m: Z) (cnt: Z) (diff_l: (@list Z)) (i: Z)  (PreH1 : (i < m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 200000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k tries 0)) /\ ((Znth k tries 0) < n)))) (PreH8 : (n = ((@Zlength Z) (text)))) (PreH9 : (m = ((@Zlength Z) (tries)))) (PreH10 : (0 <= i)) (PreH11 : (i <= m)) (PreH12 : (DifferencePrefix tries n i diff_l )) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-i) <= (Znth k diff_l 0)) /\ ((Znth k diff_l 0) <= i)))),
  (Int64Array.full ( &( "diff" ) ) (n + 1 ) ((@replace_Znth Z) (0) (((Znth 0 diff_l 0) + 1 )) (diff_l)) )
  **  (CharArray.full s n text )
  **  (IntArray.full p m tries )
  **  (Int64Array.undef_full cnt 26 )
|--
  “ (i < m) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 200000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k tries 0)) /\ ((Znth k tries 0) < n))) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ (m = ((@Zlength Z) (tries))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= m) ”
  &&  “ (DifferencePrefix tries n i diff_l ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-i) <= (Znth k diff_l 0)) /\ ((Znth k diff_l 0) <= i))) ”
  &&  (((p + (i * sizeof(INT)))) # Int  |-> (Znth i tries 0))
  **  (IntArray.missing_i p i 0 m tries )
  **  (Int64Array.full ( &( "diff" ) ) (n + 1 ) ((@replace_Znth Z) (0) (((Znth 0 diff_l 0) + 1 )) (diff_l)) )
  **  (CharArray.full s n text )
  **  (Int64Array.undef_full cnt 26 )
.

Definition solver_partial_solve_wit_5 :=
forall (text: (@list Z)) (tries: (@list Z)) (s: Z) (n: Z) (p: Z) (m: Z) (cnt: Z) (diff_l: (@list Z)) (i: Z)  (PreH1 : (i < m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 200000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k tries 0)) /\ ((Znth k tries 0) < n)))) (PreH8 : (n = ((@Zlength Z) (text)))) (PreH9 : (m = ((@Zlength Z) (tries)))) (PreH10 : (0 <= i)) (PreH11 : (i <= m)) (PreH12 : (DifferencePrefix tries n i diff_l )) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-i) <= (Znth k diff_l 0)) /\ ((Znth k diff_l 0) <= i)))),
  (IntArray.full p m tries )
  **  (Int64Array.full ( &( "diff" ) ) (n + 1 ) ((@replace_Znth Z) (0) (((Znth 0 diff_l 0) + 1 )) (diff_l)) )
  **  (CharArray.full s n text )
  **  (Int64Array.undef_full cnt 26 )
|--
  “ (i < m) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 200000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k tries 0)) /\ ((Znth k tries 0) < n))) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ (m = ((@Zlength Z) (tries))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= m) ”
  &&  “ (DifferencePrefix tries n i diff_l ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-i) <= (Znth k diff_l 0)) /\ ((Znth k diff_l 0) <= i))) ”
  &&  (((p + (i * sizeof(INT)))) # Int  |-> (Znth i tries 0))
  **  (IntArray.missing_i p i 0 m tries )
  **  (Int64Array.full ( &( "diff" ) ) (n + 1 ) ((@replace_Znth Z) (0) (((Znth 0 diff_l 0) + 1 )) (diff_l)) )
  **  (CharArray.full s n text )
  **  (Int64Array.undef_full cnt 26 )
.

Definition solver_partial_solve_wit_6 :=
forall (text: (@list Z)) (tries: (@list Z)) (s: Z) (n: Z) (p: Z) (m: Z) (cnt: Z) (diff_l: (@list Z)) (i: Z)  (PreH1 : (i < m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 200000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k tries 0)) /\ ((Znth k tries 0) < n)))) (PreH8 : (n = ((@Zlength Z) (text)))) (PreH9 : (m = ((@Zlength Z) (tries)))) (PreH10 : (0 <= i)) (PreH11 : (i <= m)) (PreH12 : (DifferencePrefix tries n i diff_l )) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-i) <= (Znth k diff_l 0)) /\ ((Znth k diff_l 0) <= i)))),
  (IntArray.full p m tries )
  **  (Int64Array.full ( &( "diff" ) ) (n + 1 ) ((@replace_Znth Z) (0) (((Znth 0 diff_l 0) + 1 )) (diff_l)) )
  **  (CharArray.full s n text )
  **  (Int64Array.undef_full cnt 26 )
|--
  “ (i < m) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 200000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k tries 0)) /\ ((Znth k tries 0) < n))) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ (m = ((@Zlength Z) (tries))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= m) ”
  &&  “ (DifferencePrefix tries n i diff_l ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-i) <= (Znth k diff_l 0)) /\ ((Znth k diff_l 0) <= i))) ”
  &&  (((( &( "diff" ) ) + ((Znth i tries 0) * sizeof(INT64)))) # Int64  |-> (Znth (Znth i tries 0) ((@replace_Znth Z) (0) (((Znth 0 diff_l 0) + 1 )) (diff_l)) 0))
  **  (Int64Array.missing_i ( &( "diff" ) ) (Znth i tries 0) 0 (n + 1 ) ((@replace_Znth Z) (0) (((Znth 0 diff_l 0) + 1 )) (diff_l)) )
  **  (IntArray.full p m tries )
  **  (CharArray.full s n text )
  **  (Int64Array.undef_full cnt 26 )
.

Definition solver_partial_solve_wit_7 :=
forall (text: (@list Z)) (tries: (@list Z)) (s: Z) (n: Z) (p: Z) (m: Z) (cnt: Z) (diff_l: (@list Z)) (i: Z)  (PreH1 : (i < m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 200000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k tries 0)) /\ ((Znth k tries 0) < n)))) (PreH8 : (n = ((@Zlength Z) (text)))) (PreH9 : (m = ((@Zlength Z) (tries)))) (PreH10 : (0 <= i)) (PreH11 : (i <= m)) (PreH12 : (DifferencePrefix tries n i diff_l )) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-i) <= (Znth k diff_l 0)) /\ ((Znth k diff_l 0) <= i)))),
  (Int64Array.full ( &( "diff" ) ) (n + 1 ) ((@replace_Znth Z) (0) (((Znth 0 diff_l 0) + 1 )) (diff_l)) )
  **  (IntArray.full p m tries )
  **  (CharArray.full s n text )
  **  (Int64Array.undef_full cnt 26 )
|--
  “ (i < m) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 200000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k tries 0)) /\ ((Znth k tries 0) < n))) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ (m = ((@Zlength Z) (tries))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= m) ”
  &&  “ (DifferencePrefix tries n i diff_l ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-i) <= (Znth k diff_l 0)) /\ ((Znth k diff_l 0) <= i))) ”
  &&  (((( &( "diff" ) ) + ((Znth i tries 0) * sizeof(INT64)))) # Int64  |->_)
  **  (Int64Array.missing_i ( &( "diff" ) ) (Znth i tries 0) 0 (n + 1 ) ((@replace_Znth Z) (0) (((Znth 0 diff_l 0) + 1 )) (diff_l)) )
  **  (IntArray.full p m tries )
  **  (CharArray.full s n text )
  **  (Int64Array.undef_full cnt 26 )
.

Definition solver_partial_solve_wit_8 :=
forall (text: (@list Z)) (tries: (@list Z)) (s: Z) (n: Z) (p: Z) (m: Z) (cnt: Z) (diff_l: (@list Z)) (i: Z)  (PreH1 : (i >= m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 200000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k tries 0)) /\ ((Znth k tries 0) < n)))) (PreH8 : (n = ((@Zlength Z) (text)))) (PreH9 : (m = ((@Zlength Z) (tries)))) (PreH10 : (0 <= i)) (PreH11 : (i <= m)) (PreH12 : (DifferencePrefix tries n i diff_l )) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-i) <= (Znth k diff_l 0)) /\ ((Znth k diff_l 0) <= i)))),
  (CharArray.full s n text )
  **  (IntArray.full p m tries )
  **  (Int64Array.undef_full cnt 26 )
  **  (Int64Array.full ( &( "diff" ) ) (n + 1 ) diff_l )
|--
  “ (i >= m) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 200000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k tries 0)) /\ ((Znth k tries 0) < n))) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ (m = ((@Zlength Z) (tries))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= m) ”
  &&  “ (DifferencePrefix tries n i diff_l ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-i) <= (Znth k diff_l 0)) /\ ((Znth k diff_l 0) <= i))) ”
  &&  (((( &( "diff" ) ) + (0 * sizeof(INT64)))) # Int64  |-> (Znth 0 diff_l 0))
  **  (Int64Array.missing_i ( &( "diff" ) ) 0 0 (n + 1 ) diff_l )
  **  (CharArray.full s n text )
  **  (IntArray.full p m tries )
  **  (Int64Array.undef_full cnt 26 )
.

Definition solver_partial_solve_wit_9 :=
forall (text: (@list Z)) (tries: (@list Z)) (s: Z) (n: Z) (p: Z) (m: Z) (cnt: Z) (diff_l: (@list Z)) (i: Z)  (PreH1 : (i >= m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 200000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k tries 0)) /\ ((Znth k tries 0) < n)))) (PreH8 : (n = ((@Zlength Z) (text)))) (PreH9 : (m = ((@Zlength Z) (tries)))) (PreH10 : (0 <= i)) (PreH11 : (i <= m)) (PreH12 : (DifferencePrefix tries n i diff_l )) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-i) <= (Znth k diff_l 0)) /\ ((Znth k diff_l 0) <= i)))),
  (Int64Array.full ( &( "diff" ) ) (n + 1 ) diff_l )
  **  (CharArray.full s n text )
  **  (IntArray.full p m tries )
  **  (Int64Array.undef_full cnt 26 )
|--
  “ (i >= m) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 200000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k tries 0)) /\ ((Znth k tries 0) < n))) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ (m = ((@Zlength Z) (tries))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= m) ”
  &&  “ (DifferencePrefix tries n i diff_l ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-i) <= (Znth k diff_l 0)) /\ ((Znth k diff_l 0) <= i))) ”
  &&  (((( &( "diff" ) ) + (0 * sizeof(INT64)))) # Int64  |->_)
  **  (Int64Array.missing_i ( &( "diff" ) ) 0 0 (n + 1 ) diff_l )
  **  (CharArray.full s n text )
  **  (IntArray.full p m tries )
  **  (Int64Array.undef_full cnt 26 )
.

Definition solver_partial_solve_wit_10 :=
forall (text: (@list Z)) (tries: (@list Z)) (s: Z) (n: Z) (p: Z) (m: Z) (cnt: Z) (diff_l: (@list Z))  (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 200000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k tries 0)) /\ ((Znth k tries 0) < n)))) (PreH7 : (n = ((@Zlength Z) (text)))) (PreH8 : (m = ((@Zlength Z) (tries)))) (PreH9 : (DifferenceReady tries n diff_l )) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-m) <= (Znth k diff_l 0)) /\ ((Znth k diff_l 0) <= (m + 1 ))))) (PreH11 : (aligned_4 cnt )),
  (CharArray.full s n text )
  **  (IntArray.full p m tries )
  **  (Int64Array.full ( &( "diff" ) ) (n + 1 ) diff_l )
  **  (UCharArray.undef_full cnt (sizeof(INT64) * 26 ) )
|--
  “ (0 <= (sizeof(INT64) * 26 )) ”
  &&  “ (0 = 0) ”
  &&  “ (aligned_4 cnt ) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 200000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k tries 0)) /\ ((Znth k tries 0) < n))) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ (m = ((@Zlength Z) (tries))) ”
  &&  “ (DifferenceReady tries n diff_l ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-m) <= (Znth k diff_l 0)) /\ ((Znth k diff_l 0) <= (m + 1 )))) ”
  &&  “ (aligned_4 cnt ) ”
  &&  (UCharArray.undef_full cnt (sizeof(INT64) * 26 ) )
  **  (CharArray.full s n text )
  **  (IntArray.full p m tries )
  **  (Int64Array.full ( &( "diff" ) ) (n + 1 ) diff_l )
.

Definition solver_partial_solve_wit_11 :=
forall (text: (@list Z)) (tries: (@list Z)) (s: Z) (n: Z) (p: Z) (m: Z) (cnt: Z) (diff_l: (@list Z)) (out: (@list Z)) (j: Z) (cover: Z)  (PreH1 : (j < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 200000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k tries 0)) /\ ((Znth k tries 0) < n)))) (PreH8 : (n = ((@Zlength Z) (text)))) (PreH9 : (m = ((@Zlength Z) (tries)))) (PreH10 : (0 <= j)) (PreH11 : (j <= n)) (PreH12 : (DifferenceReady tries n diff_l )) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-m) <= (Znth k diff_l 0)) /\ ((Znth k diff_l 0) <= (m + 1 ))))) (PreH14 : (cover = (sum (((@sublist Z) (0) (j) (diff_l)))))) (PreH15 : (0 <= cover)) (PreH16 : (cover <= (m + 1 ))) (PreH17 : (PartialSpec text tries j out )) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> ((0 <= (Znth k out 0)) /\ ((Znth k out 0) <= (j * (m + 1 ) ))))),
  (CharArray.full s n text )
  **  (IntArray.full p m tries )
  **  (Int64Array.full ( &( "diff" ) ) (n + 1 ) diff_l )
  **  (Int64Array.full cnt 26 out )
|--
  “ (j < n) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 200000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k tries 0)) /\ ((Znth k tries 0) < n))) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ (m = ((@Zlength Z) (tries))) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= n) ”
  &&  “ (DifferenceReady tries n diff_l ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-m) <= (Znth k diff_l 0)) /\ ((Znth k diff_l 0) <= (m + 1 )))) ”
  &&  “ (cover = (sum (((@sublist Z) (0) (j) (diff_l))))) ”
  &&  “ (0 <= cover) ”
  &&  “ (cover <= (m + 1 )) ”
  &&  “ (PartialSpec text tries j out ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 26)) -> ((0 <= (Znth k out 0)) /\ ((Znth k out 0) <= (j * (m + 1 ) )))) ”
  &&  (((( &( "diff" ) ) + (j * sizeof(INT64)))) # Int64  |-> (Znth j diff_l 0))
  **  (Int64Array.missing_i ( &( "diff" ) ) j 0 (n + 1 ) diff_l )
  **  (CharArray.full s n text )
  **  (IntArray.full p m tries )
  **  (Int64Array.full cnt 26 out )
.

Definition solver_partial_solve_wit_12 :=
forall (text: (@list Z)) (tries: (@list Z)) (s: Z) (n: Z) (p: Z) (m: Z) (cnt: Z) (diff_l: (@list Z)) (out: (@list Z)) (j: Z) (cover: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 200000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k tries 0)) /\ ((Znth k tries 0) < n)))) (PreH7 : (n = ((@Zlength Z) (text)))) (PreH8 : (m = ((@Zlength Z) (tries)))) (PreH9 : (0 <= j)) (PreH10 : (j < n)) (PreH11 : (DifferenceReady tries n diff_l )) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-m) <= (Znth k diff_l 0)) /\ ((Znth k diff_l 0) <= (m + 1 ))))) (PreH13 : (cover = (sum (((@sublist Z) (0) ((j + 1 )) (diff_l)))))) (PreH14 : (0 <= cover)) (PreH15 : (cover <= (m + 1 ))) (PreH16 : (PartialSpec text tries j out )) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> ((0 <= (Znth k out 0)) /\ ((Znth k out 0) <= (j * (m + 1 ) ))))),
  (CharArray.full s n text )
  **  (IntArray.full p m tries )
  **  (Int64Array.full ( &( "diff" ) ) (n + 1 ) diff_l )
  **  (Int64Array.full cnt 26 out )
|--
  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 200000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k tries 0)) /\ ((Znth k tries 0) < n))) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ (m = ((@Zlength Z) (tries))) ”
  &&  “ (0 <= j) ”
  &&  “ (j < n) ”
  &&  “ (DifferenceReady tries n diff_l ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-m) <= (Znth k diff_l 0)) /\ ((Znth k diff_l 0) <= (m + 1 )))) ”
  &&  “ (cover = (sum (((@sublist Z) (0) ((j + 1 )) (diff_l))))) ”
  &&  “ (0 <= cover) ”
  &&  “ (cover <= (m + 1 )) ”
  &&  “ (PartialSpec text tries j out ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 26)) -> ((0 <= (Znth k out 0)) /\ ((Znth k out 0) <= (j * (m + 1 ) )))) ”
  &&  (((s + (j * sizeof(CHAR)))) # Char  |-> (Znth j text 0))
  **  (CharArray.missing_i s j 0 n text )
  **  (IntArray.full p m tries )
  **  (Int64Array.full ( &( "diff" ) ) (n + 1 ) diff_l )
  **  (Int64Array.full cnt 26 out )
.

Definition solver_partial_solve_wit_13 :=
forall (text: (@list Z)) (tries: (@list Z)) (s: Z) (n: Z) (p: Z) (m: Z) (cnt: Z) (diff_l: (@list Z)) (out: (@list Z)) (j: Z) (cover: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 200000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k tries 0)) /\ ((Znth k tries 0) < n)))) (PreH7 : (n = ((@Zlength Z) (text)))) (PreH8 : (m = ((@Zlength Z) (tries)))) (PreH9 : (0 <= j)) (PreH10 : (j < n)) (PreH11 : (DifferenceReady tries n diff_l )) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-m) <= (Znth k diff_l 0)) /\ ((Znth k diff_l 0) <= (m + 1 ))))) (PreH13 : (cover = (sum (((@sublist Z) (0) ((j + 1 )) (diff_l)))))) (PreH14 : (0 <= cover)) (PreH15 : (cover <= (m + 1 ))) (PreH16 : (PartialSpec text tries j out )) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> ((0 <= (Znth k out 0)) /\ ((Znth k out 0) <= (j * (m + 1 ) ))))),
  (CharArray.full s n text )
  **  (IntArray.full p m tries )
  **  (Int64Array.full ( &( "diff" ) ) (n + 1 ) diff_l )
  **  (Int64Array.full cnt 26 out )
|--
  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 200000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k tries 0)) /\ ((Znth k tries 0) < n))) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ (m = ((@Zlength Z) (tries))) ”
  &&  “ (0 <= j) ”
  &&  “ (j < n) ”
  &&  “ (DifferenceReady tries n diff_l ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-m) <= (Znth k diff_l 0)) /\ ((Znth k diff_l 0) <= (m + 1 )))) ”
  &&  “ (cover = (sum (((@sublist Z) (0) ((j + 1 )) (diff_l))))) ”
  &&  “ (0 <= cover) ”
  &&  “ (cover <= (m + 1 )) ”
  &&  “ (PartialSpec text tries j out ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 26)) -> ((0 <= (Znth k out 0)) /\ ((Znth k out 0) <= (j * (m + 1 ) )))) ”
  &&  (((cnt + (((Znth j text 0) - 97 ) * sizeof(INT64)))) # Int64  |-> (Znth ((Znth j text 0) - 97 ) out 0))
  **  (Int64Array.missing_i cnt ((Znth j text 0) - 97 ) 0 26 out )
  **  (CharArray.full s n text )
  **  (IntArray.full p m tries )
  **  (Int64Array.full ( &( "diff" ) ) (n + 1 ) diff_l )
.

Definition solver_partial_solve_wit_14 :=
forall (text: (@list Z)) (tries: (@list Z)) (s: Z) (n: Z) (p: Z) (m: Z) (cnt: Z) (diff_l: (@list Z)) (out: (@list Z)) (j: Z) (cover: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 200000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k tries 0)) /\ ((Znth k tries 0) < n)))) (PreH7 : (n = ((@Zlength Z) (text)))) (PreH8 : (m = ((@Zlength Z) (tries)))) (PreH9 : (0 <= j)) (PreH10 : (j < n)) (PreH11 : (DifferenceReady tries n diff_l )) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-m) <= (Znth k diff_l 0)) /\ ((Znth k diff_l 0) <= (m + 1 ))))) (PreH13 : (cover = (sum (((@sublist Z) (0) ((j + 1 )) (diff_l)))))) (PreH14 : (0 <= cover)) (PreH15 : (cover <= (m + 1 ))) (PreH16 : (PartialSpec text tries j out )) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> ((0 <= (Znth k out 0)) /\ ((Znth k out 0) <= (j * (m + 1 ) ))))),
  (Int64Array.full cnt 26 out )
  **  (CharArray.full s n text )
  **  (IntArray.full p m tries )
  **  (Int64Array.full ( &( "diff" ) ) (n + 1 ) diff_l )
|--
  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 200000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k tries 0)) /\ ((Znth k tries 0) < n))) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ (m = ((@Zlength Z) (tries))) ”
  &&  “ (0 <= j) ”
  &&  “ (j < n) ”
  &&  “ (DifferenceReady tries n diff_l ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-m) <= (Znth k diff_l 0)) /\ ((Znth k diff_l 0) <= (m + 1 )))) ”
  &&  “ (cover = (sum (((@sublist Z) (0) ((j + 1 )) (diff_l))))) ”
  &&  “ (0 <= cover) ”
  &&  “ (cover <= (m + 1 )) ”
  &&  “ (PartialSpec text tries j out ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 26)) -> ((0 <= (Znth k out 0)) /\ ((Znth k out 0) <= (j * (m + 1 ) )))) ”
  &&  (((cnt + (((Znth j text 0) - 97 ) * sizeof(INT64)))) # Int64  |->_)
  **  (Int64Array.missing_i cnt ((Znth j text 0) - 97 ) 0 26 out )
  **  (CharArray.full s n text )
  **  (IntArray.full p m tries )
  **  (Int64Array.full ( &( "diff" ) ) (n + 1 ) diff_l )
.

Module Type VC_Correct.


Axiom proof_of_memset_safety_wit_1 : memset_safety_wit_1.
Axiom proof_of_memset_safety_wit_2 : memset_safety_wit_2.
Axiom proof_of_memset_entail_wit_1 : memset_entail_wit_1.
Axiom proof_of_memset_entail_wit_2 : memset_entail_wit_2.
Axiom proof_of_memset_return_wit_1 : memset_return_wit_1.
Axiom proof_of_memset_partial_solve_wit_1 : memset_partial_solve_wit_1.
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
Axiom proof_of_solver_entail_wit_1 : solver_entail_wit_1.
Axiom proof_of_solver_entail_wit_2 : solver_entail_wit_2.
Axiom proof_of_solver_entail_wit_3 : solver_entail_wit_3.
Axiom proof_of_solver_entail_wit_4 : solver_entail_wit_4.
Axiom proof_of_solver_entail_wit_5 : solver_entail_wit_5.
Axiom proof_of_solver_entail_wit_6 : solver_entail_wit_6.
Axiom proof_of_solver_entail_wit_7 : solver_entail_wit_7.
Axiom proof_of_solver_entail_wit_8 : solver_entail_wit_8.
Axiom proof_of_solver_entail_wit_9 : solver_entail_wit_9.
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

End VC_Correct.
