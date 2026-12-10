From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Algorithms.rmq.rmq_lib.
Local Open Scope sac.

Module Specs.
Module query.
Definition default : naive_C_Rules.Spec ([ * i32; i32; i32; i32; i32], i32)%ctype :=
  fun F =>
ALL (l: (@list Z)),
ALL (st_l: (@list Z)),
HoareFun ([ * i32; i32; i32; i32; i32], i32)%ctype
  (fun '((_ as st), ((_ as n), ((_ as K), ((_ as left), (_ as right))))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= K) ”
  &&  “ (K <= 30) ”
  &&  “ ((n * K ) <= 1000000) ”
  &&  “ (n < (Power2 (K))) ”
  &&  “ (0 <= left) ”
  &&  “ (left <= right) ”
  &&  “ (right < n) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (STBuilt l st_l K n ) ”
  &&  (IntArray.full st (n * K ) st_l )))
  (fun '((_ as st), ((_ as n), ((_ as K), ((_ as left), (_ as right))))) retval =>
  (“ (RangeMaxValue l left (right + 1 ) retval ) ”
  &&  (IntArray.full st (n * K ) st_l )))
  F.
End query.
Module build.
Definition default : naive_C_Rules.Spec ([ * i32; i32; i32;  * i32], void)%ctype :=
  fun F =>
ALL (l: (@list Z)),
ALL (st0: (@list Z)),
HoareFun ([ * i32; i32; i32;  * i32], void)%ctype
  (fun '((_ as arr), ((_ as n), ((_ as K), (_ as st)))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= K) ”
  &&  “ (K <= 30) ”
  &&  “ ((n * K ) <= 1000000) ”
  &&  “ (n < (Power2 (K))) ”
  &&  “ ((@Forall Z) (Z.le ((INT_MIN))) l ) ”
  &&  “ ((@Forall Z) (Z.ge (INT_MAX)) l ) ”
  &&  (IntArray.full arr n l )
  **  (IntArray.full st (n * K ) st0 )))
  (fun '((_ as arr), ((_ as n), ((_ as K), (_ as st)))) (_ : unit) =>
  (EX (st_l: (@list Z)) ,
  “ (STBuilt l st_l K n ) ”
  &&  (IntArray.full arr n l )
  **  (IntArray.full st (n * K ) st_l )))
  F.
End build.
End Specs.

Module FnPtrSpec.
Module query.
Definition default : Assertion :=
  func_ptr_spec ( &( "query" ) ) Specs.query.default.
End query.
Module build.
Definition default : Assertion :=
  func_ptr_spec ( &( "build" ) ) Specs.build.default.
End build.
End FnPtrSpec.

(*----- Function build -----*)

Definition build_safety_wit_1 :=
forall (l: (@list Z)) (st0: (@list Z)) (arr: Z) (n: Z) (K: Z) (st: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= K)) (PreH4 : (K <= 30)) (PreH5 : ((n * K ) <= 1000000)) (PreH6 : (n < (Power2 (K)))) (PreH7 : ((@Forall Z) (Z.le ((INT_MIN))) l )) (PreH8 : ((@Forall Z) (Z.ge (INT_MAX)) l )),
  ((( &( "idx" ) )) # Int  |->_)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "K" ) )) # Int  |-> K)
  **  ((( &( "st" ) )) # Ptr  |-> st)
  **  (IntArray.full arr n l )
  **  (IntArray.full st (n * K ) st0 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition build_safety_wit_2 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (K: Z) (st: Z) (st_l: (@list Z)) (idx: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= K)) (PreH4 : (K <= 30)) (PreH5 : ((n * K ) <= 1000000)) (PreH6 : (0 <= idx)) (PreH7 : (idx <= (n * K ))),
  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "K" ) )) # Int  |-> K)
  **  ((( &( "st" ) )) # Ptr  |-> st)
  **  ((( &( "idx" ) )) # Int  |-> idx)
  **  (IntArray.full arr n l )
  **  (IntArray.full st (n * K ) st_l )
|--
  “ ((n * K ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n * K )) ”
.

Definition build_safety_wit_3 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (K: Z) (st: Z) (st_l: (@list Z)) (idx: Z)  (PreH1 : (idx < (n * K ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= K)) (PreH5 : (K <= 30)) (PreH6 : ((n * K ) <= 1000000)) (PreH7 : (0 <= idx)) (PreH8 : (idx <= (n * K ))),
  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "K" ) )) # Int  |-> K)
  **  ((( &( "st" ) )) # Ptr  |-> st)
  **  ((( &( "idx" ) )) # Int  |-> idx)
  **  (IntArray.full arr n l )
  **  (IntArray.full st (n * K ) st_l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition build_safety_wit_4 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (K: Z) (st: Z) (st_l: (@list Z)) (idx: Z)  (PreH1 : (idx < (n * K ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= K)) (PreH5 : (K <= 30)) (PreH6 : ((n * K ) <= 1000000)) (PreH7 : (0 <= idx)) (PreH8 : (idx <= (n * K ))),
  (IntArray.full st (n * K ) ((@replace_Znth Z) (idx) (0) (st_l)) )
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "K" ) )) # Int  |-> K)
  **  ((( &( "st" ) )) # Ptr  |-> st)
  **  ((( &( "idx" ) )) # Int  |-> idx)
  **  (IntArray.full arr n l )
|--
  “ ((idx + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (idx + 1 )) ”
.

Definition build_safety_wit_5 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (K: Z) (st: Z) (st_l: (@list Z)) (idx: Z)  (PreH1 : (idx < (n * K ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= K)) (PreH5 : (K <= 30)) (PreH6 : ((n * K ) <= 1000000)) (PreH7 : (0 <= idx)) (PreH8 : (idx <= (n * K ))),
  (IntArray.full st (n * K ) ((@replace_Znth Z) (idx) (0) (st_l)) )
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "K" ) )) # Int  |-> K)
  **  ((( &( "st" ) )) # Ptr  |-> st)
  **  ((( &( "idx" ) )) # Int  |-> idx)
  **  (IntArray.full arr n l )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition build_safety_wit_6 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (K: Z) (st: Z) (st_l: (@list Z)) (idx: Z)  (PreH1 : (idx >= (n * K ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= K)) (PreH5 : (K <= 30)) (PreH6 : ((n * K ) <= 1000000)) (PreH7 : (0 <= idx)) (PreH8 : (idx <= (n * K ))),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "K" ) )) # Int  |-> K)
  **  ((( &( "st" ) )) # Ptr  |-> st)
  **  (IntArray.full arr n l )
  **  (IntArray.full st (n * K ) st_l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition build_safety_wit_7 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (K: Z) (st: Z) (st_l: (@list Z)) (i: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= K)) (PreH4 : (K <= 30)) (PreH5 : ((n * K ) <= 1000000)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= (i * K ))) (PreH9 : ((i * K ) < (n * K ))) (PreH10 : (STBasePrefix l st_l K n i )),
  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "K" ) )) # Int  |-> K)
  **  ((( &( "st" ) )) # Ptr  |-> st)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full arr n l )
  **  (IntArray.full st (n * K ) st_l )
|--
  “ ((i * K ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i * K )) ”
.

Definition build_safety_wit_8 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (K: Z) (st: Z) (st_l: (@list Z)) (i: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= K)) (PreH4 : (K <= 30)) (PreH5 : ((n * K ) <= 1000000)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= (i * K ))) (PreH9 : ((i * K ) < (n * K ))) (PreH10 : (STBasePrefix l st_l K n i )),
  (IntArray.full st (n * K ) ((@replace_Znth Z) ((i * K )) ((Znth i l 0)) (st_l)) )
  **  (IntArray.full arr n l )
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "K" ) )) # Int  |-> K)
  **  ((( &( "st" ) )) # Ptr  |-> st)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition build_safety_wit_9 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (K: Z) (st: Z) (st_l: (@list Z)) (i: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= K)) (PreH4 : (K <= 30)) (PreH5 : ((n * K ) <= 1000000)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= (i * K ))) (PreH9 : ((i * K ) < (n * K ))) (PreH10 : (STBasePrefix l st_l K n i )),
  (IntArray.full st (n * K ) ((@replace_Znth Z) ((i * K )) ((Znth i l 0)) (st_l)) )
  **  (IntArray.full arr n l )
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "K" ) )) # Int  |-> K)
  **  ((( &( "st" ) )) # Ptr  |-> st)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition build_safety_wit_10 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (K: Z) (st: Z) (st_l: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= K)) (PreH5 : (K <= 30)) (PreH6 : ((n * K ) <= 1000000)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (STBasePrefix l st_l K n i )),
  ((( &( "half" ) )) # Int  |->_)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "K" ) )) # Int  |-> K)
  **  ((( &( "st" ) )) # Ptr  |-> st)
  **  (IntArray.full arr n l )
  **  (IntArray.full st (n * K ) st_l )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition build_safety_wit_11 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (K: Z) (st: Z) (st_l: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= K)) (PreH5 : (K <= 30)) (PreH6 : ((n * K ) <= 1000000)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (STBasePrefix l st_l K n i )),
  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "half" ) )) # Int  |-> 1)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "K" ) )) # Int  |-> K)
  **  ((( &( "st" ) )) # Ptr  |-> st)
  **  (IntArray.full arr n l )
  **  (IntArray.full st (n * K ) st_l )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition build_safety_wit_12 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (K: Z) (st: Z) (st_l: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= K)) (PreH5 : (K <= 30)) (PreH6 : ((n * K ) <= 1000000)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (STBasePrefix l st_l K n i )),
  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "len" ) )) # Int  |-> 2)
  **  ((( &( "half" ) )) # Int  |-> 1)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "K" ) )) # Int  |-> K)
  **  ((( &( "st" ) )) # Ptr  |-> st)
  **  (IntArray.full arr n l )
  **  (IntArray.full st (n * K ) st_l )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition build_safety_wit_13 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (K: Z) (st: Z) (st_l: (@list Z)) (j: Z) (half: Z) (len: Z)  (PreH1 : (j < K)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= K)) (PreH5 : (K <= 30)) (PreH6 : ((n * K ) <= 1000000)) (PreH7 : (1 <= j)) (PreH8 : (j <= K)) (PreH9 : (half = (Power2 ((j - 1 ))))) (PreH10 : (len = (Power2 (j)))) (PreH11 : (STBuiltBeforeLevel l st_l K n j )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "K" ) )) # Int  |-> K)
  **  ((( &( "st" ) )) # Ptr  |-> st)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "half" ) )) # Int  |-> half)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  (IntArray.full arr n l )
  **  (IntArray.full st (n * K ) st_l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition build_safety_wit_14 :=
(
forall (l: (@list Z)) (arr: Z) (n: Z) (K: Z) (st: Z) (st_l: (@list Z)) (j: Z) (half: Z) (len: Z) (i: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= K)) (PreH4 : (K <= 30)) (PreH5 : ((n * K ) <= 1000000)) (PreH6 : (1 <= j)) (PreH7 : (j < K)) (PreH8 : (half = (Power2 ((j - 1 ))))) (PreH9 : (len = (Power2 (j)))) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (STBuiltBeforeLevel l st_l K n j )) (PreH13 : (STLevelPrefix l st_l K n j i )),
  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "K" ) )) # Int  |-> K)
  **  ((( &( "st" ) )) # Ptr  |-> st)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "half" ) )) # Int  |-> half)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full arr n l )
  **  (IntArray.full st (n * K ) st_l )
|--
  “ ((i + len ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + len )) ”
) \/
(
forall (l: (@list Z)) (arr: Z) (n: Z) (K: Z) (st: Z) (st_l: (@list Z)) (j: Z) (half: Z) (len: Z) (i: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= K)) (PreH4 : (K <= 30)) (PreH5 : ((n * K ) <= 1000000)) (PreH6 : (1 <= j)) (PreH7 : (j < K)) (PreH8 : (half = (Power2 ((j - 1 ))))) (PreH9 : (len = (Power2 (j)))) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (STBuiltBeforeLevel l st_l K n j )) (PreH13 : (STLevelPrefix l st_l K n j i )),
  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "K" ) )) # Int  |-> K)
  **  ((( &( "st" ) )) # Ptr  |-> st)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "half" ) )) # Int  |-> half)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full arr n l )
  **  (IntArray.full st (n * K ) st_l )
|--
  “ ((i + len ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + len )) ”
).

Definition build_safety_wit_14_split_goal_1 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (K: Z) (st: Z) (st_l: (@list Z)) (j: Z) (half: Z) (len: Z) (i: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= K)) (PreH4 : (K <= 30)) (PreH5 : ((n * K ) <= 1000000)) (PreH6 : (1 <= j)) (PreH7 : (j < K)) (PreH8 : (half = (Power2 ((j - 1 ))))) (PreH9 : (len = (Power2 (j)))) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (STBuiltBeforeLevel l st_l K n j )) (PreH13 : (STLevelPrefix l st_l K n j i )),
  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "K" ) )) # Int  |-> K)
  **  ((( &( "st" ) )) # Ptr  |-> st)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "half" ) )) # Int  |-> half)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full arr n l )
  **  (IntArray.full st (n * K ) st_l )
|--
  “ ((i + len ) <= INT_MAX) ”
.

Definition build_safety_wit_14_split_goal_2 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (K: Z) (st: Z) (st_l: (@list Z)) (j: Z) (half: Z) (len: Z) (i: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= K)) (PreH4 : (K <= 30)) (PreH5 : ((n * K ) <= 1000000)) (PreH6 : (1 <= j)) (PreH7 : (j < K)) (PreH8 : (half = (Power2 ((j - 1 ))))) (PreH9 : (len = (Power2 (j)))) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (STBuiltBeforeLevel l st_l K n j )) (PreH13 : (STLevelPrefix l st_l K n j i )),
  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "K" ) )) # Int  |-> K)
  **  ((( &( "st" ) )) # Ptr  |-> st)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "half" ) )) # Int  |-> half)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full arr n l )
  **  (IntArray.full st (n * K ) st_l )
|--
  “ ((INT_MIN) <= (i + len )) ”
.

Definition build_safety_wit_15 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (K: Z) (st: Z) (st_l: (@list Z)) (j: Z) (half: Z) (len: Z) (i: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= K)) (PreH4 : (K <= 30)) (PreH5 : ((n * K ) <= 1000000)) (PreH6 : (1 <= j)) (PreH7 : (j < K)) (PreH8 : (half = (Power2 ((j - 1 ))))) (PreH9 : (len = (Power2 (j)))) (PreH10 : (0 <= i)) (PreH11 : ((i + len ) <= n)) (PreH12 : (0 <= (((i * K ) + j ) - 1 ))) (PreH13 : ((((i * K ) + j ) - 1 ) < (n * K ))) (PreH14 : (0 <= ((((i + half ) * K ) + j ) - 1 ))) (PreH15 : (((((i + half ) * K ) + j ) - 1 ) < (n * K ))) (PreH16 : (0 <= ((i * K ) + j ))) (PreH17 : (((i * K ) + j ) < (n * K ))) (PreH18 : (STBuiltBeforeLevel l st_l K n j )) (PreH19 : (STLevelPrefix l st_l K n j i )),
  ((( &( "a" ) )) # Int  |->_)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "K" ) )) # Int  |-> K)
  **  ((( &( "st" ) )) # Ptr  |-> st)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "half" ) )) # Int  |-> half)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full arr n l )
  **  (IntArray.full st (n * K ) st_l )
|--
  “ ((((i * K ) + j ) - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((i * K ) + j ) - 1 )) ”
.

Definition build_safety_wit_16 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (K: Z) (st: Z) (st_l: (@list Z)) (j: Z) (half: Z) (len: Z) (i: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= K)) (PreH4 : (K <= 30)) (PreH5 : ((n * K ) <= 1000000)) (PreH6 : (1 <= j)) (PreH7 : (j < K)) (PreH8 : (half = (Power2 ((j - 1 ))))) (PreH9 : (len = (Power2 (j)))) (PreH10 : (0 <= i)) (PreH11 : ((i + len ) <= n)) (PreH12 : (0 <= (((i * K ) + j ) - 1 ))) (PreH13 : ((((i * K ) + j ) - 1 ) < (n * K ))) (PreH14 : (0 <= ((((i + half ) * K ) + j ) - 1 ))) (PreH15 : (((((i + half ) * K ) + j ) - 1 ) < (n * K ))) (PreH16 : (0 <= ((i * K ) + j ))) (PreH17 : (((i * K ) + j ) < (n * K ))) (PreH18 : (STBuiltBeforeLevel l st_l K n j )) (PreH19 : (STLevelPrefix l st_l K n j i )),
  ((( &( "a" ) )) # Int  |->_)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "K" ) )) # Int  |-> K)
  **  ((( &( "st" ) )) # Ptr  |-> st)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "half" ) )) # Int  |-> half)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full arr n l )
  **  (IntArray.full st (n * K ) st_l )
|--
  “ (((i * K ) + j ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((i * K ) + j )) ”
.

Definition build_safety_wit_17 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (K: Z) (st: Z) (st_l: (@list Z)) (j: Z) (half: Z) (len: Z) (i: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= K)) (PreH4 : (K <= 30)) (PreH5 : ((n * K ) <= 1000000)) (PreH6 : (1 <= j)) (PreH7 : (j < K)) (PreH8 : (half = (Power2 ((j - 1 ))))) (PreH9 : (len = (Power2 (j)))) (PreH10 : (0 <= i)) (PreH11 : ((i + len ) <= n)) (PreH12 : (0 <= (((i * K ) + j ) - 1 ))) (PreH13 : ((((i * K ) + j ) - 1 ) < (n * K ))) (PreH14 : (0 <= ((((i + half ) * K ) + j ) - 1 ))) (PreH15 : (((((i + half ) * K ) + j ) - 1 ) < (n * K ))) (PreH16 : (0 <= ((i * K ) + j ))) (PreH17 : (((i * K ) + j ) < (n * K ))) (PreH18 : (STBuiltBeforeLevel l st_l K n j )) (PreH19 : (STLevelPrefix l st_l K n j i )),
  ((( &( "a" ) )) # Int  |->_)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "K" ) )) # Int  |-> K)
  **  ((( &( "st" ) )) # Ptr  |-> st)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "half" ) )) # Int  |-> half)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full arr n l )
  **  (IntArray.full st (n * K ) st_l )
|--
  “ ((i * K ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i * K )) ”
.

Definition build_safety_wit_18 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (K: Z) (st: Z) (st_l: (@list Z)) (j: Z) (half: Z) (len: Z) (i: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= K)) (PreH4 : (K <= 30)) (PreH5 : ((n * K ) <= 1000000)) (PreH6 : (1 <= j)) (PreH7 : (j < K)) (PreH8 : (half = (Power2 ((j - 1 ))))) (PreH9 : (len = (Power2 (j)))) (PreH10 : (0 <= i)) (PreH11 : ((i + len ) <= n)) (PreH12 : (0 <= (((i * K ) + j ) - 1 ))) (PreH13 : ((((i * K ) + j ) - 1 ) < (n * K ))) (PreH14 : (0 <= ((((i + half ) * K ) + j ) - 1 ))) (PreH15 : (((((i + half ) * K ) + j ) - 1 ) < (n * K ))) (PreH16 : (0 <= ((i * K ) + j ))) (PreH17 : (((i * K ) + j ) < (n * K ))) (PreH18 : (STBuiltBeforeLevel l st_l K n j )) (PreH19 : (STLevelPrefix l st_l K n j i )),
  ((( &( "a" ) )) # Int  |->_)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "K" ) )) # Int  |-> K)
  **  ((( &( "st" ) )) # Ptr  |-> st)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "half" ) )) # Int  |-> half)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full arr n l )
  **  (IntArray.full st (n * K ) st_l )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition build_safety_wit_19 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (K: Z) (st: Z) (st_l: (@list Z)) (j: Z) (half: Z) (len: Z) (i: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= K)) (PreH4 : (K <= 30)) (PreH5 : ((n * K ) <= 1000000)) (PreH6 : (1 <= j)) (PreH7 : (j < K)) (PreH8 : (half = (Power2 ((j - 1 ))))) (PreH9 : (len = (Power2 (j)))) (PreH10 : (0 <= i)) (PreH11 : ((i + len ) <= n)) (PreH12 : (0 <= (((i * K ) + j ) - 1 ))) (PreH13 : ((((i * K ) + j ) - 1 ) < (n * K ))) (PreH14 : (0 <= ((((i + half ) * K ) + j ) - 1 ))) (PreH15 : (((((i + half ) * K ) + j ) - 1 ) < (n * K ))) (PreH16 : (0 <= ((i * K ) + j ))) (PreH17 : (((i * K ) + j ) < (n * K ))) (PreH18 : (STBuiltBeforeLevel l st_l K n j )) (PreH19 : (STLevelPrefix l st_l K n j i )),
  ((( &( "b" ) )) # Int  |->_)
  **  (IntArray.full st (n * K ) st_l )
  **  ((( &( "a" ) )) # Int  |-> (Znth (((i * K ) + j ) - 1 ) st_l 0))
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "K" ) )) # Int  |-> K)
  **  ((( &( "st" ) )) # Ptr  |-> st)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "half" ) )) # Int  |-> half)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full arr n l )
|--
  “ (((((i + half ) * K ) + j ) - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((((i + half ) * K ) + j ) - 1 )) ”
.

Definition build_safety_wit_20 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (K: Z) (st: Z) (st_l: (@list Z)) (j: Z) (half: Z) (len: Z) (i: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= K)) (PreH4 : (K <= 30)) (PreH5 : ((n * K ) <= 1000000)) (PreH6 : (1 <= j)) (PreH7 : (j < K)) (PreH8 : (half = (Power2 ((j - 1 ))))) (PreH9 : (len = (Power2 (j)))) (PreH10 : (0 <= i)) (PreH11 : ((i + len ) <= n)) (PreH12 : (0 <= (((i * K ) + j ) - 1 ))) (PreH13 : ((((i * K ) + j ) - 1 ) < (n * K ))) (PreH14 : (0 <= ((((i + half ) * K ) + j ) - 1 ))) (PreH15 : (((((i + half ) * K ) + j ) - 1 ) < (n * K ))) (PreH16 : (0 <= ((i * K ) + j ))) (PreH17 : (((i * K ) + j ) < (n * K ))) (PreH18 : (STBuiltBeforeLevel l st_l K n j )) (PreH19 : (STLevelPrefix l st_l K n j i )),
  ((( &( "b" ) )) # Int  |->_)
  **  (IntArray.full st (n * K ) st_l )
  **  ((( &( "a" ) )) # Int  |-> (Znth (((i * K ) + j ) - 1 ) st_l 0))
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "K" ) )) # Int  |-> K)
  **  ((( &( "st" ) )) # Ptr  |-> st)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "half" ) )) # Int  |-> half)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full arr n l )
|--
  “ ((((i + half ) * K ) + j ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((i + half ) * K ) + j )) ”
.

Definition build_safety_wit_21 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (K: Z) (st: Z) (st_l: (@list Z)) (j: Z) (half: Z) (len: Z) (i: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= K)) (PreH4 : (K <= 30)) (PreH5 : ((n * K ) <= 1000000)) (PreH6 : (1 <= j)) (PreH7 : (j < K)) (PreH8 : (half = (Power2 ((j - 1 ))))) (PreH9 : (len = (Power2 (j)))) (PreH10 : (0 <= i)) (PreH11 : ((i + len ) <= n)) (PreH12 : (0 <= (((i * K ) + j ) - 1 ))) (PreH13 : ((((i * K ) + j ) - 1 ) < (n * K ))) (PreH14 : (0 <= ((((i + half ) * K ) + j ) - 1 ))) (PreH15 : (((((i + half ) * K ) + j ) - 1 ) < (n * K ))) (PreH16 : (0 <= ((i * K ) + j ))) (PreH17 : (((i * K ) + j ) < (n * K ))) (PreH18 : (STBuiltBeforeLevel l st_l K n j )) (PreH19 : (STLevelPrefix l st_l K n j i )),
  ((( &( "b" ) )) # Int  |->_)
  **  (IntArray.full st (n * K ) st_l )
  **  ((( &( "a" ) )) # Int  |-> (Znth (((i * K ) + j ) - 1 ) st_l 0))
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "K" ) )) # Int  |-> K)
  **  ((( &( "st" ) )) # Ptr  |-> st)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "half" ) )) # Int  |-> half)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full arr n l )
|--
  “ (((i + half ) * K ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((i + half ) * K )) ”
.

Definition build_safety_wit_22 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (K: Z) (st: Z) (st_l: (@list Z)) (j: Z) (half: Z) (len: Z) (i: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= K)) (PreH4 : (K <= 30)) (PreH5 : ((n * K ) <= 1000000)) (PreH6 : (1 <= j)) (PreH7 : (j < K)) (PreH8 : (half = (Power2 ((j - 1 ))))) (PreH9 : (len = (Power2 (j)))) (PreH10 : (0 <= i)) (PreH11 : ((i + len ) <= n)) (PreH12 : (0 <= (((i * K ) + j ) - 1 ))) (PreH13 : ((((i * K ) + j ) - 1 ) < (n * K ))) (PreH14 : (0 <= ((((i + half ) * K ) + j ) - 1 ))) (PreH15 : (((((i + half ) * K ) + j ) - 1 ) < (n * K ))) (PreH16 : (0 <= ((i * K ) + j ))) (PreH17 : (((i * K ) + j ) < (n * K ))) (PreH18 : (STBuiltBeforeLevel l st_l K n j )) (PreH19 : (STLevelPrefix l st_l K n j i )),
  ((( &( "b" ) )) # Int  |->_)
  **  (IntArray.full st (n * K ) st_l )
  **  ((( &( "a" ) )) # Int  |-> (Znth (((i * K ) + j ) - 1 ) st_l 0))
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "K" ) )) # Int  |-> K)
  **  ((( &( "st" ) )) # Ptr  |-> st)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "half" ) )) # Int  |-> half)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full arr n l )
|--
  “ ((i + half ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + half )) ”
.

Definition build_safety_wit_23 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (K: Z) (st: Z) (st_l: (@list Z)) (j: Z) (half: Z) (len: Z) (i: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= K)) (PreH4 : (K <= 30)) (PreH5 : ((n * K ) <= 1000000)) (PreH6 : (1 <= j)) (PreH7 : (j < K)) (PreH8 : (half = (Power2 ((j - 1 ))))) (PreH9 : (len = (Power2 (j)))) (PreH10 : (0 <= i)) (PreH11 : ((i + len ) <= n)) (PreH12 : (0 <= (((i * K ) + j ) - 1 ))) (PreH13 : ((((i * K ) + j ) - 1 ) < (n * K ))) (PreH14 : (0 <= ((((i + half ) * K ) + j ) - 1 ))) (PreH15 : (((((i + half ) * K ) + j ) - 1 ) < (n * K ))) (PreH16 : (0 <= ((i * K ) + j ))) (PreH17 : (((i * K ) + j ) < (n * K ))) (PreH18 : (STBuiltBeforeLevel l st_l K n j )) (PreH19 : (STLevelPrefix l st_l K n j i )),
  ((( &( "b" ) )) # Int  |->_)
  **  (IntArray.full st (n * K ) st_l )
  **  ((( &( "a" ) )) # Int  |-> (Znth (((i * K ) + j ) - 1 ) st_l 0))
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "K" ) )) # Int  |-> K)
  **  ((( &( "st" ) )) # Ptr  |-> st)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "half" ) )) # Int  |-> half)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full arr n l )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition build_safety_wit_24 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (K: Z) (st: Z) (st_l: (@list Z)) (j: Z) (half: Z) (len: Z) (i: Z)  (PreH1 : ((Znth (((i * K ) + j ) - 1 ) st_l 0) >= (Znth ((((i + half ) * K ) + j ) - 1 ) st_l 0))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= K)) (PreH5 : (K <= 30)) (PreH6 : ((n * K ) <= 1000000)) (PreH7 : (1 <= j)) (PreH8 : (j < K)) (PreH9 : (half = (Power2 ((j - 1 ))))) (PreH10 : (len = (Power2 (j)))) (PreH11 : (0 <= i)) (PreH12 : ((i + len ) <= n)) (PreH13 : (0 <= (((i * K ) + j ) - 1 ))) (PreH14 : ((((i * K ) + j ) - 1 ) < (n * K ))) (PreH15 : (0 <= ((((i + half ) * K ) + j ) - 1 ))) (PreH16 : (((((i + half ) * K ) + j ) - 1 ) < (n * K ))) (PreH17 : (0 <= ((i * K ) + j ))) (PreH18 : (((i * K ) + j ) < (n * K ))) (PreH19 : (STBuiltBeforeLevel l st_l K n j )) (PreH20 : (STLevelPrefix l st_l K n j i )),
  (IntArray.full st (n * K ) st_l )
  **  ((( &( "b" ) )) # Int  |-> (Znth ((((i + half ) * K ) + j ) - 1 ) st_l 0))
  **  ((( &( "a" ) )) # Int  |-> (Znth (((i * K ) + j ) - 1 ) st_l 0))
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "K" ) )) # Int  |-> K)
  **  ((( &( "st" ) )) # Ptr  |-> st)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "half" ) )) # Int  |-> half)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full arr n l )
|--
  “ (((i * K ) + j ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((i * K ) + j )) ”
.

Definition build_safety_wit_25 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (K: Z) (st: Z) (st_l: (@list Z)) (j: Z) (half: Z) (len: Z) (i: Z)  (PreH1 : ((Znth (((i * K ) + j ) - 1 ) st_l 0) >= (Znth ((((i + half ) * K ) + j ) - 1 ) st_l 0))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= K)) (PreH5 : (K <= 30)) (PreH6 : ((n * K ) <= 1000000)) (PreH7 : (1 <= j)) (PreH8 : (j < K)) (PreH9 : (half = (Power2 ((j - 1 ))))) (PreH10 : (len = (Power2 (j)))) (PreH11 : (0 <= i)) (PreH12 : ((i + len ) <= n)) (PreH13 : (0 <= (((i * K ) + j ) - 1 ))) (PreH14 : ((((i * K ) + j ) - 1 ) < (n * K ))) (PreH15 : (0 <= ((((i + half ) * K ) + j ) - 1 ))) (PreH16 : (((((i + half ) * K ) + j ) - 1 ) < (n * K ))) (PreH17 : (0 <= ((i * K ) + j ))) (PreH18 : (((i * K ) + j ) < (n * K ))) (PreH19 : (STBuiltBeforeLevel l st_l K n j )) (PreH20 : (STLevelPrefix l st_l K n j i )),
  (IntArray.full st (n * K ) st_l )
  **  ((( &( "b" ) )) # Int  |-> (Znth ((((i + half ) * K ) + j ) - 1 ) st_l 0))
  **  ((( &( "a" ) )) # Int  |-> (Znth (((i * K ) + j ) - 1 ) st_l 0))
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "K" ) )) # Int  |-> K)
  **  ((( &( "st" ) )) # Ptr  |-> st)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "half" ) )) # Int  |-> half)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full arr n l )
|--
  “ ((i * K ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i * K )) ”
.

Definition build_safety_wit_26 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (K: Z) (st: Z) (st_l: (@list Z)) (j: Z) (half: Z) (len: Z) (i: Z)  (PreH1 : ((Znth (((i * K ) + j ) - 1 ) st_l 0) < (Znth ((((i + half ) * K ) + j ) - 1 ) st_l 0))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= K)) (PreH5 : (K <= 30)) (PreH6 : ((n * K ) <= 1000000)) (PreH7 : (1 <= j)) (PreH8 : (j < K)) (PreH9 : (half = (Power2 ((j - 1 ))))) (PreH10 : (len = (Power2 (j)))) (PreH11 : (0 <= i)) (PreH12 : ((i + len ) <= n)) (PreH13 : (0 <= (((i * K ) + j ) - 1 ))) (PreH14 : ((((i * K ) + j ) - 1 ) < (n * K ))) (PreH15 : (0 <= ((((i + half ) * K ) + j ) - 1 ))) (PreH16 : (((((i + half ) * K ) + j ) - 1 ) < (n * K ))) (PreH17 : (0 <= ((i * K ) + j ))) (PreH18 : (((i * K ) + j ) < (n * K ))) (PreH19 : (STBuiltBeforeLevel l st_l K n j )) (PreH20 : (STLevelPrefix l st_l K n j i )),
  (IntArray.full st (n * K ) st_l )
  **  ((( &( "b" ) )) # Int  |-> (Znth ((((i + half ) * K ) + j ) - 1 ) st_l 0))
  **  ((( &( "a" ) )) # Int  |-> (Znth (((i * K ) + j ) - 1 ) st_l 0))
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "K" ) )) # Int  |-> K)
  **  ((( &( "st" ) )) # Ptr  |-> st)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "half" ) )) # Int  |-> half)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full arr n l )
|--
  “ (((i * K ) + j ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((i * K ) + j )) ”
.

Definition build_safety_wit_27 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (K: Z) (st: Z) (st_l: (@list Z)) (j: Z) (half: Z) (len: Z) (i: Z)  (PreH1 : ((Znth (((i * K ) + j ) - 1 ) st_l 0) < (Znth ((((i + half ) * K ) + j ) - 1 ) st_l 0))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= K)) (PreH5 : (K <= 30)) (PreH6 : ((n * K ) <= 1000000)) (PreH7 : (1 <= j)) (PreH8 : (j < K)) (PreH9 : (half = (Power2 ((j - 1 ))))) (PreH10 : (len = (Power2 (j)))) (PreH11 : (0 <= i)) (PreH12 : ((i + len ) <= n)) (PreH13 : (0 <= (((i * K ) + j ) - 1 ))) (PreH14 : ((((i * K ) + j ) - 1 ) < (n * K ))) (PreH15 : (0 <= ((((i + half ) * K ) + j ) - 1 ))) (PreH16 : (((((i + half ) * K ) + j ) - 1 ) < (n * K ))) (PreH17 : (0 <= ((i * K ) + j ))) (PreH18 : (((i * K ) + j ) < (n * K ))) (PreH19 : (STBuiltBeforeLevel l st_l K n j )) (PreH20 : (STLevelPrefix l st_l K n j i )),
  (IntArray.full st (n * K ) st_l )
  **  ((( &( "b" ) )) # Int  |-> (Znth ((((i + half ) * K ) + j ) - 1 ) st_l 0))
  **  ((( &( "a" ) )) # Int  |-> (Znth (((i * K ) + j ) - 1 ) st_l 0))
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "K" ) )) # Int  |-> K)
  **  ((( &( "st" ) )) # Ptr  |-> st)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "half" ) )) # Int  |-> half)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full arr n l )
|--
  “ ((i * K ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i * K )) ”
.

Definition build_safety_wit_28 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (K: Z) (st: Z) (st_l: (@list Z)) (j: Z) (half: Z) (len: Z) (i: Z)  (PreH1 : ((Znth (((i * K ) + j ) - 1 ) st_l 0) >= (Znth ((((i + half ) * K ) + j ) - 1 ) st_l 0))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= K)) (PreH5 : (K <= 30)) (PreH6 : ((n * K ) <= 1000000)) (PreH7 : (1 <= j)) (PreH8 : (j < K)) (PreH9 : (half = (Power2 ((j - 1 ))))) (PreH10 : (len = (Power2 (j)))) (PreH11 : (0 <= i)) (PreH12 : ((i + len ) <= n)) (PreH13 : (0 <= (((i * K ) + j ) - 1 ))) (PreH14 : ((((i * K ) + j ) - 1 ) < (n * K ))) (PreH15 : (0 <= ((((i + half ) * K ) + j ) - 1 ))) (PreH16 : (((((i + half ) * K ) + j ) - 1 ) < (n * K ))) (PreH17 : (0 <= ((i * K ) + j ))) (PreH18 : (((i * K ) + j ) < (n * K ))) (PreH19 : (STBuiltBeforeLevel l st_l K n j )) (PreH20 : (STLevelPrefix l st_l K n j i )),
  (IntArray.full st (n * K ) ((@replace_Znth Z) (((i * K ) + j )) ((Znth (((i * K ) + j ) - 1 ) st_l 0)) (st_l)) )
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "K" ) )) # Int  |-> K)
  **  ((( &( "st" ) )) # Ptr  |-> st)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "half" ) )) # Int  |-> half)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full arr n l )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition build_safety_wit_29 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (K: Z) (st: Z) (st_l: (@list Z)) (j: Z) (half: Z) (len: Z) (i: Z)  (PreH1 : ((Znth (((i * K ) + j ) - 1 ) st_l 0) >= (Znth ((((i + half ) * K ) + j ) - 1 ) st_l 0))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= K)) (PreH5 : (K <= 30)) (PreH6 : ((n * K ) <= 1000000)) (PreH7 : (1 <= j)) (PreH8 : (j < K)) (PreH9 : (half = (Power2 ((j - 1 ))))) (PreH10 : (len = (Power2 (j)))) (PreH11 : (0 <= i)) (PreH12 : ((i + len ) <= n)) (PreH13 : (0 <= (((i * K ) + j ) - 1 ))) (PreH14 : ((((i * K ) + j ) - 1 ) < (n * K ))) (PreH15 : (0 <= ((((i + half ) * K ) + j ) - 1 ))) (PreH16 : (((((i + half ) * K ) + j ) - 1 ) < (n * K ))) (PreH17 : (0 <= ((i * K ) + j ))) (PreH18 : (((i * K ) + j ) < (n * K ))) (PreH19 : (STBuiltBeforeLevel l st_l K n j )) (PreH20 : (STLevelPrefix l st_l K n j i )),
  (IntArray.full st (n * K ) ((@replace_Znth Z) (((i * K ) + j )) ((Znth (((i * K ) + j ) - 1 ) st_l 0)) (st_l)) )
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "K" ) )) # Int  |-> K)
  **  ((( &( "st" ) )) # Ptr  |-> st)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "half" ) )) # Int  |-> half)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full arr n l )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition build_safety_wit_30 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (K: Z) (st: Z) (st_l: (@list Z)) (j: Z) (half: Z) (len: Z) (i: Z)  (PreH1 : ((Znth (((i * K ) + j ) - 1 ) st_l 0) < (Znth ((((i + half ) * K ) + j ) - 1 ) st_l 0))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= K)) (PreH5 : (K <= 30)) (PreH6 : ((n * K ) <= 1000000)) (PreH7 : (1 <= j)) (PreH8 : (j < K)) (PreH9 : (half = (Power2 ((j - 1 ))))) (PreH10 : (len = (Power2 (j)))) (PreH11 : (0 <= i)) (PreH12 : ((i + len ) <= n)) (PreH13 : (0 <= (((i * K ) + j ) - 1 ))) (PreH14 : ((((i * K ) + j ) - 1 ) < (n * K ))) (PreH15 : (0 <= ((((i + half ) * K ) + j ) - 1 ))) (PreH16 : (((((i + half ) * K ) + j ) - 1 ) < (n * K ))) (PreH17 : (0 <= ((i * K ) + j ))) (PreH18 : (((i * K ) + j ) < (n * K ))) (PreH19 : (STBuiltBeforeLevel l st_l K n j )) (PreH20 : (STLevelPrefix l st_l K n j i )),
  (IntArray.full st (n * K ) ((@replace_Znth Z) (((i * K ) + j )) ((Znth ((((i + half ) * K ) + j ) - 1 ) st_l 0)) (st_l)) )
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "K" ) )) # Int  |-> K)
  **  ((( &( "st" ) )) # Ptr  |-> st)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "half" ) )) # Int  |-> half)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full arr n l )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition build_safety_wit_31 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (K: Z) (st: Z) (st_l: (@list Z)) (j: Z) (half: Z) (len: Z) (i: Z)  (PreH1 : ((Znth (((i * K ) + j ) - 1 ) st_l 0) < (Znth ((((i + half ) * K ) + j ) - 1 ) st_l 0))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= K)) (PreH5 : (K <= 30)) (PreH6 : ((n * K ) <= 1000000)) (PreH7 : (1 <= j)) (PreH8 : (j < K)) (PreH9 : (half = (Power2 ((j - 1 ))))) (PreH10 : (len = (Power2 (j)))) (PreH11 : (0 <= i)) (PreH12 : ((i + len ) <= n)) (PreH13 : (0 <= (((i * K ) + j ) - 1 ))) (PreH14 : ((((i * K ) + j ) - 1 ) < (n * K ))) (PreH15 : (0 <= ((((i + half ) * K ) + j ) - 1 ))) (PreH16 : (((((i + half ) * K ) + j ) - 1 ) < (n * K ))) (PreH17 : (0 <= ((i * K ) + j ))) (PreH18 : (((i * K ) + j ) < (n * K ))) (PreH19 : (STBuiltBeforeLevel l st_l K n j )) (PreH20 : (STLevelPrefix l st_l K n j i )),
  (IntArray.full st (n * K ) ((@replace_Znth Z) (((i * K ) + j )) ((Znth ((((i + half ) * K ) + j ) - 1 ) st_l 0)) (st_l)) )
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "K" ) )) # Int  |-> K)
  **  ((( &( "st" ) )) # Ptr  |-> st)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "half" ) )) # Int  |-> half)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full arr n l )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition build_safety_wit_32 :=
(
forall (l: (@list Z)) (arr: Z) (n: Z) (K: Z) (st: Z) (st_l: (@list Z)) (j: Z) (half: Z) (len: Z) (i: Z)  (PreH1 : ((i + len ) > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= K)) (PreH5 : (K <= 30)) (PreH6 : ((n * K ) <= 1000000)) (PreH7 : (1 <= j)) (PreH8 : (j < K)) (PreH9 : (half = (Power2 ((j - 1 ))))) (PreH10 : (len = (Power2 (j)))) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (STBuiltBeforeLevel l st_l K n j )) (PreH14 : (STLevelPrefix l st_l K n j i )),
  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "K" ) )) # Int  |-> K)
  **  ((( &( "st" ) )) # Ptr  |-> st)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "half" ) )) # Int  |-> len)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  (IntArray.full arr n l )
  **  (IntArray.full st (n * K ) st_l )
|--
  “ ((len * 2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (len * 2 )) ”
) \/
(
forall (l: (@list Z)) (arr: Z) (n: Z) (K: Z) (st: Z) (st_l: (@list Z)) (j: Z) (half: Z) (len: Z) (i: Z)  (PreH1 : ((i + len ) > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= K)) (PreH5 : (K <= 30)) (PreH6 : ((n * K ) <= 1000000)) (PreH7 : (1 <= j)) (PreH8 : (j < K)) (PreH9 : (half = (Power2 ((j - 1 ))))) (PreH10 : (len = (Power2 (j)))) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (STBuiltBeforeLevel l st_l K n j )) (PreH14 : (STLevelPrefix l st_l K n j i )),
  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "K" ) )) # Int  |-> K)
  **  ((( &( "st" ) )) # Ptr  |-> st)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "half" ) )) # Int  |-> len)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  (IntArray.full arr n l )
  **  (IntArray.full st (n * K ) st_l )
|--
  “ ((len * 2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (len * 2 )) ”
).

Definition build_safety_wit_32_split_goal_1 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (K: Z) (st: Z) (st_l: (@list Z)) (j: Z) (half: Z) (len: Z) (i: Z)  (PreH1 : ((i + len ) > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= K)) (PreH5 : (K <= 30)) (PreH6 : ((n * K ) <= 1000000)) (PreH7 : (1 <= j)) (PreH8 : (j < K)) (PreH9 : (half = (Power2 ((j - 1 ))))) (PreH10 : (len = (Power2 (j)))) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (STBuiltBeforeLevel l st_l K n j )) (PreH14 : (STLevelPrefix l st_l K n j i )),
  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "K" ) )) # Int  |-> K)
  **  ((( &( "st" ) )) # Ptr  |-> st)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "half" ) )) # Int  |-> len)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  (IntArray.full arr n l )
  **  (IntArray.full st (n * K ) st_l )
|--
  “ ((len * 2 ) <= INT_MAX) ”
.

Definition build_safety_wit_32_split_goal_2 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (K: Z) (st: Z) (st_l: (@list Z)) (j: Z) (half: Z) (len: Z) (i: Z)  (PreH1 : ((i + len ) > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= K)) (PreH5 : (K <= 30)) (PreH6 : ((n * K ) <= 1000000)) (PreH7 : (1 <= j)) (PreH8 : (j < K)) (PreH9 : (half = (Power2 ((j - 1 ))))) (PreH10 : (len = (Power2 (j)))) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (STBuiltBeforeLevel l st_l K n j )) (PreH14 : (STLevelPrefix l st_l K n j i )),
  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "K" ) )) # Int  |-> K)
  **  ((( &( "st" ) )) # Ptr  |-> st)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "half" ) )) # Int  |-> len)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  (IntArray.full arr n l )
  **  (IntArray.full st (n * K ) st_l )
|--
  “ ((INT_MIN) <= (len * 2 )) ”
.

Definition build_safety_wit_33 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (K: Z) (st: Z) (st_l: (@list Z)) (j: Z) (half: Z) (len: Z) (i: Z)  (PreH1 : ((i + len ) > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= K)) (PreH5 : (K <= 30)) (PreH6 : ((n * K ) <= 1000000)) (PreH7 : (1 <= j)) (PreH8 : (j < K)) (PreH9 : (half = (Power2 ((j - 1 ))))) (PreH10 : (len = (Power2 (j)))) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (STBuiltBeforeLevel l st_l K n j )) (PreH14 : (STLevelPrefix l st_l K n j i )),
  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "K" ) )) # Int  |-> K)
  **  ((( &( "st" ) )) # Ptr  |-> st)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "half" ) )) # Int  |-> len)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  (IntArray.full arr n l )
  **  (IntArray.full st (n * K ) st_l )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition build_safety_wit_34 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (K: Z) (st: Z) (st_l: (@list Z)) (j: Z) (half: Z) (len: Z) (i: Z)  (PreH1 : ((i + len ) > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= K)) (PreH5 : (K <= 30)) (PreH6 : ((n * K ) <= 1000000)) (PreH7 : (1 <= j)) (PreH8 : (j < K)) (PreH9 : (half = (Power2 ((j - 1 ))))) (PreH10 : (len = (Power2 (j)))) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (STBuiltBeforeLevel l st_l K n j )) (PreH14 : (STLevelPrefix l st_l K n j i )),
  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "K" ) )) # Int  |-> K)
  **  ((( &( "st" ) )) # Ptr  |-> st)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "half" ) )) # Int  |-> len)
  **  ((( &( "len" ) )) # Int  |-> (len * 2 ))
  **  (IntArray.full arr n l )
  **  (IntArray.full st (n * K ) st_l )
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition build_safety_wit_35 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (K: Z) (st: Z) (st_l: (@list Z)) (j: Z) (half: Z) (len: Z) (i: Z)  (PreH1 : ((i + len ) > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= K)) (PreH5 : (K <= 30)) (PreH6 : ((n * K ) <= 1000000)) (PreH7 : (1 <= j)) (PreH8 : (j < K)) (PreH9 : (half = (Power2 ((j - 1 ))))) (PreH10 : (len = (Power2 (j)))) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (STBuiltBeforeLevel l st_l K n j )) (PreH14 : (STLevelPrefix l st_l K n j i )),
  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "K" ) )) # Int  |-> K)
  **  ((( &( "st" ) )) # Ptr  |-> st)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "half" ) )) # Int  |-> len)
  **  ((( &( "len" ) )) # Int  |-> (len * 2 ))
  **  (IntArray.full arr n l )
  **  (IntArray.full st (n * K ) st_l )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition build_entail_wit_1 :=
forall (l: (@list Z)) (st0: (@list Z)) (arr: Z) (n: Z) (K: Z) (st: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= K)) (PreH4 : (K <= 30)) (PreH5 : ((n * K ) <= 1000000)) (PreH6 : (n < (Power2 (K)))) (PreH7 : ((@Forall Z) (Z.le ((INT_MIN))) l )) (PreH8 : ((@Forall Z) (Z.ge (INT_MAX)) l )),
  (IntArray.full arr n l )
  **  (IntArray.full st (n * K ) st0 )
|--
  EX (st_l: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= K) ”
  &&  “ (K <= 30) ”
  &&  “ ((n * K ) <= 1000000) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (n * K )) ”
  &&  (IntArray.full arr n l )
  **  (IntArray.full st (n * K ) st_l )
.

Definition build_entail_wit_2 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (K: Z) (st: Z) (st_l: (@list Z)) (idx: Z)  (PreH1 : (idx < (n * K ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= K)) (PreH5 : (K <= 30)) (PreH6 : ((n * K ) <= 1000000)) (PreH7 : (0 <= idx)) (PreH8 : (idx <= (n * K ))),
  (IntArray.full st (n * K ) ((@replace_Znth Z) (idx) (0) (st_l)) )
  **  (IntArray.full arr n l )
|--
  EX (st_l_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= K) ”
  &&  “ (K <= 30) ”
  &&  “ ((n * K ) <= 1000000) ”
  &&  “ (0 <= (idx + 1 )) ”
  &&  “ ((idx + 1 ) <= (n * K )) ”
  &&  (IntArray.full arr n l )
  **  (IntArray.full st (n * K ) st_l_2 )
.

Definition build_entail_wit_3 :=
(
forall (l: (@list Z)) (arr: Z) (n: Z) (K: Z) (st: Z) (st_l: (@list Z)) (idx: Z)  (PreH1 : (idx >= (n * K ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= K)) (PreH5 : (K <= 30)) (PreH6 : ((n * K ) <= 1000000)) (PreH7 : (0 <= idx)) (PreH8 : (idx <= (n * K ))),
  (IntArray.full arr n l )
  **  (IntArray.full st (n * K ) st_l )
|--
  EX (st_l_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= K) ”
  &&  “ (K <= 30) ”
  &&  “ ((n * K ) <= 1000000) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (STBasePrefix l st_l_2 K n 0 ) ”
  &&  (IntArray.full arr n l )
  **  (IntArray.full st (n * K ) st_l_2 )
) \/
(
forall (l: (@list Z)) (n: Z) (K: Z) (st_l: (@list Z)) (idx: Z)  (PreH1 : (idx >= (n * K ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= K)) (PreH5 : (K <= 30)) (PreH6 : ((n * K ) <= 1000000)) (PreH7 : (0 <= idx)) (PreH8 : (idx <= (n * K ))),
  TT && emp 
|--
  “ (STBasePrefix l st_l K n 0 ) ”
  &&  emp
).

Definition build_entail_wit_3_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (K: Z) (st_l: (@list Z)) (idx: Z)  (PreH1 : (idx >= (n * K ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= K)) (PreH5 : (K <= 30)) (PreH6 : ((n * K ) <= 1000000)) (PreH7 : (0 <= idx)) (PreH8 : (idx <= (n * K ))),
  (STBasePrefix l st_l K n 0 )
.

Definition build_entail_wit_4 :=
(
forall (l: (@list Z)) (arr: Z) (n: Z) (K: Z) (st: Z) (st_l: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= K)) (PreH5 : (K <= 30)) (PreH6 : ((n * K ) <= 1000000)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (STBasePrefix l st_l K n i )),
  (IntArray.full arr n l )
  **  (IntArray.full st (n * K ) st_l )
|--
  EX (st_l_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= K) ”
  &&  “ (K <= 30) ”
  &&  “ ((n * K ) <= 1000000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= (i * K )) ”
  &&  “ ((i * K ) < (n * K )) ”
  &&  “ (STBasePrefix l st_l_2 K n i ) ”
  &&  (IntArray.full arr n l )
  **  (IntArray.full st (n * K ) st_l_2 )
) \/
(
forall (l: (@list Z)) (n: Z) (K: Z) (st_l: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= K)) (PreH5 : (K <= 30)) (PreH6 : ((n * K ) <= 1000000)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (STBasePrefix l st_l K n i )),
  TT && emp 
|--
  “ ((i * K ) < (n * K )) ”
  &&  emp
).

Definition build_entail_wit_4_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (K: Z) (st_l: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= K)) (PreH5 : (K <= 30)) (PreH6 : ((n * K ) <= 1000000)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (STBasePrefix l st_l K n i )),
  ((i * K ) < (n * K ))
.

Definition build_entail_wit_5 :=
(
forall (l: (@list Z)) (arr: Z) (n: Z) (K: Z) (st: Z) (st_l: (@list Z)) (i: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= K)) (PreH4 : (K <= 30)) (PreH5 : ((n * K ) <= 1000000)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= (i * K ))) (PreH9 : ((i * K ) < (n * K ))) (PreH10 : (STBasePrefix l st_l K n i )),
  (IntArray.full st (n * K ) ((@replace_Znth Z) ((i * K )) ((Znth i l 0)) (st_l)) )
  **  (IntArray.full arr n l )
|--
  EX (st_l_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= K) ”
  &&  “ (K <= 30) ”
  &&  “ ((n * K ) <= 1000000) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (STBasePrefix l st_l_2 K n (i + 1 ) ) ”
  &&  (IntArray.full arr n l )
  **  (IntArray.full st (n * K ) st_l_2 )
) \/
(
forall (l: (@list Z)) (n: Z) (K: Z) (st_l: (@list Z)) (i: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= K)) (PreH4 : (K <= 30)) (PreH5 : ((n * K ) <= 1000000)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= (i * K ))) (PreH9 : ((i * K ) < (n * K ))) (PreH10 : (STBasePrefix l st_l K n i )),
  TT && emp 
|--
  “ (STBasePrefix l ((@replace_Znth Z) ((i * K )) ((Znth i l 0)) (st_l)) K n (i + 1 ) ) ”
  &&  emp
).

Definition build_entail_wit_5_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (K: Z) (st_l: (@list Z)) (i: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= K)) (PreH4 : (K <= 30)) (PreH5 : ((n * K ) <= 1000000)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= (i * K ))) (PreH9 : ((i * K ) < (n * K ))) (PreH10 : (STBasePrefix l st_l K n i )),
  (STBasePrefix l ((@replace_Znth Z) ((i * K )) ((Znth i l 0)) (st_l)) K n (i + 1 ) )
.

Definition build_entail_wit_6 :=
(
forall (l: (@list Z)) (arr: Z) (n: Z) (K: Z) (st: Z) (st_l: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= K)) (PreH5 : (K <= 30)) (PreH6 : ((n * K ) <= 1000000)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (STBasePrefix l st_l K n i )),
  (IntArray.full arr n l )
  **  (IntArray.full st (n * K ) st_l )
|--
  EX (st_l_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= K) ”
  &&  “ (K <= 30) ”
  &&  “ ((n * K ) <= 1000000) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= K) ”
  &&  “ (1 = (Power2 ((1 - 1 )))) ”
  &&  “ (2 = (Power2 (1))) ”
  &&  “ (STBuiltBeforeLevel l st_l_2 K n 1 ) ”
  &&  (IntArray.full arr n l )
  **  (IntArray.full st (n * K ) st_l_2 )
) \/
(
forall (l: (@list Z)) (n: Z) (K: Z) (st_l: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= K)) (PreH5 : (K <= 30)) (PreH6 : ((n * K ) <= 1000000)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (STBasePrefix l st_l K n i )),
  TT && emp 
|--
  “ (STBuiltBeforeLevel l st_l K n 1 ) ”
  &&  “ (2 = (Power2 (1))) ”
  &&  “ (1 = (Power2 ((1 - 1 )))) ”
  &&  emp
).

Definition build_entail_wit_6_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (K: Z) (st_l: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= K)) (PreH5 : (K <= 30)) (PreH6 : ((n * K ) <= 1000000)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (STBasePrefix l st_l K n i )),
  (STBuiltBeforeLevel l st_l K n 1 )
.

Definition build_entail_wit_6_split_goal_2 :=
forall (l: (@list Z)) (n: Z) (K: Z) (st_l: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= K)) (PreH5 : (K <= 30)) (PreH6 : ((n * K ) <= 1000000)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (STBasePrefix l st_l K n i )),
  (2 = (Power2 (1)))
.

Definition build_entail_wit_6_split_goal_3 :=
forall (l: (@list Z)) (n: Z) (K: Z) (st_l: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= K)) (PreH5 : (K <= 30)) (PreH6 : ((n * K ) <= 1000000)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (STBasePrefix l st_l K n i )),
  (1 = (Power2 ((1 - 1 ))))
.

Definition build_entail_wit_7 :=
(
forall (l: (@list Z)) (arr: Z) (n: Z) (K: Z) (st: Z) (st_l: (@list Z)) (j: Z) (half: Z) (len: Z)  (PreH1 : (j < K)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= K)) (PreH5 : (K <= 30)) (PreH6 : ((n * K ) <= 1000000)) (PreH7 : (1 <= j)) (PreH8 : (j <= K)) (PreH9 : (half = (Power2 ((j - 1 ))))) (PreH10 : (len = (Power2 (j)))) (PreH11 : (STBuiltBeforeLevel l st_l K n j )),
  (IntArray.full arr n l )
  **  (IntArray.full st (n * K ) st_l )
|--
  EX (st_l_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= K) ”
  &&  “ (K <= 30) ”
  &&  “ ((n * K ) <= 1000000) ”
  &&  “ (1 <= j) ”
  &&  “ (j < K) ”
  &&  “ (half = (Power2 ((j - 1 )))) ”
  &&  “ (len = (Power2 (j))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (STBuiltBeforeLevel l st_l_2 K n j ) ”
  &&  “ (STLevelPrefix l st_l_2 K n j 0 ) ”
  &&  (IntArray.full arr n l )
  **  (IntArray.full st (n * K ) st_l_2 )
) \/
(
forall (l: (@list Z)) (n: Z) (K: Z) (st_l: (@list Z)) (j: Z) (half: Z) (len: Z)  (PreH1 : (j < K)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= K)) (PreH5 : (K <= 30)) (PreH6 : ((n * K ) <= 1000000)) (PreH7 : (1 <= j)) (PreH8 : (j <= K)) (PreH9 : (half = (Power2 ((j - 1 ))))) (PreH10 : (len = (Power2 (j)))) (PreH11 : (STBuiltBeforeLevel l st_l K n j )),
  TT && emp 
|--
  “ (STLevelPrefix l st_l K n j 0 ) ”
  &&  emp
).

Definition build_entail_wit_7_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (K: Z) (st_l: (@list Z)) (j: Z) (half: Z) (len: Z)  (PreH1 : (j < K)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= K)) (PreH5 : (K <= 30)) (PreH6 : ((n * K ) <= 1000000)) (PreH7 : (1 <= j)) (PreH8 : (j <= K)) (PreH9 : (half = (Power2 ((j - 1 ))))) (PreH10 : (len = (Power2 (j)))) (PreH11 : (STBuiltBeforeLevel l st_l K n j )),
  (STLevelPrefix l st_l K n j 0 )
.

Definition build_entail_wit_8 :=
(
forall (l: (@list Z)) (arr: Z) (n: Z) (K: Z) (st: Z) (st_l: (@list Z)) (j: Z) (half: Z) (len: Z) (i: Z)  (PreH1 : ((i + len ) <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= K)) (PreH5 : (K <= 30)) (PreH6 : ((n * K ) <= 1000000)) (PreH7 : (1 <= j)) (PreH8 : (j < K)) (PreH9 : (half = (Power2 ((j - 1 ))))) (PreH10 : (len = (Power2 (j)))) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (STBuiltBeforeLevel l st_l K n j )) (PreH14 : (STLevelPrefix l st_l K n j i )),
  (IntArray.full arr n l )
  **  (IntArray.full st (n * K ) st_l )
|--
  EX (st_l_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= K) ”
  &&  “ (K <= 30) ”
  &&  “ ((n * K ) <= 1000000) ”
  &&  “ (1 <= j) ”
  &&  “ (j < K) ”
  &&  “ (half = (Power2 ((j - 1 )))) ”
  &&  “ (len = (Power2 (j))) ”
  &&  “ (0 <= i) ”
  &&  “ ((i + len ) <= n) ”
  &&  “ (0 <= (((i * K ) + j ) - 1 )) ”
  &&  “ ((((i * K ) + j ) - 1 ) < (n * K )) ”
  &&  “ (0 <= ((((i + half ) * K ) + j ) - 1 )) ”
  &&  “ (((((i + half ) * K ) + j ) - 1 ) < (n * K )) ”
  &&  “ (0 <= ((i * K ) + j )) ”
  &&  “ (((i * K ) + j ) < (n * K )) ”
  &&  “ (STBuiltBeforeLevel l st_l_2 K n j ) ”
  &&  “ (STLevelPrefix l st_l_2 K n j i ) ”
  &&  (IntArray.full arr n l )
  **  (IntArray.full st (n * K ) st_l_2 )
) \/
(
forall (l: (@list Z)) (n: Z) (K: Z) (st_l: (@list Z)) (j: Z) (half: Z) (len: Z) (i: Z)  (PreH1 : ((i + len ) <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= K)) (PreH5 : (K <= 30)) (PreH6 : ((n * K ) <= 1000000)) (PreH7 : (1 <= j)) (PreH8 : (j < K)) (PreH9 : (half = (Power2 ((j - 1 ))))) (PreH10 : (len = (Power2 (j)))) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (STBuiltBeforeLevel l st_l K n j )) (PreH14 : (STLevelPrefix l st_l K n j i )),
  TT && emp 
|--
  “ (((i * K ) + j ) < (n * K )) ”
  &&  “ (((((i + half ) * K ) + j ) - 1 ) < (n * K )) ”
  &&  “ (0 <= ((((i + half ) * K ) + j ) - 1 )) ”
  &&  “ ((((i * K ) + j ) - 1 ) < (n * K )) ”
  &&  emp
).

Definition build_entail_wit_8_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (K: Z) (st_l: (@list Z)) (j: Z) (half: Z) (len: Z) (i: Z)  (PreH1 : ((i + len ) <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= K)) (PreH5 : (K <= 30)) (PreH6 : ((n * K ) <= 1000000)) (PreH7 : (1 <= j)) (PreH8 : (j < K)) (PreH9 : (half = (Power2 ((j - 1 ))))) (PreH10 : (len = (Power2 (j)))) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (STBuiltBeforeLevel l st_l K n j )) (PreH14 : (STLevelPrefix l st_l K n j i )),
  (((i * K ) + j ) < (n * K ))
.

Definition build_entail_wit_8_split_goal_2 :=
forall (l: (@list Z)) (n: Z) (K: Z) (st_l: (@list Z)) (j: Z) (half: Z) (len: Z) (i: Z)  (PreH1 : ((i + len ) <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= K)) (PreH5 : (K <= 30)) (PreH6 : ((n * K ) <= 1000000)) (PreH7 : (1 <= j)) (PreH8 : (j < K)) (PreH9 : (half = (Power2 ((j - 1 ))))) (PreH10 : (len = (Power2 (j)))) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (STBuiltBeforeLevel l st_l K n j )) (PreH14 : (STLevelPrefix l st_l K n j i )),
  (((((i + half ) * K ) + j ) - 1 ) < (n * K ))
.

Definition build_entail_wit_8_split_goal_3 :=
forall (l: (@list Z)) (n: Z) (K: Z) (st_l: (@list Z)) (j: Z) (half: Z) (len: Z) (i: Z)  (PreH1 : ((i + len ) <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= K)) (PreH5 : (K <= 30)) (PreH6 : ((n * K ) <= 1000000)) (PreH7 : (1 <= j)) (PreH8 : (j < K)) (PreH9 : (half = (Power2 ((j - 1 ))))) (PreH10 : (len = (Power2 (j)))) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (STBuiltBeforeLevel l st_l K n j )) (PreH14 : (STLevelPrefix l st_l K n j i )),
  (0 <= ((((i + half ) * K ) + j ) - 1 ))
.

Definition build_entail_wit_8_split_goal_4 :=
forall (l: (@list Z)) (n: Z) (K: Z) (st_l: (@list Z)) (j: Z) (half: Z) (len: Z) (i: Z)  (PreH1 : ((i + len ) <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= K)) (PreH5 : (K <= 30)) (PreH6 : ((n * K ) <= 1000000)) (PreH7 : (1 <= j)) (PreH8 : (j < K)) (PreH9 : (half = (Power2 ((j - 1 ))))) (PreH10 : (len = (Power2 (j)))) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (STBuiltBeforeLevel l st_l K n j )) (PreH14 : (STLevelPrefix l st_l K n j i )),
  ((((i * K ) + j ) - 1 ) < (n * K ))
.

Definition build_entail_wit_9_1 :=
(
forall (l: (@list Z)) (arr: Z) (n: Z) (K: Z) (st: Z) (st_l: (@list Z)) (j: Z) (half: Z) (len: Z) (i: Z)  (PreH1 : ((Znth (((i * K ) + j ) - 1 ) st_l 0) >= (Znth ((((i + half ) * K ) + j ) - 1 ) st_l 0))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= K)) (PreH5 : (K <= 30)) (PreH6 : ((n * K ) <= 1000000)) (PreH7 : (1 <= j)) (PreH8 : (j < K)) (PreH9 : (half = (Power2 ((j - 1 ))))) (PreH10 : (len = (Power2 (j)))) (PreH11 : (0 <= i)) (PreH12 : ((i + len ) <= n)) (PreH13 : (0 <= (((i * K ) + j ) - 1 ))) (PreH14 : ((((i * K ) + j ) - 1 ) < (n * K ))) (PreH15 : (0 <= ((((i + half ) * K ) + j ) - 1 ))) (PreH16 : (((((i + half ) * K ) + j ) - 1 ) < (n * K ))) (PreH17 : (0 <= ((i * K ) + j ))) (PreH18 : (((i * K ) + j ) < (n * K ))) (PreH19 : (STBuiltBeforeLevel l st_l K n j )) (PreH20 : (STLevelPrefix l st_l K n j i )),
  (IntArray.full st (n * K ) ((@replace_Znth Z) (((i * K ) + j )) ((Znth (((i * K ) + j ) - 1 ) st_l 0)) (st_l)) )
  **  (IntArray.full arr n l )
|--
  EX (st_l_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= K) ”
  &&  “ (K <= 30) ”
  &&  “ ((n * K ) <= 1000000) ”
  &&  “ (1 <= j) ”
  &&  “ (j < K) ”
  &&  “ (half = (Power2 ((j - 1 )))) ”
  &&  “ (len = (Power2 (j))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (STBuiltBeforeLevel l st_l_2 K n j ) ”
  &&  “ (STLevelPrefix l st_l_2 K n j (i + 1 ) ) ”
  &&  (IntArray.full arr n l )
  **  (IntArray.full st (n * K ) st_l_2 )
) \/
(
forall (l: (@list Z)) (n: Z) (K: Z) (st_l: (@list Z)) (j: Z) (half: Z) (len: Z) (i: Z)  (PreH1 : ((Znth (((i * K ) + j ) - 1 ) st_l 0) >= (Znth ((((i + half ) * K ) + j ) - 1 ) st_l 0))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= K)) (PreH5 : (K <= 30)) (PreH6 : ((n * K ) <= 1000000)) (PreH7 : (1 <= j)) (PreH8 : (j < K)) (PreH9 : (half = (Power2 ((j - 1 ))))) (PreH10 : (len = (Power2 (j)))) (PreH11 : (0 <= i)) (PreH12 : ((i + len ) <= n)) (PreH13 : (0 <= (((i * K ) + j ) - 1 ))) (PreH14 : ((((i * K ) + j ) - 1 ) < (n * K ))) (PreH15 : (0 <= ((((i + half ) * K ) + j ) - 1 ))) (PreH16 : (((((i + half ) * K ) + j ) - 1 ) < (n * K ))) (PreH17 : (0 <= ((i * K ) + j ))) (PreH18 : (((i * K ) + j ) < (n * K ))) (PreH19 : (STBuiltBeforeLevel l st_l K n j )) (PreH20 : (STLevelPrefix l st_l K n j i )),
  TT && emp 
|--
  “ (STLevelPrefix l ((@replace_Znth Z) (((i * K ) + j )) ((Znth (((i * K ) + j ) - 1 ) st_l 0)) (st_l)) K n j (i + 1 ) ) ”
  &&  “ (STBuiltBeforeLevel l ((@replace_Znth Z) (((i * K ) + j )) ((Znth (((i * K ) + j ) - 1 ) st_l 0)) (st_l)) K n j ) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  emp
).

Definition build_entail_wit_9_1_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (K: Z) (st_l: (@list Z)) (j: Z) (half: Z) (len: Z) (i: Z)  (PreH1 : ((Znth (((i * K ) + j ) - 1 ) st_l 0) >= (Znth ((((i + half ) * K ) + j ) - 1 ) st_l 0))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= K)) (PreH5 : (K <= 30)) (PreH6 : ((n * K ) <= 1000000)) (PreH7 : (1 <= j)) (PreH8 : (j < K)) (PreH9 : (half = (Power2 ((j - 1 ))))) (PreH10 : (len = (Power2 (j)))) (PreH11 : (0 <= i)) (PreH12 : ((i + len ) <= n)) (PreH13 : (0 <= (((i * K ) + j ) - 1 ))) (PreH14 : ((((i * K ) + j ) - 1 ) < (n * K ))) (PreH15 : (0 <= ((((i + half ) * K ) + j ) - 1 ))) (PreH16 : (((((i + half ) * K ) + j ) - 1 ) < (n * K ))) (PreH17 : (0 <= ((i * K ) + j ))) (PreH18 : (((i * K ) + j ) < (n * K ))) (PreH19 : (STBuiltBeforeLevel l st_l K n j )) (PreH20 : (STLevelPrefix l st_l K n j i )),
  (STLevelPrefix l ((@replace_Znth Z) (((i * K ) + j )) ((Znth (((i * K ) + j ) - 1 ) st_l 0)) (st_l)) K n j (i + 1 ) )
.

Definition build_entail_wit_9_1_split_goal_2 :=
forall (l: (@list Z)) (n: Z) (K: Z) (st_l: (@list Z)) (j: Z) (half: Z) (len: Z) (i: Z)  (PreH1 : ((Znth (((i * K ) + j ) - 1 ) st_l 0) >= (Znth ((((i + half ) * K ) + j ) - 1 ) st_l 0))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= K)) (PreH5 : (K <= 30)) (PreH6 : ((n * K ) <= 1000000)) (PreH7 : (1 <= j)) (PreH8 : (j < K)) (PreH9 : (half = (Power2 ((j - 1 ))))) (PreH10 : (len = (Power2 (j)))) (PreH11 : (0 <= i)) (PreH12 : ((i + len ) <= n)) (PreH13 : (0 <= (((i * K ) + j ) - 1 ))) (PreH14 : ((((i * K ) + j ) - 1 ) < (n * K ))) (PreH15 : (0 <= ((((i + half ) * K ) + j ) - 1 ))) (PreH16 : (((((i + half ) * K ) + j ) - 1 ) < (n * K ))) (PreH17 : (0 <= ((i * K ) + j ))) (PreH18 : (((i * K ) + j ) < (n * K ))) (PreH19 : (STBuiltBeforeLevel l st_l K n j )) (PreH20 : (STLevelPrefix l st_l K n j i )),
  (STBuiltBeforeLevel l ((@replace_Znth Z) (((i * K ) + j )) ((Znth (((i * K ) + j ) - 1 ) st_l 0)) (st_l)) K n j )
.

Definition build_entail_wit_9_1_split_goal_3 :=
forall (l: (@list Z)) (n: Z) (K: Z) (st_l: (@list Z)) (j: Z) (half: Z) (len: Z) (i: Z)  (PreH1 : ((Znth (((i * K ) + j ) - 1 ) st_l 0) >= (Znth ((((i + half ) * K ) + j ) - 1 ) st_l 0))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= K)) (PreH5 : (K <= 30)) (PreH6 : ((n * K ) <= 1000000)) (PreH7 : (1 <= j)) (PreH8 : (j < K)) (PreH9 : (half = (Power2 ((j - 1 ))))) (PreH10 : (len = (Power2 (j)))) (PreH11 : (0 <= i)) (PreH12 : ((i + len ) <= n)) (PreH13 : (0 <= (((i * K ) + j ) - 1 ))) (PreH14 : ((((i * K ) + j ) - 1 ) < (n * K ))) (PreH15 : (0 <= ((((i + half ) * K ) + j ) - 1 ))) (PreH16 : (((((i + half ) * K ) + j ) - 1 ) < (n * K ))) (PreH17 : (0 <= ((i * K ) + j ))) (PreH18 : (((i * K ) + j ) < (n * K ))) (PreH19 : (STBuiltBeforeLevel l st_l K n j )) (PreH20 : (STLevelPrefix l st_l K n j i )),
  ((i + 1 ) <= n)
.

Definition build_entail_wit_9_2 :=
(
forall (l: (@list Z)) (arr: Z) (n: Z) (K: Z) (st: Z) (st_l: (@list Z)) (j: Z) (half: Z) (len: Z) (i: Z)  (PreH1 : ((Znth (((i * K ) + j ) - 1 ) st_l 0) < (Znth ((((i + half ) * K ) + j ) - 1 ) st_l 0))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= K)) (PreH5 : (K <= 30)) (PreH6 : ((n * K ) <= 1000000)) (PreH7 : (1 <= j)) (PreH8 : (j < K)) (PreH9 : (half = (Power2 ((j - 1 ))))) (PreH10 : (len = (Power2 (j)))) (PreH11 : (0 <= i)) (PreH12 : ((i + len ) <= n)) (PreH13 : (0 <= (((i * K ) + j ) - 1 ))) (PreH14 : ((((i * K ) + j ) - 1 ) < (n * K ))) (PreH15 : (0 <= ((((i + half ) * K ) + j ) - 1 ))) (PreH16 : (((((i + half ) * K ) + j ) - 1 ) < (n * K ))) (PreH17 : (0 <= ((i * K ) + j ))) (PreH18 : (((i * K ) + j ) < (n * K ))) (PreH19 : (STBuiltBeforeLevel l st_l K n j )) (PreH20 : (STLevelPrefix l st_l K n j i )),
  (IntArray.full st (n * K ) ((@replace_Znth Z) (((i * K ) + j )) ((Znth ((((i + half ) * K ) + j ) - 1 ) st_l 0)) (st_l)) )
  **  (IntArray.full arr n l )
|--
  EX (st_l_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= K) ”
  &&  “ (K <= 30) ”
  &&  “ ((n * K ) <= 1000000) ”
  &&  “ (1 <= j) ”
  &&  “ (j < K) ”
  &&  “ (half = (Power2 ((j - 1 )))) ”
  &&  “ (len = (Power2 (j))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (STBuiltBeforeLevel l st_l_2 K n j ) ”
  &&  “ (STLevelPrefix l st_l_2 K n j (i + 1 ) ) ”
  &&  (IntArray.full arr n l )
  **  (IntArray.full st (n * K ) st_l_2 )
) \/
(
forall (l: (@list Z)) (n: Z) (K: Z) (st_l: (@list Z)) (j: Z) (half: Z) (len: Z) (i: Z)  (PreH1 : ((Znth (((i * K ) + j ) - 1 ) st_l 0) < (Znth ((((i + half ) * K ) + j ) - 1 ) st_l 0))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= K)) (PreH5 : (K <= 30)) (PreH6 : ((n * K ) <= 1000000)) (PreH7 : (1 <= j)) (PreH8 : (j < K)) (PreH9 : (half = (Power2 ((j - 1 ))))) (PreH10 : (len = (Power2 (j)))) (PreH11 : (0 <= i)) (PreH12 : ((i + len ) <= n)) (PreH13 : (0 <= (((i * K ) + j ) - 1 ))) (PreH14 : ((((i * K ) + j ) - 1 ) < (n * K ))) (PreH15 : (0 <= ((((i + half ) * K ) + j ) - 1 ))) (PreH16 : (((((i + half ) * K ) + j ) - 1 ) < (n * K ))) (PreH17 : (0 <= ((i * K ) + j ))) (PreH18 : (((i * K ) + j ) < (n * K ))) (PreH19 : (STBuiltBeforeLevel l st_l K n j )) (PreH20 : (STLevelPrefix l st_l K n j i )),
  TT && emp 
|--
  “ (STLevelPrefix l ((@replace_Znth Z) (((i * K ) + j )) ((Znth ((((i + half ) * K ) + j ) - 1 ) st_l 0)) (st_l)) K n j (i + 1 ) ) ”
  &&  “ (STBuiltBeforeLevel l ((@replace_Znth Z) (((i * K ) + j )) ((Znth ((((i + half ) * K ) + j ) - 1 ) st_l 0)) (st_l)) K n j ) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  emp
).

Definition build_entail_wit_9_2_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (K: Z) (st_l: (@list Z)) (j: Z) (half: Z) (len: Z) (i: Z)  (PreH1 : ((Znth (((i * K ) + j ) - 1 ) st_l 0) < (Znth ((((i + half ) * K ) + j ) - 1 ) st_l 0))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= K)) (PreH5 : (K <= 30)) (PreH6 : ((n * K ) <= 1000000)) (PreH7 : (1 <= j)) (PreH8 : (j < K)) (PreH9 : (half = (Power2 ((j - 1 ))))) (PreH10 : (len = (Power2 (j)))) (PreH11 : (0 <= i)) (PreH12 : ((i + len ) <= n)) (PreH13 : (0 <= (((i * K ) + j ) - 1 ))) (PreH14 : ((((i * K ) + j ) - 1 ) < (n * K ))) (PreH15 : (0 <= ((((i + half ) * K ) + j ) - 1 ))) (PreH16 : (((((i + half ) * K ) + j ) - 1 ) < (n * K ))) (PreH17 : (0 <= ((i * K ) + j ))) (PreH18 : (((i * K ) + j ) < (n * K ))) (PreH19 : (STBuiltBeforeLevel l st_l K n j )) (PreH20 : (STLevelPrefix l st_l K n j i )),
  (STLevelPrefix l ((@replace_Znth Z) (((i * K ) + j )) ((Znth ((((i + half ) * K ) + j ) - 1 ) st_l 0)) (st_l)) K n j (i + 1 ) )
.

Definition build_entail_wit_9_2_split_goal_2 :=
forall (l: (@list Z)) (n: Z) (K: Z) (st_l: (@list Z)) (j: Z) (half: Z) (len: Z) (i: Z)  (PreH1 : ((Znth (((i * K ) + j ) - 1 ) st_l 0) < (Znth ((((i + half ) * K ) + j ) - 1 ) st_l 0))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= K)) (PreH5 : (K <= 30)) (PreH6 : ((n * K ) <= 1000000)) (PreH7 : (1 <= j)) (PreH8 : (j < K)) (PreH9 : (half = (Power2 ((j - 1 ))))) (PreH10 : (len = (Power2 (j)))) (PreH11 : (0 <= i)) (PreH12 : ((i + len ) <= n)) (PreH13 : (0 <= (((i * K ) + j ) - 1 ))) (PreH14 : ((((i * K ) + j ) - 1 ) < (n * K ))) (PreH15 : (0 <= ((((i + half ) * K ) + j ) - 1 ))) (PreH16 : (((((i + half ) * K ) + j ) - 1 ) < (n * K ))) (PreH17 : (0 <= ((i * K ) + j ))) (PreH18 : (((i * K ) + j ) < (n * K ))) (PreH19 : (STBuiltBeforeLevel l st_l K n j )) (PreH20 : (STLevelPrefix l st_l K n j i )),
  (STBuiltBeforeLevel l ((@replace_Znth Z) (((i * K ) + j )) ((Znth ((((i + half ) * K ) + j ) - 1 ) st_l 0)) (st_l)) K n j )
.

Definition build_entail_wit_9_2_split_goal_3 :=
forall (l: (@list Z)) (n: Z) (K: Z) (st_l: (@list Z)) (j: Z) (half: Z) (len: Z) (i: Z)  (PreH1 : ((Znth (((i * K ) + j ) - 1 ) st_l 0) < (Znth ((((i + half ) * K ) + j ) - 1 ) st_l 0))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= K)) (PreH5 : (K <= 30)) (PreH6 : ((n * K ) <= 1000000)) (PreH7 : (1 <= j)) (PreH8 : (j < K)) (PreH9 : (half = (Power2 ((j - 1 ))))) (PreH10 : (len = (Power2 (j)))) (PreH11 : (0 <= i)) (PreH12 : ((i + len ) <= n)) (PreH13 : (0 <= (((i * K ) + j ) - 1 ))) (PreH14 : ((((i * K ) + j ) - 1 ) < (n * K ))) (PreH15 : (0 <= ((((i + half ) * K ) + j ) - 1 ))) (PreH16 : (((((i + half ) * K ) + j ) - 1 ) < (n * K ))) (PreH17 : (0 <= ((i * K ) + j ))) (PreH18 : (((i * K ) + j ) < (n * K ))) (PreH19 : (STBuiltBeforeLevel l st_l K n j )) (PreH20 : (STLevelPrefix l st_l K n j i )),
  ((i + 1 ) <= n)
.

Definition build_entail_wit_10 :=
(
forall (l: (@list Z)) (arr: Z) (n: Z) (K: Z) (st: Z) (st_l: (@list Z)) (j: Z) (half: Z) (len: Z) (i: Z)  (PreH1 : ((i + len ) > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= K)) (PreH5 : (K <= 30)) (PreH6 : ((n * K ) <= 1000000)) (PreH7 : (1 <= j)) (PreH8 : (j < K)) (PreH9 : (half = (Power2 ((j - 1 ))))) (PreH10 : (len = (Power2 (j)))) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (STBuiltBeforeLevel l st_l K n j )) (PreH14 : (STLevelPrefix l st_l K n j i )),
  (IntArray.full arr n l )
  **  (IntArray.full st (n * K ) st_l )
|--
  EX (st_l_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= K) ”
  &&  “ (K <= 30) ”
  &&  “ ((n * K ) <= 1000000) ”
  &&  “ (1 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= K) ”
  &&  “ (len = (Power2 (((j + 1 ) - 1 )))) ”
  &&  “ ((len * 2 ) = (Power2 ((j + 1 )))) ”
  &&  “ (STBuiltBeforeLevel l st_l_2 K n (j + 1 ) ) ”
  &&  (IntArray.full arr n l )
  **  (IntArray.full st (n * K ) st_l_2 )
) \/
(
forall (l: (@list Z)) (n: Z) (K: Z) (st_l: (@list Z)) (j: Z) (half: Z) (len: Z) (i: Z)  (PreH1 : ((i + len ) > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= K)) (PreH5 : (K <= 30)) (PreH6 : ((n * K ) <= 1000000)) (PreH7 : (1 <= j)) (PreH8 : (j < K)) (PreH9 : (half = (Power2 ((j - 1 ))))) (PreH10 : (len = (Power2 (j)))) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (STBuiltBeforeLevel l st_l K n j )) (PreH14 : (STLevelPrefix l st_l K n j i )),
  TT && emp 
|--
  “ (STBuiltBeforeLevel l st_l K n (j + 1 ) ) ”
  &&  “ ((len * 2 ) = (Power2 ((j + 1 )))) ”
  &&  “ (len = (Power2 (((j + 1 ) - 1 )))) ”
  &&  emp
).

Definition build_entail_wit_10_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (K: Z) (st_l: (@list Z)) (j: Z) (half: Z) (len: Z) (i: Z)  (PreH1 : ((i + len ) > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= K)) (PreH5 : (K <= 30)) (PreH6 : ((n * K ) <= 1000000)) (PreH7 : (1 <= j)) (PreH8 : (j < K)) (PreH9 : (half = (Power2 ((j - 1 ))))) (PreH10 : (len = (Power2 (j)))) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (STBuiltBeforeLevel l st_l K n j )) (PreH14 : (STLevelPrefix l st_l K n j i )),
  (STBuiltBeforeLevel l st_l K n (j + 1 ) )
.

Definition build_entail_wit_10_split_goal_2 :=
forall (l: (@list Z)) (n: Z) (K: Z) (st_l: (@list Z)) (j: Z) (half: Z) (len: Z) (i: Z)  (PreH1 : ((i + len ) > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= K)) (PreH5 : (K <= 30)) (PreH6 : ((n * K ) <= 1000000)) (PreH7 : (1 <= j)) (PreH8 : (j < K)) (PreH9 : (half = (Power2 ((j - 1 ))))) (PreH10 : (len = (Power2 (j)))) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (STBuiltBeforeLevel l st_l K n j )) (PreH14 : (STLevelPrefix l st_l K n j i )),
  ((len * 2 ) = (Power2 ((j + 1 ))))
.

Definition build_entail_wit_10_split_goal_3 :=
forall (l: (@list Z)) (n: Z) (K: Z) (st_l: (@list Z)) (j: Z) (half: Z) (len: Z) (i: Z)  (PreH1 : ((i + len ) > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= K)) (PreH5 : (K <= 30)) (PreH6 : ((n * K ) <= 1000000)) (PreH7 : (1 <= j)) (PreH8 : (j < K)) (PreH9 : (half = (Power2 ((j - 1 ))))) (PreH10 : (len = (Power2 (j)))) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (STBuiltBeforeLevel l st_l K n j )) (PreH14 : (STLevelPrefix l st_l K n j i )),
  (len = (Power2 (((j + 1 ) - 1 ))))
.

Definition build_return_wit_1 :=
(
forall (l: (@list Z)) (arr: Z) (n: Z) (K: Z) (st: Z) (st_l: (@list Z)) (j: Z) (half: Z) (len: Z)  (PreH1 : (j >= K)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= K)) (PreH5 : (K <= 30)) (PreH6 : ((n * K ) <= 1000000)) (PreH7 : (1 <= j)) (PreH8 : (j <= K)) (PreH9 : (half = (Power2 ((j - 1 ))))) (PreH10 : (len = (Power2 (j)))) (PreH11 : (STBuiltBeforeLevel l st_l K n j )),
  (IntArray.full arr n l )
  **  (IntArray.full st (n * K ) st_l )
|--
  EX (st_l_2: (@list Z)) ,
  “ (STBuilt l st_l_2 K n ) ”
  &&  (IntArray.full arr n l )
  **  (IntArray.full st (n * K ) st_l_2 )
) \/
(
forall (l: (@list Z)) (n: Z) (K: Z) (st_l: (@list Z)) (j: Z) (half: Z) (len: Z)  (PreH1 : (j >= K)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= K)) (PreH5 : (K <= 30)) (PreH6 : ((n * K ) <= 1000000)) (PreH7 : (1 <= j)) (PreH8 : (j <= K)) (PreH9 : (half = (Power2 ((j - 1 ))))) (PreH10 : (len = (Power2 (j)))) (PreH11 : (STBuiltBeforeLevel l st_l K n j )),
  TT && emp 
|--
  “ (STBuilt l st_l K n ) ”
  &&  emp
).

Definition build_return_wit_1_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (K: Z) (st_l: (@list Z)) (j: Z) (half: Z) (len: Z)  (PreH1 : (j >= K)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= K)) (PreH5 : (K <= 30)) (PreH6 : ((n * K ) <= 1000000)) (PreH7 : (1 <= j)) (PreH8 : (j <= K)) (PreH9 : (half = (Power2 ((j - 1 ))))) (PreH10 : (len = (Power2 (j)))) (PreH11 : (STBuiltBeforeLevel l st_l K n j )),
  (STBuilt l st_l K n )
.

Definition build_partial_solve_wit_1 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (K: Z) (st: Z) (st_l: (@list Z)) (idx: Z)  (PreH1 : (idx < (n * K ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= K)) (PreH5 : (K <= 30)) (PreH6 : ((n * K ) <= 1000000)) (PreH7 : (0 <= idx)) (PreH8 : (idx <= (n * K ))),
  (IntArray.full arr n l )
  **  (IntArray.full st (n * K ) st_l )
|--
  “ (idx < (n * K )) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= K) ”
  &&  “ (K <= 30) ”
  &&  “ ((n * K ) <= 1000000) ”
  &&  “ (0 <= idx) ”
  &&  “ (idx <= (n * K )) ”
  &&  (((st + (idx * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i st idx 0 (n * K ) st_l )
  **  (IntArray.full arr n l )
.

Definition build_partial_solve_wit_2 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (K: Z) (st: Z) (st_l: (@list Z)) (i: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= K)) (PreH4 : (K <= 30)) (PreH5 : ((n * K ) <= 1000000)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= (i * K ))) (PreH9 : ((i * K ) < (n * K ))) (PreH10 : (STBasePrefix l st_l K n i )),
  (IntArray.full arr n l )
  **  (IntArray.full st (n * K ) st_l )
|--
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= K) ”
  &&  “ (K <= 30) ”
  &&  “ ((n * K ) <= 1000000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= (i * K )) ”
  &&  “ ((i * K ) < (n * K )) ”
  &&  “ (STBasePrefix l st_l K n i ) ”
  &&  (((arr + (i * sizeof(INT)))) # Int  |-> (Znth i l 0))
  **  (IntArray.missing_i arr i 0 n l )
  **  (IntArray.full st (n * K ) st_l )
.

Definition build_partial_solve_wit_3 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (K: Z) (st: Z) (st_l: (@list Z)) (i: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= K)) (PreH4 : (K <= 30)) (PreH5 : ((n * K ) <= 1000000)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= (i * K ))) (PreH9 : ((i * K ) < (n * K ))) (PreH10 : (STBasePrefix l st_l K n i )),
  (IntArray.full arr n l )
  **  (IntArray.full st (n * K ) st_l )
|--
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= K) ”
  &&  “ (K <= 30) ”
  &&  “ ((n * K ) <= 1000000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= (i * K )) ”
  &&  “ ((i * K ) < (n * K )) ”
  &&  “ (STBasePrefix l st_l K n i ) ”
  &&  (((st + ((i * K ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i st (i * K ) 0 (n * K ) st_l )
  **  (IntArray.full arr n l )
.

Definition build_partial_solve_wit_4 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (K: Z) (st: Z) (st_l: (@list Z)) (j: Z) (half: Z) (len: Z) (i: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= K)) (PreH4 : (K <= 30)) (PreH5 : ((n * K ) <= 1000000)) (PreH6 : (1 <= j)) (PreH7 : (j < K)) (PreH8 : (half = (Power2 ((j - 1 ))))) (PreH9 : (len = (Power2 (j)))) (PreH10 : (0 <= i)) (PreH11 : ((i + len ) <= n)) (PreH12 : (0 <= (((i * K ) + j ) - 1 ))) (PreH13 : ((((i * K ) + j ) - 1 ) < (n * K ))) (PreH14 : (0 <= ((((i + half ) * K ) + j ) - 1 ))) (PreH15 : (((((i + half ) * K ) + j ) - 1 ) < (n * K ))) (PreH16 : (0 <= ((i * K ) + j ))) (PreH17 : (((i * K ) + j ) < (n * K ))) (PreH18 : (STBuiltBeforeLevel l st_l K n j )) (PreH19 : (STLevelPrefix l st_l K n j i )),
  (IntArray.full arr n l )
  **  (IntArray.full st (n * K ) st_l )
|--
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= K) ”
  &&  “ (K <= 30) ”
  &&  “ ((n * K ) <= 1000000) ”
  &&  “ (1 <= j) ”
  &&  “ (j < K) ”
  &&  “ (half = (Power2 ((j - 1 )))) ”
  &&  “ (len = (Power2 (j))) ”
  &&  “ (0 <= i) ”
  &&  “ ((i + len ) <= n) ”
  &&  “ (0 <= (((i * K ) + j ) - 1 )) ”
  &&  “ ((((i * K ) + j ) - 1 ) < (n * K )) ”
  &&  “ (0 <= ((((i + half ) * K ) + j ) - 1 )) ”
  &&  “ (((((i + half ) * K ) + j ) - 1 ) < (n * K )) ”
  &&  “ (0 <= ((i * K ) + j )) ”
  &&  “ (((i * K ) + j ) < (n * K )) ”
  &&  “ (STBuiltBeforeLevel l st_l K n j ) ”
  &&  “ (STLevelPrefix l st_l K n j i ) ”
  &&  (((st + ((((i * K ) + j ) - 1 ) * sizeof(INT)))) # Int  |-> (Znth (((i * K ) + j ) - 1 ) st_l 0))
  **  (IntArray.missing_i st (((i * K ) + j ) - 1 ) 0 (n * K ) st_l )
  **  (IntArray.full arr n l )
.

Definition build_partial_solve_wit_5 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (K: Z) (st: Z) (st_l: (@list Z)) (j: Z) (half: Z) (len: Z) (i: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= K)) (PreH4 : (K <= 30)) (PreH5 : ((n * K ) <= 1000000)) (PreH6 : (1 <= j)) (PreH7 : (j < K)) (PreH8 : (half = (Power2 ((j - 1 ))))) (PreH9 : (len = (Power2 (j)))) (PreH10 : (0 <= i)) (PreH11 : ((i + len ) <= n)) (PreH12 : (0 <= (((i * K ) + j ) - 1 ))) (PreH13 : ((((i * K ) + j ) - 1 ) < (n * K ))) (PreH14 : (0 <= ((((i + half ) * K ) + j ) - 1 ))) (PreH15 : (((((i + half ) * K ) + j ) - 1 ) < (n * K ))) (PreH16 : (0 <= ((i * K ) + j ))) (PreH17 : (((i * K ) + j ) < (n * K ))) (PreH18 : (STBuiltBeforeLevel l st_l K n j )) (PreH19 : (STLevelPrefix l st_l K n j i )),
  (IntArray.full st (n * K ) st_l )
  **  (IntArray.full arr n l )
|--
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= K) ”
  &&  “ (K <= 30) ”
  &&  “ ((n * K ) <= 1000000) ”
  &&  “ (1 <= j) ”
  &&  “ (j < K) ”
  &&  “ (half = (Power2 ((j - 1 )))) ”
  &&  “ (len = (Power2 (j))) ”
  &&  “ (0 <= i) ”
  &&  “ ((i + len ) <= n) ”
  &&  “ (0 <= (((i * K ) + j ) - 1 )) ”
  &&  “ ((((i * K ) + j ) - 1 ) < (n * K )) ”
  &&  “ (0 <= ((((i + half ) * K ) + j ) - 1 )) ”
  &&  “ (((((i + half ) * K ) + j ) - 1 ) < (n * K )) ”
  &&  “ (0 <= ((i * K ) + j )) ”
  &&  “ (((i * K ) + j ) < (n * K )) ”
  &&  “ (STBuiltBeforeLevel l st_l K n j ) ”
  &&  “ (STLevelPrefix l st_l K n j i ) ”
  &&  (((st + (((((i + half ) * K ) + j ) - 1 ) * sizeof(INT)))) # Int  |-> (Znth ((((i + half ) * K ) + j ) - 1 ) st_l 0))
  **  (IntArray.missing_i st ((((i + half ) * K ) + j ) - 1 ) 0 (n * K ) st_l )
  **  (IntArray.full arr n l )
.

Definition build_partial_solve_wit_6 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (K: Z) (st: Z) (st_l: (@list Z)) (j: Z) (half: Z) (len: Z) (i: Z)  (PreH1 : ((Znth (((i * K ) + j ) - 1 ) st_l 0) >= (Znth ((((i + half ) * K ) + j ) - 1 ) st_l 0))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= K)) (PreH5 : (K <= 30)) (PreH6 : ((n * K ) <= 1000000)) (PreH7 : (1 <= j)) (PreH8 : (j < K)) (PreH9 : (half = (Power2 ((j - 1 ))))) (PreH10 : (len = (Power2 (j)))) (PreH11 : (0 <= i)) (PreH12 : ((i + len ) <= n)) (PreH13 : (0 <= (((i * K ) + j ) - 1 ))) (PreH14 : ((((i * K ) + j ) - 1 ) < (n * K ))) (PreH15 : (0 <= ((((i + half ) * K ) + j ) - 1 ))) (PreH16 : (((((i + half ) * K ) + j ) - 1 ) < (n * K ))) (PreH17 : (0 <= ((i * K ) + j ))) (PreH18 : (((i * K ) + j ) < (n * K ))) (PreH19 : (STBuiltBeforeLevel l st_l K n j )) (PreH20 : (STLevelPrefix l st_l K n j i )),
  (IntArray.full st (n * K ) st_l )
  **  (IntArray.full arr n l )
|--
  “ ((Znth (((i * K ) + j ) - 1 ) st_l 0) >= (Znth ((((i + half ) * K ) + j ) - 1 ) st_l 0)) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= K) ”
  &&  “ (K <= 30) ”
  &&  “ ((n * K ) <= 1000000) ”
  &&  “ (1 <= j) ”
  &&  “ (j < K) ”
  &&  “ (half = (Power2 ((j - 1 )))) ”
  &&  “ (len = (Power2 (j))) ”
  &&  “ (0 <= i) ”
  &&  “ ((i + len ) <= n) ”
  &&  “ (0 <= (((i * K ) + j ) - 1 )) ”
  &&  “ ((((i * K ) + j ) - 1 ) < (n * K )) ”
  &&  “ (0 <= ((((i + half ) * K ) + j ) - 1 )) ”
  &&  “ (((((i + half ) * K ) + j ) - 1 ) < (n * K )) ”
  &&  “ (0 <= ((i * K ) + j )) ”
  &&  “ (((i * K ) + j ) < (n * K )) ”
  &&  “ (STBuiltBeforeLevel l st_l K n j ) ”
  &&  “ (STLevelPrefix l st_l K n j i ) ”
  &&  (((st + (((i * K ) + j ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i st ((i * K ) + j ) 0 (n * K ) st_l )
  **  (IntArray.full arr n l )
.

Definition build_partial_solve_wit_7 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (K: Z) (st: Z) (st_l: (@list Z)) (j: Z) (half: Z) (len: Z) (i: Z)  (PreH1 : ((Znth (((i * K ) + j ) - 1 ) st_l 0) < (Znth ((((i + half ) * K ) + j ) - 1 ) st_l 0))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= K)) (PreH5 : (K <= 30)) (PreH6 : ((n * K ) <= 1000000)) (PreH7 : (1 <= j)) (PreH8 : (j < K)) (PreH9 : (half = (Power2 ((j - 1 ))))) (PreH10 : (len = (Power2 (j)))) (PreH11 : (0 <= i)) (PreH12 : ((i + len ) <= n)) (PreH13 : (0 <= (((i * K ) + j ) - 1 ))) (PreH14 : ((((i * K ) + j ) - 1 ) < (n * K ))) (PreH15 : (0 <= ((((i + half ) * K ) + j ) - 1 ))) (PreH16 : (((((i + half ) * K ) + j ) - 1 ) < (n * K ))) (PreH17 : (0 <= ((i * K ) + j ))) (PreH18 : (((i * K ) + j ) < (n * K ))) (PreH19 : (STBuiltBeforeLevel l st_l K n j )) (PreH20 : (STLevelPrefix l st_l K n j i )),
  (IntArray.full st (n * K ) st_l )
  **  (IntArray.full arr n l )
|--
  “ ((Znth (((i * K ) + j ) - 1 ) st_l 0) < (Znth ((((i + half ) * K ) + j ) - 1 ) st_l 0)) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= K) ”
  &&  “ (K <= 30) ”
  &&  “ ((n * K ) <= 1000000) ”
  &&  “ (1 <= j) ”
  &&  “ (j < K) ”
  &&  “ (half = (Power2 ((j - 1 )))) ”
  &&  “ (len = (Power2 (j))) ”
  &&  “ (0 <= i) ”
  &&  “ ((i + len ) <= n) ”
  &&  “ (0 <= (((i * K ) + j ) - 1 )) ”
  &&  “ ((((i * K ) + j ) - 1 ) < (n * K )) ”
  &&  “ (0 <= ((((i + half ) * K ) + j ) - 1 )) ”
  &&  “ (((((i + half ) * K ) + j ) - 1 ) < (n * K )) ”
  &&  “ (0 <= ((i * K ) + j )) ”
  &&  “ (((i * K ) + j ) < (n * K )) ”
  &&  “ (STBuiltBeforeLevel l st_l K n j ) ”
  &&  “ (STLevelPrefix l st_l K n j i ) ”
  &&  (((st + (((i * K ) + j ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i st ((i * K ) + j ) 0 (n * K ) st_l )
  **  (IntArray.full arr n l )
.

(*----- Function query -----*)

Definition query_safety_wit_1 :=
forall (l: (@list Z)) (st_l: (@list Z)) (st: Z) (n: Z) (K: Z) (left: Z) (right: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= K)) (PreH4 : (K <= 30)) (PreH5 : ((n * K ) <= 1000000)) (PreH6 : (n < (Power2 (K)))) (PreH7 : (0 <= left)) (PreH8 : (left <= right)) (PreH9 : (right < n)) (PreH10 : (((@Zlength Z) (l)) = n)) (PreH11 : (STBuilt l st_l K n )),
  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "st" ) )) # Ptr  |-> st)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "K" ) )) # Int  |-> K)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  (IntArray.full st (n * K ) st_l )
|--
  “ (((right - left ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((right - left ) + 1 )) ”
.

Definition query_safety_wit_2 :=
forall (l: (@list Z)) (st_l: (@list Z)) (st: Z) (n: Z) (K: Z) (left: Z) (right: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= K)) (PreH4 : (K <= 30)) (PreH5 : ((n * K ) <= 1000000)) (PreH6 : (n < (Power2 (K)))) (PreH7 : (0 <= left)) (PreH8 : (left <= right)) (PreH9 : (right < n)) (PreH10 : (((@Zlength Z) (l)) = n)) (PreH11 : (STBuilt l st_l K n )),
  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "st" ) )) # Ptr  |-> st)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "K" ) )) # Int  |-> K)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  (IntArray.full st (n * K ) st_l )
|--
  “ ((right - left ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (right - left )) ”
.

Definition query_safety_wit_3 :=
forall (l: (@list Z)) (st_l: (@list Z)) (st: Z) (n: Z) (K: Z) (left: Z) (right: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= K)) (PreH4 : (K <= 30)) (PreH5 : ((n * K ) <= 1000000)) (PreH6 : (n < (Power2 (K)))) (PreH7 : (0 <= left)) (PreH8 : (left <= right)) (PreH9 : (right < n)) (PreH10 : (((@Zlength Z) (l)) = n)) (PreH11 : (STBuilt l st_l K n )),
  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "st" ) )) # Ptr  |-> st)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "K" ) )) # Int  |-> K)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  (IntArray.full st (n * K ) st_l )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition query_safety_wit_4 :=
forall (l: (@list Z)) (st_l: (@list Z)) (st: Z) (n: Z) (K: Z) (left: Z) (right: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= K)) (PreH4 : (K <= 30)) (PreH5 : ((n * K ) <= 1000000)) (PreH6 : (n < (Power2 (K)))) (PreH7 : (0 <= left)) (PreH8 : (left <= right)) (PreH9 : (right < n)) (PreH10 : (((@Zlength Z) (l)) = n)) (PreH11 : (STBuilt l st_l K n )),
  ((( &( "k" ) )) # Int  |->_)
  **  ((( &( "len" ) )) # Int  |-> ((right - left ) + 1 ))
  **  ((( &( "st" ) )) # Ptr  |-> st)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "K" ) )) # Int  |-> K)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  (IntArray.full st (n * K ) st_l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition query_safety_wit_5 :=
forall (l: (@list Z)) (st_l: (@list Z)) (st: Z) (n: Z) (K: Z) (left: Z) (right: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= K)) (PreH4 : (K <= 30)) (PreH5 : ((n * K ) <= 1000000)) (PreH6 : (n < (Power2 (K)))) (PreH7 : (0 <= left)) (PreH8 : (left <= right)) (PreH9 : (right < n)) (PreH10 : (((@Zlength Z) (l)) = n)) (PreH11 : (STBuilt l st_l K n )),
  ((( &( "pow" ) )) # Int  |->_)
  **  ((( &( "k" ) )) # Int  |-> 0)
  **  ((( &( "len" ) )) # Int  |-> ((right - left ) + 1 ))
  **  ((( &( "st" ) )) # Ptr  |-> st)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "K" ) )) # Int  |-> K)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  (IntArray.full st (n * K ) st_l )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition query_safety_wit_6 :=
forall (l: (@list Z)) (st_l: (@list Z)) (st: Z) (n: Z) (K: Z) (left: Z) (right: Z) (len: Z) (k: Z) (pow: Z)  (PreH1 : (n <= 100000)) (PreH2 : (1 <= K)) (PreH3 : (K <= 30)) (PreH4 : ((n * K ) <= 1000000)) (PreH5 : (n < (Power2 (K)))) (PreH6 : (0 <= left)) (PreH7 : (left <= right)) (PreH8 : (right < n)) (PreH9 : (len = ((right - left ) + 1 ))) (PreH10 : (0 <= k)) (PreH11 : (k < K)) (PreH12 : (pow = (Power2 (k)))) (PreH13 : (1 <= pow)) (PreH14 : (pow <= len)) (PreH15 : (STBuilt l st_l K n )),
  ((( &( "st" ) )) # Ptr  |-> st)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "K" ) )) # Int  |-> K)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pow" ) )) # Int  |-> pow)
  **  (IntArray.full st (n * K ) st_l )
|--
  “ ((pow * 2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (pow * 2 )) ”
.

Definition query_safety_wit_7 :=
forall (l: (@list Z)) (st_l: (@list Z)) (st: Z) (n: Z) (K: Z) (left: Z) (right: Z) (len: Z) (k: Z) (pow: Z)  (PreH1 : (n <= 100000)) (PreH2 : (1 <= K)) (PreH3 : (K <= 30)) (PreH4 : ((n * K ) <= 1000000)) (PreH5 : (n < (Power2 (K)))) (PreH6 : (0 <= left)) (PreH7 : (left <= right)) (PreH8 : (right < n)) (PreH9 : (len = ((right - left ) + 1 ))) (PreH10 : (0 <= k)) (PreH11 : (k < K)) (PreH12 : (pow = (Power2 (k)))) (PreH13 : (1 <= pow)) (PreH14 : (pow <= len)) (PreH15 : (STBuilt l st_l K n )),
  ((( &( "st" ) )) # Ptr  |-> st)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "K" ) )) # Int  |-> K)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pow" ) )) # Int  |-> pow)
  **  (IntArray.full st (n * K ) st_l )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition query_safety_wit_8 :=
forall (l: (@list Z)) (st_l: (@list Z)) (st: Z) (n: Z) (K: Z) (left: Z) (right: Z) (len: Z) (k: Z) (pow: Z)  (PreH1 : ((pow * 2 ) <= len)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= K)) (PreH4 : (K <= 30)) (PreH5 : ((n * K ) <= 1000000)) (PreH6 : (n < (Power2 (K)))) (PreH7 : (0 <= left)) (PreH8 : (left <= right)) (PreH9 : (right < n)) (PreH10 : (len = ((right - left ) + 1 ))) (PreH11 : (0 <= k)) (PreH12 : (k < K)) (PreH13 : (pow = (Power2 (k)))) (PreH14 : (1 <= pow)) (PreH15 : (pow <= len)) (PreH16 : (STBuilt l st_l K n )),
  ((( &( "st" ) )) # Ptr  |-> st)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "K" ) )) # Int  |-> K)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pow" ) )) # Int  |-> pow)
  **  (IntArray.full st (n * K ) st_l )
|--
  “ ((pow * 2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (pow * 2 )) ”
.

Definition query_safety_wit_9 :=
forall (l: (@list Z)) (st_l: (@list Z)) (st: Z) (n: Z) (K: Z) (left: Z) (right: Z) (len: Z) (k: Z) (pow: Z)  (PreH1 : ((pow * 2 ) <= len)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= K)) (PreH4 : (K <= 30)) (PreH5 : ((n * K ) <= 1000000)) (PreH6 : (n < (Power2 (K)))) (PreH7 : (0 <= left)) (PreH8 : (left <= right)) (PreH9 : (right < n)) (PreH10 : (len = ((right - left ) + 1 ))) (PreH11 : (0 <= k)) (PreH12 : (k < K)) (PreH13 : (pow = (Power2 (k)))) (PreH14 : (1 <= pow)) (PreH15 : (pow <= len)) (PreH16 : (STBuilt l st_l K n )),
  ((( &( "st" ) )) # Ptr  |-> st)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "K" ) )) # Int  |-> K)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pow" ) )) # Int  |-> pow)
  **  (IntArray.full st (n * K ) st_l )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition query_safety_wit_10 :=
forall (l: (@list Z)) (st_l: (@list Z)) (st: Z) (n: Z) (K: Z) (left: Z) (right: Z) (len: Z) (k: Z) (pow: Z)  (PreH1 : ((pow * 2 ) <= len)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= K)) (PreH4 : (K <= 30)) (PreH5 : ((n * K ) <= 1000000)) (PreH6 : (n < (Power2 (K)))) (PreH7 : (0 <= left)) (PreH8 : (left <= right)) (PreH9 : (right < n)) (PreH10 : (len = ((right - left ) + 1 ))) (PreH11 : (0 <= k)) (PreH12 : (k < K)) (PreH13 : (pow = (Power2 (k)))) (PreH14 : (1 <= pow)) (PreH15 : (pow <= len)) (PreH16 : (STBuilt l st_l K n )),
  ((( &( "st" ) )) # Ptr  |-> st)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "K" ) )) # Int  |-> K)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pow" ) )) # Int  |-> (pow * 2 ))
  **  (IntArray.full st (n * K ) st_l )
|--
  “ ((k + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition query_safety_wit_11 :=
forall (l: (@list Z)) (st_l: (@list Z)) (st: Z) (n: Z) (K: Z) (left: Z) (right: Z) (len: Z) (k: Z) (pow: Z)  (PreH1 : ((pow * 2 ) <= len)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= K)) (PreH4 : (K <= 30)) (PreH5 : ((n * K ) <= 1000000)) (PreH6 : (n < (Power2 (K)))) (PreH7 : (0 <= left)) (PreH8 : (left <= right)) (PreH9 : (right < n)) (PreH10 : (len = ((right - left ) + 1 ))) (PreH11 : (0 <= k)) (PreH12 : (k < K)) (PreH13 : (pow = (Power2 (k)))) (PreH14 : (1 <= pow)) (PreH15 : (pow <= len)) (PreH16 : (STBuilt l st_l K n )),
  ((( &( "st" ) )) # Ptr  |-> st)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "K" ) )) # Int  |-> K)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pow" ) )) # Int  |-> (pow * 2 ))
  **  (IntArray.full st (n * K ) st_l )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition query_safety_wit_12 :=
forall (l: (@list Z)) (st_l: (@list Z)) (st: Z) (n: Z) (K: Z) (left: Z) (right: Z) (len: Z) (k: Z) (pow: Z)  (PreH1 : (n <= 100000)) (PreH2 : (1 <= K)) (PreH3 : (K <= 30)) (PreH4 : ((n * K ) <= 1000000)) (PreH5 : (n < (Power2 (K)))) (PreH6 : (0 <= left)) (PreH7 : (left <= right)) (PreH8 : (right < n)) (PreH9 : (len = ((right - left ) + 1 ))) (PreH10 : (0 <= k)) (PreH11 : (k < K)) (PreH12 : (pow = (Power2 (k)))) (PreH13 : (1 <= pow)) (PreH14 : (pow <= len)) (PreH15 : (len < (pow * 2 ))) (PreH16 : (0 <= ((left * K ) + k ))) (PreH17 : (((left * K ) + k ) < (n * K ))) (PreH18 : (0 <= ((((right - pow ) + 1 ) * K ) + k ))) (PreH19 : (((((right - pow ) + 1 ) * K ) + k ) < (n * K ))) (PreH20 : (STBuilt l st_l K n )),
  ((( &( "a" ) )) # Int  |->_)
  **  ((( &( "st" ) )) # Ptr  |-> st)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "K" ) )) # Int  |-> K)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pow" ) )) # Int  |-> pow)
  **  (IntArray.full st (n * K ) st_l )
|--
  “ (((left * K ) + k ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((left * K ) + k )) ”
.

Definition query_safety_wit_13 :=
forall (l: (@list Z)) (st_l: (@list Z)) (st: Z) (n: Z) (K: Z) (left: Z) (right: Z) (len: Z) (k: Z) (pow: Z)  (PreH1 : (n <= 100000)) (PreH2 : (1 <= K)) (PreH3 : (K <= 30)) (PreH4 : ((n * K ) <= 1000000)) (PreH5 : (n < (Power2 (K)))) (PreH6 : (0 <= left)) (PreH7 : (left <= right)) (PreH8 : (right < n)) (PreH9 : (len = ((right - left ) + 1 ))) (PreH10 : (0 <= k)) (PreH11 : (k < K)) (PreH12 : (pow = (Power2 (k)))) (PreH13 : (1 <= pow)) (PreH14 : (pow <= len)) (PreH15 : (len < (pow * 2 ))) (PreH16 : (0 <= ((left * K ) + k ))) (PreH17 : (((left * K ) + k ) < (n * K ))) (PreH18 : (0 <= ((((right - pow ) + 1 ) * K ) + k ))) (PreH19 : (((((right - pow ) + 1 ) * K ) + k ) < (n * K ))) (PreH20 : (STBuilt l st_l K n )),
  ((( &( "a" ) )) # Int  |->_)
  **  ((( &( "st" ) )) # Ptr  |-> st)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "K" ) )) # Int  |-> K)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pow" ) )) # Int  |-> pow)
  **  (IntArray.full st (n * K ) st_l )
|--
  “ ((left * K ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (left * K )) ”
.

Definition query_safety_wit_14 :=
forall (l: (@list Z)) (st_l: (@list Z)) (st: Z) (n: Z) (K: Z) (left: Z) (right: Z) (len: Z) (k: Z) (pow: Z)  (PreH1 : (n <= 100000)) (PreH2 : (1 <= K)) (PreH3 : (K <= 30)) (PreH4 : ((n * K ) <= 1000000)) (PreH5 : (n < (Power2 (K)))) (PreH6 : (0 <= left)) (PreH7 : (left <= right)) (PreH8 : (right < n)) (PreH9 : (len = ((right - left ) + 1 ))) (PreH10 : (0 <= k)) (PreH11 : (k < K)) (PreH12 : (pow = (Power2 (k)))) (PreH13 : (1 <= pow)) (PreH14 : (pow <= len)) (PreH15 : (len < (pow * 2 ))) (PreH16 : (0 <= ((left * K ) + k ))) (PreH17 : (((left * K ) + k ) < (n * K ))) (PreH18 : (0 <= ((((right - pow ) + 1 ) * K ) + k ))) (PreH19 : (((((right - pow ) + 1 ) * K ) + k ) < (n * K ))) (PreH20 : (STBuilt l st_l K n )),
  ((( &( "b" ) )) # Int  |->_)
  **  (IntArray.full st (n * K ) st_l )
  **  ((( &( "a" ) )) # Int  |-> (Znth ((left * K ) + k ) st_l 0))
  **  ((( &( "st" ) )) # Ptr  |-> st)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "K" ) )) # Int  |-> K)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pow" ) )) # Int  |-> pow)
|--
  “ (((((right - pow ) + 1 ) * K ) + k ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((((right - pow ) + 1 ) * K ) + k )) ”
.

Definition query_safety_wit_15 :=
forall (l: (@list Z)) (st_l: (@list Z)) (st: Z) (n: Z) (K: Z) (left: Z) (right: Z) (len: Z) (k: Z) (pow: Z)  (PreH1 : (n <= 100000)) (PreH2 : (1 <= K)) (PreH3 : (K <= 30)) (PreH4 : ((n * K ) <= 1000000)) (PreH5 : (n < (Power2 (K)))) (PreH6 : (0 <= left)) (PreH7 : (left <= right)) (PreH8 : (right < n)) (PreH9 : (len = ((right - left ) + 1 ))) (PreH10 : (0 <= k)) (PreH11 : (k < K)) (PreH12 : (pow = (Power2 (k)))) (PreH13 : (1 <= pow)) (PreH14 : (pow <= len)) (PreH15 : (len < (pow * 2 ))) (PreH16 : (0 <= ((left * K ) + k ))) (PreH17 : (((left * K ) + k ) < (n * K ))) (PreH18 : (0 <= ((((right - pow ) + 1 ) * K ) + k ))) (PreH19 : (((((right - pow ) + 1 ) * K ) + k ) < (n * K ))) (PreH20 : (STBuilt l st_l K n )),
  ((( &( "b" ) )) # Int  |->_)
  **  (IntArray.full st (n * K ) st_l )
  **  ((( &( "a" ) )) # Int  |-> (Znth ((left * K ) + k ) st_l 0))
  **  ((( &( "st" ) )) # Ptr  |-> st)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "K" ) )) # Int  |-> K)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pow" ) )) # Int  |-> pow)
|--
  “ ((((right - pow ) + 1 ) * K ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((right - pow ) + 1 ) * K )) ”
.

Definition query_safety_wit_16 :=
forall (l: (@list Z)) (st_l: (@list Z)) (st: Z) (n: Z) (K: Z) (left: Z) (right: Z) (len: Z) (k: Z) (pow: Z)  (PreH1 : (n <= 100000)) (PreH2 : (1 <= K)) (PreH3 : (K <= 30)) (PreH4 : ((n * K ) <= 1000000)) (PreH5 : (n < (Power2 (K)))) (PreH6 : (0 <= left)) (PreH7 : (left <= right)) (PreH8 : (right < n)) (PreH9 : (len = ((right - left ) + 1 ))) (PreH10 : (0 <= k)) (PreH11 : (k < K)) (PreH12 : (pow = (Power2 (k)))) (PreH13 : (1 <= pow)) (PreH14 : (pow <= len)) (PreH15 : (len < (pow * 2 ))) (PreH16 : (0 <= ((left * K ) + k ))) (PreH17 : (((left * K ) + k ) < (n * K ))) (PreH18 : (0 <= ((((right - pow ) + 1 ) * K ) + k ))) (PreH19 : (((((right - pow ) + 1 ) * K ) + k ) < (n * K ))) (PreH20 : (STBuilt l st_l K n )),
  ((( &( "b" ) )) # Int  |->_)
  **  (IntArray.full st (n * K ) st_l )
  **  ((( &( "a" ) )) # Int  |-> (Znth ((left * K ) + k ) st_l 0))
  **  ((( &( "st" ) )) # Ptr  |-> st)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "K" ) )) # Int  |-> K)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pow" ) )) # Int  |-> pow)
|--
  “ (((right - pow ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((right - pow ) + 1 )) ”
.

Definition query_safety_wit_17 :=
forall (l: (@list Z)) (st_l: (@list Z)) (st: Z) (n: Z) (K: Z) (left: Z) (right: Z) (len: Z) (k: Z) (pow: Z)  (PreH1 : (n <= 100000)) (PreH2 : (1 <= K)) (PreH3 : (K <= 30)) (PreH4 : ((n * K ) <= 1000000)) (PreH5 : (n < (Power2 (K)))) (PreH6 : (0 <= left)) (PreH7 : (left <= right)) (PreH8 : (right < n)) (PreH9 : (len = ((right - left ) + 1 ))) (PreH10 : (0 <= k)) (PreH11 : (k < K)) (PreH12 : (pow = (Power2 (k)))) (PreH13 : (1 <= pow)) (PreH14 : (pow <= len)) (PreH15 : (len < (pow * 2 ))) (PreH16 : (0 <= ((left * K ) + k ))) (PreH17 : (((left * K ) + k ) < (n * K ))) (PreH18 : (0 <= ((((right - pow ) + 1 ) * K ) + k ))) (PreH19 : (((((right - pow ) + 1 ) * K ) + k ) < (n * K ))) (PreH20 : (STBuilt l st_l K n )),
  ((( &( "b" ) )) # Int  |->_)
  **  (IntArray.full st (n * K ) st_l )
  **  ((( &( "a" ) )) # Int  |-> (Znth ((left * K ) + k ) st_l 0))
  **  ((( &( "st" ) )) # Ptr  |-> st)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "K" ) )) # Int  |-> K)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pow" ) )) # Int  |-> pow)
|--
  “ ((right - pow ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (right - pow )) ”
.

Definition query_safety_wit_18 :=
forall (l: (@list Z)) (st_l: (@list Z)) (st: Z) (n: Z) (K: Z) (left: Z) (right: Z) (len: Z) (k: Z) (pow: Z)  (PreH1 : (n <= 100000)) (PreH2 : (1 <= K)) (PreH3 : (K <= 30)) (PreH4 : ((n * K ) <= 1000000)) (PreH5 : (n < (Power2 (K)))) (PreH6 : (0 <= left)) (PreH7 : (left <= right)) (PreH8 : (right < n)) (PreH9 : (len = ((right - left ) + 1 ))) (PreH10 : (0 <= k)) (PreH11 : (k < K)) (PreH12 : (pow = (Power2 (k)))) (PreH13 : (1 <= pow)) (PreH14 : (pow <= len)) (PreH15 : (len < (pow * 2 ))) (PreH16 : (0 <= ((left * K ) + k ))) (PreH17 : (((left * K ) + k ) < (n * K ))) (PreH18 : (0 <= ((((right - pow ) + 1 ) * K ) + k ))) (PreH19 : (((((right - pow ) + 1 ) * K ) + k ) < (n * K ))) (PreH20 : (STBuilt l st_l K n )),
  ((( &( "b" ) )) # Int  |->_)
  **  (IntArray.full st (n * K ) st_l )
  **  ((( &( "a" ) )) # Int  |-> (Znth ((left * K ) + k ) st_l 0))
  **  ((( &( "st" ) )) # Ptr  |-> st)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "K" ) )) # Int  |-> K)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pow" ) )) # Int  |-> pow)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition query_entail_wit_1 :=
(
forall (l: (@list Z)) (st_l: (@list Z)) (st: Z) (n: Z) (K: Z) (left: Z) (right: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= K)) (PreH4 : (K <= 30)) (PreH5 : ((n * K ) <= 1000000)) (PreH6 : (n < (Power2 (K)))) (PreH7 : (0 <= left)) (PreH8 : (left <= right)) (PreH9 : (right < n)) (PreH10 : (((@Zlength Z) (l)) = n)) (PreH11 : (STBuilt l st_l K n )),
  (IntArray.full st (n * K ) st_l )
|--
  “ (n <= 100000) ”
  &&  “ (1 <= K) ”
  &&  “ (K <= 30) ”
  &&  “ ((n * K ) <= 1000000) ”
  &&  “ (n < (Power2 (K))) ”
  &&  “ (0 <= left) ”
  &&  “ (left <= right) ”
  &&  “ (right < n) ”
  &&  “ (((right - left ) + 1 ) = ((right - left ) + 1 )) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 < K) ”
  &&  “ (1 = (Power2 (0))) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= ((right - left ) + 1 )) ”
  &&  “ (STBuilt l st_l K n ) ”
  &&  (IntArray.full st (n * K ) st_l )
) \/
(
forall (l: (@list Z)) (st_l: (@list Z)) (n: Z) (K: Z) (left: Z) (right: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= K)) (PreH4 : (K <= 30)) (PreH5 : ((n * K ) <= 1000000)) (PreH6 : (n < (Power2 (K)))) (PreH7 : (0 <= left)) (PreH8 : (left <= right)) (PreH9 : (right < n)) (PreH10 : (((@Zlength Z) (l)) = n)) (PreH11 : (STBuilt l st_l K n )),
  TT && emp 
|--
  “ (1 = (Power2 (0))) ”
  &&  emp
).

Definition query_entail_wit_1_split_goal_1 :=
forall (l: (@list Z)) (st_l: (@list Z)) (n: Z) (K: Z) (left: Z) (right: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= K)) (PreH4 : (K <= 30)) (PreH5 : ((n * K ) <= 1000000)) (PreH6 : (n < (Power2 (K)))) (PreH7 : (0 <= left)) (PreH8 : (left <= right)) (PreH9 : (right < n)) (PreH10 : (((@Zlength Z) (l)) = n)) (PreH11 : (STBuilt l st_l K n )),
  (1 = (Power2 (0)))
.

Definition query_entail_wit_2 :=
(
forall (l: (@list Z)) (st_l: (@list Z)) (st: Z) (n: Z) (K: Z) (left: Z) (right: Z) (len: Z) (k: Z) (pow: Z)  (PreH1 : ((pow * 2 ) <= len)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= K)) (PreH4 : (K <= 30)) (PreH5 : ((n * K ) <= 1000000)) (PreH6 : (n < (Power2 (K)))) (PreH7 : (0 <= left)) (PreH8 : (left <= right)) (PreH9 : (right < n)) (PreH10 : (len = ((right - left ) + 1 ))) (PreH11 : (0 <= k)) (PreH12 : (k < K)) (PreH13 : (pow = (Power2 (k)))) (PreH14 : (1 <= pow)) (PreH15 : (pow <= len)) (PreH16 : (STBuilt l st_l K n )),
  (IntArray.full st (n * K ) st_l )
|--
  “ (n <= 100000) ”
  &&  “ (1 <= K) ”
  &&  “ (K <= 30) ”
  &&  “ ((n * K ) <= 1000000) ”
  &&  “ (n < (Power2 (K))) ”
  &&  “ (0 <= left) ”
  &&  “ (left <= right) ”
  &&  “ (right < n) ”
  &&  “ (len = ((right - left ) + 1 )) ”
  &&  “ (0 <= (k + 1 )) ”
  &&  “ ((k + 1 ) < K) ”
  &&  “ ((pow * 2 ) = (Power2 ((k + 1 )))) ”
  &&  “ (1 <= (pow * 2 )) ”
  &&  “ ((pow * 2 ) <= len) ”
  &&  “ (STBuilt l st_l K n ) ”
  &&  (IntArray.full st (n * K ) st_l )
) \/
(
forall (l: (@list Z)) (st_l: (@list Z)) (n: Z) (K: Z) (left: Z) (right: Z) (len: Z) (k: Z) (pow: Z)  (PreH1 : ((pow * 2 ) <= len)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= K)) (PreH4 : (K <= 30)) (PreH5 : ((n * K ) <= 1000000)) (PreH6 : (n < (Power2 (K)))) (PreH7 : (0 <= left)) (PreH8 : (left <= right)) (PreH9 : (right < n)) (PreH10 : (len = ((right - left ) + 1 ))) (PreH11 : (0 <= k)) (PreH12 : (k < K)) (PreH13 : (pow = (Power2 (k)))) (PreH14 : (1 <= pow)) (PreH15 : (pow <= len)) (PreH16 : (STBuilt l st_l K n )),
  TT && emp 
|--
  “ ((pow * 2 ) = (Power2 ((k + 1 )))) ”
  &&  “ ((k + 1 ) < K) ”
  &&  emp
).

Definition query_entail_wit_2_split_goal_1 :=
forall (l: (@list Z)) (st_l: (@list Z)) (n: Z) (K: Z) (left: Z) (right: Z) (len: Z) (k: Z) (pow: Z)  (PreH1 : ((pow * 2 ) <= len)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= K)) (PreH4 : (K <= 30)) (PreH5 : ((n * K ) <= 1000000)) (PreH6 : (n < (Power2 (K)))) (PreH7 : (0 <= left)) (PreH8 : (left <= right)) (PreH9 : (right < n)) (PreH10 : (len = ((right - left ) + 1 ))) (PreH11 : (0 <= k)) (PreH12 : (k < K)) (PreH13 : (pow = (Power2 (k)))) (PreH14 : (1 <= pow)) (PreH15 : (pow <= len)) (PreH16 : (STBuilt l st_l K n )),
  ((pow * 2 ) = (Power2 ((k + 1 ))))
.

Definition query_entail_wit_2_split_goal_2 :=
forall (l: (@list Z)) (st_l: (@list Z)) (n: Z) (K: Z) (left: Z) (right: Z) (len: Z) (k: Z) (pow: Z)  (PreH1 : ((pow * 2 ) <= len)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= K)) (PreH4 : (K <= 30)) (PreH5 : ((n * K ) <= 1000000)) (PreH6 : (n < (Power2 (K)))) (PreH7 : (0 <= left)) (PreH8 : (left <= right)) (PreH9 : (right < n)) (PreH10 : (len = ((right - left ) + 1 ))) (PreH11 : (0 <= k)) (PreH12 : (k < K)) (PreH13 : (pow = (Power2 (k)))) (PreH14 : (1 <= pow)) (PreH15 : (pow <= len)) (PreH16 : (STBuilt l st_l K n )),
  ((k + 1 ) < K)
.

Definition query_entail_wit_3 :=
(
forall (l: (@list Z)) (st_l: (@list Z)) (st: Z) (n: Z) (K: Z) (left: Z) (right: Z) (len: Z) (k: Z) (pow: Z)  (PreH1 : ((pow * 2 ) > len)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= K)) (PreH4 : (K <= 30)) (PreH5 : ((n * K ) <= 1000000)) (PreH6 : (n < (Power2 (K)))) (PreH7 : (0 <= left)) (PreH8 : (left <= right)) (PreH9 : (right < n)) (PreH10 : (len = ((right - left ) + 1 ))) (PreH11 : (0 <= k)) (PreH12 : (k < K)) (PreH13 : (pow = (Power2 (k)))) (PreH14 : (1 <= pow)) (PreH15 : (pow <= len)) (PreH16 : (STBuilt l st_l K n )),
  (IntArray.full st (n * K ) st_l )
|--
  “ (n <= 100000) ”
  &&  “ (1 <= K) ”
  &&  “ (K <= 30) ”
  &&  “ ((n * K ) <= 1000000) ”
  &&  “ (n < (Power2 (K))) ”
  &&  “ (0 <= left) ”
  &&  “ (left <= right) ”
  &&  “ (right < n) ”
  &&  “ (len = ((right - left ) + 1 )) ”
  &&  “ (0 <= k) ”
  &&  “ (k < K) ”
  &&  “ (pow = (Power2 (k))) ”
  &&  “ (1 <= pow) ”
  &&  “ (pow <= len) ”
  &&  “ (len < (pow * 2 )) ”
  &&  “ (0 <= ((left * K ) + k )) ”
  &&  “ (((left * K ) + k ) < (n * K )) ”
  &&  “ (0 <= ((((right - pow ) + 1 ) * K ) + k )) ”
  &&  “ (((((right - pow ) + 1 ) * K ) + k ) < (n * K )) ”
  &&  “ (STBuilt l st_l K n ) ”
  &&  (IntArray.full st (n * K ) st_l )
) \/
(
forall (l: (@list Z)) (st_l: (@list Z)) (n: Z) (K: Z) (left: Z) (right: Z) (len: Z) (k: Z) (pow: Z)  (PreH1 : ((pow * 2 ) > len)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= K)) (PreH4 : (K <= 30)) (PreH5 : ((n * K ) <= 1000000)) (PreH6 : (n < (Power2 (K)))) (PreH7 : (0 <= left)) (PreH8 : (left <= right)) (PreH9 : (right < n)) (PreH10 : (len = ((right - left ) + 1 ))) (PreH11 : (0 <= k)) (PreH12 : (k < K)) (PreH13 : (pow = (Power2 (k)))) (PreH14 : (1 <= pow)) (PreH15 : (pow <= len)) (PreH16 : (STBuilt l st_l K n )),
  TT && emp 
|--
  “ (((((right - pow ) + 1 ) * K ) + k ) < (n * K )) ”
  &&  “ (0 <= ((((right - pow ) + 1 ) * K ) + k )) ”
  &&  “ (((left * K ) + k ) < (n * K )) ”
  &&  emp
).

Definition query_entail_wit_3_split_goal_1 :=
forall (l: (@list Z)) (st_l: (@list Z)) (n: Z) (K: Z) (left: Z) (right: Z) (len: Z) (k: Z) (pow: Z)  (PreH1 : ((pow * 2 ) > len)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= K)) (PreH4 : (K <= 30)) (PreH5 : ((n * K ) <= 1000000)) (PreH6 : (n < (Power2 (K)))) (PreH7 : (0 <= left)) (PreH8 : (left <= right)) (PreH9 : (right < n)) (PreH10 : (len = ((right - left ) + 1 ))) (PreH11 : (0 <= k)) (PreH12 : (k < K)) (PreH13 : (pow = (Power2 (k)))) (PreH14 : (1 <= pow)) (PreH15 : (pow <= len)) (PreH16 : (STBuilt l st_l K n )),
  (((((right - pow ) + 1 ) * K ) + k ) < (n * K ))
.

Definition query_entail_wit_3_split_goal_2 :=
forall (l: (@list Z)) (st_l: (@list Z)) (n: Z) (K: Z) (left: Z) (right: Z) (len: Z) (k: Z) (pow: Z)  (PreH1 : ((pow * 2 ) > len)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= K)) (PreH4 : (K <= 30)) (PreH5 : ((n * K ) <= 1000000)) (PreH6 : (n < (Power2 (K)))) (PreH7 : (0 <= left)) (PreH8 : (left <= right)) (PreH9 : (right < n)) (PreH10 : (len = ((right - left ) + 1 ))) (PreH11 : (0 <= k)) (PreH12 : (k < K)) (PreH13 : (pow = (Power2 (k)))) (PreH14 : (1 <= pow)) (PreH15 : (pow <= len)) (PreH16 : (STBuilt l st_l K n )),
  (0 <= ((((right - pow ) + 1 ) * K ) + k ))
.

Definition query_entail_wit_3_split_goal_3 :=
forall (l: (@list Z)) (st_l: (@list Z)) (n: Z) (K: Z) (left: Z) (right: Z) (len: Z) (k: Z) (pow: Z)  (PreH1 : ((pow * 2 ) > len)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= K)) (PreH4 : (K <= 30)) (PreH5 : ((n * K ) <= 1000000)) (PreH6 : (n < (Power2 (K)))) (PreH7 : (0 <= left)) (PreH8 : (left <= right)) (PreH9 : (right < n)) (PreH10 : (len = ((right - left ) + 1 ))) (PreH11 : (0 <= k)) (PreH12 : (k < K)) (PreH13 : (pow = (Power2 (k)))) (PreH14 : (1 <= pow)) (PreH15 : (pow <= len)) (PreH16 : (STBuilt l st_l K n )),
  (((left * K ) + k ) < (n * K ))
.

Definition query_return_wit_1 :=
(
forall (l: (@list Z)) (st_l: (@list Z)) (st: Z) (n: Z) (K: Z) (left: Z) (right: Z) (len: Z) (k: Z) (pow: Z)  (PreH1 : ((Znth ((left * K ) + k ) st_l 0) < (Znth ((((right - pow ) + 1 ) * K ) + k ) st_l 0))) (PreH2 : (n <= 100000)) (PreH3 : (1 <= K)) (PreH4 : (K <= 30)) (PreH5 : ((n * K ) <= 1000000)) (PreH6 : (n < (Power2 (K)))) (PreH7 : (0 <= left)) (PreH8 : (left <= right)) (PreH9 : (right < n)) (PreH10 : (len = ((right - left ) + 1 ))) (PreH11 : (0 <= k)) (PreH12 : (k < K)) (PreH13 : (pow = (Power2 (k)))) (PreH14 : (1 <= pow)) (PreH15 : (pow <= len)) (PreH16 : (len < (pow * 2 ))) (PreH17 : (0 <= ((left * K ) + k ))) (PreH18 : (((left * K ) + k ) < (n * K ))) (PreH19 : (0 <= ((((right - pow ) + 1 ) * K ) + k ))) (PreH20 : (((((right - pow ) + 1 ) * K ) + k ) < (n * K ))) (PreH21 : (STBuilt l st_l K n )),
  (IntArray.full st (n * K ) st_l )
|--
  “ (RangeMaxValue l left (right + 1 ) (Znth ((((right - pow ) + 1 ) * K ) + k ) st_l 0) ) ”
  &&  (IntArray.full st (n * K ) st_l )
) \/
(
forall (l: (@list Z)) (st_l: (@list Z)) (n: Z) (K: Z) (left: Z) (right: Z) (len: Z) (k: Z) (pow: Z)  (PreH1 : ((Znth ((left * K ) + k ) st_l 0) < (Znth ((((right - pow ) + 1 ) * K ) + k ) st_l 0))) (PreH2 : (n <= 100000)) (PreH3 : (1 <= K)) (PreH4 : (K <= 30)) (PreH5 : ((n * K ) <= 1000000)) (PreH6 : (n < (Power2 (K)))) (PreH7 : (0 <= left)) (PreH8 : (left <= right)) (PreH9 : (right < n)) (PreH10 : (len = ((right - left ) + 1 ))) (PreH11 : (0 <= k)) (PreH12 : (k < K)) (PreH13 : (pow = (Power2 (k)))) (PreH14 : (1 <= pow)) (PreH15 : (pow <= len)) (PreH16 : (len < (pow * 2 ))) (PreH17 : (0 <= ((left * K ) + k ))) (PreH18 : (((left * K ) + k ) < (n * K ))) (PreH19 : (0 <= ((((right - pow ) + 1 ) * K ) + k ))) (PreH20 : (((((right - pow ) + 1 ) * K ) + k ) < (n * K ))) (PreH21 : (STBuilt l st_l K n )),
  TT && emp 
|--
  “ (RangeMaxValue l left (right + 1 ) (Znth ((((right - pow ) + 1 ) * K ) + k ) st_l 0) ) ”
  &&  emp
).

Definition query_return_wit_1_split_goal_1 :=
forall (l: (@list Z)) (st_l: (@list Z)) (n: Z) (K: Z) (left: Z) (right: Z) (len: Z) (k: Z) (pow: Z)  (PreH1 : ((Znth ((left * K ) + k ) st_l 0) < (Znth ((((right - pow ) + 1 ) * K ) + k ) st_l 0))) (PreH2 : (n <= 100000)) (PreH3 : (1 <= K)) (PreH4 : (K <= 30)) (PreH5 : ((n * K ) <= 1000000)) (PreH6 : (n < (Power2 (K)))) (PreH7 : (0 <= left)) (PreH8 : (left <= right)) (PreH9 : (right < n)) (PreH10 : (len = ((right - left ) + 1 ))) (PreH11 : (0 <= k)) (PreH12 : (k < K)) (PreH13 : (pow = (Power2 (k)))) (PreH14 : (1 <= pow)) (PreH15 : (pow <= len)) (PreH16 : (len < (pow * 2 ))) (PreH17 : (0 <= ((left * K ) + k ))) (PreH18 : (((left * K ) + k ) < (n * K ))) (PreH19 : (0 <= ((((right - pow ) + 1 ) * K ) + k ))) (PreH20 : (((((right - pow ) + 1 ) * K ) + k ) < (n * K ))) (PreH21 : (STBuilt l st_l K n )),
  (RangeMaxValue l left (right + 1 ) (Znth ((((right - pow ) + 1 ) * K ) + k ) st_l 0) )
.

Definition query_return_wit_2 :=
(
forall (l: (@list Z)) (st_l: (@list Z)) (st: Z) (n: Z) (K: Z) (left: Z) (right: Z) (len: Z) (k: Z) (pow: Z)  (PreH1 : ((Znth ((left * K ) + k ) st_l 0) >= (Znth ((((right - pow ) + 1 ) * K ) + k ) st_l 0))) (PreH2 : (n <= 100000)) (PreH3 : (1 <= K)) (PreH4 : (K <= 30)) (PreH5 : ((n * K ) <= 1000000)) (PreH6 : (n < (Power2 (K)))) (PreH7 : (0 <= left)) (PreH8 : (left <= right)) (PreH9 : (right < n)) (PreH10 : (len = ((right - left ) + 1 ))) (PreH11 : (0 <= k)) (PreH12 : (k < K)) (PreH13 : (pow = (Power2 (k)))) (PreH14 : (1 <= pow)) (PreH15 : (pow <= len)) (PreH16 : (len < (pow * 2 ))) (PreH17 : (0 <= ((left * K ) + k ))) (PreH18 : (((left * K ) + k ) < (n * K ))) (PreH19 : (0 <= ((((right - pow ) + 1 ) * K ) + k ))) (PreH20 : (((((right - pow ) + 1 ) * K ) + k ) < (n * K ))) (PreH21 : (STBuilt l st_l K n )),
  (IntArray.full st (n * K ) st_l )
|--
  “ (RangeMaxValue l left (right + 1 ) (Znth ((left * K ) + k ) st_l 0) ) ”
  &&  (IntArray.full st (n * K ) st_l )
) \/
(
forall (l: (@list Z)) (st_l: (@list Z)) (n: Z) (K: Z) (left: Z) (right: Z) (len: Z) (k: Z) (pow: Z)  (PreH1 : ((Znth ((left * K ) + k ) st_l 0) >= (Znth ((((right - pow ) + 1 ) * K ) + k ) st_l 0))) (PreH2 : (n <= 100000)) (PreH3 : (1 <= K)) (PreH4 : (K <= 30)) (PreH5 : ((n * K ) <= 1000000)) (PreH6 : (n < (Power2 (K)))) (PreH7 : (0 <= left)) (PreH8 : (left <= right)) (PreH9 : (right < n)) (PreH10 : (len = ((right - left ) + 1 ))) (PreH11 : (0 <= k)) (PreH12 : (k < K)) (PreH13 : (pow = (Power2 (k)))) (PreH14 : (1 <= pow)) (PreH15 : (pow <= len)) (PreH16 : (len < (pow * 2 ))) (PreH17 : (0 <= ((left * K ) + k ))) (PreH18 : (((left * K ) + k ) < (n * K ))) (PreH19 : (0 <= ((((right - pow ) + 1 ) * K ) + k ))) (PreH20 : (((((right - pow ) + 1 ) * K ) + k ) < (n * K ))) (PreH21 : (STBuilt l st_l K n )),
  TT && emp 
|--
  “ (RangeMaxValue l left (right + 1 ) (Znth ((left * K ) + k ) st_l 0) ) ”
  &&  emp
).

Definition query_return_wit_2_split_goal_1 :=
forall (l: (@list Z)) (st_l: (@list Z)) (n: Z) (K: Z) (left: Z) (right: Z) (len: Z) (k: Z) (pow: Z)  (PreH1 : ((Znth ((left * K ) + k ) st_l 0) >= (Znth ((((right - pow ) + 1 ) * K ) + k ) st_l 0))) (PreH2 : (n <= 100000)) (PreH3 : (1 <= K)) (PreH4 : (K <= 30)) (PreH5 : ((n * K ) <= 1000000)) (PreH6 : (n < (Power2 (K)))) (PreH7 : (0 <= left)) (PreH8 : (left <= right)) (PreH9 : (right < n)) (PreH10 : (len = ((right - left ) + 1 ))) (PreH11 : (0 <= k)) (PreH12 : (k < K)) (PreH13 : (pow = (Power2 (k)))) (PreH14 : (1 <= pow)) (PreH15 : (pow <= len)) (PreH16 : (len < (pow * 2 ))) (PreH17 : (0 <= ((left * K ) + k ))) (PreH18 : (((left * K ) + k ) < (n * K ))) (PreH19 : (0 <= ((((right - pow ) + 1 ) * K ) + k ))) (PreH20 : (((((right - pow ) + 1 ) * K ) + k ) < (n * K ))) (PreH21 : (STBuilt l st_l K n )),
  (RangeMaxValue l left (right + 1 ) (Znth ((left * K ) + k ) st_l 0) )
.

Definition query_partial_solve_wit_1 :=
forall (l: (@list Z)) (st_l: (@list Z)) (st: Z) (n: Z) (K: Z) (left: Z) (right: Z) (len: Z) (k: Z) (pow: Z)  (PreH1 : (n <= 100000)) (PreH2 : (1 <= K)) (PreH3 : (K <= 30)) (PreH4 : ((n * K ) <= 1000000)) (PreH5 : (n < (Power2 (K)))) (PreH6 : (0 <= left)) (PreH7 : (left <= right)) (PreH8 : (right < n)) (PreH9 : (len = ((right - left ) + 1 ))) (PreH10 : (0 <= k)) (PreH11 : (k < K)) (PreH12 : (pow = (Power2 (k)))) (PreH13 : (1 <= pow)) (PreH14 : (pow <= len)) (PreH15 : (len < (pow * 2 ))) (PreH16 : (0 <= ((left * K ) + k ))) (PreH17 : (((left * K ) + k ) < (n * K ))) (PreH18 : (0 <= ((((right - pow ) + 1 ) * K ) + k ))) (PreH19 : (((((right - pow ) + 1 ) * K ) + k ) < (n * K ))) (PreH20 : (STBuilt l st_l K n )),
  (IntArray.full st (n * K ) st_l )
|--
  “ (n <= 100000) ”
  &&  “ (1 <= K) ”
  &&  “ (K <= 30) ”
  &&  “ ((n * K ) <= 1000000) ”
  &&  “ (n < (Power2 (K))) ”
  &&  “ (0 <= left) ”
  &&  “ (left <= right) ”
  &&  “ (right < n) ”
  &&  “ (len = ((right - left ) + 1 )) ”
  &&  “ (0 <= k) ”
  &&  “ (k < K) ”
  &&  “ (pow = (Power2 (k))) ”
  &&  “ (1 <= pow) ”
  &&  “ (pow <= len) ”
  &&  “ (len < (pow * 2 )) ”
  &&  “ (0 <= ((left * K ) + k )) ”
  &&  “ (((left * K ) + k ) < (n * K )) ”
  &&  “ (0 <= ((((right - pow ) + 1 ) * K ) + k )) ”
  &&  “ (((((right - pow ) + 1 ) * K ) + k ) < (n * K )) ”
  &&  “ (STBuilt l st_l K n ) ”
  &&  (((st + (((left * K ) + k ) * sizeof(INT)))) # Int  |-> (Znth ((left * K ) + k ) st_l 0))
  **  (IntArray.missing_i st ((left * K ) + k ) 0 (n * K ) st_l )
.

Definition query_partial_solve_wit_2 :=
forall (l: (@list Z)) (st_l: (@list Z)) (st: Z) (n: Z) (K: Z) (left: Z) (right: Z) (len: Z) (k: Z) (pow: Z)  (PreH1 : (n <= 100000)) (PreH2 : (1 <= K)) (PreH3 : (K <= 30)) (PreH4 : ((n * K ) <= 1000000)) (PreH5 : (n < (Power2 (K)))) (PreH6 : (0 <= left)) (PreH7 : (left <= right)) (PreH8 : (right < n)) (PreH9 : (len = ((right - left ) + 1 ))) (PreH10 : (0 <= k)) (PreH11 : (k < K)) (PreH12 : (pow = (Power2 (k)))) (PreH13 : (1 <= pow)) (PreH14 : (pow <= len)) (PreH15 : (len < (pow * 2 ))) (PreH16 : (0 <= ((left * K ) + k ))) (PreH17 : (((left * K ) + k ) < (n * K ))) (PreH18 : (0 <= ((((right - pow ) + 1 ) * K ) + k ))) (PreH19 : (((((right - pow ) + 1 ) * K ) + k ) < (n * K ))) (PreH20 : (STBuilt l st_l K n )),
  (IntArray.full st (n * K ) st_l )
|--
  “ (n <= 100000) ”
  &&  “ (1 <= K) ”
  &&  “ (K <= 30) ”
  &&  “ ((n * K ) <= 1000000) ”
  &&  “ (n < (Power2 (K))) ”
  &&  “ (0 <= left) ”
  &&  “ (left <= right) ”
  &&  “ (right < n) ”
  &&  “ (len = ((right - left ) + 1 )) ”
  &&  “ (0 <= k) ”
  &&  “ (k < K) ”
  &&  “ (pow = (Power2 (k))) ”
  &&  “ (1 <= pow) ”
  &&  “ (pow <= len) ”
  &&  “ (len < (pow * 2 )) ”
  &&  “ (0 <= ((left * K ) + k )) ”
  &&  “ (((left * K ) + k ) < (n * K )) ”
  &&  “ (0 <= ((((right - pow ) + 1 ) * K ) + k )) ”
  &&  “ (((((right - pow ) + 1 ) * K ) + k ) < (n * K )) ”
  &&  “ (STBuilt l st_l K n ) ”
  &&  (((st + (((((right - pow ) + 1 ) * K ) + k ) * sizeof(INT)))) # Int  |-> (Znth ((((right - pow ) + 1 ) * K ) + k ) st_l 0))
  **  (IntArray.missing_i st ((((right - pow ) + 1 ) * K ) + k ) 0 (n * K ) st_l )
.

Module Type VC_Correct.


Axiom proof_of_build_safety_wit_1 : build_safety_wit_1.
Axiom proof_of_build_safety_wit_2 : build_safety_wit_2.
Axiom proof_of_build_safety_wit_3 : build_safety_wit_3.
Axiom proof_of_build_safety_wit_4 : build_safety_wit_4.
Axiom proof_of_build_safety_wit_5 : build_safety_wit_5.
Axiom proof_of_build_safety_wit_6 : build_safety_wit_6.
Axiom proof_of_build_safety_wit_7 : build_safety_wit_7.
Axiom proof_of_build_safety_wit_8 : build_safety_wit_8.
Axiom proof_of_build_safety_wit_9 : build_safety_wit_9.
Axiom proof_of_build_safety_wit_10 : build_safety_wit_10.
Axiom proof_of_build_safety_wit_11 : build_safety_wit_11.
Axiom proof_of_build_safety_wit_12 : build_safety_wit_12.
Axiom proof_of_build_safety_wit_13 : build_safety_wit_13.
Axiom proof_of_build_safety_wit_14 : build_safety_wit_14.
Axiom proof_of_build_safety_wit_15 : build_safety_wit_15.
Axiom proof_of_build_safety_wit_16 : build_safety_wit_16.
Axiom proof_of_build_safety_wit_17 : build_safety_wit_17.
Axiom proof_of_build_safety_wit_18 : build_safety_wit_18.
Axiom proof_of_build_safety_wit_19 : build_safety_wit_19.
Axiom proof_of_build_safety_wit_20 : build_safety_wit_20.
Axiom proof_of_build_safety_wit_21 : build_safety_wit_21.
Axiom proof_of_build_safety_wit_22 : build_safety_wit_22.
Axiom proof_of_build_safety_wit_23 : build_safety_wit_23.
Axiom proof_of_build_safety_wit_24 : build_safety_wit_24.
Axiom proof_of_build_safety_wit_25 : build_safety_wit_25.
Axiom proof_of_build_safety_wit_26 : build_safety_wit_26.
Axiom proof_of_build_safety_wit_27 : build_safety_wit_27.
Axiom proof_of_build_safety_wit_28 : build_safety_wit_28.
Axiom proof_of_build_safety_wit_29 : build_safety_wit_29.
Axiom proof_of_build_safety_wit_30 : build_safety_wit_30.
Axiom proof_of_build_safety_wit_31 : build_safety_wit_31.
Axiom proof_of_build_safety_wit_32 : build_safety_wit_32.
Axiom proof_of_build_safety_wit_33 : build_safety_wit_33.
Axiom proof_of_build_safety_wit_34 : build_safety_wit_34.
Axiom proof_of_build_safety_wit_35 : build_safety_wit_35.
Axiom proof_of_build_entail_wit_1 : build_entail_wit_1.
Axiom proof_of_build_entail_wit_2 : build_entail_wit_2.
Axiom proof_of_build_entail_wit_3 : build_entail_wit_3.
Axiom proof_of_build_entail_wit_4 : build_entail_wit_4.
Axiom proof_of_build_entail_wit_5 : build_entail_wit_5.
Axiom proof_of_build_entail_wit_6 : build_entail_wit_6.
Axiom proof_of_build_entail_wit_7 : build_entail_wit_7.
Axiom proof_of_build_entail_wit_8 : build_entail_wit_8.
Axiom proof_of_build_entail_wit_9_1 : build_entail_wit_9_1.
Axiom proof_of_build_entail_wit_9_2 : build_entail_wit_9_2.
Axiom proof_of_build_entail_wit_10 : build_entail_wit_10.
Axiom proof_of_build_return_wit_1 : build_return_wit_1.
Axiom proof_of_build_partial_solve_wit_1 : build_partial_solve_wit_1.
Axiom proof_of_build_partial_solve_wit_2 : build_partial_solve_wit_2.
Axiom proof_of_build_partial_solve_wit_3 : build_partial_solve_wit_3.
Axiom proof_of_build_partial_solve_wit_4 : build_partial_solve_wit_4.
Axiom proof_of_build_partial_solve_wit_5 : build_partial_solve_wit_5.
Axiom proof_of_build_partial_solve_wit_6 : build_partial_solve_wit_6.
Axiom proof_of_build_partial_solve_wit_7 : build_partial_solve_wit_7.
Axiom proof_of_query_safety_wit_1 : query_safety_wit_1.
Axiom proof_of_query_safety_wit_2 : query_safety_wit_2.
Axiom proof_of_query_safety_wit_3 : query_safety_wit_3.
Axiom proof_of_query_safety_wit_4 : query_safety_wit_4.
Axiom proof_of_query_safety_wit_5 : query_safety_wit_5.
Axiom proof_of_query_safety_wit_6 : query_safety_wit_6.
Axiom proof_of_query_safety_wit_7 : query_safety_wit_7.
Axiom proof_of_query_safety_wit_8 : query_safety_wit_8.
Axiom proof_of_query_safety_wit_9 : query_safety_wit_9.
Axiom proof_of_query_safety_wit_10 : query_safety_wit_10.
Axiom proof_of_query_safety_wit_11 : query_safety_wit_11.
Axiom proof_of_query_safety_wit_12 : query_safety_wit_12.
Axiom proof_of_query_safety_wit_13 : query_safety_wit_13.
Axiom proof_of_query_safety_wit_14 : query_safety_wit_14.
Axiom proof_of_query_safety_wit_15 : query_safety_wit_15.
Axiom proof_of_query_safety_wit_16 : query_safety_wit_16.
Axiom proof_of_query_safety_wit_17 : query_safety_wit_17.
Axiom proof_of_query_safety_wit_18 : query_safety_wit_18.
Axiom proof_of_query_entail_wit_1 : query_entail_wit_1.
Axiom proof_of_query_entail_wit_2 : query_entail_wit_2.
Axiom proof_of_query_entail_wit_3 : query_entail_wit_3.
Axiom proof_of_query_return_wit_1 : query_return_wit_1.
Axiom proof_of_query_return_wit_2 : query_return_wit_2.
Axiom proof_of_query_partial_solve_wit_1 : query_partial_solve_wit_1.
Axiom proof_of_query_partial_solve_wit_2 : query_partial_solve_wit_2.

End VC_Correct.
