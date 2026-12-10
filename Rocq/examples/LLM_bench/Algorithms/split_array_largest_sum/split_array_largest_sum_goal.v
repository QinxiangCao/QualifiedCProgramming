From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Algorithms.split_array_largest_sum.split_array_largest_sum_lib.
Local Open Scope sac.

Module Specs.
Module splitArrayLargestSum.
Definition default : naive_C_Rules.Spec ([ * i32; i32; i32], i32)%ctype :=
  fun F =>
ALL (l: (@list Z)),
HoareFun ([ * i32; i32; i32], i32)%ctype
  (fun '((_ as arr), ((_ as n), (_ as m))) =>
  (EX (ans: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= n) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ ((@Forall Z) (Z.le (0)) l ) ”
  &&  “ ((@Forall Z) (Z.gt (100000000)) l ) ”
  &&  “ ((sum (l)) <= 1000000000) ”
  &&  “ (MinimizedMaxSegmentSum l m ans ) ”
  &&  “ (0 <= ans) ”
  &&  “ (ans <= 1000000000) ”
  &&  (IntArray.full arr n l )))
  (fun '((_ as arr), ((_ as n), (_ as m))) retval =>
  (“ (MinimizedMaxSegmentSum l m retval ) ”
  &&  (IntArray.full arr n l )))
  F.
End splitArrayLargestSum.
Module check.
Definition default : naive_C_Rules.Spec ([ * i32; i32; i32; i32], i32)%ctype :=
  fun F =>
ALL (l: (@list Z)),
HoareFun ([ * i32; i32; i32; i32], i32)%ctype
  (fun '((_ as arr), ((_ as n), ((_ as m), (_ as cap)))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= n) ”
  &&  “ (0 <= cap) ”
  &&  “ (cap <= 1000000000) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ ((@Forall Z) (Z.le (0)) l ) ”
  &&  “ ((@Forall Z) (Z.gt (100000000)) l ) ”
  &&  (IntArray.full arr n l )))
  (fun '((_ as arr), ((_ as n), ((_ as m), (_ as cap)))) retval =>
  (“ (0 <= retval) ”
  &&  “ (retval <= 1) ”
  &&  “ ((retval = 1) -> (SplitFeasible l m cap )) ”
  &&  “ ((retval = 0) -> (SplitInfeasible l m cap )) ”
  &&  (IntArray.full arr n l )))
  F.
End check.
End Specs.

Module FnPtrSpec.
Module splitArrayLargestSum.
Definition default : Assertion :=
  func_ptr_spec ( &( "splitArrayLargestSum" ) ) Specs.splitArrayLargestSum.default.
End splitArrayLargestSum.
Module check.
Definition default : Assertion :=
  func_ptr_spec ( &( "check" ) ) Specs.check.default.
End check.
End FnPtrSpec.

(*----- Function check -----*)

Definition check_safety_wit_1 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (m: Z) (cap: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= m)) (PreH4 : (m <= n)) (PreH5 : (0 <= cap)) (PreH6 : (cap <= 1000000000)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : ((@Forall Z) (Z.le (0)) l )) (PreH9 : ((@Forall Z) (Z.gt (100000000)) l )),
  ((( &( "cnt" ) )) # Int  |->_)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  (IntArray.full arr n l )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition check_safety_wit_2 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (m: Z) (cap: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= m)) (PreH4 : (m <= n)) (PreH5 : (0 <= cap)) (PreH6 : (cap <= 1000000000)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : ((@Forall Z) (Z.le (0)) l )) (PreH9 : ((@Forall Z) (Z.gt (100000000)) l )),
  ((( &( "cur" ) )) # Int  |->_)
  **  ((( &( "cnt" ) )) # Int  |-> 1)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  (IntArray.full arr n l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition check_safety_wit_3 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (m: Z) (cap: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= m)) (PreH4 : (m <= n)) (PreH5 : (0 <= cap)) (PreH6 : (cap <= 1000000000)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : ((@Forall Z) (Z.le (0)) l )) (PreH9 : ((@Forall Z) (Z.gt (100000000)) l )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "cur" ) )) # Int  |-> 0)
  **  ((( &( "cnt" ) )) # Int  |-> 1)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  (IntArray.full arr n l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition check_safety_wit_4 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (m: Z) (cap: Z) (i: Z) (cnt: Z) (cur: Z)  (PreH1 : ((Znth i l 0) > cap)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= m)) (PreH6 : (m <= n)) (PreH7 : (0 <= cap)) (PreH8 : (cap <= 1000000000)) (PreH9 : (((@Zlength Z) (l)) = n)) (PreH10 : ((@Forall Z) (Z.le (0)) l )) (PreH11 : ((@Forall Z) (Z.gt (100000000)) l )) (PreH12 : (0 <= i)) (PreH13 : (i <= n)) (PreH14 : (1 <= cnt)) (PreH15 : (cnt <= (i + 1 ))) (PreH16 : (0 <= cur)) (PreH17 : (cur <= cap)) (PreH18 : (SplitProgress ((@sublist Z) (0) (i) (l)) cap cnt cur )),
  (IntArray.full arr n l )
  **  ((( &( "x" ) )) # Int  |-> (Znth i l 0))
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  ((( &( "cur" ) )) # Int  |-> cur)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition check_safety_wit_5 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (m: Z) (cap: Z) (i: Z) (cnt: Z) (cur: Z)  (PreH1 : ((Znth i l 0) <= cap)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= m)) (PreH6 : (m <= n)) (PreH7 : (0 <= cap)) (PreH8 : (cap <= 1000000000)) (PreH9 : (((@Zlength Z) (l)) = n)) (PreH10 : ((@Forall Z) (Z.le (0)) l )) (PreH11 : ((@Forall Z) (Z.gt (100000000)) l )) (PreH12 : (0 <= i)) (PreH13 : (i <= n)) (PreH14 : (1 <= cnt)) (PreH15 : (cnt <= (i + 1 ))) (PreH16 : (0 <= cur)) (PreH17 : (cur <= cap)) (PreH18 : (SplitProgress ((@sublist Z) (0) (i) (l)) cap cnt cur )),
  (IntArray.full arr n l )
  **  ((( &( "x" ) )) # Int  |-> (Znth i l 0))
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  ((( &( "cur" ) )) # Int  |-> cur)
|--
  “ ((cur + (Znth i l 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (cur + (Znth i l 0) )) ”
.

Definition check_safety_wit_6 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (m: Z) (cap: Z) (i: Z) (cnt: Z) (cur: Z)  (PreH1 : ((cur + (Znth i l 0) ) > cap)) (PreH2 : ((Znth i l 0) <= cap)) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (1 <= m)) (PreH7 : (m <= n)) (PreH8 : (0 <= cap)) (PreH9 : (cap <= 1000000000)) (PreH10 : (((@Zlength Z) (l)) = n)) (PreH11 : ((@Forall Z) (Z.le (0)) l )) (PreH12 : ((@Forall Z) (Z.gt (100000000)) l )) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : (1 <= cnt)) (PreH16 : (cnt <= (i + 1 ))) (PreH17 : (0 <= cur)) (PreH18 : (cur <= cap)) (PreH19 : (SplitProgress ((@sublist Z) (0) (i) (l)) cap cnt cur )),
  (IntArray.full arr n l )
  **  ((( &( "x" ) )) # Int  |-> (Znth i l 0))
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  ((( &( "cur" ) )) # Int  |-> cur)
|--
  “ ((cnt + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (cnt + 1 )) ”
.

Definition check_safety_wit_7 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (m: Z) (cap: Z) (i: Z) (cnt: Z) (cur: Z)  (PreH1 : ((cur + (Znth i l 0) ) > cap)) (PreH2 : ((Znth i l 0) <= cap)) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (1 <= m)) (PreH7 : (m <= n)) (PreH8 : (0 <= cap)) (PreH9 : (cap <= 1000000000)) (PreH10 : (((@Zlength Z) (l)) = n)) (PreH11 : ((@Forall Z) (Z.le (0)) l )) (PreH12 : ((@Forall Z) (Z.gt (100000000)) l )) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : (1 <= cnt)) (PreH16 : (cnt <= (i + 1 ))) (PreH17 : (0 <= cur)) (PreH18 : (cur <= cap)) (PreH19 : (SplitProgress ((@sublist Z) (0) (i) (l)) cap cnt cur )),
  (IntArray.full arr n l )
  **  ((( &( "x" ) )) # Int  |-> (Znth i l 0))
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  ((( &( "cur" ) )) # Int  |-> cur)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition check_safety_wit_8 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (m: Z) (cap: Z) (i: Z) (cnt: Z) (cur: Z)  (PreH1 : ((cur + (Znth i l 0) ) <= cap)) (PreH2 : ((Znth i l 0) <= cap)) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (1 <= m)) (PreH7 : (m <= n)) (PreH8 : (0 <= cap)) (PreH9 : (cap <= 1000000000)) (PreH10 : (((@Zlength Z) (l)) = n)) (PreH11 : ((@Forall Z) (Z.le (0)) l )) (PreH12 : ((@Forall Z) (Z.gt (100000000)) l )) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : (1 <= cnt)) (PreH16 : (cnt <= (i + 1 ))) (PreH17 : (0 <= cur)) (PreH18 : (cur <= cap)) (PreH19 : (SplitProgress ((@sublist Z) (0) (i) (l)) cap cnt cur )),
  (IntArray.full arr n l )
  **  ((( &( "x" ) )) # Int  |-> (Znth i l 0))
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  ((( &( "cur" ) )) # Int  |-> cur)
|--
  “ ((cur + (Znth i l 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (cur + (Znth i l 0) )) ”
.

Definition check_safety_wit_9 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (m: Z) (cap: Z) (i: Z) (cnt: Z) (cur: Z)  (PreH1 : ((cur + (Znth i l 0) ) > cap)) (PreH2 : ((Znth i l 0) <= cap)) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (1 <= m)) (PreH7 : (m <= n)) (PreH8 : (0 <= cap)) (PreH9 : (cap <= 1000000000)) (PreH10 : (((@Zlength Z) (l)) = n)) (PreH11 : ((@Forall Z) (Z.le (0)) l )) (PreH12 : ((@Forall Z) (Z.gt (100000000)) l )) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : (1 <= cnt)) (PreH16 : (cnt <= (i + 1 ))) (PreH17 : (0 <= cur)) (PreH18 : (cur <= cap)) (PreH19 : (SplitProgress ((@sublist Z) (0) (i) (l)) cap cnt cur )),
  (IntArray.full arr n l )
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cnt" ) )) # Int  |-> (cnt + 1 ))
  **  ((( &( "cur" ) )) # Int  |-> (Znth i l 0))
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition check_safety_wit_10 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (m: Z) (cap: Z) (i: Z) (cnt: Z) (cur: Z)  (PreH1 : ((cur + (Znth i l 0) ) > cap)) (PreH2 : ((Znth i l 0) <= cap)) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (1 <= m)) (PreH7 : (m <= n)) (PreH8 : (0 <= cap)) (PreH9 : (cap <= 1000000000)) (PreH10 : (((@Zlength Z) (l)) = n)) (PreH11 : ((@Forall Z) (Z.le (0)) l )) (PreH12 : ((@Forall Z) (Z.gt (100000000)) l )) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : (1 <= cnt)) (PreH16 : (cnt <= (i + 1 ))) (PreH17 : (0 <= cur)) (PreH18 : (cur <= cap)) (PreH19 : (SplitProgress ((@sublist Z) (0) (i) (l)) cap cnt cur )),
  (IntArray.full arr n l )
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cnt" ) )) # Int  |-> (cnt + 1 ))
  **  ((( &( "cur" ) )) # Int  |-> (Znth i l 0))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition check_safety_wit_11 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (m: Z) (cap: Z) (i: Z) (cnt: Z) (cur: Z)  (PreH1 : ((cur + (Znth i l 0) ) <= cap)) (PreH2 : ((Znth i l 0) <= cap)) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (1 <= m)) (PreH7 : (m <= n)) (PreH8 : (0 <= cap)) (PreH9 : (cap <= 1000000000)) (PreH10 : (((@Zlength Z) (l)) = n)) (PreH11 : ((@Forall Z) (Z.le (0)) l )) (PreH12 : ((@Forall Z) (Z.gt (100000000)) l )) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : (1 <= cnt)) (PreH16 : (cnt <= (i + 1 ))) (PreH17 : (0 <= cur)) (PreH18 : (cur <= cap)) (PreH19 : (SplitProgress ((@sublist Z) (0) (i) (l)) cap cnt cur )),
  (IntArray.full arr n l )
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  ((( &( "cur" ) )) # Int  |-> (cur + (Znth i l 0) ))
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition check_safety_wit_12 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (m: Z) (cap: Z) (i: Z) (cnt: Z) (cur: Z)  (PreH1 : ((cur + (Znth i l 0) ) <= cap)) (PreH2 : ((Znth i l 0) <= cap)) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (1 <= m)) (PreH7 : (m <= n)) (PreH8 : (0 <= cap)) (PreH9 : (cap <= 1000000000)) (PreH10 : (((@Zlength Z) (l)) = n)) (PreH11 : ((@Forall Z) (Z.le (0)) l )) (PreH12 : ((@Forall Z) (Z.gt (100000000)) l )) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : (1 <= cnt)) (PreH16 : (cnt <= (i + 1 ))) (PreH17 : (0 <= cur)) (PreH18 : (cur <= cap)) (PreH19 : (SplitProgress ((@sublist Z) (0) (i) (l)) cap cnt cur )),
  (IntArray.full arr n l )
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  ((( &( "cur" ) )) # Int  |-> (cur + (Znth i l 0) ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition check_safety_wit_13 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (m: Z) (cap: Z) (i: Z) (cnt: Z) (cur: Z)  (PreH1 : (cnt <= m)) (PreH2 : (i >= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= m)) (PreH6 : (m <= n)) (PreH7 : (0 <= cap)) (PreH8 : (cap <= 1000000000)) (PreH9 : (((@Zlength Z) (l)) = n)) (PreH10 : ((@Forall Z) (Z.le (0)) l )) (PreH11 : ((@Forall Z) (Z.gt (100000000)) l )) (PreH12 : (0 <= i)) (PreH13 : (i <= n)) (PreH14 : (1 <= cnt)) (PreH15 : (cnt <= (i + 1 ))) (PreH16 : (0 <= cur)) (PreH17 : (cur <= cap)) (PreH18 : (SplitProgress ((@sublist Z) (0) (i) (l)) cap cnt cur )),
  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  (IntArray.full arr n l )
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  ((( &( "cur" ) )) # Int  |-> cur)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition check_safety_wit_14 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (m: Z) (cap: Z) (i: Z) (cnt: Z) (cur: Z)  (PreH1 : (cnt > m)) (PreH2 : (i >= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= m)) (PreH6 : (m <= n)) (PreH7 : (0 <= cap)) (PreH8 : (cap <= 1000000000)) (PreH9 : (((@Zlength Z) (l)) = n)) (PreH10 : ((@Forall Z) (Z.le (0)) l )) (PreH11 : ((@Forall Z) (Z.gt (100000000)) l )) (PreH12 : (0 <= i)) (PreH13 : (i <= n)) (PreH14 : (1 <= cnt)) (PreH15 : (cnt <= (i + 1 ))) (PreH16 : (0 <= cur)) (PreH17 : (cur <= cap)) (PreH18 : (SplitProgress ((@sublist Z) (0) (i) (l)) cap cnt cur )),
  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  (IntArray.full arr n l )
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  ((( &( "cur" ) )) # Int  |-> cur)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition check_entail_wit_1 :=
(
forall (l: (@list Z)) (arr: Z) (n: Z) (m: Z) (cap: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= m)) (PreH4 : (m <= n)) (PreH5 : (0 <= cap)) (PreH6 : (cap <= 1000000000)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : ((@Forall Z) (Z.le (0)) l )) (PreH9 : ((@Forall Z) (Z.gt (100000000)) l )),
  (IntArray.full arr n l )
|--
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= n) ”
  &&  “ (0 <= cap) ”
  &&  “ (cap <= 1000000000) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ ((@Forall Z) (Z.le (0)) l ) ”
  &&  “ ((@Forall Z) (Z.gt (100000000)) l ) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= (0 + 1 )) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= cap) ”
  &&  “ (SplitProgress ((@sublist Z) (0) (0) (l)) cap 1 0 ) ”
  &&  (IntArray.full arr n l )
) \/
(
forall (l: (@list Z)) (n: Z) (m: Z) (cap: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= m)) (PreH4 : (m <= n)) (PreH5 : (0 <= cap)) (PreH6 : (cap <= 1000000000)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : ((@Forall Z) (Z.le (0)) l )) (PreH9 : ((@Forall Z) (Z.gt (100000000)) l )),
  TT && emp 
|--
  “ (SplitProgress ((@sublist Z) (0) (0) (l)) cap 1 0 ) ”
  &&  emp
).

Definition check_entail_wit_1_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (m: Z) (cap: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= m)) (PreH4 : (m <= n)) (PreH5 : (0 <= cap)) (PreH6 : (cap <= 1000000000)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : ((@Forall Z) (Z.le (0)) l )) (PreH9 : ((@Forall Z) (Z.gt (100000000)) l )),
  (SplitProgress ((@sublist Z) (0) (0) (l)) cap 1 0 )
.

Definition check_entail_wit_2_1 :=
(
forall (l: (@list Z)) (arr: Z) (n: Z) (m: Z) (cap: Z) (i: Z) (cnt: Z) (cur: Z)  (PreH1 : ((cur + (Znth i l 0) ) > cap)) (PreH2 : ((Znth i l 0) <= cap)) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (1 <= m)) (PreH7 : (m <= n)) (PreH8 : (0 <= cap)) (PreH9 : (cap <= 1000000000)) (PreH10 : (((@Zlength Z) (l)) = n)) (PreH11 : ((@Forall Z) (Z.le (0)) l )) (PreH12 : ((@Forall Z) (Z.gt (100000000)) l )) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : (1 <= cnt)) (PreH16 : (cnt <= (i + 1 ))) (PreH17 : (0 <= cur)) (PreH18 : (cur <= cap)) (PreH19 : (SplitProgress ((@sublist Z) (0) (i) (l)) cap cnt cur )),
  (IntArray.full arr n l )
|--
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= n) ”
  &&  “ (0 <= cap) ”
  &&  “ (cap <= 1000000000) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ ((@Forall Z) (Z.le (0)) l ) ”
  &&  “ ((@Forall Z) (Z.gt (100000000)) l ) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (1 <= (cnt + 1 )) ”
  &&  “ ((cnt + 1 ) <= ((i + 1 ) + 1 )) ”
  &&  “ (0 <= (Znth i l 0)) ”
  &&  “ ((Znth i l 0) <= cap) ”
  &&  “ (SplitProgress ((@sublist Z) (0) ((i + 1 )) (l)) cap (cnt + 1 ) (Znth i l 0) ) ”
  &&  (IntArray.full arr n l )
) \/
(
forall (l: (@list Z)) (n: Z) (m: Z) (cap: Z) (i: Z) (cnt: Z) (cur: Z)  (PreH1 : ((cur + (Znth i l 0) ) > cap)) (PreH2 : ((Znth i l 0) <= cap)) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (1 <= m)) (PreH7 : (m <= n)) (PreH8 : (0 <= cap)) (PreH9 : (cap <= 1000000000)) (PreH10 : (((@Zlength Z) (l)) = n)) (PreH11 : ((@Forall Z) (Z.le (0)) l )) (PreH12 : ((@Forall Z) (Z.gt (100000000)) l )) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : (1 <= cnt)) (PreH16 : (cnt <= (i + 1 ))) (PreH17 : (0 <= cur)) (PreH18 : (cur <= cap)) (PreH19 : (SplitProgress ((@sublist Z) (0) (i) (l)) cap cnt cur )),
  TT && emp 
|--
  “ (SplitProgress ((@sublist Z) (0) ((i + 1 )) (l)) cap (cnt + 1 ) (Znth i l 0) ) ”
  &&  emp
).

Definition check_entail_wit_2_1_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (m: Z) (cap: Z) (i: Z) (cnt: Z) (cur: Z)  (PreH1 : ((cur + (Znth i l 0) ) > cap)) (PreH2 : ((Znth i l 0) <= cap)) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (1 <= m)) (PreH7 : (m <= n)) (PreH8 : (0 <= cap)) (PreH9 : (cap <= 1000000000)) (PreH10 : (((@Zlength Z) (l)) = n)) (PreH11 : ((@Forall Z) (Z.le (0)) l )) (PreH12 : ((@Forall Z) (Z.gt (100000000)) l )) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : (1 <= cnt)) (PreH16 : (cnt <= (i + 1 ))) (PreH17 : (0 <= cur)) (PreH18 : (cur <= cap)) (PreH19 : (SplitProgress ((@sublist Z) (0) (i) (l)) cap cnt cur )),
  (SplitProgress ((@sublist Z) (0) ((i + 1 )) (l)) cap (cnt + 1 ) (Znth i l 0) )
.

Definition check_entail_wit_2_2 :=
(
forall (l: (@list Z)) (arr: Z) (n: Z) (m: Z) (cap: Z) (i: Z) (cnt: Z) (cur: Z)  (PreH1 : ((cur + (Znth i l 0) ) <= cap)) (PreH2 : ((Znth i l 0) <= cap)) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (1 <= m)) (PreH7 : (m <= n)) (PreH8 : (0 <= cap)) (PreH9 : (cap <= 1000000000)) (PreH10 : (((@Zlength Z) (l)) = n)) (PreH11 : ((@Forall Z) (Z.le (0)) l )) (PreH12 : ((@Forall Z) (Z.gt (100000000)) l )) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : (1 <= cnt)) (PreH16 : (cnt <= (i + 1 ))) (PreH17 : (0 <= cur)) (PreH18 : (cur <= cap)) (PreH19 : (SplitProgress ((@sublist Z) (0) (i) (l)) cap cnt cur )),
  (IntArray.full arr n l )
|--
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= n) ”
  &&  “ (0 <= cap) ”
  &&  “ (cap <= 1000000000) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ ((@Forall Z) (Z.le (0)) l ) ”
  &&  “ ((@Forall Z) (Z.gt (100000000)) l ) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (1 <= cnt) ”
  &&  “ (cnt <= ((i + 1 ) + 1 )) ”
  &&  “ (0 <= (cur + (Znth i l 0) )) ”
  &&  “ ((cur + (Znth i l 0) ) <= cap) ”
  &&  “ (SplitProgress ((@sublist Z) (0) ((i + 1 )) (l)) cap cnt (cur + (Znth i l 0) ) ) ”
  &&  (IntArray.full arr n l )
) \/
(
forall (l: (@list Z)) (n: Z) (m: Z) (cap: Z) (i: Z) (cnt: Z) (cur: Z)  (PreH1 : ((cur + (Znth i l 0) ) <= cap)) (PreH2 : ((Znth i l 0) <= cap)) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (1 <= m)) (PreH7 : (m <= n)) (PreH8 : (0 <= cap)) (PreH9 : (cap <= 1000000000)) (PreH10 : (((@Zlength Z) (l)) = n)) (PreH11 : ((@Forall Z) (Z.le (0)) l )) (PreH12 : ((@Forall Z) (Z.gt (100000000)) l )) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : (1 <= cnt)) (PreH16 : (cnt <= (i + 1 ))) (PreH17 : (0 <= cur)) (PreH18 : (cur <= cap)) (PreH19 : (SplitProgress ((@sublist Z) (0) (i) (l)) cap cnt cur )),
  TT && emp 
|--
  “ (SplitProgress ((@sublist Z) (0) ((i + 1 )) (l)) cap cnt (cur + (Znth i l 0) ) ) ”
  &&  “ (0 <= (cur + (Znth i l 0) )) ”
  &&  emp
).

Definition check_entail_wit_2_2_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (m: Z) (cap: Z) (i: Z) (cnt: Z) (cur: Z)  (PreH1 : ((cur + (Znth i l 0) ) <= cap)) (PreH2 : ((Znth i l 0) <= cap)) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (1 <= m)) (PreH7 : (m <= n)) (PreH8 : (0 <= cap)) (PreH9 : (cap <= 1000000000)) (PreH10 : (((@Zlength Z) (l)) = n)) (PreH11 : ((@Forall Z) (Z.le (0)) l )) (PreH12 : ((@Forall Z) (Z.gt (100000000)) l )) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : (1 <= cnt)) (PreH16 : (cnt <= (i + 1 ))) (PreH17 : (0 <= cur)) (PreH18 : (cur <= cap)) (PreH19 : (SplitProgress ((@sublist Z) (0) (i) (l)) cap cnt cur )),
  (SplitProgress ((@sublist Z) (0) ((i + 1 )) (l)) cap cnt (cur + (Znth i l 0) ) )
.

Definition check_entail_wit_2_2_split_goal_2 :=
forall (l: (@list Z)) (n: Z) (m: Z) (cap: Z) (i: Z) (cnt: Z) (cur: Z)  (PreH1 : ((cur + (Znth i l 0) ) <= cap)) (PreH2 : ((Znth i l 0) <= cap)) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (1 <= m)) (PreH7 : (m <= n)) (PreH8 : (0 <= cap)) (PreH9 : (cap <= 1000000000)) (PreH10 : (((@Zlength Z) (l)) = n)) (PreH11 : ((@Forall Z) (Z.le (0)) l )) (PreH12 : ((@Forall Z) (Z.gt (100000000)) l )) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : (1 <= cnt)) (PreH16 : (cnt <= (i + 1 ))) (PreH17 : (0 <= cur)) (PreH18 : (cur <= cap)) (PreH19 : (SplitProgress ((@sublist Z) (0) (i) (l)) cap cnt cur )),
  (0 <= (cur + (Znth i l 0) ))
.

Definition check_return_wit_1 :=
(
forall (l: (@list Z)) (arr: Z) (n: Z) (m: Z) (cap: Z) (i: Z) (cnt: Z) (cur: Z)  (PreH1 : (cnt > m)) (PreH2 : (i >= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= m)) (PreH6 : (m <= n)) (PreH7 : (0 <= cap)) (PreH8 : (cap <= 1000000000)) (PreH9 : (((@Zlength Z) (l)) = n)) (PreH10 : ((@Forall Z) (Z.le (0)) l )) (PreH11 : ((@Forall Z) (Z.gt (100000000)) l )) (PreH12 : (0 <= i)) (PreH13 : (i <= n)) (PreH14 : (1 <= cnt)) (PreH15 : (cnt <= (i + 1 ))) (PreH16 : (0 <= cur)) (PreH17 : (cur <= cap)) (PreH18 : (SplitProgress ((@sublist Z) (0) (i) (l)) cap cnt cur )),
  (IntArray.full arr n l )
|--
  “ (0 <= 0) ”
  &&  “ (0 <= 1) ”
  &&  “ ((0 = 1) -> (SplitFeasible l m cap )) ”
  &&  “ ((0 = 0) -> (SplitInfeasible l m cap )) ”
  &&  (IntArray.full arr n l )
) \/
(
forall (l: (@list Z)) (n: Z) (m: Z) (cap: Z) (i: Z) (cnt: Z) (cur: Z)  (PreH1 : (cnt > m)) (PreH2 : (i >= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= m)) (PreH6 : (m <= n)) (PreH7 : (0 <= cap)) (PreH8 : (cap <= 1000000000)) (PreH9 : (((@Zlength Z) (l)) = n)) (PreH10 : ((@Forall Z) (Z.le (0)) l )) (PreH11 : ((@Forall Z) (Z.gt (100000000)) l )) (PreH12 : (0 <= i)) (PreH13 : (i <= n)) (PreH14 : (1 <= cnt)) (PreH15 : (cnt <= (i + 1 ))) (PreH16 : (0 <= cur)) (PreH17 : (cur <= cap)) (PreH18 : (SplitProgress ((@sublist Z) (0) (i) (l)) cap cnt cur )),
  TT && emp 
|--
  “ ((0 = 0) -> (SplitInfeasible l m cap )) ”
  &&  emp
).

Definition check_return_wit_1_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (m: Z) (cap: Z) (i: Z) (cnt: Z) (cur: Z)  (PreH1 : (cnt > m)) (PreH2 : (i >= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= m)) (PreH6 : (m <= n)) (PreH7 : (0 <= cap)) (PreH8 : (cap <= 1000000000)) (PreH9 : (((@Zlength Z) (l)) = n)) (PreH10 : ((@Forall Z) (Z.le (0)) l )) (PreH11 : ((@Forall Z) (Z.gt (100000000)) l )) (PreH12 : (0 <= i)) (PreH13 : (i <= n)) (PreH14 : (1 <= cnt)) (PreH15 : (cnt <= (i + 1 ))) (PreH16 : (0 <= cur)) (PreH17 : (cur <= cap)) (PreH18 : (SplitProgress ((@sublist Z) (0) (i) (l)) cap cnt cur )),
  ((0 = 0) -> (SplitInfeasible l m cap ))
.

Definition check_return_wit_2 :=
(
forall (l: (@list Z)) (arr: Z) (n: Z) (m: Z) (cap: Z) (i: Z) (cnt: Z) (cur: Z)  (PreH1 : (cnt <= m)) (PreH2 : (i >= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= m)) (PreH6 : (m <= n)) (PreH7 : (0 <= cap)) (PreH8 : (cap <= 1000000000)) (PreH9 : (((@Zlength Z) (l)) = n)) (PreH10 : ((@Forall Z) (Z.le (0)) l )) (PreH11 : ((@Forall Z) (Z.gt (100000000)) l )) (PreH12 : (0 <= i)) (PreH13 : (i <= n)) (PreH14 : (1 <= cnt)) (PreH15 : (cnt <= (i + 1 ))) (PreH16 : (0 <= cur)) (PreH17 : (cur <= cap)) (PreH18 : (SplitProgress ((@sublist Z) (0) (i) (l)) cap cnt cur )),
  (IntArray.full arr n l )
|--
  “ (0 <= 1) ”
  &&  “ (1 <= 1) ”
  &&  “ ((1 = 1) -> (SplitFeasible l m cap )) ”
  &&  “ ((1 = 0) -> (SplitInfeasible l m cap )) ”
  &&  (IntArray.full arr n l )
) \/
(
forall (l: (@list Z)) (n: Z) (m: Z) (cap: Z) (i: Z) (cnt: Z) (cur: Z)  (PreH1 : (cnt <= m)) (PreH2 : (i >= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= m)) (PreH6 : (m <= n)) (PreH7 : (0 <= cap)) (PreH8 : (cap <= 1000000000)) (PreH9 : (((@Zlength Z) (l)) = n)) (PreH10 : ((@Forall Z) (Z.le (0)) l )) (PreH11 : ((@Forall Z) (Z.gt (100000000)) l )) (PreH12 : (0 <= i)) (PreH13 : (i <= n)) (PreH14 : (1 <= cnt)) (PreH15 : (cnt <= (i + 1 ))) (PreH16 : (0 <= cur)) (PreH17 : (cur <= cap)) (PreH18 : (SplitProgress ((@sublist Z) (0) (i) (l)) cap cnt cur )),
  TT && emp 
|--
  “ ((1 = 1) -> (SplitFeasible l m cap )) ”
  &&  emp
).

Definition check_return_wit_2_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (m: Z) (cap: Z) (i: Z) (cnt: Z) (cur: Z)  (PreH1 : (cnt <= m)) (PreH2 : (i >= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= m)) (PreH6 : (m <= n)) (PreH7 : (0 <= cap)) (PreH8 : (cap <= 1000000000)) (PreH9 : (((@Zlength Z) (l)) = n)) (PreH10 : ((@Forall Z) (Z.le (0)) l )) (PreH11 : ((@Forall Z) (Z.gt (100000000)) l )) (PreH12 : (0 <= i)) (PreH13 : (i <= n)) (PreH14 : (1 <= cnt)) (PreH15 : (cnt <= (i + 1 ))) (PreH16 : (0 <= cur)) (PreH17 : (cur <= cap)) (PreH18 : (SplitProgress ((@sublist Z) (0) (i) (l)) cap cnt cur )),
  ((1 = 1) -> (SplitFeasible l m cap ))
.

Definition check_return_wit_3 :=
(
forall (l: (@list Z)) (arr: Z) (n: Z) (m: Z) (cap: Z) (i: Z) (cnt: Z) (cur: Z)  (PreH1 : ((Znth i l 0) > cap)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= m)) (PreH6 : (m <= n)) (PreH7 : (0 <= cap)) (PreH8 : (cap <= 1000000000)) (PreH9 : (((@Zlength Z) (l)) = n)) (PreH10 : ((@Forall Z) (Z.le (0)) l )) (PreH11 : ((@Forall Z) (Z.gt (100000000)) l )) (PreH12 : (0 <= i)) (PreH13 : (i <= n)) (PreH14 : (1 <= cnt)) (PreH15 : (cnt <= (i + 1 ))) (PreH16 : (0 <= cur)) (PreH17 : (cur <= cap)) (PreH18 : (SplitProgress ((@sublist Z) (0) (i) (l)) cap cnt cur )),
  (IntArray.full arr n l )
|--
  “ (0 <= 0) ”
  &&  “ (0 <= 1) ”
  &&  “ ((0 = 1) -> (SplitFeasible l m cap )) ”
  &&  “ ((0 = 0) -> (SplitInfeasible l m cap )) ”
  &&  (IntArray.full arr n l )
) \/
(
forall (l: (@list Z)) (n: Z) (m: Z) (cap: Z) (i: Z) (cnt: Z) (cur: Z)  (PreH1 : ((Znth i l 0) > cap)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= m)) (PreH6 : (m <= n)) (PreH7 : (0 <= cap)) (PreH8 : (cap <= 1000000000)) (PreH9 : (((@Zlength Z) (l)) = n)) (PreH10 : ((@Forall Z) (Z.le (0)) l )) (PreH11 : ((@Forall Z) (Z.gt (100000000)) l )) (PreH12 : (0 <= i)) (PreH13 : (i <= n)) (PreH14 : (1 <= cnt)) (PreH15 : (cnt <= (i + 1 ))) (PreH16 : (0 <= cur)) (PreH17 : (cur <= cap)) (PreH18 : (SplitProgress ((@sublist Z) (0) (i) (l)) cap cnt cur )),
  TT && emp 
|--
  “ ((0 = 0) -> (SplitInfeasible l m cap )) ”
  &&  emp
).

Definition check_return_wit_3_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (m: Z) (cap: Z) (i: Z) (cnt: Z) (cur: Z)  (PreH1 : ((Znth i l 0) > cap)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= m)) (PreH6 : (m <= n)) (PreH7 : (0 <= cap)) (PreH8 : (cap <= 1000000000)) (PreH9 : (((@Zlength Z) (l)) = n)) (PreH10 : ((@Forall Z) (Z.le (0)) l )) (PreH11 : ((@Forall Z) (Z.gt (100000000)) l )) (PreH12 : (0 <= i)) (PreH13 : (i <= n)) (PreH14 : (1 <= cnt)) (PreH15 : (cnt <= (i + 1 ))) (PreH16 : (0 <= cur)) (PreH17 : (cur <= cap)) (PreH18 : (SplitProgress ((@sublist Z) (0) (i) (l)) cap cnt cur )),
  ((0 = 0) -> (SplitInfeasible l m cap ))
.

Definition check_partial_solve_wit_1 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (m: Z) (cap: Z) (i: Z) (cnt: Z) (cur: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= m)) (PreH5 : (m <= n)) (PreH6 : (0 <= cap)) (PreH7 : (cap <= 1000000000)) (PreH8 : (((@Zlength Z) (l)) = n)) (PreH9 : ((@Forall Z) (Z.le (0)) l )) (PreH10 : ((@Forall Z) (Z.gt (100000000)) l )) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (1 <= cnt)) (PreH14 : (cnt <= (i + 1 ))) (PreH15 : (0 <= cur)) (PreH16 : (cur <= cap)) (PreH17 : (SplitProgress ((@sublist Z) (0) (i) (l)) cap cnt cur )),
  (IntArray.full arr n l )
|--
  “ (i < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= n) ”
  &&  “ (0 <= cap) ”
  &&  “ (cap <= 1000000000) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ ((@Forall Z) (Z.le (0)) l ) ”
  &&  “ ((@Forall Z) (Z.gt (100000000)) l ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (1 <= cnt) ”
  &&  “ (cnt <= (i + 1 )) ”
  &&  “ (0 <= cur) ”
  &&  “ (cur <= cap) ”
  &&  “ (SplitProgress ((@sublist Z) (0) (i) (l)) cap cnt cur ) ”
  &&  (((arr + (i * sizeof(INT)))) # Int  |-> (Znth i l 0))
  **  (IntArray.missing_i arr i 0 n l )
.

(*----- Function splitArrayLargestSum -----*)

Definition splitArrayLargestSum_safety_wit_1 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (m: Z) (ans: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= m)) (PreH4 : (m <= n)) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : ((@Forall Z) (Z.le (0)) l )) (PreH7 : ((@Forall Z) (Z.gt (100000000)) l )) (PreH8 : ((sum (l)) <= 1000000000)) (PreH9 : (MinimizedMaxSegmentSum l m ans )) (PreH10 : (0 <= ans)) (PreH11 : (ans <= 1000000000)),
  ((( &( "left" ) )) # Int  |->_)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  (IntArray.full arr n l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition splitArrayLargestSum_safety_wit_2 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (m: Z) (ans: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= m)) (PreH4 : (m <= n)) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : ((@Forall Z) (Z.le (0)) l )) (PreH7 : ((@Forall Z) (Z.gt (100000000)) l )) (PreH8 : ((sum (l)) <= 1000000000)) (PreH9 : (MinimizedMaxSegmentSum l m ans )) (PreH10 : (0 <= ans)) (PreH11 : (ans <= 1000000000)),
  ((( &( "right" ) )) # Int  |->_)
  **  ((( &( "left" ) )) # Int  |-> 0)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  (IntArray.full arr n l )
|--
  “ (1000000000 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1000000000) ”
.

Definition splitArrayLargestSum_safety_wit_3 :=
(
forall (l: (@list Z)) (arr: Z) (n: Z) (m: Z) (res: Z) (left: Z) (right: Z)  (PreH1 : (left < right)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= m)) (PreH5 : (m <= n)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : ((@Forall Z) (Z.le (0)) l )) (PreH8 : ((@Forall Z) (Z.gt (100000000)) l )) (PreH9 : (0 <= left)) (PreH10 : (right <= 1000000000)) (PreH11 : (left <= right)) (PreH12 : (left <= res)) (PreH13 : (res <= right)) (PreH14 : (MinimizedMaxSegmentSum l m res )),
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  (IntArray.full arr n l )
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
|--
  “ ((left + ((right - left ) ÷ 2 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (left + ((right - left ) ÷ 2 ) )) ”
) \/
(
forall (l: (@list Z)) (arr: Z) (n: Z) (m: Z) (res: Z) (left: Z) (right: Z)  (PreH1 : (left < right)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= m)) (PreH5 : (m <= n)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : ((@Forall Z) (Z.le (0)) l )) (PreH8 : ((@Forall Z) (Z.gt (100000000)) l )) (PreH9 : (0 <= left)) (PreH10 : (right <= 1000000000)) (PreH11 : (left <= right)) (PreH12 : (left <= res)) (PreH13 : (res <= right)) (PreH14 : (MinimizedMaxSegmentSum l m res )),
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  (IntArray.full arr n l )
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
|--
  “ ((left + ((right - left ) ÷ 2 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (left + ((right - left ) ÷ 2 ) )) ”
).

Definition splitArrayLargestSum_safety_wit_3_split_goal_1 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (m: Z) (res: Z) (left: Z) (right: Z)  (PreH1 : (left < right)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= m)) (PreH5 : (m <= n)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : ((@Forall Z) (Z.le (0)) l )) (PreH8 : ((@Forall Z) (Z.gt (100000000)) l )) (PreH9 : (0 <= left)) (PreH10 : (right <= 1000000000)) (PreH11 : (left <= right)) (PreH12 : (left <= res)) (PreH13 : (res <= right)) (PreH14 : (MinimizedMaxSegmentSum l m res )),
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  (IntArray.full arr n l )
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
|--
  “ ((left + ((right - left ) ÷ 2 ) ) <= INT_MAX) ”
.

Definition splitArrayLargestSum_safety_wit_3_split_goal_2 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (m: Z) (res: Z) (left: Z) (right: Z)  (PreH1 : (left < right)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= m)) (PreH5 : (m <= n)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : ((@Forall Z) (Z.le (0)) l )) (PreH8 : ((@Forall Z) (Z.gt (100000000)) l )) (PreH9 : (0 <= left)) (PreH10 : (right <= 1000000000)) (PreH11 : (left <= right)) (PreH12 : (left <= res)) (PreH13 : (res <= right)) (PreH14 : (MinimizedMaxSegmentSum l m res )),
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  (IntArray.full arr n l )
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
|--
  “ ((INT_MIN) <= (left + ((right - left ) ÷ 2 ) )) ”
.

Definition splitArrayLargestSum_safety_wit_4 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (m: Z) (res: Z) (left: Z) (right: Z)  (PreH1 : (left < right)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= m)) (PreH5 : (m <= n)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : ((@Forall Z) (Z.le (0)) l )) (PreH8 : ((@Forall Z) (Z.gt (100000000)) l )) (PreH9 : (0 <= left)) (PreH10 : (right <= 1000000000)) (PreH11 : (left <= right)) (PreH12 : (left <= res)) (PreH13 : (res <= right)) (PreH14 : (MinimizedMaxSegmentSum l m res )),
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  (IntArray.full arr n l )
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
|--
  “ (((right - left ) <> (INT_MIN)) \/ (2 <> (-1))) ”
  &&  “ (2 <> 0) ”
.

Definition splitArrayLargestSum_safety_wit_5 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (m: Z) (res: Z) (left: Z) (right: Z)  (PreH1 : (left < right)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= m)) (PreH5 : (m <= n)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : ((@Forall Z) (Z.le (0)) l )) (PreH8 : ((@Forall Z) (Z.gt (100000000)) l )) (PreH9 : (0 <= left)) (PreH10 : (right <= 1000000000)) (PreH11 : (left <= right)) (PreH12 : (left <= res)) (PreH13 : (res <= right)) (PreH14 : (MinimizedMaxSegmentSum l m res )),
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  (IntArray.full arr n l )
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
|--
  “ ((right - left ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (right - left )) ”
.

Definition splitArrayLargestSum_safety_wit_6 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (m: Z) (res: Z) (left: Z) (right: Z)  (PreH1 : (left < right)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= m)) (PreH5 : (m <= n)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : ((@Forall Z) (Z.le (0)) l )) (PreH8 : ((@Forall Z) (Z.gt (100000000)) l )) (PreH9 : (0 <= left)) (PreH10 : (right <= 1000000000)) (PreH11 : (left <= right)) (PreH12 : (left <= res)) (PreH13 : (res <= right)) (PreH14 : (MinimizedMaxSegmentSum l m res )),
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  (IntArray.full arr n l )
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition splitArrayLargestSum_safety_wit_7 :=
(
forall (l: (@list Z)) (arr: Z) (n: Z) (m: Z) (res: Z) (left: Z) (right: Z) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval <= 1)) (PreH3 : ((retval = 1) -> (SplitFeasible l m (left + ((right - left ) ÷ 2 ) ) ))) (PreH4 : ((retval = 0) -> (SplitInfeasible l m (left + ((right - left ) ÷ 2 ) ) ))) (PreH5 : (left < right)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= m)) (PreH9 : (m <= n)) (PreH10 : (((@Zlength Z) (l)) = n)) (PreH11 : ((@Forall Z) (Z.le (0)) l )) (PreH12 : ((@Forall Z) (Z.gt (100000000)) l )) (PreH13 : (0 <= left)) (PreH14 : (right <= 1000000000)) (PreH15 : (left <= right)) (PreH16 : (left <= res)) (PreH17 : (res <= right)) (PreH18 : (MinimizedMaxSegmentSum l m res )) (PreH19 : (retval = 0)),
  (IntArray.full arr n l )
  **  ((( &( "ok" ) )) # Int  |-> retval)
  **  ((( &( "mid" ) )) # Int  |-> (left + ((right - left ) ÷ 2 ) ))
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
|--
  “ (((left + ((right - left ) ÷ 2 ) ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((left + ((right - left ) ÷ 2 ) ) + 1 )) ”
) \/
(
forall (l: (@list Z)) (arr: Z) (n: Z) (m: Z) (res: Z) (left: Z) (right: Z) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval <= 1)) (PreH3 : ((retval = 1) -> (SplitFeasible l m (left + ((right - left ) ÷ 2 ) ) ))) (PreH4 : ((retval = 0) -> (SplitInfeasible l m (left + ((right - left ) ÷ 2 ) ) ))) (PreH5 : (left < right)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= m)) (PreH9 : (m <= n)) (PreH10 : (((@Zlength Z) (l)) = n)) (PreH11 : ((@Forall Z) (Z.le (0)) l )) (PreH12 : ((@Forall Z) (Z.gt (100000000)) l )) (PreH13 : (0 <= left)) (PreH14 : (right <= 1000000000)) (PreH15 : (left <= right)) (PreH16 : (left <= res)) (PreH17 : (res <= right)) (PreH18 : (MinimizedMaxSegmentSum l m res )) (PreH19 : (retval = 0)),
  (IntArray.full arr n l )
  **  ((( &( "ok" ) )) # Int  |-> retval)
  **  ((( &( "mid" ) )) # Int  |-> (left + ((right - left ) ÷ 2 ) ))
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
|--
  “ (((left + ((right - left ) ÷ 2 ) ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((left + ((right - left ) ÷ 2 ) ) + 1 )) ”
).

Definition splitArrayLargestSum_safety_wit_7_split_goal_1 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (m: Z) (res: Z) (left: Z) (right: Z) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval <= 1)) (PreH3 : ((retval = 1) -> (SplitFeasible l m (left + ((right - left ) ÷ 2 ) ) ))) (PreH4 : ((retval = 0) -> (SplitInfeasible l m (left + ((right - left ) ÷ 2 ) ) ))) (PreH5 : (left < right)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= m)) (PreH9 : (m <= n)) (PreH10 : (((@Zlength Z) (l)) = n)) (PreH11 : ((@Forall Z) (Z.le (0)) l )) (PreH12 : ((@Forall Z) (Z.gt (100000000)) l )) (PreH13 : (0 <= left)) (PreH14 : (right <= 1000000000)) (PreH15 : (left <= right)) (PreH16 : (left <= res)) (PreH17 : (res <= right)) (PreH18 : (MinimizedMaxSegmentSum l m res )) (PreH19 : (retval = 0)),
  (IntArray.full arr n l )
  **  ((( &( "ok" ) )) # Int  |-> retval)
  **  ((( &( "mid" ) )) # Int  |-> (left + ((right - left ) ÷ 2 ) ))
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
|--
  “ (((left + ((right - left ) ÷ 2 ) ) + 1 ) <= INT_MAX) ”
.

Definition splitArrayLargestSum_safety_wit_7_split_goal_2 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (m: Z) (res: Z) (left: Z) (right: Z) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval <= 1)) (PreH3 : ((retval = 1) -> (SplitFeasible l m (left + ((right - left ) ÷ 2 ) ) ))) (PreH4 : ((retval = 0) -> (SplitInfeasible l m (left + ((right - left ) ÷ 2 ) ) ))) (PreH5 : (left < right)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= m)) (PreH9 : (m <= n)) (PreH10 : (((@Zlength Z) (l)) = n)) (PreH11 : ((@Forall Z) (Z.le (0)) l )) (PreH12 : ((@Forall Z) (Z.gt (100000000)) l )) (PreH13 : (0 <= left)) (PreH14 : (right <= 1000000000)) (PreH15 : (left <= right)) (PreH16 : (left <= res)) (PreH17 : (res <= right)) (PreH18 : (MinimizedMaxSegmentSum l m res )) (PreH19 : (retval = 0)),
  (IntArray.full arr n l )
  **  ((( &( "ok" ) )) # Int  |-> retval)
  **  ((( &( "mid" ) )) # Int  |-> (left + ((right - left ) ÷ 2 ) ))
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
|--
  “ ((INT_MIN) <= ((left + ((right - left ) ÷ 2 ) ) + 1 )) ”
.

Definition splitArrayLargestSum_safety_wit_8 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (m: Z) (res: Z) (left: Z) (right: Z) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval <= 1)) (PreH3 : ((retval = 1) -> (SplitFeasible l m (left + ((right - left ) ÷ 2 ) ) ))) (PreH4 : ((retval = 0) -> (SplitInfeasible l m (left + ((right - left ) ÷ 2 ) ) ))) (PreH5 : (left < right)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= m)) (PreH9 : (m <= n)) (PreH10 : (((@Zlength Z) (l)) = n)) (PreH11 : ((@Forall Z) (Z.le (0)) l )) (PreH12 : ((@Forall Z) (Z.gt (100000000)) l )) (PreH13 : (0 <= left)) (PreH14 : (right <= 1000000000)) (PreH15 : (left <= right)) (PreH16 : (left <= res)) (PreH17 : (res <= right)) (PreH18 : (MinimizedMaxSegmentSum l m res )) (PreH19 : (retval = 0)),
  (IntArray.full arr n l )
  **  ((( &( "ok" ) )) # Int  |-> retval)
  **  ((( &( "mid" ) )) # Int  |-> (left + ((right - left ) ÷ 2 ) ))
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition splitArrayLargestSum_entail_wit_1 :=
(
forall (l: (@list Z)) (arr: Z) (n: Z) (m: Z) (ans: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= m)) (PreH4 : (m <= n)) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : ((@Forall Z) (Z.le (0)) l )) (PreH7 : ((@Forall Z) (Z.gt (100000000)) l )) (PreH8 : ((sum (l)) <= 1000000000)) (PreH9 : (MinimizedMaxSegmentSum l m ans )) (PreH10 : (0 <= ans)) (PreH11 : (ans <= 1000000000)),
  (IntArray.full arr n l )
|--
  EX (res: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= n) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ ((@Forall Z) (Z.le (0)) l ) ”
  &&  “ ((@Forall Z) (Z.gt (100000000)) l ) ”
  &&  “ (0 <= 0) ”
  &&  “ (1000000000 <= 1000000000) ”
  &&  “ (0 <= 1000000000) ”
  &&  “ (0 <= res) ”
  &&  “ (res <= 1000000000) ”
  &&  “ (MinimizedMaxSegmentSum l m res ) ”
  &&  (IntArray.full arr n l )
) \/
(
forall (l: (@list Z)) (n: Z) (m: Z) (ans: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= m)) (PreH4 : (m <= n)) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : ((@Forall Z) (Z.le (0)) l )) (PreH7 : ((@Forall Z) (Z.gt (100000000)) l )) (PreH8 : ((sum (l)) <= 1000000000)) (PreH9 : (MinimizedMaxSegmentSum l m ans )) (PreH10 : (0 <= ans)) (PreH11 : (ans <= 1000000000)),
  TT && emp 
|--
  EX (res: Z) ,
  “ (0 <= 0) ”
  &&  “ (1000000000 <= 1000000000) ”
  &&  “ (0 <= 1000000000) ”
  &&  “ (0 <= res) ”
  &&  “ (res <= 1000000000) ”
  &&  “ (MinimizedMaxSegmentSum l m res ) ”
  &&  emp
).

Definition splitArrayLargestSum_entail_wit_2_1 :=
(
forall (l: (@list Z)) (arr: Z) (n: Z) (m: Z) (res: Z) (left: Z) (right: Z) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval <= 1)) (PreH3 : ((retval = 1) -> (SplitFeasible l m (left + ((right - left ) ÷ 2 ) ) ))) (PreH4 : ((retval = 0) -> (SplitInfeasible l m (left + ((right - left ) ÷ 2 ) ) ))) (PreH5 : (left < right)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= m)) (PreH9 : (m <= n)) (PreH10 : (((@Zlength Z) (l)) = n)) (PreH11 : ((@Forall Z) (Z.le (0)) l )) (PreH12 : ((@Forall Z) (Z.gt (100000000)) l )) (PreH13 : (0 <= left)) (PreH14 : (right <= 1000000000)) (PreH15 : (left <= right)) (PreH16 : (left <= res)) (PreH17 : (res <= right)) (PreH18 : (MinimizedMaxSegmentSum l m res )) (PreH19 : (retval <> 0)),
  (IntArray.full arr n l )
|--
  EX (res_2: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= n) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ ((@Forall Z) (Z.le (0)) l ) ”
  &&  “ ((@Forall Z) (Z.gt (100000000)) l ) ”
  &&  “ (0 <= left) ”
  &&  “ ((left + ((right - left ) ÷ 2 ) ) <= 1000000000) ”
  &&  “ (left <= (left + ((right - left ) ÷ 2 ) )) ”
  &&  “ (left <= res_2) ”
  &&  “ (res_2 <= (left + ((right - left ) ÷ 2 ) )) ”
  &&  “ (MinimizedMaxSegmentSum l m res_2 ) ”
  &&  (IntArray.full arr n l )
) \/
(
forall (l: (@list Z)) (n: Z) (m: Z) (res: Z) (left: Z) (right: Z) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval <= 1)) (PreH3 : ((retval = 1) -> (SplitFeasible l m (left + ((right - left ) ÷ 2 ) ) ))) (PreH4 : ((retval = 0) -> (SplitInfeasible l m (left + ((right - left ) ÷ 2 ) ) ))) (PreH5 : (left < right)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= m)) (PreH9 : (m <= n)) (PreH10 : (((@Zlength Z) (l)) = n)) (PreH11 : ((@Forall Z) (Z.le (0)) l )) (PreH12 : ((@Forall Z) (Z.gt (100000000)) l )) (PreH13 : (0 <= left)) (PreH14 : (right <= 1000000000)) (PreH15 : (left <= right)) (PreH16 : (left <= res)) (PreH17 : (res <= right)) (PreH18 : (MinimizedMaxSegmentSum l m res )) (PreH19 : (retval <> 0)),
  TT && emp 
|--
  EX (res_2: Z) ,
  “ ((left + ((right - left ) ÷ 2 ) ) <= 1000000000) ”
  &&  “ (left <= (left + ((right - left ) ÷ 2 ) )) ”
  &&  “ (left <= res_2) ”
  &&  “ (res_2 <= (left + ((right - left ) ÷ 2 ) )) ”
  &&  “ (MinimizedMaxSegmentSum l m res_2 ) ”
  &&  emp
).

Definition splitArrayLargestSum_entail_wit_2_2 :=
(
forall (l: (@list Z)) (arr: Z) (n: Z) (m: Z) (res: Z) (left: Z) (right: Z) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval <= 1)) (PreH3 : ((retval = 1) -> (SplitFeasible l m (left + ((right - left ) ÷ 2 ) ) ))) (PreH4 : ((retval = 0) -> (SplitInfeasible l m (left + ((right - left ) ÷ 2 ) ) ))) (PreH5 : (left < right)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= m)) (PreH9 : (m <= n)) (PreH10 : (((@Zlength Z) (l)) = n)) (PreH11 : ((@Forall Z) (Z.le (0)) l )) (PreH12 : ((@Forall Z) (Z.gt (100000000)) l )) (PreH13 : (0 <= left)) (PreH14 : (right <= 1000000000)) (PreH15 : (left <= right)) (PreH16 : (left <= res)) (PreH17 : (res <= right)) (PreH18 : (MinimizedMaxSegmentSum l m res )) (PreH19 : (retval = 0)),
  (IntArray.full arr n l )
|--
  EX (res_2: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= n) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ ((@Forall Z) (Z.le (0)) l ) ”
  &&  “ ((@Forall Z) (Z.gt (100000000)) l ) ”
  &&  “ (0 <= ((left + ((right - left ) ÷ 2 ) ) + 1 )) ”
  &&  “ (right <= 1000000000) ”
  &&  “ (((left + ((right - left ) ÷ 2 ) ) + 1 ) <= right) ”
  &&  “ (((left + ((right - left ) ÷ 2 ) ) + 1 ) <= res_2) ”
  &&  “ (res_2 <= right) ”
  &&  “ (MinimizedMaxSegmentSum l m res_2 ) ”
  &&  (IntArray.full arr n l )
) \/
(
forall (l: (@list Z)) (n: Z) (m: Z) (res: Z) (left: Z) (right: Z) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval <= 1)) (PreH3 : ((retval = 1) -> (SplitFeasible l m (left + ((right - left ) ÷ 2 ) ) ))) (PreH4 : ((retval = 0) -> (SplitInfeasible l m (left + ((right - left ) ÷ 2 ) ) ))) (PreH5 : (left < right)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= m)) (PreH9 : (m <= n)) (PreH10 : (((@Zlength Z) (l)) = n)) (PreH11 : ((@Forall Z) (Z.le (0)) l )) (PreH12 : ((@Forall Z) (Z.gt (100000000)) l )) (PreH13 : (0 <= left)) (PreH14 : (right <= 1000000000)) (PreH15 : (left <= right)) (PreH16 : (left <= res)) (PreH17 : (res <= right)) (PreH18 : (MinimizedMaxSegmentSum l m res )) (PreH19 : (retval = 0)),
  TT && emp 
|--
  EX (res_2: Z) ,
  “ (0 <= ((left + ((right - left ) ÷ 2 ) ) + 1 )) ”
  &&  “ (((left + ((right - left ) ÷ 2 ) ) + 1 ) <= right) ”
  &&  “ (((left + ((right - left ) ÷ 2 ) ) + 1 ) <= res_2) ”
  &&  “ (res_2 <= right) ”
  &&  “ (MinimizedMaxSegmentSum l m res_2 ) ”
  &&  emp
).

Definition splitArrayLargestSum_return_wit_1 :=
(
forall (l: (@list Z)) (arr: Z) (n: Z) (m: Z) (res: Z) (left: Z) (right: Z)  (PreH1 : (left >= right)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= m)) (PreH5 : (m <= n)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : ((@Forall Z) (Z.le (0)) l )) (PreH8 : ((@Forall Z) (Z.gt (100000000)) l )) (PreH9 : (0 <= left)) (PreH10 : (right <= 1000000000)) (PreH11 : (left <= right)) (PreH12 : (left <= res)) (PreH13 : (res <= right)) (PreH14 : (MinimizedMaxSegmentSum l m res )),
  (IntArray.full arr n l )
|--
  “ (MinimizedMaxSegmentSum l m left ) ”
  &&  (IntArray.full arr n l )
) \/
(
forall (l: (@list Z)) (n: Z) (m: Z) (res: Z) (left: Z) (right: Z)  (PreH1 : (left >= right)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= m)) (PreH5 : (m <= n)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : ((@Forall Z) (Z.le (0)) l )) (PreH8 : ((@Forall Z) (Z.gt (100000000)) l )) (PreH9 : (0 <= left)) (PreH10 : (right <= 1000000000)) (PreH11 : (left <= right)) (PreH12 : (left <= res)) (PreH13 : (res <= right)) (PreH14 : (MinimizedMaxSegmentSum l m res )),
  TT && emp 
|--
  “ (MinimizedMaxSegmentSum l m left ) ”
  &&  emp
).

Definition splitArrayLargestSum_return_wit_1_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (m: Z) (res: Z) (left: Z) (right: Z)  (PreH1 : (left >= right)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= m)) (PreH5 : (m <= n)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : ((@Forall Z) (Z.le (0)) l )) (PreH8 : ((@Forall Z) (Z.gt (100000000)) l )) (PreH9 : (0 <= left)) (PreH10 : (right <= 1000000000)) (PreH11 : (left <= right)) (PreH12 : (left <= res)) (PreH13 : (res <= right)) (PreH14 : (MinimizedMaxSegmentSum l m res )),
  (MinimizedMaxSegmentSum l m left )
.

Definition splitArrayLargestSum_partial_solve_wit_1_pure :=
(
forall (l: (@list Z)) (arr: Z) (n: Z) (m: Z) (res: Z) (left: Z) (right: Z)  (PreH1 : (left < right)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= m)) (PreH5 : (m <= n)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : ((@Forall Z) (Z.le (0)) l )) (PreH8 : ((@Forall Z) (Z.gt (100000000)) l )) (PreH9 : (0 <= left)) (PreH10 : (right <= 1000000000)) (PreH11 : (left <= right)) (PreH12 : (left <= res)) (PreH13 : (res <= right)) (PreH14 : (MinimizedMaxSegmentSum l m res )),
  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "mid" ) )) # Int  |-> (left + ((right - left ) ÷ 2 ) ))
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  (IntArray.full arr n l )
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
|--
  “ ((left + ((right - left ) ÷ 2 ) ) <= 1000000000) ”
  &&  “ (0 <= (left + ((right - left ) ÷ 2 ) )) ”
) \/
(
forall (l: (@list Z)) (arr: Z) (n: Z) (m: Z) (res: Z) (left: Z) (right: Z)  (PreH1 : (right <= INT_MAX)) (PreH2 : (left <= INT_MAX)) (PreH3 : (m <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : ((left + ((right - left ) ÷ 2 ) ) <= INT_MAX)) (PreH6 : (right >= INT_MIN)) (PreH7 : (left >= INT_MIN)) (PreH8 : (m >= INT_MIN)) (PreH9 : (n >= INT_MIN)) (PreH10 : ((left + ((right - left ) ÷ 2 ) ) >= INT_MIN)) (PreH11 : (left < right)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100000)) (PreH14 : (1 <= m)) (PreH15 : (m <= n)) (PreH16 : (((@Zlength Z) (l)) = n)) (PreH17 : ((@Forall Z) (Z.le (0)) l )) (PreH18 : ((@Forall Z) (Z.gt (100000000)) l )) (PreH19 : (0 <= left)) (PreH20 : (right <= 1000000000)) (PreH21 : (left <= right)) (PreH22 : (left <= res)) (PreH23 : (res <= right)) (PreH24 : (MinimizedMaxSegmentSum l m res )),
  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "mid" ) )) # Int  |-> (left + ((right - left ) ÷ 2 ) ))
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  (IntArray.full arr n l )
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
|--
  “ (0 <= (left + ((right - left ) ÷ 2 ) )) ”
  &&  “ ((left + ((right - left ) ÷ 2 ) ) <= 1000000000) ”
).

Definition splitArrayLargestSum_partial_solve_wit_1_pure_split_goal_1 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (m: Z) (res: Z) (left: Z) (right: Z)  (PreH1 : (right <= INT_MAX)) (PreH2 : (left <= INT_MAX)) (PreH3 : (m <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : ((left + ((right - left ) ÷ 2 ) ) <= INT_MAX)) (PreH6 : (right >= INT_MIN)) (PreH7 : (left >= INT_MIN)) (PreH8 : (m >= INT_MIN)) (PreH9 : (n >= INT_MIN)) (PreH10 : ((left + ((right - left ) ÷ 2 ) ) >= INT_MIN)) (PreH11 : (left < right)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100000)) (PreH14 : (1 <= m)) (PreH15 : (m <= n)) (PreH16 : (((@Zlength Z) (l)) = n)) (PreH17 : ((@Forall Z) (Z.le (0)) l )) (PreH18 : ((@Forall Z) (Z.gt (100000000)) l )) (PreH19 : (0 <= left)) (PreH20 : (right <= 1000000000)) (PreH21 : (left <= right)) (PreH22 : (left <= res)) (PreH23 : (res <= right)) (PreH24 : (MinimizedMaxSegmentSum l m res )),
  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "mid" ) )) # Int  |-> (left + ((right - left ) ÷ 2 ) ))
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  (IntArray.full arr n l )
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
|--
  “ (0 <= (left + ((right - left ) ÷ 2 ) )) ”
.

Definition splitArrayLargestSum_partial_solve_wit_1_pure_split_goal_2 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (m: Z) (res: Z) (left: Z) (right: Z)  (PreH1 : (right <= INT_MAX)) (PreH2 : (left <= INT_MAX)) (PreH3 : (m <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : ((left + ((right - left ) ÷ 2 ) ) <= INT_MAX)) (PreH6 : (right >= INT_MIN)) (PreH7 : (left >= INT_MIN)) (PreH8 : (m >= INT_MIN)) (PreH9 : (n >= INT_MIN)) (PreH10 : ((left + ((right - left ) ÷ 2 ) ) >= INT_MIN)) (PreH11 : (left < right)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100000)) (PreH14 : (1 <= m)) (PreH15 : (m <= n)) (PreH16 : (((@Zlength Z) (l)) = n)) (PreH17 : ((@Forall Z) (Z.le (0)) l )) (PreH18 : ((@Forall Z) (Z.gt (100000000)) l )) (PreH19 : (0 <= left)) (PreH20 : (right <= 1000000000)) (PreH21 : (left <= right)) (PreH22 : (left <= res)) (PreH23 : (res <= right)) (PreH24 : (MinimizedMaxSegmentSum l m res )),
  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "mid" ) )) # Int  |-> (left + ((right - left ) ÷ 2 ) ))
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  (IntArray.full arr n l )
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
|--
  “ ((left + ((right - left ) ÷ 2 ) ) <= 1000000000) ”
.

Definition splitArrayLargestSum_partial_solve_wit_1_aux :=
forall (l: (@list Z)) (arr: Z) (n: Z) (m: Z) (res: Z) (left: Z) (right: Z)  (PreH1 : (left < right)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= m)) (PreH5 : (m <= n)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : ((@Forall Z) (Z.le (0)) l )) (PreH8 : ((@Forall Z) (Z.gt (100000000)) l )) (PreH9 : (0 <= left)) (PreH10 : (right <= 1000000000)) (PreH11 : (left <= right)) (PreH12 : (left <= res)) (PreH13 : (res <= right)) (PreH14 : (MinimizedMaxSegmentSum l m res )),
  (IntArray.full arr n l )
|--
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= n) ”
  &&  “ (0 <= (left + ((right - left ) ÷ 2 ) )) ”
  &&  “ ((left + ((right - left ) ÷ 2 ) ) <= 1000000000) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ ((@Forall Z) (Z.le (0)) l ) ”
  &&  “ ((@Forall Z) (Z.gt (100000000)) l ) ”
  &&  “ (left < right) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= n) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ ((@Forall Z) (Z.le (0)) l ) ”
  &&  “ ((@Forall Z) (Z.gt (100000000)) l ) ”
  &&  “ (0 <= left) ”
  &&  “ (right <= 1000000000) ”
  &&  “ (left <= right) ”
  &&  “ (left <= res) ”
  &&  “ (res <= right) ”
  &&  “ (MinimizedMaxSegmentSum l m res ) ”
  &&  (IntArray.full arr n l )
.

Definition splitArrayLargestSum_partial_solve_wit_1 := splitArrayLargestSum_partial_solve_wit_1_pure -> splitArrayLargestSum_partial_solve_wit_1_aux.

Module Type VC_Correct.


Axiom proof_of_check_safety_wit_1 : check_safety_wit_1.
Axiom proof_of_check_safety_wit_2 : check_safety_wit_2.
Axiom proof_of_check_safety_wit_3 : check_safety_wit_3.
Axiom proof_of_check_safety_wit_4 : check_safety_wit_4.
Axiom proof_of_check_safety_wit_5 : check_safety_wit_5.
Axiom proof_of_check_safety_wit_6 : check_safety_wit_6.
Axiom proof_of_check_safety_wit_7 : check_safety_wit_7.
Axiom proof_of_check_safety_wit_8 : check_safety_wit_8.
Axiom proof_of_check_safety_wit_9 : check_safety_wit_9.
Axiom proof_of_check_safety_wit_10 : check_safety_wit_10.
Axiom proof_of_check_safety_wit_11 : check_safety_wit_11.
Axiom proof_of_check_safety_wit_12 : check_safety_wit_12.
Axiom proof_of_check_safety_wit_13 : check_safety_wit_13.
Axiom proof_of_check_safety_wit_14 : check_safety_wit_14.
Axiom proof_of_check_entail_wit_1 : check_entail_wit_1.
Axiom proof_of_check_entail_wit_2_1 : check_entail_wit_2_1.
Axiom proof_of_check_entail_wit_2_2 : check_entail_wit_2_2.
Axiom proof_of_check_return_wit_1 : check_return_wit_1.
Axiom proof_of_check_return_wit_2 : check_return_wit_2.
Axiom proof_of_check_return_wit_3 : check_return_wit_3.
Axiom proof_of_check_partial_solve_wit_1 : check_partial_solve_wit_1.
Axiom proof_of_splitArrayLargestSum_safety_wit_1 : splitArrayLargestSum_safety_wit_1.
Axiom proof_of_splitArrayLargestSum_safety_wit_2 : splitArrayLargestSum_safety_wit_2.
Axiom proof_of_splitArrayLargestSum_safety_wit_3 : splitArrayLargestSum_safety_wit_3.
Axiom proof_of_splitArrayLargestSum_safety_wit_4 : splitArrayLargestSum_safety_wit_4.
Axiom proof_of_splitArrayLargestSum_safety_wit_5 : splitArrayLargestSum_safety_wit_5.
Axiom proof_of_splitArrayLargestSum_safety_wit_6 : splitArrayLargestSum_safety_wit_6.
Axiom proof_of_splitArrayLargestSum_safety_wit_7 : splitArrayLargestSum_safety_wit_7.
Axiom proof_of_splitArrayLargestSum_safety_wit_8 : splitArrayLargestSum_safety_wit_8.
Axiom proof_of_splitArrayLargestSum_entail_wit_1 : splitArrayLargestSum_entail_wit_1.
Axiom proof_of_splitArrayLargestSum_entail_wit_2_1 : splitArrayLargestSum_entail_wit_2_1.
Axiom proof_of_splitArrayLargestSum_entail_wit_2_2 : splitArrayLargestSum_entail_wit_2_2.
Axiom proof_of_splitArrayLargestSum_return_wit_1 : splitArrayLargestSum_return_wit_1.
Axiom proof_of_splitArrayLargestSum_partial_solve_wit_1_pure : splitArrayLargestSum_partial_solve_wit_1_pure.
Axiom proof_of_splitArrayLargestSum_partial_solve_wit_1 : splitArrayLargestSum_partial_solve_wit_1.

End VC_Correct.
