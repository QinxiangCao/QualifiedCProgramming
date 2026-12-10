From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P017_753A_santa_claus_and_candies_lib.
Local Open Scope sac.

Module Specs.
Module solver.
Definition default : naive_C_Rules.Spec ([i32;  * i32], i32)%ctype :=
  fun F =>
HoareFun ([i32;  * i32], i32)%ctype
  (fun '((_ as n), (_ as out)) =>
  (“ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  (IntArray.undef_full out n )))
  (fun '((_ as n), (_ as out)) retval =>
  (EX (out_spec: (@list Z)) ,
  “ (Spec n out_spec ) ”
  &&  “ (retval = ((@Zlength Z) (out_spec))) ”
  &&  (IntArray.full out ((@Zlength Z) (out_spec)) out_spec )
  **  (IntArray.undef_seg out ((@Zlength Z) (out_spec)) n )))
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
forall (n: Z) (out: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 1000)),
  ((( &( "k" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (IntArray.undef_full out n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_2 :=
forall (n: Z) (out: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 1000)),
  ((( &( "used" ) )) # Int64  |->_)
  **  ((( &( "k" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (IntArray.undef_full out n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_3 :=
forall (n: Z) (out: Z) (k: Z) (used: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 1000)) (PreH3 : (0 <= k)) (PreH4 : (k <= n)) (PreH5 : (used = (triangular (k)))) (PreH6 : (0 <= used)) (PreH7 : (used <= n)),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "used" ) )) # Int64  |-> used)
  **  (IntArray.undef_full out n )
|--
  “ ((used + (k + 1 ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (used + (k + 1 ) )) ”
.

Definition solver_safety_wit_4 :=
forall (n: Z) (out: Z) (k: Z) (used: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 1000)) (PreH3 : (0 <= k)) (PreH4 : (k <= n)) (PreH5 : (used = (triangular (k)))) (PreH6 : (0 <= used)) (PreH7 : (used <= n)),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "used" ) )) # Int64  |-> used)
  **  (IntArray.undef_full out n )
|--
  “ ((k + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition solver_safety_wit_5 :=
forall (n: Z) (out: Z) (k: Z) (used: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 1000)) (PreH3 : (0 <= k)) (PreH4 : (k <= n)) (PreH5 : (used = (triangular (k)))) (PreH6 : (0 <= used)) (PreH7 : (used <= n)),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "used" ) )) # Int64  |-> used)
  **  (IntArray.undef_full out n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_6 :=
forall (n: Z) (out: Z) (k: Z) (used: Z)  (PreH1 : ((used + (k + 1 ) ) <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (0 <= k)) (PreH5 : (k <= n)) (PreH6 : (used = (triangular (k)))) (PreH7 : (0 <= used)) (PreH8 : (used <= n)),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "used" ) )) # Int64  |-> used)
  **  (IntArray.undef_full out n )
|--
  “ ((k + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition solver_safety_wit_7 :=
forall (n: Z) (out: Z) (k: Z) (used: Z)  (PreH1 : ((used + (k + 1 ) ) <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (0 <= k)) (PreH5 : (k <= n)) (PreH6 : (used = (triangular (k)))) (PreH7 : (0 <= used)) (PreH8 : (used <= n)),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "used" ) )) # Int64  |-> used)
  **  (IntArray.undef_full out n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_8 :=
forall (n: Z) (out: Z) (k: Z) (used: Z)  (PreH1 : ((used + (k + 1 ) ) <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (0 <= k)) (PreH5 : (k <= n)) (PreH6 : (used = (triangular (k)))) (PreH7 : (0 <= used)) (PreH8 : (used <= n)),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "k" ) )) # Int  |-> (k + 1 ))
  **  ((( &( "used" ) )) # Int64  |-> used)
  **  (IntArray.undef_full out n )
|--
  “ ((used + (k + 1 ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (used + (k + 1 ) )) ”
.

Definition solver_safety_wit_9 :=
forall (n: Z) (out: Z) (k: Z) (used: Z)  (PreH1 : ((used + (k + 1 ) ) > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (0 <= k)) (PreH5 : (k <= n)) (PreH6 : (used = (triangular (k)))) (PreH7 : (0 <= used)) (PreH8 : (used <= n)),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "used" ) )) # Int64  |-> used)
  **  (IntArray.undef_full out n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_10 :=
forall (n: Z) (out: Z) (written: (@list Z)) (k: Z) (used: Z) (i: Z)  (PreH1 : (i < k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (used = (triangular (k)))) (PreH7 : (0 <= used)) (PreH8 : (used <= n)) (PreH9 : (n < (used + (k + 1 ) ))) (PreH10 : (0 <= i)) (PreH11 : (i <= k)) (PreH12 : (CandyPrefix i written )),
  (IntArray.seg out 0 (i + 1 ) ((@app Z) (written) (((@cons Z) ((i + 1 )) ((@nil Z))))) )
  **  (IntArray.undef_seg out (i + 1 ) n )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "used" ) )) # Int64  |-> used)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_11 :=
forall (n: Z) (out: Z) (written: (@list Z)) (k: Z) (used: Z) (i: Z)  (PreH1 : (i < k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (used = (triangular (k)))) (PreH7 : (0 <= used)) (PreH8 : (used <= n)) (PreH9 : (n < (used + (k + 1 ) ))) (PreH10 : (0 <= i)) (PreH11 : (i <= k)) (PreH12 : (CandyPrefix i written )),
  (IntArray.seg out 0 (i + 1 ) ((@app Z) (written) (((@cons Z) ((i + 1 )) ((@nil Z))))) )
  **  (IntArray.undef_seg out (i + 1 ) n )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "used" ) )) # Int64  |-> used)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_12 :=
forall (n: Z) (out: Z) (written: (@list Z)) (k: Z) (used: Z) (i: Z)  (PreH1 : (i < k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (used = (triangular (k)))) (PreH7 : (0 <= used)) (PreH8 : (used <= n)) (PreH9 : (n < (used + (k + 1 ) ))) (PreH10 : (0 <= i)) (PreH11 : (i <= k)) (PreH12 : (CandyPrefix i written )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "used" ) )) # Int64  |-> used)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg out 0 i written )
  **  (IntArray.undef_seg out i n )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_13 :=
forall (n: Z) (out: Z) (written: (@list Z)) (k: Z) (used: Z) (i: Z)  (PreH1 : (i < k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (used = (triangular (k)))) (PreH7 : (0 <= used)) (PreH8 : (used <= n)) (PreH9 : (n < (used + (k + 1 ) ))) (PreH10 : (0 <= i)) (PreH11 : (i <= k)) (PreH12 : (CandyPrefix i written )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "used" ) )) # Int64  |-> used)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg out 0 i written )
  **  (IntArray.undef_seg out i n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_14 :=
forall (n: Z) (out: Z) (written: (@list Z)) (k: Z) (used: Z) (i: Z)  (PreH1 : (i >= k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (used = (triangular (k)))) (PreH7 : (0 <= used)) (PreH8 : (used <= n)) (PreH9 : (n < (used + (k + 1 ) ))) (PreH10 : (0 <= i)) (PreH11 : (i <= k)) (PreH12 : (CandyPrefix i written )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "used" ) )) # Int64  |-> used)
  **  (IntArray.seg out 0 i written )
  **  (IntArray.undef_seg out i n )
|--
  “ ((k - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k - 1 )) ”
.

Definition solver_safety_wit_15 :=
forall (n: Z) (out: Z) (written: (@list Z)) (k: Z) (used: Z) (i: Z)  (PreH1 : (i >= k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (used = (triangular (k)))) (PreH7 : (0 <= used)) (PreH8 : (used <= n)) (PreH9 : (n < (used + (k + 1 ) ))) (PreH10 : (0 <= i)) (PreH11 : (i <= k)) (PreH12 : (CandyPrefix i written )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "used" ) )) # Int64  |-> used)
  **  (IntArray.seg out 0 i written )
  **  (IntArray.undef_seg out i n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_16 :=
(
forall (n: Z) (out: Z) (written: (@list Z)) (k: Z) (used: Z) (i: Z)  (PreH1 : (i >= k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (used = (triangular (k)))) (PreH7 : (0 <= used)) (PreH8 : (used <= n)) (PreH9 : (n < (used + (k + 1 ) ))) (PreH10 : (0 <= i)) (PreH11 : (i <= k)) (PreH12 : (CandyPrefix i written )),
  (IntArray.seg out 0 i written )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "used" ) )) # Int64  |-> used)
  **  (IntArray.undef_seg out i n )
|--
  “ (((Znth ((k - 1 ) - 0 ) written 0) + (n - used ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth ((k - 1 ) - 0 ) written 0) + (n - used ) )) ”
) \/
(
forall (n: Z) (out: Z) (written: (@list Z)) (k: Z) (used: Z) (i: Z)  (PreH1 : (i >= k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (used = (triangular (k)))) (PreH7 : (0 <= used)) (PreH8 : (used <= n)) (PreH9 : (n < (used + (k + 1 ) ))) (PreH10 : (0 <= i)) (PreH11 : (i <= k)) (PreH12 : (CandyPrefix i written )),
  (IntArray.seg out 0 i written )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "used" ) )) # Int64  |-> used)
  **  (IntArray.undef_seg out i n )
|--
  “ (((Znth ((k - 1 ) - 0 ) written 0) + (n - used ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth ((k - 1 ) - 0 ) written 0) + (n - used ) )) ”
).

Definition solver_safety_wit_16_split_goal_1 :=
forall (n: Z) (out: Z) (written: (@list Z)) (k: Z) (used: Z) (i: Z)  (PreH1 : (i >= k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (used = (triangular (k)))) (PreH7 : (0 <= used)) (PreH8 : (used <= n)) (PreH9 : (n < (used + (k + 1 ) ))) (PreH10 : (0 <= i)) (PreH11 : (i <= k)) (PreH12 : (CandyPrefix i written )),
  (IntArray.seg out 0 i written )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "used" ) )) # Int64  |-> used)
  **  (IntArray.undef_seg out i n )
|--
  “ (((Znth ((k - 1 ) - 0 ) written 0) + (n - used ) ) <= INT_MAX) ”
.

Definition solver_safety_wit_16_split_goal_2 :=
forall (n: Z) (out: Z) (written: (@list Z)) (k: Z) (used: Z) (i: Z)  (PreH1 : (i >= k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (used = (triangular (k)))) (PreH7 : (0 <= used)) (PreH8 : (used <= n)) (PreH9 : (n < (used + (k + 1 ) ))) (PreH10 : (0 <= i)) (PreH11 : (i <= k)) (PreH12 : (CandyPrefix i written )),
  (IntArray.seg out 0 i written )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "used" ) )) # Int64  |-> used)
  **  (IntArray.undef_seg out i n )
|--
  “ ((INT_MIN) <= ((Znth ((k - 1 ) - 0 ) written 0) + (n - used ) )) ”
.

Definition solver_safety_wit_17 :=
forall (n: Z) (out: Z) (written: (@list Z)) (k: Z) (used: Z) (i: Z)  (PreH1 : (i >= k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (used = (triangular (k)))) (PreH7 : (0 <= used)) (PreH8 : (used <= n)) (PreH9 : (n < (used + (k + 1 ) ))) (PreH10 : (0 <= i)) (PreH11 : (i <= k)) (PreH12 : (CandyPrefix i written )),
  (IntArray.seg out 0 i written )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "used" ) )) # Int64  |-> used)
  **  (IntArray.undef_seg out i n )
|--
  “ ((n - used ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (n - used )) ”
.

Definition solver_entail_wit_1 :=
(
forall (n: Z) (out: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 1000)),
  (IntArray.undef_full out n )
|--
  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (0 = (triangular (0))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  (IntArray.undef_full out n )
) \/
(
forall (n: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 1000)),
  TT && emp 
|--
  “ (0 = (triangular (0))) ”
  &&  emp
).

Definition solver_entail_wit_1_split_goal_1 :=
forall (n: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 1000)),
  (0 = (triangular (0)))
.

Definition solver_entail_wit_2 :=
(
forall (n: Z) (out: Z) (k: Z) (used: Z)  (PreH1 : ((used + (k + 1 ) ) <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (0 <= k)) (PreH5 : (k <= n)) (PreH6 : (used = (triangular (k)))) (PreH7 : (0 <= used)) (PreH8 : (used <= n)),
  (IntArray.undef_full out n )
|--
  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (0 <= (k + 1 )) ”
  &&  “ ((k + 1 ) <= n) ”
  &&  “ ((used + (k + 1 ) ) = (triangular ((k + 1 )))) ”
  &&  “ (0 <= (used + (k + 1 ) )) ”
  &&  “ ((used + (k + 1 ) ) <= n) ”
  &&  (IntArray.undef_full out n )
) \/
(
forall (n: Z) (k: Z) (used: Z)  (PreH1 : ((used + (k + 1 ) ) <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (0 <= k)) (PreH5 : (k <= n)) (PreH6 : (used = (triangular (k)))) (PreH7 : (0 <= used)) (PreH8 : (used <= n)),
  TT && emp 
|--
  “ ((used + (k + 1 ) ) = (triangular ((k + 1 )))) ”
  &&  emp
).

Definition solver_entail_wit_2_split_goal_1 :=
forall (n: Z) (k: Z) (used: Z)  (PreH1 : ((used + (k + 1 ) ) <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (0 <= k)) (PreH5 : (k <= n)) (PreH6 : (used = (triangular (k)))) (PreH7 : (0 <= used)) (PreH8 : (used <= n)),
  ((used + (k + 1 ) ) = (triangular ((k + 1 ))))
.

Definition solver_entail_wit_3 :=
(
forall (n: Z) (out: Z) (k: Z) (used: Z)  (PreH1 : ((used + (k + 1 ) ) > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (0 <= k)) (PreH5 : (k <= n)) (PreH6 : (used = (triangular (k)))) (PreH7 : (0 <= used)) (PreH8 : (used <= n)),
  (IntArray.undef_full out n )
|--
  EX (written: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (used = (triangular (k))) ”
  &&  “ (0 <= used) ”
  &&  “ (used <= n) ”
  &&  “ (n < (used + (k + 1 ) )) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= k) ”
  &&  “ (CandyPrefix 0 written ) ”
  &&  (IntArray.seg out 0 0 written )
  **  (IntArray.undef_seg out 0 n )
) \/
(
forall (n: Z) (k: Z) (used: Z)  (PreH1 : ((used + (k + 1 ) ) > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (0 <= k)) (PreH5 : (k <= n)) (PreH6 : (used = (triangular (k)))) (PreH7 : (0 <= used)) (PreH8 : (used <= n)),
  TT && emp 
|--
  “ (CandyPrefix 0 (@nil Z) ) ”
  &&  “ (1 <= k) ”
  &&  emp
).

Definition solver_entail_wit_3_split_goal_1 :=
forall (n: Z) (k: Z) (used: Z)  (PreH1 : ((used + (k + 1 ) ) > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (0 <= k)) (PreH5 : (k <= n)) (PreH6 : (used = (triangular (k)))) (PreH7 : (0 <= used)) (PreH8 : (used <= n)),
  (CandyPrefix 0 (@nil Z) )
.

Definition solver_entail_wit_3_split_goal_2 :=
forall (n: Z) (k: Z) (used: Z)  (PreH1 : ((used + (k + 1 ) ) > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (0 <= k)) (PreH5 : (k <= n)) (PreH6 : (used = (triangular (k)))) (PreH7 : (0 <= used)) (PreH8 : (used <= n)),
  (1 <= k)
.

Definition solver_entail_wit_4 :=
(
forall (n: Z) (out: Z) (written: (@list Z)) (k: Z) (used: Z) (i: Z)  (PreH1 : (i < k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (used = (triangular (k)))) (PreH7 : (0 <= used)) (PreH8 : (used <= n)) (PreH9 : (n < (used + (k + 1 ) ))) (PreH10 : (0 <= i)) (PreH11 : (i <= k)) (PreH12 : (CandyPrefix i written )),
  (IntArray.seg out 0 (i + 1 ) ((@app Z) (written) (((@cons Z) ((i + 1 )) ((@nil Z))))) )
  **  (IntArray.undef_seg out (i + 1 ) n )
|--
  EX (written_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (used = (triangular (k))) ”
  &&  “ (0 <= used) ”
  &&  “ (used <= n) ”
  &&  “ (n < (used + (k + 1 ) )) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= k) ”
  &&  “ (CandyPrefix (i + 1 ) written_2 ) ”
  &&  (IntArray.seg out 0 (i + 1 ) written_2 )
  **  (IntArray.undef_seg out (i + 1 ) n )
) \/
(
forall (n: Z) (written: (@list Z)) (k: Z) (used: Z) (i: Z)  (PreH1 : (i < k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (used = (triangular (k)))) (PreH7 : (0 <= used)) (PreH8 : (used <= n)) (PreH9 : (n < (used + (k + 1 ) ))) (PreH10 : (0 <= i)) (PreH11 : (i <= k)) (PreH12 : (CandyPrefix i written )),
  TT && emp 
|--
  “ (CandyPrefix (i + 1 ) ((@app Z) (written) (((@cons Z) ((i + 1 )) ((@nil Z))))) ) ”
  &&  emp
).

Definition solver_entail_wit_4_split_goal_1 :=
forall (n: Z) (written: (@list Z)) (k: Z) (used: Z) (i: Z)  (PreH1 : (i < k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (used = (triangular (k)))) (PreH7 : (0 <= used)) (PreH8 : (used <= n)) (PreH9 : (n < (used + (k + 1 ) ))) (PreH10 : (0 <= i)) (PreH11 : (i <= k)) (PreH12 : (CandyPrefix i written )),
  (CandyPrefix (i + 1 ) ((@app Z) (written) (((@cons Z) ((i + 1 )) ((@nil Z))))) )
.

Definition solver_entail_wit_5 :=
(
forall (n: Z) (out: Z) (written: (@list Z)) (k: Z) (used: Z) (i: Z)  (PreH1 : (i >= k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (used = (triangular (k)))) (PreH7 : (0 <= used)) (PreH8 : (used <= n)) (PreH9 : (n < (used + (k + 1 ) ))) (PreH10 : (0 <= i)) (PreH11 : (i <= k)) (PreH12 : (CandyPrefix i written )),
  (IntArray.full out i ((@replace_Znth Z) ((k - 1 )) (((Znth ((k - 1 ) - 0 ) written 0) + (n - used ) )) (written)) )
  **  (IntArray.undef_seg out i n )
|--
  EX (out_spec: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (used = (triangular (k))) ”
  &&  “ (0 <= used) ”
  &&  “ (used <= n) ”
  &&  “ (n < (used + (k + 1 ) )) ”
  &&  “ (GreedyCandyPlan n k out_spec ) ”
  &&  “ (Spec n out_spec ) ”
  &&  (IntArray.full out k out_spec )
  **  (IntArray.undef_seg out k n )
) \/
(
forall (n: Z) (out: Z) (written: (@list Z)) (k: Z) (used: Z) (i: Z)  (PreH1 : (i >= k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (used = (triangular (k)))) (PreH7 : (0 <= used)) (PreH8 : (used <= n)) (PreH9 : (n < (used + (k + 1 ) ))) (PreH10 : (0 <= i)) (PreH11 : (i <= k)) (PreH12 : (CandyPrefix i written )),
  (IntArray.full out i ((@replace_Znth Z) ((k - 1 )) (((Znth ((k - 1 ) - 0 ) written 0) + (n - used ) )) (written)) )
|--
  EX (out_spec: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (used = (triangular (k))) ”
  &&  “ (0 <= used) ”
  &&  “ (used <= n) ”
  &&  “ (n < (used + (k + 1 ) )) ”
  &&  “ (GreedyCandyPlan n k out_spec ) ”
  &&  “ (Spec n out_spec ) ”
  &&  (IntArray.full out k out_spec )
).

Definition solver_return_wit_1 :=
(
forall (n: Z) (out: Z) (out_spec: (@list Z)) (k: Z) (used: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 1000)) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (used = (triangular (k)))) (PreH6 : (0 <= used)) (PreH7 : (used <= n)) (PreH8 : (n < (used + (k + 1 ) ))) (PreH9 : (GreedyCandyPlan n k out_spec )) (PreH10 : (Spec n out_spec )),
  (IntArray.full out k out_spec )
  **  (IntArray.undef_seg out k n )
|--
  EX (out_spec_2: (@list Z)) ,
  “ (Spec n out_spec_2 ) ”
  &&  “ (k = ((@Zlength Z) (out_spec_2))) ”
  &&  (IntArray.full out ((@Zlength Z) (out_spec_2)) out_spec_2 )
  **  (IntArray.undef_seg out ((@Zlength Z) (out_spec_2)) n )
) \/
(
forall (n: Z) (out: Z) (out_spec: (@list Z)) (k: Z) (used: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 1000)) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (used = (triangular (k)))) (PreH6 : (0 <= used)) (PreH7 : (used <= n)) (PreH8 : (n < (used + (k + 1 ) ))) (PreH9 : (GreedyCandyPlan n k out_spec )) (PreH10 : (Spec n out_spec )),
  (IntArray.full out k out_spec )
  **  (IntArray.undef_seg out k n )
|--
  EX (out_spec_2: (@list Z)) ,
  “ (Spec n out_spec_2 ) ”
  &&  “ (k = ((@Zlength Z) (out_spec_2))) ”
  &&  (IntArray.full out ((@Zlength Z) (out_spec_2)) out_spec_2 )
  **  (IntArray.undef_seg out ((@Zlength Z) (out_spec_2)) n )
).

Definition solver_partial_solve_wit_1 :=
forall (n: Z) (out: Z) (written: (@list Z)) (k: Z) (used: Z) (i: Z)  (PreH1 : (i < k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (used = (triangular (k)))) (PreH7 : (0 <= used)) (PreH8 : (used <= n)) (PreH9 : (n < (used + (k + 1 ) ))) (PreH10 : (0 <= i)) (PreH11 : (i <= k)) (PreH12 : (CandyPrefix i written )),
  (IntArray.seg out 0 i written )
  **  (IntArray.undef_seg out i n )
|--
  “ (i < k) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (used = (triangular (k))) ”
  &&  “ (0 <= used) ”
  &&  “ (used <= n) ”
  &&  “ (n < (used + (k + 1 ) )) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= k) ”
  &&  “ (CandyPrefix i written ) ”
  &&  (((out + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg out (i + 1 ) n )
  **  (IntArray.seg out 0 i written )
.

Definition solver_partial_solve_wit_2 :=
forall (n: Z) (out: Z) (written: (@list Z)) (k: Z) (used: Z) (i: Z)  (PreH1 : (i >= k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (used = (triangular (k)))) (PreH7 : (0 <= used)) (PreH8 : (used <= n)) (PreH9 : (n < (used + (k + 1 ) ))) (PreH10 : (0 <= i)) (PreH11 : (i <= k)) (PreH12 : (CandyPrefix i written )),
  (IntArray.seg out 0 i written )
  **  (IntArray.undef_seg out i n )
|--
  “ (i >= k) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (used = (triangular (k))) ”
  &&  “ (0 <= used) ”
  &&  “ (used <= n) ”
  &&  “ (n < (used + (k + 1 ) )) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= k) ”
  &&  “ (CandyPrefix i written ) ”
  &&  (((out + ((k - 1 ) * sizeof(INT)))) # Int  |-> (Znth ((k - 1 ) - 0 ) written 0))
  **  (IntArray.missing_i out (k - 1 ) 0 i written )
  **  (IntArray.undef_seg out i n )
.

Definition solver_partial_solve_wit_3 :=
forall (n: Z) (out: Z) (written: (@list Z)) (k: Z) (used: Z) (i: Z)  (PreH1 : (i >= k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (used = (triangular (k)))) (PreH7 : (0 <= used)) (PreH8 : (used <= n)) (PreH9 : (n < (used + (k + 1 ) ))) (PreH10 : (0 <= i)) (PreH11 : (i <= k)) (PreH12 : (CandyPrefix i written )),
  (IntArray.seg out 0 i written )
  **  (IntArray.undef_seg out i n )
|--
  “ (i >= k) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (used = (triangular (k))) ”
  &&  “ (0 <= used) ”
  &&  “ (used <= n) ”
  &&  “ (n < (used + (k + 1 ) )) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= k) ”
  &&  “ (CandyPrefix i written ) ”
  &&  (((out + ((k - 1 ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i out (k - 1 ) 0 i written )
  **  (IntArray.undef_seg out i n )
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
Axiom proof_of_solver_entail_wit_1 : solver_entail_wit_1.
Axiom proof_of_solver_entail_wit_2 : solver_entail_wit_2.
Axiom proof_of_solver_entail_wit_3 : solver_entail_wit_3.
Axiom proof_of_solver_entail_wit_4 : solver_entail_wit_4.
Axiom proof_of_solver_entail_wit_5 : solver_entail_wit_5.
Axiom proof_of_solver_return_wit_1 : solver_return_wit_1.
Axiom proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1.
Axiom proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2.
Axiom proof_of_solver_partial_solve_wit_3 : solver_partial_solve_wit_3.

End VC_Correct.
