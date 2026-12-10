From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_lib.
Local Open Scope sac.

Module Specs.
Module solver.
Definition default : naive_C_Rules.Spec ([i32; i32], i64)%ctype :=
  fun F =>
HoareFun ([i32; i32], i64)%ctype
  (fun '((_ as n), (_ as k)) =>
  (“ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= (Zmin (n) (10))) ”
  &&  emp))
  (fun '((_ as n), (_ as k)) retval =>
  (“ (Spec n k retval ) ”
  &&  emp))
  F.
End solver.
Module free.
Definition default : naive_C_Rules.Spec ([ * void], void)%ctype :=
  fun F =>
HoareFun ([ * void], void)%ctype
  (fun ptr =>
  (EX (values: (@list Z))  (cap: Z) ,
  (Int64Array.full ptr cap values )))
  (fun ptr (_ : unit) =>
  (TT && emp ))
  F.
End free.
Module calloc.
Definition default : naive_C_Rules.Spec ([u32; u32],  * void)%ctype :=
  fun F =>
HoareFun ([u32; u32],  * void)%ctype
  (fun '((_ as nmemb), (_ as size)) =>
  (“ (0 <= nmemb) ”
  &&  “ (size = sizeof(INT64)) ”
  &&  emp))
  (fun '((_ as nmemb), (_ as size)) retval =>
  (“ (retval <> 0) ”
  &&  (Int64Array.full retval nmemb ((@repeat_Z Z) (0) (nmemb)) )))
  F.
End calloc.
End Specs.

Module FnPtrSpec.
Module solver.
Definition default : Assertion :=
  func_ptr_spec ( &( "solver" ) ) Specs.solver.default.
End solver.
Module free.
Definition default : Assertion :=
  func_ptr_spec ( &( "free" ) ) Specs.free.default.
End free.
Module calloc.
Definition default : Assertion :=
  func_ptr_spec ( &( "calloc" ) ) Specs.calloc.default.
End calloc.
End FnPtrSpec.

(*----- Function solver -----*)

Definition solver_safety_wit_1 :=
(
forall (n: Z) (k: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (2 <= k)) (PreH4 : (k <= (Zmin (n) (10)))),
  ((( &( "W" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ ((k + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k + 1 )) ”
) \/
(
forall (n: Z) (k: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (2 <= k)) (PreH4 : (k <= (Zmin (n) (10)))),
  ((( &( "W" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ ((k + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k + 1 )) ”
).

Definition solver_safety_wit_1_split_goal_1 :=
forall (n: Z) (k: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (2 <= k)) (PreH4 : (k <= (Zmin (n) (10)))),
  ((( &( "W" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ ((k + 1 ) <= INT_MAX) ”
.

Definition solver_safety_wit_1_split_goal_2 :=
forall (n: Z) (k: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (2 <= k)) (PreH4 : (k <= (Zmin (n) (10)))),
  ((( &( "W" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition solver_safety_wit_2 :=
forall (n: Z) (k: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (2 <= k)) (PreH4 : (k <= (Zmin (n) (10)))),
  ((( &( "W" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_3 :=
forall (n: Z) (k: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (2 <= k)) (PreH5 : (k <= (Zmin (n) (10)))),
  ((( &( "pref" ) )) # Ptr  |->_)
  **  (Int64Array.full retval (unsigned_last_nbits (((n + 1 ) * (k + 1 ) )) (32)) ((@repeat_Z Z) (0) ((unsigned_last_nbits (((n + 1 ) * (k + 1 ) )) (32)))) )
  **  ((( &( "dp" ) )) # Ptr  |-> retval)
  **  ((( &( "W" ) )) # Int  |-> (k + 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ ((n + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n + 1 )) ”
.

Definition solver_safety_wit_4 :=
forall (n: Z) (k: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (2 <= k)) (PreH5 : (k <= (Zmin (n) (10)))),
  ((( &( "pref" ) )) # Ptr  |->_)
  **  (Int64Array.full retval (unsigned_last_nbits (((n + 1 ) * (k + 1 ) )) (32)) ((@repeat_Z Z) (0) ((unsigned_last_nbits (((n + 1 ) * (k + 1 ) )) (32)))) )
  **  ((( &( "dp" ) )) # Ptr  |-> retval)
  **  ((( &( "W" ) )) # Int  |-> (k + 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_5 :=
forall (n: Z) (k: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (2 <= k)) (PreH4 : (k <= (Zmin (n) (10)))),
  ((( &( "dp" ) )) # Ptr  |->_)
  **  ((( &( "W" ) )) # Int  |-> (k + 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ ((n + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n + 1 )) ”
.

Definition solver_safety_wit_6 :=
forall (n: Z) (k: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (2 <= k)) (PreH4 : (k <= (Zmin (n) (10)))),
  ((( &( "dp" ) )) # Ptr  |->_)
  **  ((( &( "W" ) )) # Int  |-> (k + 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_7 :=
forall (n: Z) (k: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (2 <= k)) (PreH6 : (k <= (Zmin (n) (10)))),
  ((( &( "i" ) )) # Int  |->_)
  **  (Int64Array.full retval_2 (unsigned_last_nbits (((n + 1 ) * (k + 1 ) )) (32)) ((@repeat_Z Z) (0) ((unsigned_last_nbits (((n + 1 ) * (k + 1 ) )) (32)))) )
  **  ((( &( "pref" ) )) # Ptr  |-> retval_2)
  **  (Int64Array.full retval (unsigned_last_nbits (((n + 1 ) * (k + 1 ) )) (32)) ((@repeat_Z Z) (0) ((unsigned_last_nbits (((n + 1 ) * (k + 1 ) )) (32)))) )
  **  ((( &( "dp" ) )) # Ptr  |-> retval)
  **  ((( &( "W" ) )) # Int  |-> (k + 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_8 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= ((i * W ) + 1 ))) (PreH2 : (((i * W ) + 1 ) < ((n + 1 ) * W ))) (PreH3 : (0 <= (((i - 1 ) * W ) + 1 ))) (PreH4 : ((((i - 1 ) * W ) + 1 ) < ((n + 1 ) * W ))) (PreH5 : (k <= INT_MAX)) (PreH6 : (k >= INT_MIN)) (PreH7 : (i <= n)) (PreH8 : (W = (k + 1 ))) (PreH9 : (2 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (2 <= k)) (PreH12 : (k <= (Zmin (n) (10)))) (PreH13 : (0 <= ((n + 1 ) * W ))) (PreH14 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH15 : (1 <= i)) (PreH16 : (i <= (n + 1 ))) (PreH17 : (P082InitState n k i dl pl )) (PreH18 : (P082SemanticInit n k i dl pl )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  (Int64Array.full dp ((n + 1 ) * W ) dl )
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_9 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= ((i * W ) + 1 ))) (PreH2 : (((i * W ) + 1 ) < ((n + 1 ) * W ))) (PreH3 : (0 <= (((i - 1 ) * W ) + 1 ))) (PreH4 : ((((i - 1 ) * W ) + 1 ) < ((n + 1 ) * W ))) (PreH5 : (k <= INT_MAX)) (PreH6 : (k >= INT_MIN)) (PreH7 : (i <= n)) (PreH8 : (W = (k + 1 ))) (PreH9 : (2 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (2 <= k)) (PreH12 : (k <= (Zmin (n) (10)))) (PreH13 : (0 <= ((n + 1 ) * W ))) (PreH14 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH15 : (1 <= i)) (PreH16 : (i <= (n + 1 ))) (PreH17 : (P082InitState n k i dl pl )) (PreH18 : (P082SemanticInit n k i dl pl )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  (Int64Array.full dp ((n + 1 ) * W ) dl )
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_10 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= ((i * W ) + 1 ))) (PreH2 : (((i * W ) + 1 ) < ((n + 1 ) * W ))) (PreH3 : (0 <= (((i - 1 ) * W ) + 1 ))) (PreH4 : ((((i - 1 ) * W ) + 1 ) < ((n + 1 ) * W ))) (PreH5 : (k <= INT_MAX)) (PreH6 : (k >= INT_MIN)) (PreH7 : (i <= n)) (PreH8 : (W = (k + 1 ))) (PreH9 : (2 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (2 <= k)) (PreH12 : (k <= (Zmin (n) (10)))) (PreH13 : (0 <= ((n + 1 ) * W ))) (PreH14 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH15 : (1 <= i)) (PreH16 : (i <= (n + 1 ))) (PreH17 : (P082InitState n k i dl pl )) (PreH18 : (P082SemanticInit n k i dl pl )),
  (Int64Array.full dp ((n + 1 ) * W ) ((@replace_Znth Z) (((i * W ) + 1 )) (1) (dl)) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_11 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= ((i * W ) + 1 ))) (PreH2 : (((i * W ) + 1 ) < ((n + 1 ) * W ))) (PreH3 : (0 <= (((i - 1 ) * W ) + 1 ))) (PreH4 : ((((i - 1 ) * W ) + 1 ) < ((n + 1 ) * W ))) (PreH5 : (k <= INT_MAX)) (PreH6 : (k >= INT_MIN)) (PreH7 : (i <= n)) (PreH8 : (W = (k + 1 ))) (PreH9 : (2 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (2 <= k)) (PreH12 : (k <= (Zmin (n) (10)))) (PreH13 : (0 <= ((n + 1 ) * W ))) (PreH14 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH15 : (1 <= i)) (PreH16 : (i <= (n + 1 ))) (PreH17 : (P082InitState n k i dl pl )) (PreH18 : (P082SemanticInit n k i dl pl )),
  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  (Int64Array.full dp ((n + 1 ) * W ) ((@replace_Znth Z) (((i * W ) + 1 )) (1) (dl)) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ ((((Znth (((i - 1 ) * W ) + 1 ) pl 0) + 1 ) <> (INT64_MIN)) \/ (998244353 <> (-1))) ”
  &&  “ (998244353 <> 0) ”
.

Definition solver_safety_wit_12 :=
(
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= ((i * W ) + 1 ))) (PreH2 : (((i * W ) + 1 ) < ((n + 1 ) * W ))) (PreH3 : (0 <= (((i - 1 ) * W ) + 1 ))) (PreH4 : ((((i - 1 ) * W ) + 1 ) < ((n + 1 ) * W ))) (PreH5 : (k <= INT_MAX)) (PreH6 : (k >= INT_MIN)) (PreH7 : (i <= n)) (PreH8 : (W = (k + 1 ))) (PreH9 : (2 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (2 <= k)) (PreH12 : (k <= (Zmin (n) (10)))) (PreH13 : (0 <= ((n + 1 ) * W ))) (PreH14 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH15 : (1 <= i)) (PreH16 : (i <= (n + 1 ))) (PreH17 : (P082InitState n k i dl pl )) (PreH18 : (P082SemanticInit n k i dl pl )),
  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  (Int64Array.full dp ((n + 1 ) * W ) ((@replace_Znth Z) (((i * W ) + 1 )) (1) (dl)) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ (((Znth (((i - 1 ) * W ) + 1 ) pl 0) + 1 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth (((i - 1 ) * W ) + 1 ) pl 0) + 1 )) ”
) \/
(
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= ((i * W ) + 1 ))) (PreH2 : (((i * W ) + 1 ) < ((n + 1 ) * W ))) (PreH3 : (0 <= (((i - 1 ) * W ) + 1 ))) (PreH4 : ((((i - 1 ) * W ) + 1 ) < ((n + 1 ) * W ))) (PreH5 : (k <= INT_MAX)) (PreH6 : (k >= INT_MIN)) (PreH7 : (i <= n)) (PreH8 : (W = (k + 1 ))) (PreH9 : (2 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (2 <= k)) (PreH12 : (k <= (Zmin (n) (10)))) (PreH13 : (0 <= ((n + 1 ) * W ))) (PreH14 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH15 : (1 <= i)) (PreH16 : (i <= (n + 1 ))) (PreH17 : (P082InitState n k i dl pl )) (PreH18 : (P082SemanticInit n k i dl pl )),
  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  (Int64Array.full dp ((n + 1 ) * W ) ((@replace_Znth Z) (((i * W ) + 1 )) (1) (dl)) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ (((Znth (((i - 1 ) * W ) + 1 ) pl 0) + 1 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth (((i - 1 ) * W ) + 1 ) pl 0) + 1 )) ”
).

Definition solver_safety_wit_12_split_goal_1 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= ((i * W ) + 1 ))) (PreH2 : (((i * W ) + 1 ) < ((n + 1 ) * W ))) (PreH3 : (0 <= (((i - 1 ) * W ) + 1 ))) (PreH4 : ((((i - 1 ) * W ) + 1 ) < ((n + 1 ) * W ))) (PreH5 : (k <= INT_MAX)) (PreH6 : (k >= INT_MIN)) (PreH7 : (i <= n)) (PreH8 : (W = (k + 1 ))) (PreH9 : (2 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (2 <= k)) (PreH12 : (k <= (Zmin (n) (10)))) (PreH13 : (0 <= ((n + 1 ) * W ))) (PreH14 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH15 : (1 <= i)) (PreH16 : (i <= (n + 1 ))) (PreH17 : (P082InitState n k i dl pl )) (PreH18 : (P082SemanticInit n k i dl pl )),
  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  (Int64Array.full dp ((n + 1 ) * W ) ((@replace_Znth Z) (((i * W ) + 1 )) (1) (dl)) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ (((Znth (((i - 1 ) * W ) + 1 ) pl 0) + 1 ) <= INT64_MAX) ”
.

Definition solver_safety_wit_12_split_goal_2 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= ((i * W ) + 1 ))) (PreH2 : (((i * W ) + 1 ) < ((n + 1 ) * W ))) (PreH3 : (0 <= (((i - 1 ) * W ) + 1 ))) (PreH4 : ((((i - 1 ) * W ) + 1 ) < ((n + 1 ) * W ))) (PreH5 : (k <= INT_MAX)) (PreH6 : (k >= INT_MIN)) (PreH7 : (i <= n)) (PreH8 : (W = (k + 1 ))) (PreH9 : (2 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (2 <= k)) (PreH12 : (k <= (Zmin (n) (10)))) (PreH13 : (0 <= ((n + 1 ) * W ))) (PreH14 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH15 : (1 <= i)) (PreH16 : (i <= (n + 1 ))) (PreH17 : (P082InitState n k i dl pl )) (PreH18 : (P082SemanticInit n k i dl pl )),
  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  (Int64Array.full dp ((n + 1 ) * W ) ((@replace_Znth Z) (((i * W ) + 1 )) (1) (dl)) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ ((INT64_MIN) <= ((Znth (((i - 1 ) * W ) + 1 ) pl 0) + 1 )) ”
.

Definition solver_safety_wit_13 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= ((i * W ) + 1 ))) (PreH2 : (((i * W ) + 1 ) < ((n + 1 ) * W ))) (PreH3 : (0 <= (((i - 1 ) * W ) + 1 ))) (PreH4 : ((((i - 1 ) * W ) + 1 ) < ((n + 1 ) * W ))) (PreH5 : (k <= INT_MAX)) (PreH6 : (k >= INT_MIN)) (PreH7 : (i <= n)) (PreH8 : (W = (k + 1 ))) (PreH9 : (2 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (2 <= k)) (PreH12 : (k <= (Zmin (n) (10)))) (PreH13 : (0 <= ((n + 1 ) * W ))) (PreH14 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH15 : (1 <= i)) (PreH16 : (i <= (n + 1 ))) (PreH17 : (P082InitState n k i dl pl )) (PreH18 : (P082SemanticInit n k i dl pl )),
  (Int64Array.full dp ((n + 1 ) * W ) ((@replace_Znth Z) (((i * W ) + 1 )) (1) (dl)) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
|--
  “ ((i - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i - 1 )) ”
.

Definition solver_safety_wit_14 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= ((i * W ) + 1 ))) (PreH2 : (((i * W ) + 1 ) < ((n + 1 ) * W ))) (PreH3 : (0 <= (((i - 1 ) * W ) + 1 ))) (PreH4 : ((((i - 1 ) * W ) + 1 ) < ((n + 1 ) * W ))) (PreH5 : (k <= INT_MAX)) (PreH6 : (k >= INT_MIN)) (PreH7 : (i <= n)) (PreH8 : (W = (k + 1 ))) (PreH9 : (2 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (2 <= k)) (PreH12 : (k <= (Zmin (n) (10)))) (PreH13 : (0 <= ((n + 1 ) * W ))) (PreH14 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH15 : (1 <= i)) (PreH16 : (i <= (n + 1 ))) (PreH17 : (P082InitState n k i dl pl )) (PreH18 : (P082SemanticInit n k i dl pl )),
  (Int64Array.full dp ((n + 1 ) * W ) ((@replace_Znth Z) (((i * W ) + 1 )) (1) (dl)) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_15 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= ((i * W ) + 1 ))) (PreH2 : (((i * W ) + 1 ) < ((n + 1 ) * W ))) (PreH3 : (0 <= (((i - 1 ) * W ) + 1 ))) (PreH4 : ((((i - 1 ) * W ) + 1 ) < ((n + 1 ) * W ))) (PreH5 : (k <= INT_MAX)) (PreH6 : (k >= INT_MIN)) (PreH7 : (i <= n)) (PreH8 : (W = (k + 1 ))) (PreH9 : (2 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (2 <= k)) (PreH12 : (k <= (Zmin (n) (10)))) (PreH13 : (0 <= ((n + 1 ) * W ))) (PreH14 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH15 : (1 <= i)) (PreH16 : (i <= (n + 1 ))) (PreH17 : (P082InitState n k i dl pl )) (PreH18 : (P082SemanticInit n k i dl pl )),
  (Int64Array.full dp ((n + 1 ) * W ) ((@replace_Znth Z) (((i * W ) + 1 )) (1) (dl)) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_16 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= ((i * W ) + 1 ))) (PreH2 : (((i * W ) + 1 ) < ((n + 1 ) * W ))) (PreH3 : (0 <= (((i - 1 ) * W ) + 1 ))) (PreH4 : ((((i - 1 ) * W ) + 1 ) < ((n + 1 ) * W ))) (PreH5 : (k <= INT_MAX)) (PreH6 : (k >= INT_MIN)) (PreH7 : (i <= n)) (PreH8 : (W = (k + 1 ))) (PreH9 : (2 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (2 <= k)) (PreH12 : (k <= (Zmin (n) (10)))) (PreH13 : (0 <= ((n + 1 ) * W ))) (PreH14 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH15 : (1 <= i)) (PreH16 : (i <= (n + 1 ))) (PreH17 : (P082InitState n k i dl pl )) (PreH18 : (P082SemanticInit n k i dl pl )),
  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  (Int64Array.full dp ((n + 1 ) * W ) ((@replace_Znth Z) (((i * W ) + 1 )) (1) (dl)) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_17 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= ((i * W ) + 1 ))) (PreH2 : (((i * W ) + 1 ) < ((n + 1 ) * W ))) (PreH3 : (0 <= (((i - 1 ) * W ) + 1 ))) (PreH4 : ((((i - 1 ) * W ) + 1 ) < ((n + 1 ) * W ))) (PreH5 : (k <= INT_MAX)) (PreH6 : (k >= INT_MIN)) (PreH7 : (i <= n)) (PreH8 : (W = (k + 1 ))) (PreH9 : (2 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (2 <= k)) (PreH12 : (k <= (Zmin (n) (10)))) (PreH13 : (0 <= ((n + 1 ) * W ))) (PreH14 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH15 : (1 <= i)) (PreH16 : (i <= (n + 1 ))) (PreH17 : (P082InitState n k i dl pl )) (PreH18 : (P082SemanticInit n k i dl pl )),
  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  (Int64Array.full dp ((n + 1 ) * W ) ((@replace_Znth Z) (((i * W ) + 1 )) (1) (dl)) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ (998244353 <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= 998244353) ”
.

Definition solver_safety_wit_18 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= ((i * W ) + 1 ))) (PreH2 : (((i * W ) + 1 ) < ((n + 1 ) * W ))) (PreH3 : (0 <= (((i - 1 ) * W ) + 1 ))) (PreH4 : ((((i - 1 ) * W ) + 1 ) < ((n + 1 ) * W ))) (PreH5 : (k <= INT_MAX)) (PreH6 : (k >= INT_MIN)) (PreH7 : (i <= n)) (PreH8 : (W = (k + 1 ))) (PreH9 : (2 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (2 <= k)) (PreH12 : (k <= (Zmin (n) (10)))) (PreH13 : (0 <= ((n + 1 ) * W ))) (PreH14 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH15 : (1 <= i)) (PreH16 : (i <= (n + 1 ))) (PreH17 : (P082InitState n k i dl pl )) (PreH18 : (P082SemanticInit n k i dl pl )),
  (Int64Array.full pref ((n + 1 ) * W ) ((@replace_Znth Z) (((i * W ) + 1 )) ((((Znth (((i - 1 ) * W ) + 1 ) pl 0) + 1 ) % ( 998244353 ) )) (pl)) )
  **  (Int64Array.full dp ((n + 1 ) * W ) ((@replace_Znth Z) (((i * W ) + 1 )) (1) (dl)) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_19 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= ((i * W ) + 1 ))) (PreH2 : (((i * W ) + 1 ) < ((n + 1 ) * W ))) (PreH3 : (0 <= (((i - 1 ) * W ) + 1 ))) (PreH4 : ((((i - 1 ) * W ) + 1 ) < ((n + 1 ) * W ))) (PreH5 : (k <= INT_MAX)) (PreH6 : (k >= INT_MIN)) (PreH7 : (i <= n)) (PreH8 : (W = (k + 1 ))) (PreH9 : (2 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (2 <= k)) (PreH12 : (k <= (Zmin (n) (10)))) (PreH13 : (0 <= ((n + 1 ) * W ))) (PreH14 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH15 : (1 <= i)) (PreH16 : (i <= (n + 1 ))) (PreH17 : (P082InitState n k i dl pl )) (PreH18 : (P082SemanticInit n k i dl pl )),
  (Int64Array.full pref ((n + 1 ) * W ) ((@replace_Znth Z) (((i * W ) + 1 )) ((((Znth (((i - 1 ) * W ) + 1 ) pl 0) + 1 ) % ( 998244353 ) )) (pl)) )
  **  (Int64Array.full dp ((n + 1 ) * W ) ((@replace_Znth Z) (((i * W ) + 1 )) (1) (dl)) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_20 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (i > n)) (PreH2 : (W = (k + 1 ))) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (2 <= k)) (PreH6 : (k <= (Zmin (n) (10)))) (PreH7 : (0 <= ((n + 1 ) * W ))) (PreH8 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH9 : (1 <= i)) (PreH10 : (i <= (n + 1 ))) (PreH11 : (P082InitState n k i dl pl )) (PreH12 : (P082SemanticInit n k i dl pl )),
  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  (Int64Array.full dp ((n + 1 ) * W ) dl )
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_21 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (dp: Z) (pref: Z)  (PreH1 : (j <= k)) (PreH2 : (W = (k + 1 ))) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (2 <= k)) (PreH6 : (k <= (Zmin (n) (10)))) (PreH7 : (0 <= ((n + 1 ) * W ))) (PreH8 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH9 : (2 <= j)) (PreH10 : (j <= (k + 1 ))) (PreH11 : (P082ColumnsState n k j dl pl )) (PreH12 : (P082SemanticColumns n k j dl pl )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  (Int64Array.full dp ((n + 1 ) * W ) dl )
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_22 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH2 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH3 : (k <= INT_MAX)) (PreH4 : (k >= INT_MIN)) (PreH5 : (i <= n)) (PreH6 : (W = (k + 1 ))) (PreH7 : (2 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (2 <= k)) (PreH10 : (k <= (Zmin (n) (10)))) (PreH11 : (0 <= ((n + 1 ) * W ))) (PreH12 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH13 : (2 <= j)) (PreH14 : (j <= k)) (PreH15 : (1 <= i)) (PreH16 : (i <= (n + 1 ))) (PreH17 : (P082ColumnProgress n k j i dl pl )) (PreH18 : (P082SemanticProgress n k j i dl pl )),
  ((( &( "val" ) )) # Int64  |->_)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  (Int64Array.full dp ((n + 1 ) * W ) dl )
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
|--
  “ ((j - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j - 1 )) ”
.

Definition solver_safety_wit_23 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH2 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH3 : (k <= INT_MAX)) (PreH4 : (k >= INT_MIN)) (PreH5 : (i <= n)) (PreH6 : (W = (k + 1 ))) (PreH7 : (2 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (2 <= k)) (PreH10 : (k <= (Zmin (n) (10)))) (PreH11 : (0 <= ((n + 1 ) * W ))) (PreH12 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH13 : (2 <= j)) (PreH14 : (j <= k)) (PreH15 : (1 <= i)) (PreH16 : (i <= (n + 1 ))) (PreH17 : (P082ColumnProgress n k j i dl pl )) (PreH18 : (P082SemanticProgress n k j i dl pl )),
  ((( &( "val" ) )) # Int64  |->_)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  (Int64Array.full dp ((n + 1 ) * W ) dl )
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
|--
  “ ((i - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i - 1 )) ”
.

Definition solver_safety_wit_24 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH2 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH3 : (k <= INT_MAX)) (PreH4 : (k >= INT_MIN)) (PreH5 : (i <= n)) (PreH6 : (W = (k + 1 ))) (PreH7 : (2 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (2 <= k)) (PreH10 : (k <= (Zmin (n) (10)))) (PreH11 : (0 <= ((n + 1 ) * W ))) (PreH12 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH13 : (2 <= j)) (PreH14 : (j <= k)) (PreH15 : (1 <= i)) (PreH16 : (i <= (n + 1 ))) (PreH17 : (P082ColumnProgress n k j i dl pl )) (PreH18 : (P082SemanticProgress n k j i dl pl )),
  ((( &( "val" ) )) # Int64  |->_)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  (Int64Array.full dp ((n + 1 ) * W ) dl )
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_25 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH2 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH3 : (k <= INT_MAX)) (PreH4 : (k >= INT_MIN)) (PreH5 : (i <= n)) (PreH6 : (W = (k + 1 ))) (PreH7 : (2 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (2 <= k)) (PreH10 : (k <= (Zmin (n) (10)))) (PreH11 : (0 <= ((n + 1 ) * W ))) (PreH12 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH13 : (2 <= j)) (PreH14 : (j <= k)) (PreH15 : (1 <= i)) (PreH16 : (i <= (n + 1 ))) (PreH17 : (P082ColumnProgress n k j i dl pl )) (PreH18 : (P082SemanticProgress n k j i dl pl )),
  ((( &( "val" ) )) # Int64  |->_)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  (Int64Array.full dp ((n + 1 ) * W ) dl )
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_26 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH2 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH3 : (k <= INT_MAX)) (PreH4 : (k >= INT_MIN)) (PreH5 : (i <= n)) (PreH6 : (W = (k + 1 ))) (PreH7 : (2 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (2 <= k)) (PreH10 : (k <= (Zmin (n) (10)))) (PreH11 : (0 <= ((n + 1 ) * W ))) (PreH12 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH13 : (2 <= j)) (PreH14 : (j <= k)) (PreH15 : (1 <= i)) (PreH16 : (i <= (n + 1 ))) (PreH17 : (P082ColumnProgress n k j i dl pl )) (PreH18 : (P082SemanticProgress n k j i dl pl )),
  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  ((( &( "val" ) )) # Int64  |-> (Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  (Int64Array.full dp ((n + 1 ) * W ) dl )
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ (3 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 3) ”
.

Definition solver_safety_wit_27 :=
(
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= (((i - 2 ) * W ) + (j - 1 ) ))) (PreH2 : ((((i - 2 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH3 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH4 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH5 : (i >= 3)) (PreH6 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH7 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH8 : (k <= INT_MAX)) (PreH9 : (k >= INT_MIN)) (PreH10 : (i <= n)) (PreH11 : (W = (k + 1 ))) (PreH12 : (2 <= n)) (PreH13 : (n <= 200000)) (PreH14 : (2 <= k)) (PreH15 : (k <= (Zmin (n) (10)))) (PreH16 : (0 <= ((n + 1 ) * W ))) (PreH17 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH18 : (2 <= j)) (PreH19 : (j <= k)) (PreH20 : (1 <= i)) (PreH21 : (i <= (n + 1 ))) (PreH22 : (P082ColumnProgress n k j i dl pl )) (PreH23 : (P082SemanticProgress n k j i dl pl )),
  (Int64Array.full dp ((n + 1 ) * W ) dl )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  ((( &( "val" ) )) # Int64  |-> (Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0))
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) )) ”
) \/
(
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= (((i - 2 ) * W ) + (j - 1 ) ))) (PreH2 : ((((i - 2 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH3 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH4 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH5 : (i >= 3)) (PreH6 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH7 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH8 : (k <= INT_MAX)) (PreH9 : (k >= INT_MIN)) (PreH10 : (i <= n)) (PreH11 : (W = (k + 1 ))) (PreH12 : (2 <= n)) (PreH13 : (n <= 200000)) (PreH14 : (2 <= k)) (PreH15 : (k <= (Zmin (n) (10)))) (PreH16 : (0 <= ((n + 1 ) * W ))) (PreH17 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH18 : (2 <= j)) (PreH19 : (j <= k)) (PreH20 : (1 <= i)) (PreH21 : (i <= (n + 1 ))) (PreH22 : (P082ColumnProgress n k j i dl pl )) (PreH23 : (P082SemanticProgress n k j i dl pl )),
  (Int64Array.full dp ((n + 1 ) * W ) dl )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  ((( &( "val" ) )) # Int64  |-> (Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0))
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) )) ”
).

Definition solver_safety_wit_27_split_goal_1 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= (((i - 2 ) * W ) + (j - 1 ) ))) (PreH2 : ((((i - 2 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH3 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH4 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH5 : (i >= 3)) (PreH6 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH7 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH8 : (k <= INT_MAX)) (PreH9 : (k >= INT_MIN)) (PreH10 : (i <= n)) (PreH11 : (W = (k + 1 ))) (PreH12 : (2 <= n)) (PreH13 : (n <= 200000)) (PreH14 : (2 <= k)) (PreH15 : (k <= (Zmin (n) (10)))) (PreH16 : (0 <= ((n + 1 ) * W ))) (PreH17 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH18 : (2 <= j)) (PreH19 : (j <= k)) (PreH20 : (1 <= i)) (PreH21 : (i <= (n + 1 ))) (PreH22 : (P082ColumnProgress n k j i dl pl )) (PreH23 : (P082SemanticProgress n k j i dl pl )),
  (Int64Array.full dp ((n + 1 ) * W ) dl )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  ((( &( "val" ) )) # Int64  |-> (Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0))
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) <= INT64_MAX) ”
.

Definition solver_safety_wit_27_split_goal_2 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= (((i - 2 ) * W ) + (j - 1 ) ))) (PreH2 : ((((i - 2 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH3 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH4 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH5 : (i >= 3)) (PreH6 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH7 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH8 : (k <= INT_MAX)) (PreH9 : (k >= INT_MIN)) (PreH10 : (i <= n)) (PreH11 : (W = (k + 1 ))) (PreH12 : (2 <= n)) (PreH13 : (n <= 200000)) (PreH14 : (2 <= k)) (PreH15 : (k <= (Zmin (n) (10)))) (PreH16 : (0 <= ((n + 1 ) * W ))) (PreH17 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH18 : (2 <= j)) (PreH19 : (j <= k)) (PreH20 : (1 <= i)) (PreH21 : (i <= (n + 1 ))) (PreH22 : (P082ColumnProgress n k j i dl pl )) (PreH23 : (P082SemanticProgress n k j i dl pl )),
  (Int64Array.full dp ((n + 1 ) * W ) dl )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  ((( &( "val" ) )) # Int64  |-> (Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0))
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ ((INT64_MIN) <= ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) )) ”
.

Definition solver_safety_wit_28 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= (((i - 2 ) * W ) + (j - 1 ) ))) (PreH2 : ((((i - 2 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH3 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH4 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH5 : (i >= 3)) (PreH6 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH7 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH8 : (k <= INT_MAX)) (PreH9 : (k >= INT_MIN)) (PreH10 : (i <= n)) (PreH11 : (W = (k + 1 ))) (PreH12 : (2 <= n)) (PreH13 : (n <= 200000)) (PreH14 : (2 <= k)) (PreH15 : (k <= (Zmin (n) (10)))) (PreH16 : (0 <= ((n + 1 ) * W ))) (PreH17 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH18 : (2 <= j)) (PreH19 : (j <= k)) (PreH20 : (1 <= i)) (PreH21 : (i <= (n + 1 ))) (PreH22 : (P082ColumnProgress n k j i dl pl )) (PreH23 : (P082SemanticProgress n k j i dl pl )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  ((( &( "val" ) )) # Int64  |-> (Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0))
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  (Int64Array.full dp ((n + 1 ) * W ) dl )
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ ((j - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j - 1 )) ”
.

Definition solver_safety_wit_29 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= (((i - 2 ) * W ) + (j - 1 ) ))) (PreH2 : ((((i - 2 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH3 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH4 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH5 : (i >= 3)) (PreH6 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH7 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH8 : (k <= INT_MAX)) (PreH9 : (k >= INT_MIN)) (PreH10 : (i <= n)) (PreH11 : (W = (k + 1 ))) (PreH12 : (2 <= n)) (PreH13 : (n <= 200000)) (PreH14 : (2 <= k)) (PreH15 : (k <= (Zmin (n) (10)))) (PreH16 : (0 <= ((n + 1 ) * W ))) (PreH17 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH18 : (2 <= j)) (PreH19 : (j <= k)) (PreH20 : (1 <= i)) (PreH21 : (i <= (n + 1 ))) (PreH22 : (P082ColumnProgress n k j i dl pl )) (PreH23 : (P082SemanticProgress n k j i dl pl )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  ((( &( "val" ) )) # Int64  |-> (Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0))
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  (Int64Array.full dp ((n + 1 ) * W ) dl )
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ ((i - 2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i - 2 )) ”
.

Definition solver_safety_wit_30 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= (((i - 2 ) * W ) + (j - 1 ) ))) (PreH2 : ((((i - 2 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH3 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH4 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH5 : (i >= 3)) (PreH6 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH7 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH8 : (k <= INT_MAX)) (PreH9 : (k >= INT_MIN)) (PreH10 : (i <= n)) (PreH11 : (W = (k + 1 ))) (PreH12 : (2 <= n)) (PreH13 : (n <= 200000)) (PreH14 : (2 <= k)) (PreH15 : (k <= (Zmin (n) (10)))) (PreH16 : (0 <= ((n + 1 ) * W ))) (PreH17 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH18 : (2 <= j)) (PreH19 : (j <= k)) (PreH20 : (1 <= i)) (PreH21 : (i <= (n + 1 ))) (PreH22 : (P082ColumnProgress n k j i dl pl )) (PreH23 : (P082SemanticProgress n k j i dl pl )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  ((( &( "val" ) )) # Int64  |-> (Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0))
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  (Int64Array.full dp ((n + 1 ) * W ) dl )
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_31 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= (((i - 2 ) * W ) + (j - 1 ) ))) (PreH2 : ((((i - 2 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH3 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH4 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH5 : (i >= 3)) (PreH6 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH7 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH8 : (k <= INT_MAX)) (PreH9 : (k >= INT_MIN)) (PreH10 : (i <= n)) (PreH11 : (W = (k + 1 ))) (PreH12 : (2 <= n)) (PreH13 : (n <= 200000)) (PreH14 : (2 <= k)) (PreH15 : (k <= (Zmin (n) (10)))) (PreH16 : (0 <= ((n + 1 ) * W ))) (PreH17 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH18 : (2 <= j)) (PreH19 : (j <= k)) (PreH20 : (1 <= i)) (PreH21 : (i <= (n + 1 ))) (PreH22 : (P082ColumnProgress n k j i dl pl )) (PreH23 : (P082SemanticProgress n k j i dl pl )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  ((( &( "val" ) )) # Int64  |-> (Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0))
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  (Int64Array.full dp ((n + 1 ) * W ) dl )
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_32 :=
(
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= (((i - 1 ) * W ) + k ))) (PreH2 : ((((i - 1 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH3 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) <= INT64_MAX)) (PreH4 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) >= INT64_MIN)) (PreH5 : (j <= INT_MAX)) (PreH6 : (j >= INT_MIN)) (PreH7 : (j = k)) (PreH8 : (0 <= (((i - 2 ) * W ) + (j - 1 ) ))) (PreH9 : ((((i - 2 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH10 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH11 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH12 : (i >= 3)) (PreH13 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH14 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH15 : (k <= INT_MAX)) (PreH16 : (k >= INT_MIN)) (PreH17 : (i <= n)) (PreH18 : (W = (k + 1 ))) (PreH19 : (2 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (2 <= k)) (PreH22 : (k <= (Zmin (n) (10)))) (PreH23 : (0 <= ((n + 1 ) * W ))) (PreH24 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH25 : (2 <= j)) (PreH26 : (j <= k)) (PreH27 : (1 <= i)) (PreH28 : (i <= (n + 1 ))) (PreH29 : (P082ColumnProgress n k j i dl pl )) (PreH30 : (P082SemanticProgress n k j i dl pl )),
  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (Int64Array.full dp ((n + 1 ) * W ) dl )
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "val" ) )) # Int64  |-> ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ))
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) )) ”
) \/
(
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= (((i - 1 ) * W ) + k ))) (PreH2 : ((((i - 1 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH3 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) <= INT64_MAX)) (PreH4 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) >= INT64_MIN)) (PreH5 : (j <= INT_MAX)) (PreH6 : (j >= INT_MIN)) (PreH7 : (j = k)) (PreH8 : (0 <= (((i - 2 ) * W ) + (j - 1 ) ))) (PreH9 : ((((i - 2 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH10 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH11 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH12 : (i >= 3)) (PreH13 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH14 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH15 : (k <= INT_MAX)) (PreH16 : (k >= INT_MIN)) (PreH17 : (i <= n)) (PreH18 : (W = (k + 1 ))) (PreH19 : (2 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (2 <= k)) (PreH22 : (k <= (Zmin (n) (10)))) (PreH23 : (0 <= ((n + 1 ) * W ))) (PreH24 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH25 : (2 <= j)) (PreH26 : (j <= k)) (PreH27 : (1 <= i)) (PreH28 : (i <= (n + 1 ))) (PreH29 : (P082ColumnProgress n k j i dl pl )) (PreH30 : (P082SemanticProgress n k j i dl pl )),
  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (Int64Array.full dp ((n + 1 ) * W ) dl )
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "val" ) )) # Int64  |-> ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ))
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) )) ”
).

Definition solver_safety_wit_32_split_goal_1 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= (((i - 1 ) * W ) + k ))) (PreH2 : ((((i - 1 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH3 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) <= INT64_MAX)) (PreH4 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) >= INT64_MIN)) (PreH5 : (j <= INT_MAX)) (PreH6 : (j >= INT_MIN)) (PreH7 : (j = k)) (PreH8 : (0 <= (((i - 2 ) * W ) + (j - 1 ) ))) (PreH9 : ((((i - 2 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH10 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH11 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH12 : (i >= 3)) (PreH13 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH14 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH15 : (k <= INT_MAX)) (PreH16 : (k >= INT_MIN)) (PreH17 : (i <= n)) (PreH18 : (W = (k + 1 ))) (PreH19 : (2 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (2 <= k)) (PreH22 : (k <= (Zmin (n) (10)))) (PreH23 : (0 <= ((n + 1 ) * W ))) (PreH24 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH25 : (2 <= j)) (PreH26 : (j <= k)) (PreH27 : (1 <= i)) (PreH28 : (i <= (n + 1 ))) (PreH29 : (P082ColumnProgress n k j i dl pl )) (PreH30 : (P082SemanticProgress n k j i dl pl )),
  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (Int64Array.full dp ((n + 1 ) * W ) dl )
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "val" ) )) # Int64  |-> ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ))
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) <= INT64_MAX) ”
.

Definition solver_safety_wit_32_split_goal_2 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= (((i - 1 ) * W ) + k ))) (PreH2 : ((((i - 1 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH3 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) <= INT64_MAX)) (PreH4 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) >= INT64_MIN)) (PreH5 : (j <= INT_MAX)) (PreH6 : (j >= INT_MIN)) (PreH7 : (j = k)) (PreH8 : (0 <= (((i - 2 ) * W ) + (j - 1 ) ))) (PreH9 : ((((i - 2 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH10 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH11 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH12 : (i >= 3)) (PreH13 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH14 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH15 : (k <= INT_MAX)) (PreH16 : (k >= INT_MIN)) (PreH17 : (i <= n)) (PreH18 : (W = (k + 1 ))) (PreH19 : (2 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (2 <= k)) (PreH22 : (k <= (Zmin (n) (10)))) (PreH23 : (0 <= ((n + 1 ) * W ))) (PreH24 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH25 : (2 <= j)) (PreH26 : (j <= k)) (PreH27 : (1 <= i)) (PreH28 : (i <= (n + 1 ))) (PreH29 : (P082ColumnProgress n k j i dl pl )) (PreH30 : (P082SemanticProgress n k j i dl pl )),
  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (Int64Array.full dp ((n + 1 ) * W ) dl )
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "val" ) )) # Int64  |-> ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ))
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ ((INT64_MIN) <= (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) )) ”
.

Definition solver_safety_wit_33 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= (((i - 1 ) * W ) + k ))) (PreH2 : ((((i - 1 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH3 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) <= INT64_MAX)) (PreH4 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) >= INT64_MIN)) (PreH5 : (j <= INT_MAX)) (PreH6 : (j >= INT_MIN)) (PreH7 : (j = k)) (PreH8 : (0 <= (((i - 2 ) * W ) + (j - 1 ) ))) (PreH9 : ((((i - 2 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH10 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH11 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH12 : (i >= 3)) (PreH13 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH14 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH15 : (k <= INT_MAX)) (PreH16 : (k >= INT_MIN)) (PreH17 : (i <= n)) (PreH18 : (W = (k + 1 ))) (PreH19 : (2 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (2 <= k)) (PreH22 : (k <= (Zmin (n) (10)))) (PreH23 : (0 <= ((n + 1 ) * W ))) (PreH24 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH25 : (2 <= j)) (PreH26 : (j <= k)) (PreH27 : (1 <= i)) (PreH28 : (i <= (n + 1 ))) (PreH29 : (P082ColumnProgress n k j i dl pl )) (PreH30 : (P082SemanticProgress n k j i dl pl )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (Int64Array.full dp ((n + 1 ) * W ) dl )
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  ((( &( "val" ) )) # Int64  |-> ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ))
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ ((i - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i - 1 )) ”
.

Definition solver_safety_wit_34 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= (((i - 1 ) * W ) + k ))) (PreH2 : ((((i - 1 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH3 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) <= INT64_MAX)) (PreH4 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) >= INT64_MIN)) (PreH5 : (j <= INT_MAX)) (PreH6 : (j >= INT_MIN)) (PreH7 : (j = k)) (PreH8 : (0 <= (((i - 2 ) * W ) + (j - 1 ) ))) (PreH9 : ((((i - 2 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH10 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH11 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH12 : (i >= 3)) (PreH13 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH14 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH15 : (k <= INT_MAX)) (PreH16 : (k >= INT_MIN)) (PreH17 : (i <= n)) (PreH18 : (W = (k + 1 ))) (PreH19 : (2 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (2 <= k)) (PreH22 : (k <= (Zmin (n) (10)))) (PreH23 : (0 <= ((n + 1 ) * W ))) (PreH24 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH25 : (2 <= j)) (PreH26 : (j <= k)) (PreH27 : (1 <= i)) (PreH28 : (i <= (n + 1 ))) (PreH29 : (P082ColumnProgress n k j i dl pl )) (PreH30 : (P082SemanticProgress n k j i dl pl )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (Int64Array.full dp ((n + 1 ) * W ) dl )
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  ((( &( "val" ) )) # Int64  |-> ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ))
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_35 :=
(
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= (((i - 1 ) * W ) + k ))) (PreH2 : ((((i - 1 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH3 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH4 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH5 : (j <= INT_MAX)) (PreH6 : (j >= INT_MIN)) (PreH7 : (j = k)) (PreH8 : (i < 3)) (PreH9 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH10 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH11 : (k <= INT_MAX)) (PreH12 : (k >= INT_MIN)) (PreH13 : (i <= n)) (PreH14 : (W = (k + 1 ))) (PreH15 : (2 <= n)) (PreH16 : (n <= 200000)) (PreH17 : (2 <= k)) (PreH18 : (k <= (Zmin (n) (10)))) (PreH19 : (0 <= ((n + 1 ) * W ))) (PreH20 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH21 : (2 <= j)) (PreH22 : (j <= k)) (PreH23 : (1 <= i)) (PreH24 : (i <= (n + 1 ))) (PreH25 : (P082ColumnProgress n k j i dl pl )) (PreH26 : (P082SemanticProgress n k j i dl pl )),
  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "val" ) )) # Int64  |-> (Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0))
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  (Int64Array.full dp ((n + 1 ) * W ) dl )
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) )) ”
) \/
(
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= (((i - 1 ) * W ) + k ))) (PreH2 : ((((i - 1 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH3 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH4 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH5 : (j <= INT_MAX)) (PreH6 : (j >= INT_MIN)) (PreH7 : (j = k)) (PreH8 : (i < 3)) (PreH9 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH10 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH11 : (k <= INT_MAX)) (PreH12 : (k >= INT_MIN)) (PreH13 : (i <= n)) (PreH14 : (W = (k + 1 ))) (PreH15 : (2 <= n)) (PreH16 : (n <= 200000)) (PreH17 : (2 <= k)) (PreH18 : (k <= (Zmin (n) (10)))) (PreH19 : (0 <= ((n + 1 ) * W ))) (PreH20 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH21 : (2 <= j)) (PreH22 : (j <= k)) (PreH23 : (1 <= i)) (PreH24 : (i <= (n + 1 ))) (PreH25 : (P082ColumnProgress n k j i dl pl )) (PreH26 : (P082SemanticProgress n k j i dl pl )),
  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "val" ) )) # Int64  |-> (Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0))
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  (Int64Array.full dp ((n + 1 ) * W ) dl )
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) )) ”
).

Definition solver_safety_wit_35_split_goal_1 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= (((i - 1 ) * W ) + k ))) (PreH2 : ((((i - 1 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH3 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH4 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH5 : (j <= INT_MAX)) (PreH6 : (j >= INT_MIN)) (PreH7 : (j = k)) (PreH8 : (i < 3)) (PreH9 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH10 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH11 : (k <= INT_MAX)) (PreH12 : (k >= INT_MIN)) (PreH13 : (i <= n)) (PreH14 : (W = (k + 1 ))) (PreH15 : (2 <= n)) (PreH16 : (n <= 200000)) (PreH17 : (2 <= k)) (PreH18 : (k <= (Zmin (n) (10)))) (PreH19 : (0 <= ((n + 1 ) * W ))) (PreH20 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH21 : (2 <= j)) (PreH22 : (j <= k)) (PreH23 : (1 <= i)) (PreH24 : (i <= (n + 1 ))) (PreH25 : (P082ColumnProgress n k j i dl pl )) (PreH26 : (P082SemanticProgress n k j i dl pl )),
  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "val" ) )) # Int64  |-> (Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0))
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  (Int64Array.full dp ((n + 1 ) * W ) dl )
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) <= INT64_MAX) ”
.

Definition solver_safety_wit_35_split_goal_2 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= (((i - 1 ) * W ) + k ))) (PreH2 : ((((i - 1 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH3 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH4 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH5 : (j <= INT_MAX)) (PreH6 : (j >= INT_MIN)) (PreH7 : (j = k)) (PreH8 : (i < 3)) (PreH9 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH10 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH11 : (k <= INT_MAX)) (PreH12 : (k >= INT_MIN)) (PreH13 : (i <= n)) (PreH14 : (W = (k + 1 ))) (PreH15 : (2 <= n)) (PreH16 : (n <= 200000)) (PreH17 : (2 <= k)) (PreH18 : (k <= (Zmin (n) (10)))) (PreH19 : (0 <= ((n + 1 ) * W ))) (PreH20 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH21 : (2 <= j)) (PreH22 : (j <= k)) (PreH23 : (1 <= i)) (PreH24 : (i <= (n + 1 ))) (PreH25 : (P082ColumnProgress n k j i dl pl )) (PreH26 : (P082SemanticProgress n k j i dl pl )),
  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "val" ) )) # Int64  |-> (Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0))
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  (Int64Array.full dp ((n + 1 ) * W ) dl )
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ ((INT64_MIN) <= ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) )) ”
.

Definition solver_safety_wit_36 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= (((i - 1 ) * W ) + k ))) (PreH2 : ((((i - 1 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH3 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH4 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH5 : (j <= INT_MAX)) (PreH6 : (j >= INT_MIN)) (PreH7 : (j = k)) (PreH8 : (i < 3)) (PreH9 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH10 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH11 : (k <= INT_MAX)) (PreH12 : (k >= INT_MIN)) (PreH13 : (i <= n)) (PreH14 : (W = (k + 1 ))) (PreH15 : (2 <= n)) (PreH16 : (n <= 200000)) (PreH17 : (2 <= k)) (PreH18 : (k <= (Zmin (n) (10)))) (PreH19 : (0 <= ((n + 1 ) * W ))) (PreH20 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH21 : (2 <= j)) (PreH22 : (j <= k)) (PreH23 : (1 <= i)) (PreH24 : (i <= (n + 1 ))) (PreH25 : (P082ColumnProgress n k j i dl pl )) (PreH26 : (P082SemanticProgress n k j i dl pl )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  ((( &( "val" ) )) # Int64  |-> (Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0))
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  (Int64Array.full dp ((n + 1 ) * W ) dl )
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ ((i - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i - 1 )) ”
.

Definition solver_safety_wit_37 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= (((i - 1 ) * W ) + k ))) (PreH2 : ((((i - 1 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH3 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH4 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH5 : (j <= INT_MAX)) (PreH6 : (j >= INT_MIN)) (PreH7 : (j = k)) (PreH8 : (i < 3)) (PreH9 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH10 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH11 : (k <= INT_MAX)) (PreH12 : (k >= INT_MIN)) (PreH13 : (i <= n)) (PreH14 : (W = (k + 1 ))) (PreH15 : (2 <= n)) (PreH16 : (n <= 200000)) (PreH17 : (2 <= k)) (PreH18 : (k <= (Zmin (n) (10)))) (PreH19 : (0 <= ((n + 1 ) * W ))) (PreH20 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH21 : (2 <= j)) (PreH22 : (j <= k)) (PreH23 : (1 <= i)) (PreH24 : (i <= (n + 1 ))) (PreH25 : (P082ColumnProgress n k j i dl pl )) (PreH26 : (P082SemanticProgress n k j i dl pl )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  ((( &( "val" ) )) # Int64  |-> (Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0))
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  (Int64Array.full dp ((n + 1 ) * W ) dl )
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_38 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= (((i - 1 ) * W ) + k ))) (PreH2 : ((((i - 1 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH3 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) <= INT64_MAX)) (PreH4 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) >= INT64_MIN)) (PreH5 : (j <= INT_MAX)) (PreH6 : (j >= INT_MIN)) (PreH7 : (j = k)) (PreH8 : (0 <= (((i - 2 ) * W ) + (j - 1 ) ))) (PreH9 : ((((i - 2 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH10 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH11 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH12 : (i >= 3)) (PreH13 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH14 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH15 : (k <= INT_MAX)) (PreH16 : (k >= INT_MIN)) (PreH17 : (i <= n)) (PreH18 : (W = (k + 1 ))) (PreH19 : (2 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (2 <= k)) (PreH22 : (k <= (Zmin (n) (10)))) (PreH23 : (0 <= ((n + 1 ) * W ))) (PreH24 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH25 : (2 <= j)) (PreH26 : (j <= k)) (PreH27 : (1 <= i)) (PreH28 : (i <= (n + 1 ))) (PreH29 : (P082ColumnProgress n k j i dl pl )) (PreH30 : (P082SemanticProgress n k j i dl pl )),
  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (Int64Array.full dp ((n + 1 ) * W ) dl )
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "val" ) )) # Int64  |-> (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ))
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ (3 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 3) ”
.

Definition solver_safety_wit_39 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= (((i - 1 ) * W ) + k ))) (PreH2 : ((((i - 1 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH3 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH4 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH5 : (j <= INT_MAX)) (PreH6 : (j >= INT_MIN)) (PreH7 : (j = k)) (PreH8 : (i < 3)) (PreH9 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH10 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH11 : (k <= INT_MAX)) (PreH12 : (k >= INT_MIN)) (PreH13 : (i <= n)) (PreH14 : (W = (k + 1 ))) (PreH15 : (2 <= n)) (PreH16 : (n <= 200000)) (PreH17 : (2 <= k)) (PreH18 : (k <= (Zmin (n) (10)))) (PreH19 : (0 <= ((n + 1 ) * W ))) (PreH20 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH21 : (2 <= j)) (PreH22 : (j <= k)) (PreH23 : (1 <= i)) (PreH24 : (i <= (n + 1 ))) (PreH25 : (P082ColumnProgress n k j i dl pl )) (PreH26 : (P082SemanticProgress n k j i dl pl )),
  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "val" ) )) # Int64  |-> ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ))
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  (Int64Array.full dp ((n + 1 ) * W ) dl )
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ (3 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 3) ”
.

Definition solver_safety_wit_40 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (i < 3)) (PreH2 : (0 <= (((i - 1 ) * W ) + k ))) (PreH3 : ((((i - 1 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH4 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) <= INT64_MAX)) (PreH5 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) >= INT64_MIN)) (PreH6 : (j <= INT_MAX)) (PreH7 : (j >= INT_MIN)) (PreH8 : (j = k)) (PreH9 : (0 <= (((i - 2 ) * W ) + (j - 1 ) ))) (PreH10 : ((((i - 2 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH11 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH12 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH13 : (i >= 3)) (PreH14 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH15 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH16 : (k <= INT_MAX)) (PreH17 : (k >= INT_MIN)) (PreH18 : (i <= n)) (PreH19 : (W = (k + 1 ))) (PreH20 : (2 <= n)) (PreH21 : (n <= 200000)) (PreH22 : (2 <= k)) (PreH23 : (k <= (Zmin (n) (10)))) (PreH24 : (0 <= ((n + 1 ) * W ))) (PreH25 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH26 : (2 <= j)) (PreH27 : (j <= k)) (PreH28 : (1 <= i)) (PreH29 : (i <= (n + 1 ))) (PreH30 : (P082ColumnProgress n k j i dl pl )) (PreH31 : (P082SemanticProgress n k j i dl pl )),
  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (Int64Array.full dp ((n + 1 ) * W ) dl )
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "val" ) )) # Int64  |-> (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ))
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ False ”
.

Definition solver_safety_wit_41 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (i >= 3)) (PreH2 : (0 <= (((i - 1 ) * W ) + k ))) (PreH3 : ((((i - 1 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH4 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH5 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH6 : (j <= INT_MAX)) (PreH7 : (j >= INT_MIN)) (PreH8 : (j = k)) (PreH9 : (i < 3)) (PreH10 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH11 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH12 : (k <= INT_MAX)) (PreH13 : (k >= INT_MIN)) (PreH14 : (i <= n)) (PreH15 : (W = (k + 1 ))) (PreH16 : (2 <= n)) (PreH17 : (n <= 200000)) (PreH18 : (2 <= k)) (PreH19 : (k <= (Zmin (n) (10)))) (PreH20 : (0 <= ((n + 1 ) * W ))) (PreH21 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH22 : (2 <= j)) (PreH23 : (j <= k)) (PreH24 : (1 <= i)) (PreH25 : (i <= (n + 1 ))) (PreH26 : (P082ColumnProgress n k j i dl pl )) (PreH27 : (P082SemanticProgress n k j i dl pl )),
  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "val" ) )) # Int64  |-> ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ))
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  (Int64Array.full dp ((n + 1 ) * W ) dl )
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ False ”
.

Definition solver_safety_wit_42 :=
(
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= (((i - 2 ) * W ) + k ))) (PreH2 : ((((i - 2 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH3 : ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) <= INT64_MAX)) (PreH4 : ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) >= INT64_MIN)) (PreH5 : (i >= 3)) (PreH6 : (0 <= (((i - 1 ) * W ) + k ))) (PreH7 : ((((i - 1 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH8 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) <= INT64_MAX)) (PreH9 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) >= INT64_MIN)) (PreH10 : (j <= INT_MAX)) (PreH11 : (j >= INT_MIN)) (PreH12 : (j = k)) (PreH13 : (0 <= (((i - 2 ) * W ) + (j - 1 ) ))) (PreH14 : ((((i - 2 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH15 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH16 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH17 : (i >= 3)) (PreH18 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH19 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH20 : (k <= INT_MAX)) (PreH21 : (k >= INT_MIN)) (PreH22 : (i <= n)) (PreH23 : (W = (k + 1 ))) (PreH24 : (2 <= n)) (PreH25 : (n <= 200000)) (PreH26 : (2 <= k)) (PreH27 : (k <= (Zmin (n) (10)))) (PreH28 : (0 <= ((n + 1 ) * W ))) (PreH29 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH30 : (2 <= j)) (PreH31 : (j <= k)) (PreH32 : (1 <= i)) (PreH33 : (i <= (n + 1 ))) (PreH34 : (P082ColumnProgress n k j i dl pl )) (PreH35 : (P082SemanticProgress n k j i dl pl )),
  (Int64Array.full dp ((n + 1 ) * W ) dl )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "val" ) )) # Int64  |-> (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ))
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ (((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) )) ”
) \/
(
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= (((i - 2 ) * W ) + k ))) (PreH2 : ((((i - 2 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH3 : ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) <= INT64_MAX)) (PreH4 : ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) >= INT64_MIN)) (PreH5 : (i >= 3)) (PreH6 : (0 <= (((i - 1 ) * W ) + k ))) (PreH7 : ((((i - 1 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH8 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) <= INT64_MAX)) (PreH9 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) >= INT64_MIN)) (PreH10 : (j <= INT_MAX)) (PreH11 : (j >= INT_MIN)) (PreH12 : (j = k)) (PreH13 : (0 <= (((i - 2 ) * W ) + (j - 1 ) ))) (PreH14 : ((((i - 2 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH15 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH16 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH17 : (i >= 3)) (PreH18 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH19 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH20 : (k <= INT_MAX)) (PreH21 : (k >= INT_MIN)) (PreH22 : (i <= n)) (PreH23 : (W = (k + 1 ))) (PreH24 : (2 <= n)) (PreH25 : (n <= 200000)) (PreH26 : (2 <= k)) (PreH27 : (k <= (Zmin (n) (10)))) (PreH28 : (0 <= ((n + 1 ) * W ))) (PreH29 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH30 : (2 <= j)) (PreH31 : (j <= k)) (PreH32 : (1 <= i)) (PreH33 : (i <= (n + 1 ))) (PreH34 : (P082ColumnProgress n k j i dl pl )) (PreH35 : (P082SemanticProgress n k j i dl pl )),
  (Int64Array.full dp ((n + 1 ) * W ) dl )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "val" ) )) # Int64  |-> (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ))
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ (((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) )) ”
).

Definition solver_safety_wit_42_split_goal_1 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= (((i - 2 ) * W ) + k ))) (PreH2 : ((((i - 2 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH3 : ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) <= INT64_MAX)) (PreH4 : ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) >= INT64_MIN)) (PreH5 : (i >= 3)) (PreH6 : (0 <= (((i - 1 ) * W ) + k ))) (PreH7 : ((((i - 1 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH8 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) <= INT64_MAX)) (PreH9 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) >= INT64_MIN)) (PreH10 : (j <= INT_MAX)) (PreH11 : (j >= INT_MIN)) (PreH12 : (j = k)) (PreH13 : (0 <= (((i - 2 ) * W ) + (j - 1 ) ))) (PreH14 : ((((i - 2 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH15 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH16 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH17 : (i >= 3)) (PreH18 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH19 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH20 : (k <= INT_MAX)) (PreH21 : (k >= INT_MIN)) (PreH22 : (i <= n)) (PreH23 : (W = (k + 1 ))) (PreH24 : (2 <= n)) (PreH25 : (n <= 200000)) (PreH26 : (2 <= k)) (PreH27 : (k <= (Zmin (n) (10)))) (PreH28 : (0 <= ((n + 1 ) * W ))) (PreH29 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH30 : (2 <= j)) (PreH31 : (j <= k)) (PreH32 : (1 <= i)) (PreH33 : (i <= (n + 1 ))) (PreH34 : (P082ColumnProgress n k j i dl pl )) (PreH35 : (P082SemanticProgress n k j i dl pl )),
  (Int64Array.full dp ((n + 1 ) * W ) dl )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "val" ) )) # Int64  |-> (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ))
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ (((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ) <= INT64_MAX) ”
.

Definition solver_safety_wit_42_split_goal_2 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= (((i - 2 ) * W ) + k ))) (PreH2 : ((((i - 2 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH3 : ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) <= INT64_MAX)) (PreH4 : ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) >= INT64_MIN)) (PreH5 : (i >= 3)) (PreH6 : (0 <= (((i - 1 ) * W ) + k ))) (PreH7 : ((((i - 1 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH8 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) <= INT64_MAX)) (PreH9 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) >= INT64_MIN)) (PreH10 : (j <= INT_MAX)) (PreH11 : (j >= INT_MIN)) (PreH12 : (j = k)) (PreH13 : (0 <= (((i - 2 ) * W ) + (j - 1 ) ))) (PreH14 : ((((i - 2 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH15 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH16 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH17 : (i >= 3)) (PreH18 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH19 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH20 : (k <= INT_MAX)) (PreH21 : (k >= INT_MIN)) (PreH22 : (i <= n)) (PreH23 : (W = (k + 1 ))) (PreH24 : (2 <= n)) (PreH25 : (n <= 200000)) (PreH26 : (2 <= k)) (PreH27 : (k <= (Zmin (n) (10)))) (PreH28 : (0 <= ((n + 1 ) * W ))) (PreH29 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH30 : (2 <= j)) (PreH31 : (j <= k)) (PreH32 : (1 <= i)) (PreH33 : (i <= (n + 1 ))) (PreH34 : (P082ColumnProgress n k j i dl pl )) (PreH35 : (P082SemanticProgress n k j i dl pl )),
  (Int64Array.full dp ((n + 1 ) * W ) dl )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "val" ) )) # Int64  |-> (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ))
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ ((INT64_MIN) <= ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) )) ”
.

Definition solver_safety_wit_43 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= (((i - 2 ) * W ) + k ))) (PreH2 : ((((i - 2 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH3 : ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) <= INT64_MAX)) (PreH4 : ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) >= INT64_MIN)) (PreH5 : (i >= 3)) (PreH6 : (0 <= (((i - 1 ) * W ) + k ))) (PreH7 : ((((i - 1 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH8 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) <= INT64_MAX)) (PreH9 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) >= INT64_MIN)) (PreH10 : (j <= INT_MAX)) (PreH11 : (j >= INT_MIN)) (PreH12 : (j = k)) (PreH13 : (0 <= (((i - 2 ) * W ) + (j - 1 ) ))) (PreH14 : ((((i - 2 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH15 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH16 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH17 : (i >= 3)) (PreH18 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH19 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH20 : (k <= INT_MAX)) (PreH21 : (k >= INT_MIN)) (PreH22 : (i <= n)) (PreH23 : (W = (k + 1 ))) (PreH24 : (2 <= n)) (PreH25 : (n <= 200000)) (PreH26 : (2 <= k)) (PreH27 : (k <= (Zmin (n) (10)))) (PreH28 : (0 <= ((n + 1 ) * W ))) (PreH29 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH30 : (2 <= j)) (PreH31 : (j <= k)) (PreH32 : (1 <= i)) (PreH33 : (i <= (n + 1 ))) (PreH34 : (P082ColumnProgress n k j i dl pl )) (PreH35 : (P082SemanticProgress n k j i dl pl )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  (Int64Array.full dp ((n + 1 ) * W ) dl )
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "val" ) )) # Int64  |-> (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ))
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ ((i - 2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i - 2 )) ”
.

Definition solver_safety_wit_44 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= (((i - 2 ) * W ) + k ))) (PreH2 : ((((i - 2 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH3 : ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) <= INT64_MAX)) (PreH4 : ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) >= INT64_MIN)) (PreH5 : (i >= 3)) (PreH6 : (0 <= (((i - 1 ) * W ) + k ))) (PreH7 : ((((i - 1 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH8 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) <= INT64_MAX)) (PreH9 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) >= INT64_MIN)) (PreH10 : (j <= INT_MAX)) (PreH11 : (j >= INT_MIN)) (PreH12 : (j = k)) (PreH13 : (0 <= (((i - 2 ) * W ) + (j - 1 ) ))) (PreH14 : ((((i - 2 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH15 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH16 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH17 : (i >= 3)) (PreH18 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH19 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH20 : (k <= INT_MAX)) (PreH21 : (k >= INT_MIN)) (PreH22 : (i <= n)) (PreH23 : (W = (k + 1 ))) (PreH24 : (2 <= n)) (PreH25 : (n <= 200000)) (PreH26 : (2 <= k)) (PreH27 : (k <= (Zmin (n) (10)))) (PreH28 : (0 <= ((n + 1 ) * W ))) (PreH29 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH30 : (2 <= j)) (PreH31 : (j <= k)) (PreH32 : (1 <= i)) (PreH33 : (i <= (n + 1 ))) (PreH34 : (P082ColumnProgress n k j i dl pl )) (PreH35 : (P082SemanticProgress n k j i dl pl )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  (Int64Array.full dp ((n + 1 ) * W ) dl )
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "val" ) )) # Int64  |-> (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ))
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_45 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= ((i * W ) + j ))) (PreH2 : (((i * W ) + j ) < ((n + 1 ) * W ))) (PreH3 : (((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ) <= INT64_MAX)) (PreH4 : (((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ) >= INT64_MIN)) (PreH5 : (0 <= (((i - 2 ) * W ) + k ))) (PreH6 : ((((i - 2 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH7 : ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) <= INT64_MAX)) (PreH8 : ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) >= INT64_MIN)) (PreH9 : (i >= 3)) (PreH10 : (0 <= (((i - 1 ) * W ) + k ))) (PreH11 : ((((i - 1 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH12 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) <= INT64_MAX)) (PreH13 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) >= INT64_MIN)) (PreH14 : (j <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (j = k)) (PreH17 : (0 <= (((i - 2 ) * W ) + (j - 1 ) ))) (PreH18 : ((((i - 2 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH19 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH20 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH21 : (i >= 3)) (PreH22 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH23 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH24 : (k <= INT_MAX)) (PreH25 : (k >= INT_MIN)) (PreH26 : (i <= n)) (PreH27 : (W = (k + 1 ))) (PreH28 : (2 <= n)) (PreH29 : (n <= 200000)) (PreH30 : (2 <= k)) (PreH31 : (k <= (Zmin (n) (10)))) (PreH32 : (0 <= ((n + 1 ) * W ))) (PreH33 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH34 : (2 <= j)) (PreH35 : (j <= k)) (PreH36 : (1 <= i)) (PreH37 : (i <= (n + 1 ))) (PreH38 : (P082ColumnProgress n k j i dl pl )) (PreH39 : (P082SemanticProgress n k j i dl pl )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (Int64Array.full dp ((n + 1 ) * W ) dl )
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  ((( &( "val" ) )) # Int64  |-> ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ))
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ ((((((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ) % ( 998244353 ) ) + 998244353 ) <> (INT64_MIN)) \/ (998244353 <> (-1))) ”
  &&  “ (998244353 <> 0) ”
.

Definition solver_safety_wit_46 :=
(
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= ((i * W ) + j ))) (PreH2 : (((i * W ) + j ) < ((n + 1 ) * W ))) (PreH3 : (((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ) <= INT64_MAX)) (PreH4 : (((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ) >= INT64_MIN)) (PreH5 : (0 <= (((i - 2 ) * W ) + k ))) (PreH6 : ((((i - 2 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH7 : ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) <= INT64_MAX)) (PreH8 : ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) >= INT64_MIN)) (PreH9 : (i >= 3)) (PreH10 : (0 <= (((i - 1 ) * W ) + k ))) (PreH11 : ((((i - 1 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH12 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) <= INT64_MAX)) (PreH13 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) >= INT64_MIN)) (PreH14 : (j <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (j = k)) (PreH17 : (0 <= (((i - 2 ) * W ) + (j - 1 ) ))) (PreH18 : ((((i - 2 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH19 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH20 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH21 : (i >= 3)) (PreH22 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH23 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH24 : (k <= INT_MAX)) (PreH25 : (k >= INT_MIN)) (PreH26 : (i <= n)) (PreH27 : (W = (k + 1 ))) (PreH28 : (2 <= n)) (PreH29 : (n <= 200000)) (PreH30 : (2 <= k)) (PreH31 : (k <= (Zmin (n) (10)))) (PreH32 : (0 <= ((n + 1 ) * W ))) (PreH33 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH34 : (2 <= j)) (PreH35 : (j <= k)) (PreH36 : (1 <= i)) (PreH37 : (i <= (n + 1 ))) (PreH38 : (P082ColumnProgress n k j i dl pl )) (PreH39 : (P082SemanticProgress n k j i dl pl )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (Int64Array.full dp ((n + 1 ) * W ) dl )
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  ((( &( "val" ) )) # Int64  |-> ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ))
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ (((((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ) % ( 998244353 ) ) + 998244353 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ) % ( 998244353 ) ) + 998244353 )) ”
) \/
(
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= ((i * W ) + j ))) (PreH2 : (((i * W ) + j ) < ((n + 1 ) * W ))) (PreH3 : (((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ) <= INT64_MAX)) (PreH4 : (((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ) >= INT64_MIN)) (PreH5 : (0 <= (((i - 2 ) * W ) + k ))) (PreH6 : ((((i - 2 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH7 : ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) <= INT64_MAX)) (PreH8 : ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) >= INT64_MIN)) (PreH9 : (i >= 3)) (PreH10 : (0 <= (((i - 1 ) * W ) + k ))) (PreH11 : ((((i - 1 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH12 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) <= INT64_MAX)) (PreH13 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) >= INT64_MIN)) (PreH14 : (j <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (j = k)) (PreH17 : (0 <= (((i - 2 ) * W ) + (j - 1 ) ))) (PreH18 : ((((i - 2 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH19 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH20 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH21 : (i >= 3)) (PreH22 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH23 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH24 : (k <= INT_MAX)) (PreH25 : (k >= INT_MIN)) (PreH26 : (i <= n)) (PreH27 : (W = (k + 1 ))) (PreH28 : (2 <= n)) (PreH29 : (n <= 200000)) (PreH30 : (2 <= k)) (PreH31 : (k <= (Zmin (n) (10)))) (PreH32 : (0 <= ((n + 1 ) * W ))) (PreH33 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH34 : (2 <= j)) (PreH35 : (j <= k)) (PreH36 : (1 <= i)) (PreH37 : (i <= (n + 1 ))) (PreH38 : (P082ColumnProgress n k j i dl pl )) (PreH39 : (P082SemanticProgress n k j i dl pl )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (Int64Array.full dp ((n + 1 ) * W ) dl )
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  ((( &( "val" ) )) # Int64  |-> ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ))
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ (((((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ) % ( 998244353 ) ) + 998244353 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ) % ( 998244353 ) ) + 998244353 )) ”
).

Definition solver_safety_wit_46_split_goal_1 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= ((i * W ) + j ))) (PreH2 : (((i * W ) + j ) < ((n + 1 ) * W ))) (PreH3 : (((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ) <= INT64_MAX)) (PreH4 : (((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ) >= INT64_MIN)) (PreH5 : (0 <= (((i - 2 ) * W ) + k ))) (PreH6 : ((((i - 2 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH7 : ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) <= INT64_MAX)) (PreH8 : ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) >= INT64_MIN)) (PreH9 : (i >= 3)) (PreH10 : (0 <= (((i - 1 ) * W ) + k ))) (PreH11 : ((((i - 1 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH12 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) <= INT64_MAX)) (PreH13 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) >= INT64_MIN)) (PreH14 : (j <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (j = k)) (PreH17 : (0 <= (((i - 2 ) * W ) + (j - 1 ) ))) (PreH18 : ((((i - 2 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH19 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH20 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH21 : (i >= 3)) (PreH22 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH23 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH24 : (k <= INT_MAX)) (PreH25 : (k >= INT_MIN)) (PreH26 : (i <= n)) (PreH27 : (W = (k + 1 ))) (PreH28 : (2 <= n)) (PreH29 : (n <= 200000)) (PreH30 : (2 <= k)) (PreH31 : (k <= (Zmin (n) (10)))) (PreH32 : (0 <= ((n + 1 ) * W ))) (PreH33 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH34 : (2 <= j)) (PreH35 : (j <= k)) (PreH36 : (1 <= i)) (PreH37 : (i <= (n + 1 ))) (PreH38 : (P082ColumnProgress n k j i dl pl )) (PreH39 : (P082SemanticProgress n k j i dl pl )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (Int64Array.full dp ((n + 1 ) * W ) dl )
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  ((( &( "val" ) )) # Int64  |-> ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ))
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ (((((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ) % ( 998244353 ) ) + 998244353 ) <= INT64_MAX) ”
.

Definition solver_safety_wit_46_split_goal_2 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= ((i * W ) + j ))) (PreH2 : (((i * W ) + j ) < ((n + 1 ) * W ))) (PreH3 : (((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ) <= INT64_MAX)) (PreH4 : (((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ) >= INT64_MIN)) (PreH5 : (0 <= (((i - 2 ) * W ) + k ))) (PreH6 : ((((i - 2 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH7 : ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) <= INT64_MAX)) (PreH8 : ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) >= INT64_MIN)) (PreH9 : (i >= 3)) (PreH10 : (0 <= (((i - 1 ) * W ) + k ))) (PreH11 : ((((i - 1 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH12 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) <= INT64_MAX)) (PreH13 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) >= INT64_MIN)) (PreH14 : (j <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (j = k)) (PreH17 : (0 <= (((i - 2 ) * W ) + (j - 1 ) ))) (PreH18 : ((((i - 2 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH19 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH20 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH21 : (i >= 3)) (PreH22 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH23 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH24 : (k <= INT_MAX)) (PreH25 : (k >= INT_MIN)) (PreH26 : (i <= n)) (PreH27 : (W = (k + 1 ))) (PreH28 : (2 <= n)) (PreH29 : (n <= 200000)) (PreH30 : (2 <= k)) (PreH31 : (k <= (Zmin (n) (10)))) (PreH32 : (0 <= ((n + 1 ) * W ))) (PreH33 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH34 : (2 <= j)) (PreH35 : (j <= k)) (PreH36 : (1 <= i)) (PreH37 : (i <= (n + 1 ))) (PreH38 : (P082ColumnProgress n k j i dl pl )) (PreH39 : (P082SemanticProgress n k j i dl pl )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (Int64Array.full dp ((n + 1 ) * W ) dl )
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  ((( &( "val" ) )) # Int64  |-> ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ))
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ ((INT64_MIN) <= ((((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ) % ( 998244353 ) ) + 998244353 )) ”
.

Definition solver_safety_wit_47 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= ((i * W ) + j ))) (PreH2 : (((i * W ) + j ) < ((n + 1 ) * W ))) (PreH3 : (((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ) <= INT64_MAX)) (PreH4 : (((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ) >= INT64_MIN)) (PreH5 : (0 <= (((i - 2 ) * W ) + k ))) (PreH6 : ((((i - 2 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH7 : ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) <= INT64_MAX)) (PreH8 : ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) >= INT64_MIN)) (PreH9 : (i >= 3)) (PreH10 : (0 <= (((i - 1 ) * W ) + k ))) (PreH11 : ((((i - 1 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH12 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) <= INT64_MAX)) (PreH13 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) >= INT64_MIN)) (PreH14 : (j <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (j = k)) (PreH17 : (0 <= (((i - 2 ) * W ) + (j - 1 ) ))) (PreH18 : ((((i - 2 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH19 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH20 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH21 : (i >= 3)) (PreH22 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH23 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH24 : (k <= INT_MAX)) (PreH25 : (k >= INT_MIN)) (PreH26 : (i <= n)) (PreH27 : (W = (k + 1 ))) (PreH28 : (2 <= n)) (PreH29 : (n <= 200000)) (PreH30 : (2 <= k)) (PreH31 : (k <= (Zmin (n) (10)))) (PreH32 : (0 <= ((n + 1 ) * W ))) (PreH33 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH34 : (2 <= j)) (PreH35 : (j <= k)) (PreH36 : (1 <= i)) (PreH37 : (i <= (n + 1 ))) (PreH38 : (P082ColumnProgress n k j i dl pl )) (PreH39 : (P082SemanticProgress n k j i dl pl )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (Int64Array.full dp ((n + 1 ) * W ) dl )
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  ((( &( "val" ) )) # Int64  |-> ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ))
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ ((((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ) <> (INT64_MIN)) \/ (998244353 <> (-1))) ”
  &&  “ (998244353 <> 0) ”
.

Definition solver_safety_wit_48 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= ((i * W ) + j ))) (PreH2 : (((i * W ) + j ) < ((n + 1 ) * W ))) (PreH3 : (((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ) <= INT64_MAX)) (PreH4 : (((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ) >= INT64_MIN)) (PreH5 : (0 <= (((i - 2 ) * W ) + k ))) (PreH6 : ((((i - 2 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH7 : ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) <= INT64_MAX)) (PreH8 : ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) >= INT64_MIN)) (PreH9 : (i >= 3)) (PreH10 : (0 <= (((i - 1 ) * W ) + k ))) (PreH11 : ((((i - 1 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH12 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) <= INT64_MAX)) (PreH13 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) >= INT64_MIN)) (PreH14 : (j <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (j = k)) (PreH17 : (0 <= (((i - 2 ) * W ) + (j - 1 ) ))) (PreH18 : ((((i - 2 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH19 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH20 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH21 : (i >= 3)) (PreH22 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH23 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH24 : (k <= INT_MAX)) (PreH25 : (k >= INT_MIN)) (PreH26 : (i <= n)) (PreH27 : (W = (k + 1 ))) (PreH28 : (2 <= n)) (PreH29 : (n <= 200000)) (PreH30 : (2 <= k)) (PreH31 : (k <= (Zmin (n) (10)))) (PreH32 : (0 <= ((n + 1 ) * W ))) (PreH33 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH34 : (2 <= j)) (PreH35 : (j <= k)) (PreH36 : (1 <= i)) (PreH37 : (i <= (n + 1 ))) (PreH38 : (P082ColumnProgress n k j i dl pl )) (PreH39 : (P082SemanticProgress n k j i dl pl )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (Int64Array.full dp ((n + 1 ) * W ) dl )
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  ((( &( "val" ) )) # Int64  |-> ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ))
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ (998244353 <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= 998244353) ”
.

Definition solver_safety_wit_49 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= ((i * W ) + j ))) (PreH2 : (((i * W ) + j ) < ((n + 1 ) * W ))) (PreH3 : (((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ) <= INT64_MAX)) (PreH4 : (((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ) >= INT64_MIN)) (PreH5 : (0 <= (((i - 2 ) * W ) + k ))) (PreH6 : ((((i - 2 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH7 : ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) <= INT64_MAX)) (PreH8 : ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) >= INT64_MIN)) (PreH9 : (i >= 3)) (PreH10 : (0 <= (((i - 1 ) * W ) + k ))) (PreH11 : ((((i - 1 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH12 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) <= INT64_MAX)) (PreH13 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) >= INT64_MIN)) (PreH14 : (j <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (j = k)) (PreH17 : (0 <= (((i - 2 ) * W ) + (j - 1 ) ))) (PreH18 : ((((i - 2 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH19 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH20 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH21 : (i >= 3)) (PreH22 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH23 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH24 : (k <= INT_MAX)) (PreH25 : (k >= INT_MIN)) (PreH26 : (i <= n)) (PreH27 : (W = (k + 1 ))) (PreH28 : (2 <= n)) (PreH29 : (n <= 200000)) (PreH30 : (2 <= k)) (PreH31 : (k <= (Zmin (n) (10)))) (PreH32 : (0 <= ((n + 1 ) * W ))) (PreH33 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH34 : (2 <= j)) (PreH35 : (j <= k)) (PreH36 : (1 <= i)) (PreH37 : (i <= (n + 1 ))) (PreH38 : (P082ColumnProgress n k j i dl pl )) (PreH39 : (P082SemanticProgress n k j i dl pl )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (Int64Array.full dp ((n + 1 ) * W ) dl )
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  ((( &( "val" ) )) # Int64  |-> ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ))
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ (998244353 <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= 998244353) ”
.

Definition solver_safety_wit_50 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= ((i * W ) + j ))) (PreH2 : (((i * W ) + j ) < ((n + 1 ) * W ))) (PreH3 : (((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ) <= INT64_MAX)) (PreH4 : (((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ) >= INT64_MIN)) (PreH5 : (0 <= (((i - 2 ) * W ) + k ))) (PreH6 : ((((i - 2 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH7 : ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) <= INT64_MAX)) (PreH8 : ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) >= INT64_MIN)) (PreH9 : (i >= 3)) (PreH10 : (0 <= (((i - 1 ) * W ) + k ))) (PreH11 : ((((i - 1 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH12 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) <= INT64_MAX)) (PreH13 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) >= INT64_MIN)) (PreH14 : (j <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (j = k)) (PreH17 : (0 <= (((i - 2 ) * W ) + (j - 1 ) ))) (PreH18 : ((((i - 2 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH19 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH20 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH21 : (i >= 3)) (PreH22 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH23 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH24 : (k <= INT_MAX)) (PreH25 : (k >= INT_MIN)) (PreH26 : (i <= n)) (PreH27 : (W = (k + 1 ))) (PreH28 : (2 <= n)) (PreH29 : (n <= 200000)) (PreH30 : (2 <= k)) (PreH31 : (k <= (Zmin (n) (10)))) (PreH32 : (0 <= ((n + 1 ) * W ))) (PreH33 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH34 : (2 <= j)) (PreH35 : (j <= k)) (PreH36 : (1 <= i)) (PreH37 : (i <= (n + 1 ))) (PreH38 : (P082ColumnProgress n k j i dl pl )) (PreH39 : (P082SemanticProgress n k j i dl pl )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (Int64Array.full dp ((n + 1 ) * W ) dl )
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  ((( &( "val" ) )) # Int64  |-> ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ))
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ (998244353 <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= 998244353) ”
.

Definition solver_safety_wit_51 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= ((i * W ) + j ))) (PreH2 : (((i * W ) + j ) < ((n + 1 ) * W ))) (PreH3 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) <= INT64_MAX)) (PreH4 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) >= INT64_MIN)) (PreH5 : (i < 3)) (PreH6 : (0 <= (((i - 1 ) * W ) + k ))) (PreH7 : ((((i - 1 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH8 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH9 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH10 : (j <= INT_MAX)) (PreH11 : (j >= INT_MIN)) (PreH12 : (j = k)) (PreH13 : (i < 3)) (PreH14 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH15 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH16 : (k <= INT_MAX)) (PreH17 : (k >= INT_MIN)) (PreH18 : (i <= n)) (PreH19 : (W = (k + 1 ))) (PreH20 : (2 <= n)) (PreH21 : (n <= 200000)) (PreH22 : (2 <= k)) (PreH23 : (k <= (Zmin (n) (10)))) (PreH24 : (0 <= ((n + 1 ) * W ))) (PreH25 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH26 : (2 <= j)) (PreH27 : (j <= k)) (PreH28 : (1 <= i)) (PreH29 : (i <= (n + 1 ))) (PreH30 : (P082ColumnProgress n k j i dl pl )) (PreH31 : (P082SemanticProgress n k j i dl pl )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "val" ) )) # Int64  |-> ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ))
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  (Int64Array.full dp ((n + 1 ) * W ) dl )
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ ((((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) % ( 998244353 ) ) + 998244353 ) <> (INT64_MIN)) \/ (998244353 <> (-1))) ”
  &&  “ (998244353 <> 0) ”
.

Definition solver_safety_wit_52 :=
(
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= ((i * W ) + j ))) (PreH2 : (((i * W ) + j ) < ((n + 1 ) * W ))) (PreH3 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) <= INT64_MAX)) (PreH4 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) >= INT64_MIN)) (PreH5 : (i < 3)) (PreH6 : (0 <= (((i - 1 ) * W ) + k ))) (PreH7 : ((((i - 1 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH8 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH9 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH10 : (j <= INT_MAX)) (PreH11 : (j >= INT_MIN)) (PreH12 : (j = k)) (PreH13 : (i < 3)) (PreH14 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH15 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH16 : (k <= INT_MAX)) (PreH17 : (k >= INT_MIN)) (PreH18 : (i <= n)) (PreH19 : (W = (k + 1 ))) (PreH20 : (2 <= n)) (PreH21 : (n <= 200000)) (PreH22 : (2 <= k)) (PreH23 : (k <= (Zmin (n) (10)))) (PreH24 : (0 <= ((n + 1 ) * W ))) (PreH25 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH26 : (2 <= j)) (PreH27 : (j <= k)) (PreH28 : (1 <= i)) (PreH29 : (i <= (n + 1 ))) (PreH30 : (P082ColumnProgress n k j i dl pl )) (PreH31 : (P082SemanticProgress n k j i dl pl )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "val" ) )) # Int64  |-> ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ))
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  (Int64Array.full dp ((n + 1 ) * W ) dl )
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ (((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) % ( 998244353 ) ) + 998244353 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) % ( 998244353 ) ) + 998244353 )) ”
) \/
(
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= ((i * W ) + j ))) (PreH2 : (((i * W ) + j ) < ((n + 1 ) * W ))) (PreH3 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) <= INT64_MAX)) (PreH4 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) >= INT64_MIN)) (PreH5 : (i < 3)) (PreH6 : (0 <= (((i - 1 ) * W ) + k ))) (PreH7 : ((((i - 1 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH8 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH9 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH10 : (j <= INT_MAX)) (PreH11 : (j >= INT_MIN)) (PreH12 : (j = k)) (PreH13 : (i < 3)) (PreH14 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH15 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH16 : (k <= INT_MAX)) (PreH17 : (k >= INT_MIN)) (PreH18 : (i <= n)) (PreH19 : (W = (k + 1 ))) (PreH20 : (2 <= n)) (PreH21 : (n <= 200000)) (PreH22 : (2 <= k)) (PreH23 : (k <= (Zmin (n) (10)))) (PreH24 : (0 <= ((n + 1 ) * W ))) (PreH25 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH26 : (2 <= j)) (PreH27 : (j <= k)) (PreH28 : (1 <= i)) (PreH29 : (i <= (n + 1 ))) (PreH30 : (P082ColumnProgress n k j i dl pl )) (PreH31 : (P082SemanticProgress n k j i dl pl )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "val" ) )) # Int64  |-> ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ))
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  (Int64Array.full dp ((n + 1 ) * W ) dl )
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ (((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) % ( 998244353 ) ) + 998244353 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) % ( 998244353 ) ) + 998244353 )) ”
).

Definition solver_safety_wit_52_split_goal_1 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= ((i * W ) + j ))) (PreH2 : (((i * W ) + j ) < ((n + 1 ) * W ))) (PreH3 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) <= INT64_MAX)) (PreH4 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) >= INT64_MIN)) (PreH5 : (i < 3)) (PreH6 : (0 <= (((i - 1 ) * W ) + k ))) (PreH7 : ((((i - 1 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH8 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH9 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH10 : (j <= INT_MAX)) (PreH11 : (j >= INT_MIN)) (PreH12 : (j = k)) (PreH13 : (i < 3)) (PreH14 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH15 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH16 : (k <= INT_MAX)) (PreH17 : (k >= INT_MIN)) (PreH18 : (i <= n)) (PreH19 : (W = (k + 1 ))) (PreH20 : (2 <= n)) (PreH21 : (n <= 200000)) (PreH22 : (2 <= k)) (PreH23 : (k <= (Zmin (n) (10)))) (PreH24 : (0 <= ((n + 1 ) * W ))) (PreH25 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH26 : (2 <= j)) (PreH27 : (j <= k)) (PreH28 : (1 <= i)) (PreH29 : (i <= (n + 1 ))) (PreH30 : (P082ColumnProgress n k j i dl pl )) (PreH31 : (P082SemanticProgress n k j i dl pl )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "val" ) )) # Int64  |-> ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ))
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  (Int64Array.full dp ((n + 1 ) * W ) dl )
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ (((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) % ( 998244353 ) ) + 998244353 ) <= INT64_MAX) ”
.

Definition solver_safety_wit_52_split_goal_2 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= ((i * W ) + j ))) (PreH2 : (((i * W ) + j ) < ((n + 1 ) * W ))) (PreH3 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) <= INT64_MAX)) (PreH4 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) >= INT64_MIN)) (PreH5 : (i < 3)) (PreH6 : (0 <= (((i - 1 ) * W ) + k ))) (PreH7 : ((((i - 1 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH8 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH9 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH10 : (j <= INT_MAX)) (PreH11 : (j >= INT_MIN)) (PreH12 : (j = k)) (PreH13 : (i < 3)) (PreH14 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH15 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH16 : (k <= INT_MAX)) (PreH17 : (k >= INT_MIN)) (PreH18 : (i <= n)) (PreH19 : (W = (k + 1 ))) (PreH20 : (2 <= n)) (PreH21 : (n <= 200000)) (PreH22 : (2 <= k)) (PreH23 : (k <= (Zmin (n) (10)))) (PreH24 : (0 <= ((n + 1 ) * W ))) (PreH25 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH26 : (2 <= j)) (PreH27 : (j <= k)) (PreH28 : (1 <= i)) (PreH29 : (i <= (n + 1 ))) (PreH30 : (P082ColumnProgress n k j i dl pl )) (PreH31 : (P082SemanticProgress n k j i dl pl )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "val" ) )) # Int64  |-> ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ))
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  (Int64Array.full dp ((n + 1 ) * W ) dl )
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ ((INT64_MIN) <= ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) % ( 998244353 ) ) + 998244353 )) ”
.

Definition solver_safety_wit_53 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= ((i * W ) + j ))) (PreH2 : (((i * W ) + j ) < ((n + 1 ) * W ))) (PreH3 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) <= INT64_MAX)) (PreH4 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) >= INT64_MIN)) (PreH5 : (i < 3)) (PreH6 : (0 <= (((i - 1 ) * W ) + k ))) (PreH7 : ((((i - 1 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH8 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH9 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH10 : (j <= INT_MAX)) (PreH11 : (j >= INT_MIN)) (PreH12 : (j = k)) (PreH13 : (i < 3)) (PreH14 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH15 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH16 : (k <= INT_MAX)) (PreH17 : (k >= INT_MIN)) (PreH18 : (i <= n)) (PreH19 : (W = (k + 1 ))) (PreH20 : (2 <= n)) (PreH21 : (n <= 200000)) (PreH22 : (2 <= k)) (PreH23 : (k <= (Zmin (n) (10)))) (PreH24 : (0 <= ((n + 1 ) * W ))) (PreH25 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH26 : (2 <= j)) (PreH27 : (j <= k)) (PreH28 : (1 <= i)) (PreH29 : (i <= (n + 1 ))) (PreH30 : (P082ColumnProgress n k j i dl pl )) (PreH31 : (P082SemanticProgress n k j i dl pl )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "val" ) )) # Int64  |-> ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ))
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  (Int64Array.full dp ((n + 1 ) * W ) dl )
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) <> (INT64_MIN)) \/ (998244353 <> (-1))) ”
  &&  “ (998244353 <> 0) ”
.

Definition solver_safety_wit_54 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= ((i * W ) + j ))) (PreH2 : (((i * W ) + j ) < ((n + 1 ) * W ))) (PreH3 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) <= INT64_MAX)) (PreH4 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) >= INT64_MIN)) (PreH5 : (i < 3)) (PreH6 : (0 <= (((i - 1 ) * W ) + k ))) (PreH7 : ((((i - 1 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH8 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH9 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH10 : (j <= INT_MAX)) (PreH11 : (j >= INT_MIN)) (PreH12 : (j = k)) (PreH13 : (i < 3)) (PreH14 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH15 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH16 : (k <= INT_MAX)) (PreH17 : (k >= INT_MIN)) (PreH18 : (i <= n)) (PreH19 : (W = (k + 1 ))) (PreH20 : (2 <= n)) (PreH21 : (n <= 200000)) (PreH22 : (2 <= k)) (PreH23 : (k <= (Zmin (n) (10)))) (PreH24 : (0 <= ((n + 1 ) * W ))) (PreH25 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH26 : (2 <= j)) (PreH27 : (j <= k)) (PreH28 : (1 <= i)) (PreH29 : (i <= (n + 1 ))) (PreH30 : (P082ColumnProgress n k j i dl pl )) (PreH31 : (P082SemanticProgress n k j i dl pl )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "val" ) )) # Int64  |-> ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ))
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  (Int64Array.full dp ((n + 1 ) * W ) dl )
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ (998244353 <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= 998244353) ”
.

Definition solver_safety_wit_55 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= ((i * W ) + j ))) (PreH2 : (((i * W ) + j ) < ((n + 1 ) * W ))) (PreH3 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) <= INT64_MAX)) (PreH4 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) >= INT64_MIN)) (PreH5 : (i < 3)) (PreH6 : (0 <= (((i - 1 ) * W ) + k ))) (PreH7 : ((((i - 1 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH8 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH9 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH10 : (j <= INT_MAX)) (PreH11 : (j >= INT_MIN)) (PreH12 : (j = k)) (PreH13 : (i < 3)) (PreH14 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH15 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH16 : (k <= INT_MAX)) (PreH17 : (k >= INT_MIN)) (PreH18 : (i <= n)) (PreH19 : (W = (k + 1 ))) (PreH20 : (2 <= n)) (PreH21 : (n <= 200000)) (PreH22 : (2 <= k)) (PreH23 : (k <= (Zmin (n) (10)))) (PreH24 : (0 <= ((n + 1 ) * W ))) (PreH25 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH26 : (2 <= j)) (PreH27 : (j <= k)) (PreH28 : (1 <= i)) (PreH29 : (i <= (n + 1 ))) (PreH30 : (P082ColumnProgress n k j i dl pl )) (PreH31 : (P082SemanticProgress n k j i dl pl )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "val" ) )) # Int64  |-> ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ))
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  (Int64Array.full dp ((n + 1 ) * W ) dl )
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ (998244353 <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= 998244353) ”
.

Definition solver_safety_wit_56 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= ((i * W ) + j ))) (PreH2 : (((i * W ) + j ) < ((n + 1 ) * W ))) (PreH3 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) <= INT64_MAX)) (PreH4 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) >= INT64_MIN)) (PreH5 : (i < 3)) (PreH6 : (0 <= (((i - 1 ) * W ) + k ))) (PreH7 : ((((i - 1 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH8 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH9 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH10 : (j <= INT_MAX)) (PreH11 : (j >= INT_MIN)) (PreH12 : (j = k)) (PreH13 : (i < 3)) (PreH14 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH15 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH16 : (k <= INT_MAX)) (PreH17 : (k >= INT_MIN)) (PreH18 : (i <= n)) (PreH19 : (W = (k + 1 ))) (PreH20 : (2 <= n)) (PreH21 : (n <= 200000)) (PreH22 : (2 <= k)) (PreH23 : (k <= (Zmin (n) (10)))) (PreH24 : (0 <= ((n + 1 ) * W ))) (PreH25 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH26 : (2 <= j)) (PreH27 : (j <= k)) (PreH28 : (1 <= i)) (PreH29 : (i <= (n + 1 ))) (PreH30 : (P082ColumnProgress n k j i dl pl )) (PreH31 : (P082SemanticProgress n k j i dl pl )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "val" ) )) # Int64  |-> ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ))
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  (Int64Array.full dp ((n + 1 ) * W ) dl )
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ (998244353 <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= 998244353) ”
.

Definition solver_safety_wit_57 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= ((i * W ) + j ))) (PreH2 : (((i * W ) + j ) < ((n + 1 ) * W ))) (PreH3 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) <= INT64_MAX)) (PreH4 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) >= INT64_MIN)) (PreH5 : (j <> k)) (PreH6 : (0 <= (((i - 2 ) * W ) + (j - 1 ) ))) (PreH7 : ((((i - 2 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH8 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH9 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH10 : (i >= 3)) (PreH11 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH12 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH13 : (k <= INT_MAX)) (PreH14 : (k >= INT_MIN)) (PreH15 : (i <= n)) (PreH16 : (W = (k + 1 ))) (PreH17 : (2 <= n)) (PreH18 : (n <= 200000)) (PreH19 : (2 <= k)) (PreH20 : (k <= (Zmin (n) (10)))) (PreH21 : (0 <= ((n + 1 ) * W ))) (PreH22 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH23 : (2 <= j)) (PreH24 : (j <= k)) (PreH25 : (1 <= i)) (PreH26 : (i <= (n + 1 ))) (PreH27 : (P082ColumnProgress n k j i dl pl )) (PreH28 : (P082SemanticProgress n k j i dl pl )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (Int64Array.full dp ((n + 1 ) * W ) dl )
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  ((( &( "val" ) )) # Int64  |-> ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ))
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ ((((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) % ( 998244353 ) ) + 998244353 ) <> (INT64_MIN)) \/ (998244353 <> (-1))) ”
  &&  “ (998244353 <> 0) ”
.

Definition solver_safety_wit_58 :=
(
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= ((i * W ) + j ))) (PreH2 : (((i * W ) + j ) < ((n + 1 ) * W ))) (PreH3 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) <= INT64_MAX)) (PreH4 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) >= INT64_MIN)) (PreH5 : (j <> k)) (PreH6 : (0 <= (((i - 2 ) * W ) + (j - 1 ) ))) (PreH7 : ((((i - 2 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH8 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH9 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH10 : (i >= 3)) (PreH11 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH12 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH13 : (k <= INT_MAX)) (PreH14 : (k >= INT_MIN)) (PreH15 : (i <= n)) (PreH16 : (W = (k + 1 ))) (PreH17 : (2 <= n)) (PreH18 : (n <= 200000)) (PreH19 : (2 <= k)) (PreH20 : (k <= (Zmin (n) (10)))) (PreH21 : (0 <= ((n + 1 ) * W ))) (PreH22 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH23 : (2 <= j)) (PreH24 : (j <= k)) (PreH25 : (1 <= i)) (PreH26 : (i <= (n + 1 ))) (PreH27 : (P082ColumnProgress n k j i dl pl )) (PreH28 : (P082SemanticProgress n k j i dl pl )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (Int64Array.full dp ((n + 1 ) * W ) dl )
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  ((( &( "val" ) )) # Int64  |-> ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ))
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ (((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) % ( 998244353 ) ) + 998244353 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) % ( 998244353 ) ) + 998244353 )) ”
) \/
(
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= ((i * W ) + j ))) (PreH2 : (((i * W ) + j ) < ((n + 1 ) * W ))) (PreH3 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) <= INT64_MAX)) (PreH4 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) >= INT64_MIN)) (PreH5 : (j <> k)) (PreH6 : (0 <= (((i - 2 ) * W ) + (j - 1 ) ))) (PreH7 : ((((i - 2 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH8 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH9 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH10 : (i >= 3)) (PreH11 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH12 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH13 : (k <= INT_MAX)) (PreH14 : (k >= INT_MIN)) (PreH15 : (i <= n)) (PreH16 : (W = (k + 1 ))) (PreH17 : (2 <= n)) (PreH18 : (n <= 200000)) (PreH19 : (2 <= k)) (PreH20 : (k <= (Zmin (n) (10)))) (PreH21 : (0 <= ((n + 1 ) * W ))) (PreH22 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH23 : (2 <= j)) (PreH24 : (j <= k)) (PreH25 : (1 <= i)) (PreH26 : (i <= (n + 1 ))) (PreH27 : (P082ColumnProgress n k j i dl pl )) (PreH28 : (P082SemanticProgress n k j i dl pl )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (Int64Array.full dp ((n + 1 ) * W ) dl )
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  ((( &( "val" ) )) # Int64  |-> ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ))
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ (((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) % ( 998244353 ) ) + 998244353 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) % ( 998244353 ) ) + 998244353 )) ”
).

Definition solver_safety_wit_58_split_goal_1 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= ((i * W ) + j ))) (PreH2 : (((i * W ) + j ) < ((n + 1 ) * W ))) (PreH3 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) <= INT64_MAX)) (PreH4 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) >= INT64_MIN)) (PreH5 : (j <> k)) (PreH6 : (0 <= (((i - 2 ) * W ) + (j - 1 ) ))) (PreH7 : ((((i - 2 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH8 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH9 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH10 : (i >= 3)) (PreH11 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH12 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH13 : (k <= INT_MAX)) (PreH14 : (k >= INT_MIN)) (PreH15 : (i <= n)) (PreH16 : (W = (k + 1 ))) (PreH17 : (2 <= n)) (PreH18 : (n <= 200000)) (PreH19 : (2 <= k)) (PreH20 : (k <= (Zmin (n) (10)))) (PreH21 : (0 <= ((n + 1 ) * W ))) (PreH22 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH23 : (2 <= j)) (PreH24 : (j <= k)) (PreH25 : (1 <= i)) (PreH26 : (i <= (n + 1 ))) (PreH27 : (P082ColumnProgress n k j i dl pl )) (PreH28 : (P082SemanticProgress n k j i dl pl )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (Int64Array.full dp ((n + 1 ) * W ) dl )
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  ((( &( "val" ) )) # Int64  |-> ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ))
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ (((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) % ( 998244353 ) ) + 998244353 ) <= INT64_MAX) ”
.

Definition solver_safety_wit_58_split_goal_2 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= ((i * W ) + j ))) (PreH2 : (((i * W ) + j ) < ((n + 1 ) * W ))) (PreH3 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) <= INT64_MAX)) (PreH4 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) >= INT64_MIN)) (PreH5 : (j <> k)) (PreH6 : (0 <= (((i - 2 ) * W ) + (j - 1 ) ))) (PreH7 : ((((i - 2 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH8 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH9 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH10 : (i >= 3)) (PreH11 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH12 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH13 : (k <= INT_MAX)) (PreH14 : (k >= INT_MIN)) (PreH15 : (i <= n)) (PreH16 : (W = (k + 1 ))) (PreH17 : (2 <= n)) (PreH18 : (n <= 200000)) (PreH19 : (2 <= k)) (PreH20 : (k <= (Zmin (n) (10)))) (PreH21 : (0 <= ((n + 1 ) * W ))) (PreH22 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH23 : (2 <= j)) (PreH24 : (j <= k)) (PreH25 : (1 <= i)) (PreH26 : (i <= (n + 1 ))) (PreH27 : (P082ColumnProgress n k j i dl pl )) (PreH28 : (P082SemanticProgress n k j i dl pl )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (Int64Array.full dp ((n + 1 ) * W ) dl )
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  ((( &( "val" ) )) # Int64  |-> ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ))
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ ((INT64_MIN) <= ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) % ( 998244353 ) ) + 998244353 )) ”
.

Definition solver_safety_wit_59 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= ((i * W ) + j ))) (PreH2 : (((i * W ) + j ) < ((n + 1 ) * W ))) (PreH3 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) <= INT64_MAX)) (PreH4 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) >= INT64_MIN)) (PreH5 : (j <> k)) (PreH6 : (0 <= (((i - 2 ) * W ) + (j - 1 ) ))) (PreH7 : ((((i - 2 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH8 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH9 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH10 : (i >= 3)) (PreH11 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH12 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH13 : (k <= INT_MAX)) (PreH14 : (k >= INT_MIN)) (PreH15 : (i <= n)) (PreH16 : (W = (k + 1 ))) (PreH17 : (2 <= n)) (PreH18 : (n <= 200000)) (PreH19 : (2 <= k)) (PreH20 : (k <= (Zmin (n) (10)))) (PreH21 : (0 <= ((n + 1 ) * W ))) (PreH22 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH23 : (2 <= j)) (PreH24 : (j <= k)) (PreH25 : (1 <= i)) (PreH26 : (i <= (n + 1 ))) (PreH27 : (P082ColumnProgress n k j i dl pl )) (PreH28 : (P082SemanticProgress n k j i dl pl )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (Int64Array.full dp ((n + 1 ) * W ) dl )
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  ((( &( "val" ) )) # Int64  |-> ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ))
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) <> (INT64_MIN)) \/ (998244353 <> (-1))) ”
  &&  “ (998244353 <> 0) ”
.

Definition solver_safety_wit_60 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= ((i * W ) + j ))) (PreH2 : (((i * W ) + j ) < ((n + 1 ) * W ))) (PreH3 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) <= INT64_MAX)) (PreH4 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) >= INT64_MIN)) (PreH5 : (j <> k)) (PreH6 : (0 <= (((i - 2 ) * W ) + (j - 1 ) ))) (PreH7 : ((((i - 2 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH8 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH9 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH10 : (i >= 3)) (PreH11 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH12 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH13 : (k <= INT_MAX)) (PreH14 : (k >= INT_MIN)) (PreH15 : (i <= n)) (PreH16 : (W = (k + 1 ))) (PreH17 : (2 <= n)) (PreH18 : (n <= 200000)) (PreH19 : (2 <= k)) (PreH20 : (k <= (Zmin (n) (10)))) (PreH21 : (0 <= ((n + 1 ) * W ))) (PreH22 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH23 : (2 <= j)) (PreH24 : (j <= k)) (PreH25 : (1 <= i)) (PreH26 : (i <= (n + 1 ))) (PreH27 : (P082ColumnProgress n k j i dl pl )) (PreH28 : (P082SemanticProgress n k j i dl pl )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (Int64Array.full dp ((n + 1 ) * W ) dl )
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  ((( &( "val" ) )) # Int64  |-> ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ))
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ (998244353 <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= 998244353) ”
.

Definition solver_safety_wit_61 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= ((i * W ) + j ))) (PreH2 : (((i * W ) + j ) < ((n + 1 ) * W ))) (PreH3 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) <= INT64_MAX)) (PreH4 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) >= INT64_MIN)) (PreH5 : (j <> k)) (PreH6 : (0 <= (((i - 2 ) * W ) + (j - 1 ) ))) (PreH7 : ((((i - 2 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH8 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH9 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH10 : (i >= 3)) (PreH11 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH12 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH13 : (k <= INT_MAX)) (PreH14 : (k >= INT_MIN)) (PreH15 : (i <= n)) (PreH16 : (W = (k + 1 ))) (PreH17 : (2 <= n)) (PreH18 : (n <= 200000)) (PreH19 : (2 <= k)) (PreH20 : (k <= (Zmin (n) (10)))) (PreH21 : (0 <= ((n + 1 ) * W ))) (PreH22 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH23 : (2 <= j)) (PreH24 : (j <= k)) (PreH25 : (1 <= i)) (PreH26 : (i <= (n + 1 ))) (PreH27 : (P082ColumnProgress n k j i dl pl )) (PreH28 : (P082SemanticProgress n k j i dl pl )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (Int64Array.full dp ((n + 1 ) * W ) dl )
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  ((( &( "val" ) )) # Int64  |-> ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ))
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ (998244353 <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= 998244353) ”
.

Definition solver_safety_wit_62 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= ((i * W ) + j ))) (PreH2 : (((i * W ) + j ) < ((n + 1 ) * W ))) (PreH3 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) <= INT64_MAX)) (PreH4 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) >= INT64_MIN)) (PreH5 : (j <> k)) (PreH6 : (0 <= (((i - 2 ) * W ) + (j - 1 ) ))) (PreH7 : ((((i - 2 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH8 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH9 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH10 : (i >= 3)) (PreH11 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH12 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH13 : (k <= INT_MAX)) (PreH14 : (k >= INT_MIN)) (PreH15 : (i <= n)) (PreH16 : (W = (k + 1 ))) (PreH17 : (2 <= n)) (PreH18 : (n <= 200000)) (PreH19 : (2 <= k)) (PreH20 : (k <= (Zmin (n) (10)))) (PreH21 : (0 <= ((n + 1 ) * W ))) (PreH22 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH23 : (2 <= j)) (PreH24 : (j <= k)) (PreH25 : (1 <= i)) (PreH26 : (i <= (n + 1 ))) (PreH27 : (P082ColumnProgress n k j i dl pl )) (PreH28 : (P082SemanticProgress n k j i dl pl )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (Int64Array.full dp ((n + 1 ) * W ) dl )
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  ((( &( "val" ) )) # Int64  |-> ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ))
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ (998244353 <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= 998244353) ”
.

Definition solver_safety_wit_63 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= ((i * W ) + j ))) (PreH2 : (((i * W ) + j ) < ((n + 1 ) * W ))) (PreH3 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH4 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH5 : (j <> k)) (PreH6 : (i < 3)) (PreH7 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH8 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH9 : (k <= INT_MAX)) (PreH10 : (k >= INT_MIN)) (PreH11 : (i <= n)) (PreH12 : (W = (k + 1 ))) (PreH13 : (2 <= n)) (PreH14 : (n <= 200000)) (PreH15 : (2 <= k)) (PreH16 : (k <= (Zmin (n) (10)))) (PreH17 : (0 <= ((n + 1 ) * W ))) (PreH18 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH19 : (2 <= j)) (PreH20 : (j <= k)) (PreH21 : (1 <= i)) (PreH22 : (i <= (n + 1 ))) (PreH23 : (P082ColumnProgress n k j i dl pl )) (PreH24 : (P082SemanticProgress n k j i dl pl )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  ((( &( "val" ) )) # Int64  |-> (Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0))
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  (Int64Array.full dp ((n + 1 ) * W ) dl )
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ (((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) % ( 998244353 ) ) + 998244353 ) <> (INT64_MIN)) \/ (998244353 <> (-1))) ”
  &&  “ (998244353 <> 0) ”
.

Definition solver_safety_wit_64 :=
(
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= ((i * W ) + j ))) (PreH2 : (((i * W ) + j ) < ((n + 1 ) * W ))) (PreH3 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH4 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH5 : (j <> k)) (PreH6 : (i < 3)) (PreH7 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH8 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH9 : (k <= INT_MAX)) (PreH10 : (k >= INT_MIN)) (PreH11 : (i <= n)) (PreH12 : (W = (k + 1 ))) (PreH13 : (2 <= n)) (PreH14 : (n <= 200000)) (PreH15 : (2 <= k)) (PreH16 : (k <= (Zmin (n) (10)))) (PreH17 : (0 <= ((n + 1 ) * W ))) (PreH18 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH19 : (2 <= j)) (PreH20 : (j <= k)) (PreH21 : (1 <= i)) (PreH22 : (i <= (n + 1 ))) (PreH23 : (P082ColumnProgress n k j i dl pl )) (PreH24 : (P082SemanticProgress n k j i dl pl )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  ((( &( "val" ) )) # Int64  |-> (Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0))
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  (Int64Array.full dp ((n + 1 ) * W ) dl )
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) % ( 998244353 ) ) + 998244353 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) % ( 998244353 ) ) + 998244353 )) ”
) \/
(
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= ((i * W ) + j ))) (PreH2 : (((i * W ) + j ) < ((n + 1 ) * W ))) (PreH3 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH4 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH5 : (j <> k)) (PreH6 : (i < 3)) (PreH7 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH8 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH9 : (k <= INT_MAX)) (PreH10 : (k >= INT_MIN)) (PreH11 : (i <= n)) (PreH12 : (W = (k + 1 ))) (PreH13 : (2 <= n)) (PreH14 : (n <= 200000)) (PreH15 : (2 <= k)) (PreH16 : (k <= (Zmin (n) (10)))) (PreH17 : (0 <= ((n + 1 ) * W ))) (PreH18 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH19 : (2 <= j)) (PreH20 : (j <= k)) (PreH21 : (1 <= i)) (PreH22 : (i <= (n + 1 ))) (PreH23 : (P082ColumnProgress n k j i dl pl )) (PreH24 : (P082SemanticProgress n k j i dl pl )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  ((( &( "val" ) )) # Int64  |-> (Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0))
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  (Int64Array.full dp ((n + 1 ) * W ) dl )
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) % ( 998244353 ) ) + 998244353 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) % ( 998244353 ) ) + 998244353 )) ”
).

Definition solver_safety_wit_64_split_goal_1 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= ((i * W ) + j ))) (PreH2 : (((i * W ) + j ) < ((n + 1 ) * W ))) (PreH3 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH4 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH5 : (j <> k)) (PreH6 : (i < 3)) (PreH7 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH8 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH9 : (k <= INT_MAX)) (PreH10 : (k >= INT_MIN)) (PreH11 : (i <= n)) (PreH12 : (W = (k + 1 ))) (PreH13 : (2 <= n)) (PreH14 : (n <= 200000)) (PreH15 : (2 <= k)) (PreH16 : (k <= (Zmin (n) (10)))) (PreH17 : (0 <= ((n + 1 ) * W ))) (PreH18 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH19 : (2 <= j)) (PreH20 : (j <= k)) (PreH21 : (1 <= i)) (PreH22 : (i <= (n + 1 ))) (PreH23 : (P082ColumnProgress n k j i dl pl )) (PreH24 : (P082SemanticProgress n k j i dl pl )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  ((( &( "val" ) )) # Int64  |-> (Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0))
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  (Int64Array.full dp ((n + 1 ) * W ) dl )
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) % ( 998244353 ) ) + 998244353 ) <= INT64_MAX) ”
.

Definition solver_safety_wit_64_split_goal_2 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= ((i * W ) + j ))) (PreH2 : (((i * W ) + j ) < ((n + 1 ) * W ))) (PreH3 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH4 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH5 : (j <> k)) (PreH6 : (i < 3)) (PreH7 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH8 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH9 : (k <= INT_MAX)) (PreH10 : (k >= INT_MIN)) (PreH11 : (i <= n)) (PreH12 : (W = (k + 1 ))) (PreH13 : (2 <= n)) (PreH14 : (n <= 200000)) (PreH15 : (2 <= k)) (PreH16 : (k <= (Zmin (n) (10)))) (PreH17 : (0 <= ((n + 1 ) * W ))) (PreH18 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH19 : (2 <= j)) (PreH20 : (j <= k)) (PreH21 : (1 <= i)) (PreH22 : (i <= (n + 1 ))) (PreH23 : (P082ColumnProgress n k j i dl pl )) (PreH24 : (P082SemanticProgress n k j i dl pl )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  ((( &( "val" ) )) # Int64  |-> (Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0))
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  (Int64Array.full dp ((n + 1 ) * W ) dl )
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ ((INT64_MIN) <= (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) % ( 998244353 ) ) + 998244353 )) ”
.

Definition solver_safety_wit_65 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= ((i * W ) + j ))) (PreH2 : (((i * W ) + j ) < ((n + 1 ) * W ))) (PreH3 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH4 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH5 : (j <> k)) (PreH6 : (i < 3)) (PreH7 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH8 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH9 : (k <= INT_MAX)) (PreH10 : (k >= INT_MIN)) (PreH11 : (i <= n)) (PreH12 : (W = (k + 1 ))) (PreH13 : (2 <= n)) (PreH14 : (n <= 200000)) (PreH15 : (2 <= k)) (PreH16 : (k <= (Zmin (n) (10)))) (PreH17 : (0 <= ((n + 1 ) * W ))) (PreH18 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH19 : (2 <= j)) (PreH20 : (j <= k)) (PreH21 : (1 <= i)) (PreH22 : (i <= (n + 1 ))) (PreH23 : (P082ColumnProgress n k j i dl pl )) (PreH24 : (P082SemanticProgress n k j i dl pl )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  ((( &( "val" ) )) # Int64  |-> (Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0))
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  (Int64Array.full dp ((n + 1 ) * W ) dl )
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <> (INT64_MIN)) \/ (998244353 <> (-1))) ”
  &&  “ (998244353 <> 0) ”
.

Definition solver_safety_wit_66 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= ((i * W ) + j ))) (PreH2 : (((i * W ) + j ) < ((n + 1 ) * W ))) (PreH3 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH4 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH5 : (j <> k)) (PreH6 : (i < 3)) (PreH7 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH8 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH9 : (k <= INT_MAX)) (PreH10 : (k >= INT_MIN)) (PreH11 : (i <= n)) (PreH12 : (W = (k + 1 ))) (PreH13 : (2 <= n)) (PreH14 : (n <= 200000)) (PreH15 : (2 <= k)) (PreH16 : (k <= (Zmin (n) (10)))) (PreH17 : (0 <= ((n + 1 ) * W ))) (PreH18 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH19 : (2 <= j)) (PreH20 : (j <= k)) (PreH21 : (1 <= i)) (PreH22 : (i <= (n + 1 ))) (PreH23 : (P082ColumnProgress n k j i dl pl )) (PreH24 : (P082SemanticProgress n k j i dl pl )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  ((( &( "val" ) )) # Int64  |-> (Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0))
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  (Int64Array.full dp ((n + 1 ) * W ) dl )
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ (998244353 <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= 998244353) ”
.

Definition solver_safety_wit_67 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= ((i * W ) + j ))) (PreH2 : (((i * W ) + j ) < ((n + 1 ) * W ))) (PreH3 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH4 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH5 : (j <> k)) (PreH6 : (i < 3)) (PreH7 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH8 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH9 : (k <= INT_MAX)) (PreH10 : (k >= INT_MIN)) (PreH11 : (i <= n)) (PreH12 : (W = (k + 1 ))) (PreH13 : (2 <= n)) (PreH14 : (n <= 200000)) (PreH15 : (2 <= k)) (PreH16 : (k <= (Zmin (n) (10)))) (PreH17 : (0 <= ((n + 1 ) * W ))) (PreH18 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH19 : (2 <= j)) (PreH20 : (j <= k)) (PreH21 : (1 <= i)) (PreH22 : (i <= (n + 1 ))) (PreH23 : (P082ColumnProgress n k j i dl pl )) (PreH24 : (P082SemanticProgress n k j i dl pl )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  ((( &( "val" ) )) # Int64  |-> (Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0))
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  (Int64Array.full dp ((n + 1 ) * W ) dl )
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ (998244353 <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= 998244353) ”
.

Definition solver_safety_wit_68 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= ((i * W ) + j ))) (PreH2 : (((i * W ) + j ) < ((n + 1 ) * W ))) (PreH3 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH4 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH5 : (j <> k)) (PreH6 : (i < 3)) (PreH7 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH8 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH9 : (k <= INT_MAX)) (PreH10 : (k >= INT_MIN)) (PreH11 : (i <= n)) (PreH12 : (W = (k + 1 ))) (PreH13 : (2 <= n)) (PreH14 : (n <= 200000)) (PreH15 : (2 <= k)) (PreH16 : (k <= (Zmin (n) (10)))) (PreH17 : (0 <= ((n + 1 ) * W ))) (PreH18 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH19 : (2 <= j)) (PreH20 : (j <= k)) (PreH21 : (1 <= i)) (PreH22 : (i <= (n + 1 ))) (PreH23 : (P082ColumnProgress n k j i dl pl )) (PreH24 : (P082SemanticProgress n k j i dl pl )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  ((( &( "val" ) )) # Int64  |-> (Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0))
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  (Int64Array.full dp ((n + 1 ) * W ) dl )
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ (998244353 <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= 998244353) ”
.

Definition solver_safety_wit_69 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= (((i - 1 ) * W ) + j ))) (PreH2 : ((((i - 1 ) * W ) + j ) < ((n + 1 ) * W ))) (PreH3 : (0 <= ((i * W ) + j ))) (PreH4 : (((i * W ) + j ) < ((n + 1 ) * W ))) (PreH5 : (((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ) <= INT64_MAX)) (PreH6 : (((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ) >= INT64_MIN)) (PreH7 : (0 <= (((i - 2 ) * W ) + k ))) (PreH8 : ((((i - 2 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH9 : ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) <= INT64_MAX)) (PreH10 : ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) >= INT64_MIN)) (PreH11 : (i >= 3)) (PreH12 : (0 <= (((i - 1 ) * W ) + k ))) (PreH13 : ((((i - 1 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH14 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) <= INT64_MAX)) (PreH15 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) >= INT64_MIN)) (PreH16 : (j <= INT_MAX)) (PreH17 : (j >= INT_MIN)) (PreH18 : (j = k)) (PreH19 : (0 <= (((i - 2 ) * W ) + (j - 1 ) ))) (PreH20 : ((((i - 2 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH21 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH22 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH23 : (i >= 3)) (PreH24 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH25 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH26 : (k <= INT_MAX)) (PreH27 : (k >= INT_MIN)) (PreH28 : (i <= n)) (PreH29 : (W = (k + 1 ))) (PreH30 : (2 <= n)) (PreH31 : (n <= 200000)) (PreH32 : (2 <= k)) (PreH33 : (k <= (Zmin (n) (10)))) (PreH34 : (0 <= ((n + 1 ) * W ))) (PreH35 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH36 : (2 <= j)) (PreH37 : (j <= k)) (PreH38 : (1 <= i)) (PreH39 : (i <= (n + 1 ))) (PreH40 : (P082ColumnProgress n k j i dl pl )) (PreH41 : (P082SemanticProgress n k j i dl pl )),
  (Int64Array.full dp ((n + 1 ) * W ) ((@replace_Znth Z) (((i * W ) + j )) ((((((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) )
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "val" ) )) # Int64  |-> ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ))
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ ((((Znth (((i - 1 ) * W ) + j ) pl 0) + (Znth ((i * W ) + j ) ((@replace_Znth Z) (((i * W ) + j )) ((((((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) 0) ) <> (INT64_MIN)) \/ (998244353 <> (-1))) ”
  &&  “ (998244353 <> 0) ”
.

Definition solver_safety_wit_70 :=
(
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= (((i - 1 ) * W ) + j ))) (PreH2 : ((((i - 1 ) * W ) + j ) < ((n + 1 ) * W ))) (PreH3 : (0 <= ((i * W ) + j ))) (PreH4 : (((i * W ) + j ) < ((n + 1 ) * W ))) (PreH5 : (((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ) <= INT64_MAX)) (PreH6 : (((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ) >= INT64_MIN)) (PreH7 : (0 <= (((i - 2 ) * W ) + k ))) (PreH8 : ((((i - 2 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH9 : ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) <= INT64_MAX)) (PreH10 : ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) >= INT64_MIN)) (PreH11 : (i >= 3)) (PreH12 : (0 <= (((i - 1 ) * W ) + k ))) (PreH13 : ((((i - 1 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH14 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) <= INT64_MAX)) (PreH15 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) >= INT64_MIN)) (PreH16 : (j <= INT_MAX)) (PreH17 : (j >= INT_MIN)) (PreH18 : (j = k)) (PreH19 : (0 <= (((i - 2 ) * W ) + (j - 1 ) ))) (PreH20 : ((((i - 2 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH21 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH22 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH23 : (i >= 3)) (PreH24 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH25 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH26 : (k <= INT_MAX)) (PreH27 : (k >= INT_MIN)) (PreH28 : (i <= n)) (PreH29 : (W = (k + 1 ))) (PreH30 : (2 <= n)) (PreH31 : (n <= 200000)) (PreH32 : (2 <= k)) (PreH33 : (k <= (Zmin (n) (10)))) (PreH34 : (0 <= ((n + 1 ) * W ))) (PreH35 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH36 : (2 <= j)) (PreH37 : (j <= k)) (PreH38 : (1 <= i)) (PreH39 : (i <= (n + 1 ))) (PreH40 : (P082ColumnProgress n k j i dl pl )) (PreH41 : (P082SemanticProgress n k j i dl pl )),
  (Int64Array.full dp ((n + 1 ) * W ) ((@replace_Znth Z) (((i * W ) + j )) ((((((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) )
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "val" ) )) # Int64  |-> ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ))
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ (((Znth (((i - 1 ) * W ) + j ) pl 0) + (Znth ((i * W ) + j ) ((@replace_Znth Z) (((i * W ) + j )) ((((((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth (((i - 1 ) * W ) + j ) pl 0) + (Znth ((i * W ) + j ) ((@replace_Znth Z) (((i * W ) + j )) ((((((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) 0) )) ”
) \/
(
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= (((i - 1 ) * W ) + j ))) (PreH2 : ((((i - 1 ) * W ) + j ) < ((n + 1 ) * W ))) (PreH3 : (0 <= ((i * W ) + j ))) (PreH4 : (((i * W ) + j ) < ((n + 1 ) * W ))) (PreH5 : (((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ) <= INT64_MAX)) (PreH6 : (((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ) >= INT64_MIN)) (PreH7 : (0 <= (((i - 2 ) * W ) + k ))) (PreH8 : ((((i - 2 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH9 : ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) <= INT64_MAX)) (PreH10 : ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) >= INT64_MIN)) (PreH11 : (i >= 3)) (PreH12 : (0 <= (((i - 1 ) * W ) + k ))) (PreH13 : ((((i - 1 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH14 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) <= INT64_MAX)) (PreH15 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) >= INT64_MIN)) (PreH16 : (j <= INT_MAX)) (PreH17 : (j >= INT_MIN)) (PreH18 : (j = k)) (PreH19 : (0 <= (((i - 2 ) * W ) + (j - 1 ) ))) (PreH20 : ((((i - 2 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH21 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH22 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH23 : (i >= 3)) (PreH24 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH25 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH26 : (k <= INT_MAX)) (PreH27 : (k >= INT_MIN)) (PreH28 : (i <= n)) (PreH29 : (W = (k + 1 ))) (PreH30 : (2 <= n)) (PreH31 : (n <= 200000)) (PreH32 : (2 <= k)) (PreH33 : (k <= (Zmin (n) (10)))) (PreH34 : (0 <= ((n + 1 ) * W ))) (PreH35 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH36 : (2 <= j)) (PreH37 : (j <= k)) (PreH38 : (1 <= i)) (PreH39 : (i <= (n + 1 ))) (PreH40 : (P082ColumnProgress n k j i dl pl )) (PreH41 : (P082SemanticProgress n k j i dl pl )),
  (Int64Array.full dp ((n + 1 ) * W ) ((@replace_Znth Z) (((i * W ) + j )) ((((((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) )
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "val" ) )) # Int64  |-> ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ))
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ (((Znth (((i - 1 ) * W ) + j ) pl 0) + (Znth ((i * W ) + j ) ((@replace_Znth Z) (((i * W ) + j )) ((((((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth (((i - 1 ) * W ) + j ) pl 0) + (Znth ((i * W ) + j ) ((@replace_Znth Z) (((i * W ) + j )) ((((((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) 0) )) ”
).

Definition solver_safety_wit_70_split_goal_1 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= (((i - 1 ) * W ) + j ))) (PreH2 : ((((i - 1 ) * W ) + j ) < ((n + 1 ) * W ))) (PreH3 : (0 <= ((i * W ) + j ))) (PreH4 : (((i * W ) + j ) < ((n + 1 ) * W ))) (PreH5 : (((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ) <= INT64_MAX)) (PreH6 : (((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ) >= INT64_MIN)) (PreH7 : (0 <= (((i - 2 ) * W ) + k ))) (PreH8 : ((((i - 2 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH9 : ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) <= INT64_MAX)) (PreH10 : ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) >= INT64_MIN)) (PreH11 : (i >= 3)) (PreH12 : (0 <= (((i - 1 ) * W ) + k ))) (PreH13 : ((((i - 1 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH14 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) <= INT64_MAX)) (PreH15 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) >= INT64_MIN)) (PreH16 : (j <= INT_MAX)) (PreH17 : (j >= INT_MIN)) (PreH18 : (j = k)) (PreH19 : (0 <= (((i - 2 ) * W ) + (j - 1 ) ))) (PreH20 : ((((i - 2 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH21 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH22 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH23 : (i >= 3)) (PreH24 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH25 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH26 : (k <= INT_MAX)) (PreH27 : (k >= INT_MIN)) (PreH28 : (i <= n)) (PreH29 : (W = (k + 1 ))) (PreH30 : (2 <= n)) (PreH31 : (n <= 200000)) (PreH32 : (2 <= k)) (PreH33 : (k <= (Zmin (n) (10)))) (PreH34 : (0 <= ((n + 1 ) * W ))) (PreH35 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH36 : (2 <= j)) (PreH37 : (j <= k)) (PreH38 : (1 <= i)) (PreH39 : (i <= (n + 1 ))) (PreH40 : (P082ColumnProgress n k j i dl pl )) (PreH41 : (P082SemanticProgress n k j i dl pl )),
  (Int64Array.full dp ((n + 1 ) * W ) ((@replace_Znth Z) (((i * W ) + j )) ((((((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) )
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "val" ) )) # Int64  |-> ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ))
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ (((Znth (((i - 1 ) * W ) + j ) pl 0) + (Znth ((i * W ) + j ) ((@replace_Znth Z) (((i * W ) + j )) ((((((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) 0) ) <= INT64_MAX) ”
.

Definition solver_safety_wit_70_split_goal_2 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= (((i - 1 ) * W ) + j ))) (PreH2 : ((((i - 1 ) * W ) + j ) < ((n + 1 ) * W ))) (PreH3 : (0 <= ((i * W ) + j ))) (PreH4 : (((i * W ) + j ) < ((n + 1 ) * W ))) (PreH5 : (((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ) <= INT64_MAX)) (PreH6 : (((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ) >= INT64_MIN)) (PreH7 : (0 <= (((i - 2 ) * W ) + k ))) (PreH8 : ((((i - 2 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH9 : ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) <= INT64_MAX)) (PreH10 : ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) >= INT64_MIN)) (PreH11 : (i >= 3)) (PreH12 : (0 <= (((i - 1 ) * W ) + k ))) (PreH13 : ((((i - 1 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH14 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) <= INT64_MAX)) (PreH15 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) >= INT64_MIN)) (PreH16 : (j <= INT_MAX)) (PreH17 : (j >= INT_MIN)) (PreH18 : (j = k)) (PreH19 : (0 <= (((i - 2 ) * W ) + (j - 1 ) ))) (PreH20 : ((((i - 2 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH21 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH22 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH23 : (i >= 3)) (PreH24 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH25 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH26 : (k <= INT_MAX)) (PreH27 : (k >= INT_MIN)) (PreH28 : (i <= n)) (PreH29 : (W = (k + 1 ))) (PreH30 : (2 <= n)) (PreH31 : (n <= 200000)) (PreH32 : (2 <= k)) (PreH33 : (k <= (Zmin (n) (10)))) (PreH34 : (0 <= ((n + 1 ) * W ))) (PreH35 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH36 : (2 <= j)) (PreH37 : (j <= k)) (PreH38 : (1 <= i)) (PreH39 : (i <= (n + 1 ))) (PreH40 : (P082ColumnProgress n k j i dl pl )) (PreH41 : (P082SemanticProgress n k j i dl pl )),
  (Int64Array.full dp ((n + 1 ) * W ) ((@replace_Znth Z) (((i * W ) + j )) ((((((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) )
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "val" ) )) # Int64  |-> ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ))
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ ((INT64_MIN) <= ((Znth (((i - 1 ) * W ) + j ) pl 0) + (Znth ((i * W ) + j ) ((@replace_Znth Z) (((i * W ) + j )) ((((((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) 0) )) ”
.

Definition solver_safety_wit_71 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= (((i - 1 ) * W ) + j ))) (PreH2 : ((((i - 1 ) * W ) + j ) < ((n + 1 ) * W ))) (PreH3 : (0 <= ((i * W ) + j ))) (PreH4 : (((i * W ) + j ) < ((n + 1 ) * W ))) (PreH5 : (((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ) <= INT64_MAX)) (PreH6 : (((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ) >= INT64_MIN)) (PreH7 : (0 <= (((i - 2 ) * W ) + k ))) (PreH8 : ((((i - 2 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH9 : ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) <= INT64_MAX)) (PreH10 : ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) >= INT64_MIN)) (PreH11 : (i >= 3)) (PreH12 : (0 <= (((i - 1 ) * W ) + k ))) (PreH13 : ((((i - 1 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH14 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) <= INT64_MAX)) (PreH15 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) >= INT64_MIN)) (PreH16 : (j <= INT_MAX)) (PreH17 : (j >= INT_MIN)) (PreH18 : (j = k)) (PreH19 : (0 <= (((i - 2 ) * W ) + (j - 1 ) ))) (PreH20 : ((((i - 2 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH21 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH22 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH23 : (i >= 3)) (PreH24 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH25 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH26 : (k <= INT_MAX)) (PreH27 : (k >= INT_MIN)) (PreH28 : (i <= n)) (PreH29 : (W = (k + 1 ))) (PreH30 : (2 <= n)) (PreH31 : (n <= 200000)) (PreH32 : (2 <= k)) (PreH33 : (k <= (Zmin (n) (10)))) (PreH34 : (0 <= ((n + 1 ) * W ))) (PreH35 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH36 : (2 <= j)) (PreH37 : (j <= k)) (PreH38 : (1 <= i)) (PreH39 : (i <= (n + 1 ))) (PreH40 : (P082ColumnProgress n k j i dl pl )) (PreH41 : (P082SemanticProgress n k j i dl pl )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (Int64Array.full dp ((n + 1 ) * W ) ((@replace_Znth Z) (((i * W ) + j )) ((((((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) )
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  ((( &( "val" ) )) # Int64  |-> ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ))
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ ((i - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i - 1 )) ”
.

Definition solver_safety_wit_72 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= (((i - 1 ) * W ) + j ))) (PreH2 : ((((i - 1 ) * W ) + j ) < ((n + 1 ) * W ))) (PreH3 : (0 <= ((i * W ) + j ))) (PreH4 : (((i * W ) + j ) < ((n + 1 ) * W ))) (PreH5 : (((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ) <= INT64_MAX)) (PreH6 : (((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ) >= INT64_MIN)) (PreH7 : (0 <= (((i - 2 ) * W ) + k ))) (PreH8 : ((((i - 2 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH9 : ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) <= INT64_MAX)) (PreH10 : ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) >= INT64_MIN)) (PreH11 : (i >= 3)) (PreH12 : (0 <= (((i - 1 ) * W ) + k ))) (PreH13 : ((((i - 1 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH14 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) <= INT64_MAX)) (PreH15 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) >= INT64_MIN)) (PreH16 : (j <= INT_MAX)) (PreH17 : (j >= INT_MIN)) (PreH18 : (j = k)) (PreH19 : (0 <= (((i - 2 ) * W ) + (j - 1 ) ))) (PreH20 : ((((i - 2 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH21 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH22 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH23 : (i >= 3)) (PreH24 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH25 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH26 : (k <= INT_MAX)) (PreH27 : (k >= INT_MIN)) (PreH28 : (i <= n)) (PreH29 : (W = (k + 1 ))) (PreH30 : (2 <= n)) (PreH31 : (n <= 200000)) (PreH32 : (2 <= k)) (PreH33 : (k <= (Zmin (n) (10)))) (PreH34 : (0 <= ((n + 1 ) * W ))) (PreH35 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH36 : (2 <= j)) (PreH37 : (j <= k)) (PreH38 : (1 <= i)) (PreH39 : (i <= (n + 1 ))) (PreH40 : (P082ColumnProgress n k j i dl pl )) (PreH41 : (P082SemanticProgress n k j i dl pl )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (Int64Array.full dp ((n + 1 ) * W ) ((@replace_Znth Z) (((i * W ) + j )) ((((((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) )
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  ((( &( "val" ) )) # Int64  |-> ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ))
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_73 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= (((i - 1 ) * W ) + j ))) (PreH2 : ((((i - 1 ) * W ) + j ) < ((n + 1 ) * W ))) (PreH3 : (0 <= ((i * W ) + j ))) (PreH4 : (((i * W ) + j ) < ((n + 1 ) * W ))) (PreH5 : (((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ) <= INT64_MAX)) (PreH6 : (((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ) >= INT64_MIN)) (PreH7 : (0 <= (((i - 2 ) * W ) + k ))) (PreH8 : ((((i - 2 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH9 : ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) <= INT64_MAX)) (PreH10 : ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) >= INT64_MIN)) (PreH11 : (i >= 3)) (PreH12 : (0 <= (((i - 1 ) * W ) + k ))) (PreH13 : ((((i - 1 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH14 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) <= INT64_MAX)) (PreH15 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) >= INT64_MIN)) (PreH16 : (j <= INT_MAX)) (PreH17 : (j >= INT_MIN)) (PreH18 : (j = k)) (PreH19 : (0 <= (((i - 2 ) * W ) + (j - 1 ) ))) (PreH20 : ((((i - 2 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH21 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH22 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH23 : (i >= 3)) (PreH24 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH25 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH26 : (k <= INT_MAX)) (PreH27 : (k >= INT_MIN)) (PreH28 : (i <= n)) (PreH29 : (W = (k + 1 ))) (PreH30 : (2 <= n)) (PreH31 : (n <= 200000)) (PreH32 : (2 <= k)) (PreH33 : (k <= (Zmin (n) (10)))) (PreH34 : (0 <= ((n + 1 ) * W ))) (PreH35 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH36 : (2 <= j)) (PreH37 : (j <= k)) (PreH38 : (1 <= i)) (PreH39 : (i <= (n + 1 ))) (PreH40 : (P082ColumnProgress n k j i dl pl )) (PreH41 : (P082SemanticProgress n k j i dl pl )),
  (Int64Array.full dp ((n + 1 ) * W ) ((@replace_Znth Z) (((i * W ) + j )) ((((((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) )
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "val" ) )) # Int64  |-> ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ))
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ (998244353 <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= 998244353) ”
.

Definition solver_safety_wit_74 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= (((i - 1 ) * W ) + j ))) (PreH2 : ((((i - 1 ) * W ) + j ) < ((n + 1 ) * W ))) (PreH3 : (0 <= ((i * W ) + j ))) (PreH4 : (((i * W ) + j ) < ((n + 1 ) * W ))) (PreH5 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) <= INT64_MAX)) (PreH6 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) >= INT64_MIN)) (PreH7 : (i < 3)) (PreH8 : (0 <= (((i - 1 ) * W ) + k ))) (PreH9 : ((((i - 1 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH10 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH11 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH12 : (j <= INT_MAX)) (PreH13 : (j >= INT_MIN)) (PreH14 : (j = k)) (PreH15 : (i < 3)) (PreH16 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH17 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH18 : (k <= INT_MAX)) (PreH19 : (k >= INT_MIN)) (PreH20 : (i <= n)) (PreH21 : (W = (k + 1 ))) (PreH22 : (2 <= n)) (PreH23 : (n <= 200000)) (PreH24 : (2 <= k)) (PreH25 : (k <= (Zmin (n) (10)))) (PreH26 : (0 <= ((n + 1 ) * W ))) (PreH27 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH28 : (2 <= j)) (PreH29 : (j <= k)) (PreH30 : (1 <= i)) (PreH31 : (i <= (n + 1 ))) (PreH32 : (P082ColumnProgress n k j i dl pl )) (PreH33 : (P082SemanticProgress n k j i dl pl )),
  (Int64Array.full dp ((n + 1 ) * W ) ((@replace_Znth Z) (((i * W ) + j )) ((((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) )
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "val" ) )) # Int64  |-> ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ))
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ ((((Znth (((i - 1 ) * W ) + j ) pl 0) + (Znth ((i * W ) + j ) ((@replace_Znth Z) (((i * W ) + j )) ((((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) 0) ) <> (INT64_MIN)) \/ (998244353 <> (-1))) ”
  &&  “ (998244353 <> 0) ”
.

Definition solver_safety_wit_75 :=
(
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= (((i - 1 ) * W ) + j ))) (PreH2 : ((((i - 1 ) * W ) + j ) < ((n + 1 ) * W ))) (PreH3 : (0 <= ((i * W ) + j ))) (PreH4 : (((i * W ) + j ) < ((n + 1 ) * W ))) (PreH5 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) <= INT64_MAX)) (PreH6 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) >= INT64_MIN)) (PreH7 : (i < 3)) (PreH8 : (0 <= (((i - 1 ) * W ) + k ))) (PreH9 : ((((i - 1 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH10 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH11 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH12 : (j <= INT_MAX)) (PreH13 : (j >= INT_MIN)) (PreH14 : (j = k)) (PreH15 : (i < 3)) (PreH16 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH17 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH18 : (k <= INT_MAX)) (PreH19 : (k >= INT_MIN)) (PreH20 : (i <= n)) (PreH21 : (W = (k + 1 ))) (PreH22 : (2 <= n)) (PreH23 : (n <= 200000)) (PreH24 : (2 <= k)) (PreH25 : (k <= (Zmin (n) (10)))) (PreH26 : (0 <= ((n + 1 ) * W ))) (PreH27 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH28 : (2 <= j)) (PreH29 : (j <= k)) (PreH30 : (1 <= i)) (PreH31 : (i <= (n + 1 ))) (PreH32 : (P082ColumnProgress n k j i dl pl )) (PreH33 : (P082SemanticProgress n k j i dl pl )),
  (Int64Array.full dp ((n + 1 ) * W ) ((@replace_Znth Z) (((i * W ) + j )) ((((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) )
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "val" ) )) # Int64  |-> ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ))
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ (((Znth (((i - 1 ) * W ) + j ) pl 0) + (Znth ((i * W ) + j ) ((@replace_Znth Z) (((i * W ) + j )) ((((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth (((i - 1 ) * W ) + j ) pl 0) + (Znth ((i * W ) + j ) ((@replace_Znth Z) (((i * W ) + j )) ((((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) 0) )) ”
) \/
(
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= (((i - 1 ) * W ) + j ))) (PreH2 : ((((i - 1 ) * W ) + j ) < ((n + 1 ) * W ))) (PreH3 : (0 <= ((i * W ) + j ))) (PreH4 : (((i * W ) + j ) < ((n + 1 ) * W ))) (PreH5 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) <= INT64_MAX)) (PreH6 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) >= INT64_MIN)) (PreH7 : (i < 3)) (PreH8 : (0 <= (((i - 1 ) * W ) + k ))) (PreH9 : ((((i - 1 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH10 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH11 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH12 : (j <= INT_MAX)) (PreH13 : (j >= INT_MIN)) (PreH14 : (j = k)) (PreH15 : (i < 3)) (PreH16 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH17 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH18 : (k <= INT_MAX)) (PreH19 : (k >= INT_MIN)) (PreH20 : (i <= n)) (PreH21 : (W = (k + 1 ))) (PreH22 : (2 <= n)) (PreH23 : (n <= 200000)) (PreH24 : (2 <= k)) (PreH25 : (k <= (Zmin (n) (10)))) (PreH26 : (0 <= ((n + 1 ) * W ))) (PreH27 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH28 : (2 <= j)) (PreH29 : (j <= k)) (PreH30 : (1 <= i)) (PreH31 : (i <= (n + 1 ))) (PreH32 : (P082ColumnProgress n k j i dl pl )) (PreH33 : (P082SemanticProgress n k j i dl pl )),
  (Int64Array.full dp ((n + 1 ) * W ) ((@replace_Znth Z) (((i * W ) + j )) ((((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) )
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "val" ) )) # Int64  |-> ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ))
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ (((Znth (((i - 1 ) * W ) + j ) pl 0) + (Znth ((i * W ) + j ) ((@replace_Znth Z) (((i * W ) + j )) ((((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth (((i - 1 ) * W ) + j ) pl 0) + (Znth ((i * W ) + j ) ((@replace_Znth Z) (((i * W ) + j )) ((((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) 0) )) ”
).

Definition solver_safety_wit_75_split_goal_1 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= (((i - 1 ) * W ) + j ))) (PreH2 : ((((i - 1 ) * W ) + j ) < ((n + 1 ) * W ))) (PreH3 : (0 <= ((i * W ) + j ))) (PreH4 : (((i * W ) + j ) < ((n + 1 ) * W ))) (PreH5 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) <= INT64_MAX)) (PreH6 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) >= INT64_MIN)) (PreH7 : (i < 3)) (PreH8 : (0 <= (((i - 1 ) * W ) + k ))) (PreH9 : ((((i - 1 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH10 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH11 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH12 : (j <= INT_MAX)) (PreH13 : (j >= INT_MIN)) (PreH14 : (j = k)) (PreH15 : (i < 3)) (PreH16 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH17 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH18 : (k <= INT_MAX)) (PreH19 : (k >= INT_MIN)) (PreH20 : (i <= n)) (PreH21 : (W = (k + 1 ))) (PreH22 : (2 <= n)) (PreH23 : (n <= 200000)) (PreH24 : (2 <= k)) (PreH25 : (k <= (Zmin (n) (10)))) (PreH26 : (0 <= ((n + 1 ) * W ))) (PreH27 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH28 : (2 <= j)) (PreH29 : (j <= k)) (PreH30 : (1 <= i)) (PreH31 : (i <= (n + 1 ))) (PreH32 : (P082ColumnProgress n k j i dl pl )) (PreH33 : (P082SemanticProgress n k j i dl pl )),
  (Int64Array.full dp ((n + 1 ) * W ) ((@replace_Znth Z) (((i * W ) + j )) ((((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) )
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "val" ) )) # Int64  |-> ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ))
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ (((Znth (((i - 1 ) * W ) + j ) pl 0) + (Znth ((i * W ) + j ) ((@replace_Znth Z) (((i * W ) + j )) ((((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) 0) ) <= INT64_MAX) ”
.

Definition solver_safety_wit_75_split_goal_2 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= (((i - 1 ) * W ) + j ))) (PreH2 : ((((i - 1 ) * W ) + j ) < ((n + 1 ) * W ))) (PreH3 : (0 <= ((i * W ) + j ))) (PreH4 : (((i * W ) + j ) < ((n + 1 ) * W ))) (PreH5 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) <= INT64_MAX)) (PreH6 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) >= INT64_MIN)) (PreH7 : (i < 3)) (PreH8 : (0 <= (((i - 1 ) * W ) + k ))) (PreH9 : ((((i - 1 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH10 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH11 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH12 : (j <= INT_MAX)) (PreH13 : (j >= INT_MIN)) (PreH14 : (j = k)) (PreH15 : (i < 3)) (PreH16 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH17 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH18 : (k <= INT_MAX)) (PreH19 : (k >= INT_MIN)) (PreH20 : (i <= n)) (PreH21 : (W = (k + 1 ))) (PreH22 : (2 <= n)) (PreH23 : (n <= 200000)) (PreH24 : (2 <= k)) (PreH25 : (k <= (Zmin (n) (10)))) (PreH26 : (0 <= ((n + 1 ) * W ))) (PreH27 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH28 : (2 <= j)) (PreH29 : (j <= k)) (PreH30 : (1 <= i)) (PreH31 : (i <= (n + 1 ))) (PreH32 : (P082ColumnProgress n k j i dl pl )) (PreH33 : (P082SemanticProgress n k j i dl pl )),
  (Int64Array.full dp ((n + 1 ) * W ) ((@replace_Znth Z) (((i * W ) + j )) ((((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) )
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "val" ) )) # Int64  |-> ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ))
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ ((INT64_MIN) <= ((Znth (((i - 1 ) * W ) + j ) pl 0) + (Znth ((i * W ) + j ) ((@replace_Znth Z) (((i * W ) + j )) ((((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) 0) )) ”
.

Definition solver_safety_wit_76 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= (((i - 1 ) * W ) + j ))) (PreH2 : ((((i - 1 ) * W ) + j ) < ((n + 1 ) * W ))) (PreH3 : (0 <= ((i * W ) + j ))) (PreH4 : (((i * W ) + j ) < ((n + 1 ) * W ))) (PreH5 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) <= INT64_MAX)) (PreH6 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) >= INT64_MIN)) (PreH7 : (i < 3)) (PreH8 : (0 <= (((i - 1 ) * W ) + k ))) (PreH9 : ((((i - 1 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH10 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH11 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH12 : (j <= INT_MAX)) (PreH13 : (j >= INT_MIN)) (PreH14 : (j = k)) (PreH15 : (i < 3)) (PreH16 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH17 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH18 : (k <= INT_MAX)) (PreH19 : (k >= INT_MIN)) (PreH20 : (i <= n)) (PreH21 : (W = (k + 1 ))) (PreH22 : (2 <= n)) (PreH23 : (n <= 200000)) (PreH24 : (2 <= k)) (PreH25 : (k <= (Zmin (n) (10)))) (PreH26 : (0 <= ((n + 1 ) * W ))) (PreH27 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH28 : (2 <= j)) (PreH29 : (j <= k)) (PreH30 : (1 <= i)) (PreH31 : (i <= (n + 1 ))) (PreH32 : (P082ColumnProgress n k j i dl pl )) (PreH33 : (P082SemanticProgress n k j i dl pl )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (Int64Array.full dp ((n + 1 ) * W ) ((@replace_Znth Z) (((i * W ) + j )) ((((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) )
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "val" ) )) # Int64  |-> ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ))
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ ((i - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i - 1 )) ”
.

Definition solver_safety_wit_77 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= (((i - 1 ) * W ) + j ))) (PreH2 : ((((i - 1 ) * W ) + j ) < ((n + 1 ) * W ))) (PreH3 : (0 <= ((i * W ) + j ))) (PreH4 : (((i * W ) + j ) < ((n + 1 ) * W ))) (PreH5 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) <= INT64_MAX)) (PreH6 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) >= INT64_MIN)) (PreH7 : (i < 3)) (PreH8 : (0 <= (((i - 1 ) * W ) + k ))) (PreH9 : ((((i - 1 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH10 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH11 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH12 : (j <= INT_MAX)) (PreH13 : (j >= INT_MIN)) (PreH14 : (j = k)) (PreH15 : (i < 3)) (PreH16 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH17 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH18 : (k <= INT_MAX)) (PreH19 : (k >= INT_MIN)) (PreH20 : (i <= n)) (PreH21 : (W = (k + 1 ))) (PreH22 : (2 <= n)) (PreH23 : (n <= 200000)) (PreH24 : (2 <= k)) (PreH25 : (k <= (Zmin (n) (10)))) (PreH26 : (0 <= ((n + 1 ) * W ))) (PreH27 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH28 : (2 <= j)) (PreH29 : (j <= k)) (PreH30 : (1 <= i)) (PreH31 : (i <= (n + 1 ))) (PreH32 : (P082ColumnProgress n k j i dl pl )) (PreH33 : (P082SemanticProgress n k j i dl pl )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (Int64Array.full dp ((n + 1 ) * W ) ((@replace_Znth Z) (((i * W ) + j )) ((((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) )
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "val" ) )) # Int64  |-> ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ))
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_78 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= (((i - 1 ) * W ) + j ))) (PreH2 : ((((i - 1 ) * W ) + j ) < ((n + 1 ) * W ))) (PreH3 : (0 <= ((i * W ) + j ))) (PreH4 : (((i * W ) + j ) < ((n + 1 ) * W ))) (PreH5 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) <= INT64_MAX)) (PreH6 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) >= INT64_MIN)) (PreH7 : (i < 3)) (PreH8 : (0 <= (((i - 1 ) * W ) + k ))) (PreH9 : ((((i - 1 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH10 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH11 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH12 : (j <= INT_MAX)) (PreH13 : (j >= INT_MIN)) (PreH14 : (j = k)) (PreH15 : (i < 3)) (PreH16 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH17 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH18 : (k <= INT_MAX)) (PreH19 : (k >= INT_MIN)) (PreH20 : (i <= n)) (PreH21 : (W = (k + 1 ))) (PreH22 : (2 <= n)) (PreH23 : (n <= 200000)) (PreH24 : (2 <= k)) (PreH25 : (k <= (Zmin (n) (10)))) (PreH26 : (0 <= ((n + 1 ) * W ))) (PreH27 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH28 : (2 <= j)) (PreH29 : (j <= k)) (PreH30 : (1 <= i)) (PreH31 : (i <= (n + 1 ))) (PreH32 : (P082ColumnProgress n k j i dl pl )) (PreH33 : (P082SemanticProgress n k j i dl pl )),
  (Int64Array.full dp ((n + 1 ) * W ) ((@replace_Znth Z) (((i * W ) + j )) ((((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) )
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "val" ) )) # Int64  |-> ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ))
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ (998244353 <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= 998244353) ”
.

Definition solver_safety_wit_79 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= (((i - 1 ) * W ) + j ))) (PreH2 : ((((i - 1 ) * W ) + j ) < ((n + 1 ) * W ))) (PreH3 : (0 <= ((i * W ) + j ))) (PreH4 : (((i * W ) + j ) < ((n + 1 ) * W ))) (PreH5 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) <= INT64_MAX)) (PreH6 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) >= INT64_MIN)) (PreH7 : (j <> k)) (PreH8 : (0 <= (((i - 2 ) * W ) + (j - 1 ) ))) (PreH9 : ((((i - 2 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH10 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH11 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH12 : (i >= 3)) (PreH13 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH14 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH15 : (k <= INT_MAX)) (PreH16 : (k >= INT_MIN)) (PreH17 : (i <= n)) (PreH18 : (W = (k + 1 ))) (PreH19 : (2 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (2 <= k)) (PreH22 : (k <= (Zmin (n) (10)))) (PreH23 : (0 <= ((n + 1 ) * W ))) (PreH24 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH25 : (2 <= j)) (PreH26 : (j <= k)) (PreH27 : (1 <= i)) (PreH28 : (i <= (n + 1 ))) (PreH29 : (P082ColumnProgress n k j i dl pl )) (PreH30 : (P082SemanticProgress n k j i dl pl )),
  (Int64Array.full dp ((n + 1 ) * W ) ((@replace_Znth Z) (((i * W ) + j )) ((((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) )
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "val" ) )) # Int64  |-> ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ))
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ ((((Znth (((i - 1 ) * W ) + j ) pl 0) + (Znth ((i * W ) + j ) ((@replace_Znth Z) (((i * W ) + j )) ((((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) 0) ) <> (INT64_MIN)) \/ (998244353 <> (-1))) ”
  &&  “ (998244353 <> 0) ”
.

Definition solver_safety_wit_80 :=
(
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= (((i - 1 ) * W ) + j ))) (PreH2 : ((((i - 1 ) * W ) + j ) < ((n + 1 ) * W ))) (PreH3 : (0 <= ((i * W ) + j ))) (PreH4 : (((i * W ) + j ) < ((n + 1 ) * W ))) (PreH5 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) <= INT64_MAX)) (PreH6 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) >= INT64_MIN)) (PreH7 : (j <> k)) (PreH8 : (0 <= (((i - 2 ) * W ) + (j - 1 ) ))) (PreH9 : ((((i - 2 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH10 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH11 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH12 : (i >= 3)) (PreH13 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH14 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH15 : (k <= INT_MAX)) (PreH16 : (k >= INT_MIN)) (PreH17 : (i <= n)) (PreH18 : (W = (k + 1 ))) (PreH19 : (2 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (2 <= k)) (PreH22 : (k <= (Zmin (n) (10)))) (PreH23 : (0 <= ((n + 1 ) * W ))) (PreH24 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH25 : (2 <= j)) (PreH26 : (j <= k)) (PreH27 : (1 <= i)) (PreH28 : (i <= (n + 1 ))) (PreH29 : (P082ColumnProgress n k j i dl pl )) (PreH30 : (P082SemanticProgress n k j i dl pl )),
  (Int64Array.full dp ((n + 1 ) * W ) ((@replace_Znth Z) (((i * W ) + j )) ((((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) )
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "val" ) )) # Int64  |-> ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ))
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ (((Znth (((i - 1 ) * W ) + j ) pl 0) + (Znth ((i * W ) + j ) ((@replace_Znth Z) (((i * W ) + j )) ((((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth (((i - 1 ) * W ) + j ) pl 0) + (Znth ((i * W ) + j ) ((@replace_Znth Z) (((i * W ) + j )) ((((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) 0) )) ”
) \/
(
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= (((i - 1 ) * W ) + j ))) (PreH2 : ((((i - 1 ) * W ) + j ) < ((n + 1 ) * W ))) (PreH3 : (0 <= ((i * W ) + j ))) (PreH4 : (((i * W ) + j ) < ((n + 1 ) * W ))) (PreH5 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) <= INT64_MAX)) (PreH6 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) >= INT64_MIN)) (PreH7 : (j <> k)) (PreH8 : (0 <= (((i - 2 ) * W ) + (j - 1 ) ))) (PreH9 : ((((i - 2 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH10 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH11 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH12 : (i >= 3)) (PreH13 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH14 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH15 : (k <= INT_MAX)) (PreH16 : (k >= INT_MIN)) (PreH17 : (i <= n)) (PreH18 : (W = (k + 1 ))) (PreH19 : (2 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (2 <= k)) (PreH22 : (k <= (Zmin (n) (10)))) (PreH23 : (0 <= ((n + 1 ) * W ))) (PreH24 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH25 : (2 <= j)) (PreH26 : (j <= k)) (PreH27 : (1 <= i)) (PreH28 : (i <= (n + 1 ))) (PreH29 : (P082ColumnProgress n k j i dl pl )) (PreH30 : (P082SemanticProgress n k j i dl pl )),
  (Int64Array.full dp ((n + 1 ) * W ) ((@replace_Znth Z) (((i * W ) + j )) ((((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) )
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "val" ) )) # Int64  |-> ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ))
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ (((Znth (((i - 1 ) * W ) + j ) pl 0) + (Znth ((i * W ) + j ) ((@replace_Znth Z) (((i * W ) + j )) ((((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth (((i - 1 ) * W ) + j ) pl 0) + (Znth ((i * W ) + j ) ((@replace_Znth Z) (((i * W ) + j )) ((((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) 0) )) ”
).

Definition solver_safety_wit_80_split_goal_1 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= (((i - 1 ) * W ) + j ))) (PreH2 : ((((i - 1 ) * W ) + j ) < ((n + 1 ) * W ))) (PreH3 : (0 <= ((i * W ) + j ))) (PreH4 : (((i * W ) + j ) < ((n + 1 ) * W ))) (PreH5 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) <= INT64_MAX)) (PreH6 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) >= INT64_MIN)) (PreH7 : (j <> k)) (PreH8 : (0 <= (((i - 2 ) * W ) + (j - 1 ) ))) (PreH9 : ((((i - 2 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH10 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH11 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH12 : (i >= 3)) (PreH13 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH14 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH15 : (k <= INT_MAX)) (PreH16 : (k >= INT_MIN)) (PreH17 : (i <= n)) (PreH18 : (W = (k + 1 ))) (PreH19 : (2 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (2 <= k)) (PreH22 : (k <= (Zmin (n) (10)))) (PreH23 : (0 <= ((n + 1 ) * W ))) (PreH24 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH25 : (2 <= j)) (PreH26 : (j <= k)) (PreH27 : (1 <= i)) (PreH28 : (i <= (n + 1 ))) (PreH29 : (P082ColumnProgress n k j i dl pl )) (PreH30 : (P082SemanticProgress n k j i dl pl )),
  (Int64Array.full dp ((n + 1 ) * W ) ((@replace_Znth Z) (((i * W ) + j )) ((((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) )
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "val" ) )) # Int64  |-> ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ))
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ (((Znth (((i - 1 ) * W ) + j ) pl 0) + (Znth ((i * W ) + j ) ((@replace_Znth Z) (((i * W ) + j )) ((((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) 0) ) <= INT64_MAX) ”
.

Definition solver_safety_wit_80_split_goal_2 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= (((i - 1 ) * W ) + j ))) (PreH2 : ((((i - 1 ) * W ) + j ) < ((n + 1 ) * W ))) (PreH3 : (0 <= ((i * W ) + j ))) (PreH4 : (((i * W ) + j ) < ((n + 1 ) * W ))) (PreH5 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) <= INT64_MAX)) (PreH6 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) >= INT64_MIN)) (PreH7 : (j <> k)) (PreH8 : (0 <= (((i - 2 ) * W ) + (j - 1 ) ))) (PreH9 : ((((i - 2 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH10 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH11 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH12 : (i >= 3)) (PreH13 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH14 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH15 : (k <= INT_MAX)) (PreH16 : (k >= INT_MIN)) (PreH17 : (i <= n)) (PreH18 : (W = (k + 1 ))) (PreH19 : (2 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (2 <= k)) (PreH22 : (k <= (Zmin (n) (10)))) (PreH23 : (0 <= ((n + 1 ) * W ))) (PreH24 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH25 : (2 <= j)) (PreH26 : (j <= k)) (PreH27 : (1 <= i)) (PreH28 : (i <= (n + 1 ))) (PreH29 : (P082ColumnProgress n k j i dl pl )) (PreH30 : (P082SemanticProgress n k j i dl pl )),
  (Int64Array.full dp ((n + 1 ) * W ) ((@replace_Znth Z) (((i * W ) + j )) ((((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) )
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "val" ) )) # Int64  |-> ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ))
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ ((INT64_MIN) <= ((Znth (((i - 1 ) * W ) + j ) pl 0) + (Znth ((i * W ) + j ) ((@replace_Znth Z) (((i * W ) + j )) ((((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) 0) )) ”
.

Definition solver_safety_wit_81 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= (((i - 1 ) * W ) + j ))) (PreH2 : ((((i - 1 ) * W ) + j ) < ((n + 1 ) * W ))) (PreH3 : (0 <= ((i * W ) + j ))) (PreH4 : (((i * W ) + j ) < ((n + 1 ) * W ))) (PreH5 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) <= INT64_MAX)) (PreH6 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) >= INT64_MIN)) (PreH7 : (j <> k)) (PreH8 : (0 <= (((i - 2 ) * W ) + (j - 1 ) ))) (PreH9 : ((((i - 2 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH10 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH11 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH12 : (i >= 3)) (PreH13 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH14 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH15 : (k <= INT_MAX)) (PreH16 : (k >= INT_MIN)) (PreH17 : (i <= n)) (PreH18 : (W = (k + 1 ))) (PreH19 : (2 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (2 <= k)) (PreH22 : (k <= (Zmin (n) (10)))) (PreH23 : (0 <= ((n + 1 ) * W ))) (PreH24 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH25 : (2 <= j)) (PreH26 : (j <= k)) (PreH27 : (1 <= i)) (PreH28 : (i <= (n + 1 ))) (PreH29 : (P082ColumnProgress n k j i dl pl )) (PreH30 : (P082SemanticProgress n k j i dl pl )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (Int64Array.full dp ((n + 1 ) * W ) ((@replace_Znth Z) (((i * W ) + j )) ((((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) )
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  ((( &( "val" ) )) # Int64  |-> ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ))
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ ((i - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i - 1 )) ”
.

Definition solver_safety_wit_82 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= (((i - 1 ) * W ) + j ))) (PreH2 : ((((i - 1 ) * W ) + j ) < ((n + 1 ) * W ))) (PreH3 : (0 <= ((i * W ) + j ))) (PreH4 : (((i * W ) + j ) < ((n + 1 ) * W ))) (PreH5 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) <= INT64_MAX)) (PreH6 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) >= INT64_MIN)) (PreH7 : (j <> k)) (PreH8 : (0 <= (((i - 2 ) * W ) + (j - 1 ) ))) (PreH9 : ((((i - 2 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH10 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH11 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH12 : (i >= 3)) (PreH13 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH14 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH15 : (k <= INT_MAX)) (PreH16 : (k >= INT_MIN)) (PreH17 : (i <= n)) (PreH18 : (W = (k + 1 ))) (PreH19 : (2 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (2 <= k)) (PreH22 : (k <= (Zmin (n) (10)))) (PreH23 : (0 <= ((n + 1 ) * W ))) (PreH24 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH25 : (2 <= j)) (PreH26 : (j <= k)) (PreH27 : (1 <= i)) (PreH28 : (i <= (n + 1 ))) (PreH29 : (P082ColumnProgress n k j i dl pl )) (PreH30 : (P082SemanticProgress n k j i dl pl )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (Int64Array.full dp ((n + 1 ) * W ) ((@replace_Znth Z) (((i * W ) + j )) ((((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) )
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  ((( &( "val" ) )) # Int64  |-> ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ))
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_83 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= (((i - 1 ) * W ) + j ))) (PreH2 : ((((i - 1 ) * W ) + j ) < ((n + 1 ) * W ))) (PreH3 : (0 <= ((i * W ) + j ))) (PreH4 : (((i * W ) + j ) < ((n + 1 ) * W ))) (PreH5 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) <= INT64_MAX)) (PreH6 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) >= INT64_MIN)) (PreH7 : (j <> k)) (PreH8 : (0 <= (((i - 2 ) * W ) + (j - 1 ) ))) (PreH9 : ((((i - 2 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH10 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH11 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH12 : (i >= 3)) (PreH13 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH14 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH15 : (k <= INT_MAX)) (PreH16 : (k >= INT_MIN)) (PreH17 : (i <= n)) (PreH18 : (W = (k + 1 ))) (PreH19 : (2 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (2 <= k)) (PreH22 : (k <= (Zmin (n) (10)))) (PreH23 : (0 <= ((n + 1 ) * W ))) (PreH24 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH25 : (2 <= j)) (PreH26 : (j <= k)) (PreH27 : (1 <= i)) (PreH28 : (i <= (n + 1 ))) (PreH29 : (P082ColumnProgress n k j i dl pl )) (PreH30 : (P082SemanticProgress n k j i dl pl )),
  (Int64Array.full dp ((n + 1 ) * W ) ((@replace_Znth Z) (((i * W ) + j )) ((((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) )
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "val" ) )) # Int64  |-> ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ))
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ (998244353 <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= 998244353) ”
.

Definition solver_safety_wit_84 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= (((i - 1 ) * W ) + j ))) (PreH2 : ((((i - 1 ) * W ) + j ) < ((n + 1 ) * W ))) (PreH3 : (0 <= ((i * W ) + j ))) (PreH4 : (((i * W ) + j ) < ((n + 1 ) * W ))) (PreH5 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH6 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH7 : (j <> k)) (PreH8 : (i < 3)) (PreH9 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH10 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH11 : (k <= INT_MAX)) (PreH12 : (k >= INT_MIN)) (PreH13 : (i <= n)) (PreH14 : (W = (k + 1 ))) (PreH15 : (2 <= n)) (PreH16 : (n <= 200000)) (PreH17 : (2 <= k)) (PreH18 : (k <= (Zmin (n) (10)))) (PreH19 : (0 <= ((n + 1 ) * W ))) (PreH20 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH21 : (2 <= j)) (PreH22 : (j <= k)) (PreH23 : (1 <= i)) (PreH24 : (i <= (n + 1 ))) (PreH25 : (P082ColumnProgress n k j i dl pl )) (PreH26 : (P082SemanticProgress n k j i dl pl )),
  (Int64Array.full dp ((n + 1 ) * W ) ((@replace_Znth Z) (((i * W ) + j )) (((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) )
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "val" ) )) # Int64  |-> (Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0))
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ ((((Znth (((i - 1 ) * W ) + j ) pl 0) + (Znth ((i * W ) + j ) ((@replace_Znth Z) (((i * W ) + j )) (((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) 0) ) <> (INT64_MIN)) \/ (998244353 <> (-1))) ”
  &&  “ (998244353 <> 0) ”
.

Definition solver_safety_wit_85 :=
(
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= (((i - 1 ) * W ) + j ))) (PreH2 : ((((i - 1 ) * W ) + j ) < ((n + 1 ) * W ))) (PreH3 : (0 <= ((i * W ) + j ))) (PreH4 : (((i * W ) + j ) < ((n + 1 ) * W ))) (PreH5 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH6 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH7 : (j <> k)) (PreH8 : (i < 3)) (PreH9 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH10 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH11 : (k <= INT_MAX)) (PreH12 : (k >= INT_MIN)) (PreH13 : (i <= n)) (PreH14 : (W = (k + 1 ))) (PreH15 : (2 <= n)) (PreH16 : (n <= 200000)) (PreH17 : (2 <= k)) (PreH18 : (k <= (Zmin (n) (10)))) (PreH19 : (0 <= ((n + 1 ) * W ))) (PreH20 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH21 : (2 <= j)) (PreH22 : (j <= k)) (PreH23 : (1 <= i)) (PreH24 : (i <= (n + 1 ))) (PreH25 : (P082ColumnProgress n k j i dl pl )) (PreH26 : (P082SemanticProgress n k j i dl pl )),
  (Int64Array.full dp ((n + 1 ) * W ) ((@replace_Znth Z) (((i * W ) + j )) (((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) )
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "val" ) )) # Int64  |-> (Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0))
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ (((Znth (((i - 1 ) * W ) + j ) pl 0) + (Znth ((i * W ) + j ) ((@replace_Znth Z) (((i * W ) + j )) (((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth (((i - 1 ) * W ) + j ) pl 0) + (Znth ((i * W ) + j ) ((@replace_Znth Z) (((i * W ) + j )) (((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) 0) )) ”
) \/
(
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= (((i - 1 ) * W ) + j ))) (PreH2 : ((((i - 1 ) * W ) + j ) < ((n + 1 ) * W ))) (PreH3 : (0 <= ((i * W ) + j ))) (PreH4 : (((i * W ) + j ) < ((n + 1 ) * W ))) (PreH5 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH6 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH7 : (j <> k)) (PreH8 : (i < 3)) (PreH9 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH10 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH11 : (k <= INT_MAX)) (PreH12 : (k >= INT_MIN)) (PreH13 : (i <= n)) (PreH14 : (W = (k + 1 ))) (PreH15 : (2 <= n)) (PreH16 : (n <= 200000)) (PreH17 : (2 <= k)) (PreH18 : (k <= (Zmin (n) (10)))) (PreH19 : (0 <= ((n + 1 ) * W ))) (PreH20 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH21 : (2 <= j)) (PreH22 : (j <= k)) (PreH23 : (1 <= i)) (PreH24 : (i <= (n + 1 ))) (PreH25 : (P082ColumnProgress n k j i dl pl )) (PreH26 : (P082SemanticProgress n k j i dl pl )),
  (Int64Array.full dp ((n + 1 ) * W ) ((@replace_Znth Z) (((i * W ) + j )) (((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) )
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "val" ) )) # Int64  |-> (Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0))
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ (((Znth (((i - 1 ) * W ) + j ) pl 0) + (Znth ((i * W ) + j ) ((@replace_Znth Z) (((i * W ) + j )) (((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth (((i - 1 ) * W ) + j ) pl 0) + (Znth ((i * W ) + j ) ((@replace_Znth Z) (((i * W ) + j )) (((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) 0) )) ”
).

Definition solver_safety_wit_85_split_goal_1 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= (((i - 1 ) * W ) + j ))) (PreH2 : ((((i - 1 ) * W ) + j ) < ((n + 1 ) * W ))) (PreH3 : (0 <= ((i * W ) + j ))) (PreH4 : (((i * W ) + j ) < ((n + 1 ) * W ))) (PreH5 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH6 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH7 : (j <> k)) (PreH8 : (i < 3)) (PreH9 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH10 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH11 : (k <= INT_MAX)) (PreH12 : (k >= INT_MIN)) (PreH13 : (i <= n)) (PreH14 : (W = (k + 1 ))) (PreH15 : (2 <= n)) (PreH16 : (n <= 200000)) (PreH17 : (2 <= k)) (PreH18 : (k <= (Zmin (n) (10)))) (PreH19 : (0 <= ((n + 1 ) * W ))) (PreH20 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH21 : (2 <= j)) (PreH22 : (j <= k)) (PreH23 : (1 <= i)) (PreH24 : (i <= (n + 1 ))) (PreH25 : (P082ColumnProgress n k j i dl pl )) (PreH26 : (P082SemanticProgress n k j i dl pl )),
  (Int64Array.full dp ((n + 1 ) * W ) ((@replace_Znth Z) (((i * W ) + j )) (((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) )
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "val" ) )) # Int64  |-> (Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0))
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ (((Znth (((i - 1 ) * W ) + j ) pl 0) + (Znth ((i * W ) + j ) ((@replace_Znth Z) (((i * W ) + j )) (((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) 0) ) <= INT64_MAX) ”
.

Definition solver_safety_wit_85_split_goal_2 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= (((i - 1 ) * W ) + j ))) (PreH2 : ((((i - 1 ) * W ) + j ) < ((n + 1 ) * W ))) (PreH3 : (0 <= ((i * W ) + j ))) (PreH4 : (((i * W ) + j ) < ((n + 1 ) * W ))) (PreH5 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH6 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH7 : (j <> k)) (PreH8 : (i < 3)) (PreH9 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH10 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH11 : (k <= INT_MAX)) (PreH12 : (k >= INT_MIN)) (PreH13 : (i <= n)) (PreH14 : (W = (k + 1 ))) (PreH15 : (2 <= n)) (PreH16 : (n <= 200000)) (PreH17 : (2 <= k)) (PreH18 : (k <= (Zmin (n) (10)))) (PreH19 : (0 <= ((n + 1 ) * W ))) (PreH20 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH21 : (2 <= j)) (PreH22 : (j <= k)) (PreH23 : (1 <= i)) (PreH24 : (i <= (n + 1 ))) (PreH25 : (P082ColumnProgress n k j i dl pl )) (PreH26 : (P082SemanticProgress n k j i dl pl )),
  (Int64Array.full dp ((n + 1 ) * W ) ((@replace_Znth Z) (((i * W ) + j )) (((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) )
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "val" ) )) # Int64  |-> (Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0))
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ ((INT64_MIN) <= ((Znth (((i - 1 ) * W ) + j ) pl 0) + (Znth ((i * W ) + j ) ((@replace_Znth Z) (((i * W ) + j )) (((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) 0) )) ”
.

Definition solver_safety_wit_86 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= (((i - 1 ) * W ) + j ))) (PreH2 : ((((i - 1 ) * W ) + j ) < ((n + 1 ) * W ))) (PreH3 : (0 <= ((i * W ) + j ))) (PreH4 : (((i * W ) + j ) < ((n + 1 ) * W ))) (PreH5 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH6 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH7 : (j <> k)) (PreH8 : (i < 3)) (PreH9 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH10 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH11 : (k <= INT_MAX)) (PreH12 : (k >= INT_MIN)) (PreH13 : (i <= n)) (PreH14 : (W = (k + 1 ))) (PreH15 : (2 <= n)) (PreH16 : (n <= 200000)) (PreH17 : (2 <= k)) (PreH18 : (k <= (Zmin (n) (10)))) (PreH19 : (0 <= ((n + 1 ) * W ))) (PreH20 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH21 : (2 <= j)) (PreH22 : (j <= k)) (PreH23 : (1 <= i)) (PreH24 : (i <= (n + 1 ))) (PreH25 : (P082ColumnProgress n k j i dl pl )) (PreH26 : (P082SemanticProgress n k j i dl pl )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (Int64Array.full dp ((n + 1 ) * W ) ((@replace_Znth Z) (((i * W ) + j )) (((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) )
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  ((( &( "val" ) )) # Int64  |-> (Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0))
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ ((i - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i - 1 )) ”
.

Definition solver_safety_wit_87 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= (((i - 1 ) * W ) + j ))) (PreH2 : ((((i - 1 ) * W ) + j ) < ((n + 1 ) * W ))) (PreH3 : (0 <= ((i * W ) + j ))) (PreH4 : (((i * W ) + j ) < ((n + 1 ) * W ))) (PreH5 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH6 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH7 : (j <> k)) (PreH8 : (i < 3)) (PreH9 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH10 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH11 : (k <= INT_MAX)) (PreH12 : (k >= INT_MIN)) (PreH13 : (i <= n)) (PreH14 : (W = (k + 1 ))) (PreH15 : (2 <= n)) (PreH16 : (n <= 200000)) (PreH17 : (2 <= k)) (PreH18 : (k <= (Zmin (n) (10)))) (PreH19 : (0 <= ((n + 1 ) * W ))) (PreH20 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH21 : (2 <= j)) (PreH22 : (j <= k)) (PreH23 : (1 <= i)) (PreH24 : (i <= (n + 1 ))) (PreH25 : (P082ColumnProgress n k j i dl pl )) (PreH26 : (P082SemanticProgress n k j i dl pl )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (Int64Array.full dp ((n + 1 ) * W ) ((@replace_Znth Z) (((i * W ) + j )) (((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) )
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  ((( &( "val" ) )) # Int64  |-> (Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0))
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_88 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= (((i - 1 ) * W ) + j ))) (PreH2 : ((((i - 1 ) * W ) + j ) < ((n + 1 ) * W ))) (PreH3 : (0 <= ((i * W ) + j ))) (PreH4 : (((i * W ) + j ) < ((n + 1 ) * W ))) (PreH5 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH6 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH7 : (j <> k)) (PreH8 : (i < 3)) (PreH9 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH10 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH11 : (k <= INT_MAX)) (PreH12 : (k >= INT_MIN)) (PreH13 : (i <= n)) (PreH14 : (W = (k + 1 ))) (PreH15 : (2 <= n)) (PreH16 : (n <= 200000)) (PreH17 : (2 <= k)) (PreH18 : (k <= (Zmin (n) (10)))) (PreH19 : (0 <= ((n + 1 ) * W ))) (PreH20 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH21 : (2 <= j)) (PreH22 : (j <= k)) (PreH23 : (1 <= i)) (PreH24 : (i <= (n + 1 ))) (PreH25 : (P082ColumnProgress n k j i dl pl )) (PreH26 : (P082SemanticProgress n k j i dl pl )),
  (Int64Array.full dp ((n + 1 ) * W ) ((@replace_Znth Z) (((i * W ) + j )) (((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) )
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "val" ) )) # Int64  |-> (Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0))
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ (998244353 <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= 998244353) ”
.

Definition solver_safety_wit_89 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= (((i - 1 ) * W ) + j ))) (PreH2 : ((((i - 1 ) * W ) + j ) < ((n + 1 ) * W ))) (PreH3 : (0 <= ((i * W ) + j ))) (PreH4 : (((i * W ) + j ) < ((n + 1 ) * W ))) (PreH5 : (((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ) <= INT64_MAX)) (PreH6 : (((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ) >= INT64_MIN)) (PreH7 : (0 <= (((i - 2 ) * W ) + k ))) (PreH8 : ((((i - 2 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH9 : ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) <= INT64_MAX)) (PreH10 : ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) >= INT64_MIN)) (PreH11 : (i >= 3)) (PreH12 : (0 <= (((i - 1 ) * W ) + k ))) (PreH13 : ((((i - 1 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH14 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) <= INT64_MAX)) (PreH15 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) >= INT64_MIN)) (PreH16 : (j <= INT_MAX)) (PreH17 : (j >= INT_MIN)) (PreH18 : (j = k)) (PreH19 : (0 <= (((i - 2 ) * W ) + (j - 1 ) ))) (PreH20 : ((((i - 2 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH21 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH22 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH23 : (i >= 3)) (PreH24 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH25 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH26 : (k <= INT_MAX)) (PreH27 : (k >= INT_MIN)) (PreH28 : (i <= n)) (PreH29 : (W = (k + 1 ))) (PreH30 : (2 <= n)) (PreH31 : (n <= 200000)) (PreH32 : (2 <= k)) (PreH33 : (k <= (Zmin (n) (10)))) (PreH34 : (0 <= ((n + 1 ) * W ))) (PreH35 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH36 : (2 <= j)) (PreH37 : (j <= k)) (PreH38 : (1 <= i)) (PreH39 : (i <= (n + 1 ))) (PreH40 : (P082ColumnProgress n k j i dl pl )) (PreH41 : (P082SemanticProgress n k j i dl pl )),
  (Int64Array.full pref ((n + 1 ) * W ) ((@replace_Znth Z) (((i * W ) + j )) ((((Znth (((i - 1 ) * W ) + j ) pl 0) + (Znth ((i * W ) + j ) ((@replace_Znth Z) (((i * W ) + j )) ((((((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) 0) ) % ( 998244353 ) )) (pl)) )
  **  (Int64Array.full dp ((n + 1 ) * W ) ((@replace_Znth Z) (((i * W ) + j )) ((((((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_90 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= (((i - 1 ) * W ) + j ))) (PreH2 : ((((i - 1 ) * W ) + j ) < ((n + 1 ) * W ))) (PreH3 : (0 <= ((i * W ) + j ))) (PreH4 : (((i * W ) + j ) < ((n + 1 ) * W ))) (PreH5 : (((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ) <= INT64_MAX)) (PreH6 : (((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ) >= INT64_MIN)) (PreH7 : (0 <= (((i - 2 ) * W ) + k ))) (PreH8 : ((((i - 2 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH9 : ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) <= INT64_MAX)) (PreH10 : ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) >= INT64_MIN)) (PreH11 : (i >= 3)) (PreH12 : (0 <= (((i - 1 ) * W ) + k ))) (PreH13 : ((((i - 1 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH14 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) <= INT64_MAX)) (PreH15 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) >= INT64_MIN)) (PreH16 : (j <= INT_MAX)) (PreH17 : (j >= INT_MIN)) (PreH18 : (j = k)) (PreH19 : (0 <= (((i - 2 ) * W ) + (j - 1 ) ))) (PreH20 : ((((i - 2 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH21 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH22 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH23 : (i >= 3)) (PreH24 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH25 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH26 : (k <= INT_MAX)) (PreH27 : (k >= INT_MIN)) (PreH28 : (i <= n)) (PreH29 : (W = (k + 1 ))) (PreH30 : (2 <= n)) (PreH31 : (n <= 200000)) (PreH32 : (2 <= k)) (PreH33 : (k <= (Zmin (n) (10)))) (PreH34 : (0 <= ((n + 1 ) * W ))) (PreH35 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH36 : (2 <= j)) (PreH37 : (j <= k)) (PreH38 : (1 <= i)) (PreH39 : (i <= (n + 1 ))) (PreH40 : (P082ColumnProgress n k j i dl pl )) (PreH41 : (P082SemanticProgress n k j i dl pl )),
  (Int64Array.full pref ((n + 1 ) * W ) ((@replace_Znth Z) (((i * W ) + j )) ((((Znth (((i - 1 ) * W ) + j ) pl 0) + (Znth ((i * W ) + j ) ((@replace_Znth Z) (((i * W ) + j )) ((((((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) 0) ) % ( 998244353 ) )) (pl)) )
  **  (Int64Array.full dp ((n + 1 ) * W ) ((@replace_Znth Z) (((i * W ) + j )) ((((((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_91 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= (((i - 1 ) * W ) + j ))) (PreH2 : ((((i - 1 ) * W ) + j ) < ((n + 1 ) * W ))) (PreH3 : (0 <= ((i * W ) + j ))) (PreH4 : (((i * W ) + j ) < ((n + 1 ) * W ))) (PreH5 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) <= INT64_MAX)) (PreH6 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) >= INT64_MIN)) (PreH7 : (i < 3)) (PreH8 : (0 <= (((i - 1 ) * W ) + k ))) (PreH9 : ((((i - 1 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH10 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH11 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH12 : (j <= INT_MAX)) (PreH13 : (j >= INT_MIN)) (PreH14 : (j = k)) (PreH15 : (i < 3)) (PreH16 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH17 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH18 : (k <= INT_MAX)) (PreH19 : (k >= INT_MIN)) (PreH20 : (i <= n)) (PreH21 : (W = (k + 1 ))) (PreH22 : (2 <= n)) (PreH23 : (n <= 200000)) (PreH24 : (2 <= k)) (PreH25 : (k <= (Zmin (n) (10)))) (PreH26 : (0 <= ((n + 1 ) * W ))) (PreH27 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH28 : (2 <= j)) (PreH29 : (j <= k)) (PreH30 : (1 <= i)) (PreH31 : (i <= (n + 1 ))) (PreH32 : (P082ColumnProgress n k j i dl pl )) (PreH33 : (P082SemanticProgress n k j i dl pl )),
  (Int64Array.full pref ((n + 1 ) * W ) ((@replace_Znth Z) (((i * W ) + j )) ((((Znth (((i - 1 ) * W ) + j ) pl 0) + (Znth ((i * W ) + j ) ((@replace_Znth Z) (((i * W ) + j )) ((((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) 0) ) % ( 998244353 ) )) (pl)) )
  **  (Int64Array.full dp ((n + 1 ) * W ) ((@replace_Znth Z) (((i * W ) + j )) ((((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_92 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= (((i - 1 ) * W ) + j ))) (PreH2 : ((((i - 1 ) * W ) + j ) < ((n + 1 ) * W ))) (PreH3 : (0 <= ((i * W ) + j ))) (PreH4 : (((i * W ) + j ) < ((n + 1 ) * W ))) (PreH5 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) <= INT64_MAX)) (PreH6 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) >= INT64_MIN)) (PreH7 : (i < 3)) (PreH8 : (0 <= (((i - 1 ) * W ) + k ))) (PreH9 : ((((i - 1 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH10 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH11 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH12 : (j <= INT_MAX)) (PreH13 : (j >= INT_MIN)) (PreH14 : (j = k)) (PreH15 : (i < 3)) (PreH16 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH17 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH18 : (k <= INT_MAX)) (PreH19 : (k >= INT_MIN)) (PreH20 : (i <= n)) (PreH21 : (W = (k + 1 ))) (PreH22 : (2 <= n)) (PreH23 : (n <= 200000)) (PreH24 : (2 <= k)) (PreH25 : (k <= (Zmin (n) (10)))) (PreH26 : (0 <= ((n + 1 ) * W ))) (PreH27 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH28 : (2 <= j)) (PreH29 : (j <= k)) (PreH30 : (1 <= i)) (PreH31 : (i <= (n + 1 ))) (PreH32 : (P082ColumnProgress n k j i dl pl )) (PreH33 : (P082SemanticProgress n k j i dl pl )),
  (Int64Array.full pref ((n + 1 ) * W ) ((@replace_Znth Z) (((i * W ) + j )) ((((Znth (((i - 1 ) * W ) + j ) pl 0) + (Znth ((i * W ) + j ) ((@replace_Znth Z) (((i * W ) + j )) ((((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) 0) ) % ( 998244353 ) )) (pl)) )
  **  (Int64Array.full dp ((n + 1 ) * W ) ((@replace_Znth Z) (((i * W ) + j )) ((((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_93 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= (((i - 1 ) * W ) + j ))) (PreH2 : ((((i - 1 ) * W ) + j ) < ((n + 1 ) * W ))) (PreH3 : (0 <= ((i * W ) + j ))) (PreH4 : (((i * W ) + j ) < ((n + 1 ) * W ))) (PreH5 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) <= INT64_MAX)) (PreH6 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) >= INT64_MIN)) (PreH7 : (j <> k)) (PreH8 : (0 <= (((i - 2 ) * W ) + (j - 1 ) ))) (PreH9 : ((((i - 2 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH10 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH11 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH12 : (i >= 3)) (PreH13 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH14 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH15 : (k <= INT_MAX)) (PreH16 : (k >= INT_MIN)) (PreH17 : (i <= n)) (PreH18 : (W = (k + 1 ))) (PreH19 : (2 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (2 <= k)) (PreH22 : (k <= (Zmin (n) (10)))) (PreH23 : (0 <= ((n + 1 ) * W ))) (PreH24 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH25 : (2 <= j)) (PreH26 : (j <= k)) (PreH27 : (1 <= i)) (PreH28 : (i <= (n + 1 ))) (PreH29 : (P082ColumnProgress n k j i dl pl )) (PreH30 : (P082SemanticProgress n k j i dl pl )),
  (Int64Array.full pref ((n + 1 ) * W ) ((@replace_Znth Z) (((i * W ) + j )) ((((Znth (((i - 1 ) * W ) + j ) pl 0) + (Znth ((i * W ) + j ) ((@replace_Znth Z) (((i * W ) + j )) ((((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) 0) ) % ( 998244353 ) )) (pl)) )
  **  (Int64Array.full dp ((n + 1 ) * W ) ((@replace_Znth Z) (((i * W ) + j )) ((((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_94 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= (((i - 1 ) * W ) + j ))) (PreH2 : ((((i - 1 ) * W ) + j ) < ((n + 1 ) * W ))) (PreH3 : (0 <= ((i * W ) + j ))) (PreH4 : (((i * W ) + j ) < ((n + 1 ) * W ))) (PreH5 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) <= INT64_MAX)) (PreH6 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) >= INT64_MIN)) (PreH7 : (j <> k)) (PreH8 : (0 <= (((i - 2 ) * W ) + (j - 1 ) ))) (PreH9 : ((((i - 2 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH10 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH11 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH12 : (i >= 3)) (PreH13 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH14 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH15 : (k <= INT_MAX)) (PreH16 : (k >= INT_MIN)) (PreH17 : (i <= n)) (PreH18 : (W = (k + 1 ))) (PreH19 : (2 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (2 <= k)) (PreH22 : (k <= (Zmin (n) (10)))) (PreH23 : (0 <= ((n + 1 ) * W ))) (PreH24 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH25 : (2 <= j)) (PreH26 : (j <= k)) (PreH27 : (1 <= i)) (PreH28 : (i <= (n + 1 ))) (PreH29 : (P082ColumnProgress n k j i dl pl )) (PreH30 : (P082SemanticProgress n k j i dl pl )),
  (Int64Array.full pref ((n + 1 ) * W ) ((@replace_Znth Z) (((i * W ) + j )) ((((Znth (((i - 1 ) * W ) + j ) pl 0) + (Znth ((i * W ) + j ) ((@replace_Znth Z) (((i * W ) + j )) ((((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) 0) ) % ( 998244353 ) )) (pl)) )
  **  (Int64Array.full dp ((n + 1 ) * W ) ((@replace_Znth Z) (((i * W ) + j )) ((((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_95 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= (((i - 1 ) * W ) + j ))) (PreH2 : ((((i - 1 ) * W ) + j ) < ((n + 1 ) * W ))) (PreH3 : (0 <= ((i * W ) + j ))) (PreH4 : (((i * W ) + j ) < ((n + 1 ) * W ))) (PreH5 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH6 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH7 : (j <> k)) (PreH8 : (i < 3)) (PreH9 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH10 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH11 : (k <= INT_MAX)) (PreH12 : (k >= INT_MIN)) (PreH13 : (i <= n)) (PreH14 : (W = (k + 1 ))) (PreH15 : (2 <= n)) (PreH16 : (n <= 200000)) (PreH17 : (2 <= k)) (PreH18 : (k <= (Zmin (n) (10)))) (PreH19 : (0 <= ((n + 1 ) * W ))) (PreH20 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH21 : (2 <= j)) (PreH22 : (j <= k)) (PreH23 : (1 <= i)) (PreH24 : (i <= (n + 1 ))) (PreH25 : (P082ColumnProgress n k j i dl pl )) (PreH26 : (P082SemanticProgress n k j i dl pl )),
  (Int64Array.full pref ((n + 1 ) * W ) ((@replace_Znth Z) (((i * W ) + j )) ((((Znth (((i - 1 ) * W ) + j ) pl 0) + (Znth ((i * W ) + j ) ((@replace_Znth Z) (((i * W ) + j )) (((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) 0) ) % ( 998244353 ) )) (pl)) )
  **  (Int64Array.full dp ((n + 1 ) * W ) ((@replace_Znth Z) (((i * W ) + j )) (((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_96 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= (((i - 1 ) * W ) + j ))) (PreH2 : ((((i - 1 ) * W ) + j ) < ((n + 1 ) * W ))) (PreH3 : (0 <= ((i * W ) + j ))) (PreH4 : (((i * W ) + j ) < ((n + 1 ) * W ))) (PreH5 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH6 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH7 : (j <> k)) (PreH8 : (i < 3)) (PreH9 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH10 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH11 : (k <= INT_MAX)) (PreH12 : (k >= INT_MIN)) (PreH13 : (i <= n)) (PreH14 : (W = (k + 1 ))) (PreH15 : (2 <= n)) (PreH16 : (n <= 200000)) (PreH17 : (2 <= k)) (PreH18 : (k <= (Zmin (n) (10)))) (PreH19 : (0 <= ((n + 1 ) * W ))) (PreH20 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH21 : (2 <= j)) (PreH22 : (j <= k)) (PreH23 : (1 <= i)) (PreH24 : (i <= (n + 1 ))) (PreH25 : (P082ColumnProgress n k j i dl pl )) (PreH26 : (P082SemanticProgress n k j i dl pl )),
  (Int64Array.full pref ((n + 1 ) * W ) ((@replace_Znth Z) (((i * W ) + j )) ((((Znth (((i - 1 ) * W ) + j ) pl 0) + (Znth ((i * W ) + j ) ((@replace_Znth Z) (((i * W ) + j )) (((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) 0) ) % ( 998244353 ) )) (pl)) )
  **  (Int64Array.full dp ((n + 1 ) * W ) ((@replace_Znth Z) (((i * W ) + j )) (((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_97 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (i > n)) (PreH2 : (W = (k + 1 ))) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (2 <= k)) (PreH6 : (k <= (Zmin (n) (10)))) (PreH7 : (0 <= ((n + 1 ) * W ))) (PreH8 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH9 : (2 <= j)) (PreH10 : (j <= k)) (PreH11 : (1 <= i)) (PreH12 : (i <= (n + 1 ))) (PreH13 : (P082ColumnProgress n k j i dl pl )) (PreH14 : (P082SemanticProgress n k j i dl pl )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  (Int64Array.full dp ((n + 1 ) * W ) dl )
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition solver_safety_wit_98 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (i > n)) (PreH2 : (W = (k + 1 ))) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (2 <= k)) (PreH6 : (k <= (Zmin (n) (10)))) (PreH7 : (0 <= ((n + 1 ) * W ))) (PreH8 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH9 : (2 <= j)) (PreH10 : (j <= k)) (PreH11 : (1 <= i)) (PreH12 : (i <= (n + 1 ))) (PreH13 : (P082ColumnProgress n k j i dl pl )) (PreH14 : (P082SemanticProgress n k j i dl pl )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  (Int64Array.full dp ((n + 1 ) * W ) dl )
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_99 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= ((n * W ) + k ))) (PreH2 : (((n * W ) + k ) < ((n + 1 ) * W ))) (PreH3 : (j > k)) (PreH4 : (W = (k + 1 ))) (PreH5 : (2 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (2 <= k)) (PreH8 : (k <= (Zmin (n) (10)))) (PreH9 : (0 <= ((n + 1 ) * W ))) (PreH10 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH11 : (2 <= j)) (PreH12 : (j <= (k + 1 ))) (PreH13 : (P082ColumnsState n k j dl pl )) (PreH14 : (P082SemanticColumns n k j dl pl )),
  (Int64Array.full dp ((n + 1 ) * W ) dl )
  **  ((( &( "ans" ) )) # Int64  |-> (Znth ((n * W ) + k ) dl 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_100 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (dp: Z) (pref: Z)  (PreH1 : (n < 2)) (PreH2 : (0 <= ((n * W ) + k ))) (PreH3 : (((n * W ) + k ) < ((n + 1 ) * W ))) (PreH4 : (j > k)) (PreH5 : (W = (k + 1 ))) (PreH6 : (2 <= n)) (PreH7 : (n <= 200000)) (PreH8 : (2 <= k)) (PreH9 : (k <= (Zmin (n) (10)))) (PreH10 : (0 <= ((n + 1 ) * W ))) (PreH11 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH12 : (2 <= j)) (PreH13 : (j <= (k + 1 ))) (PreH14 : (P082ColumnsState n k j dl pl )) (PreH15 : (P082SemanticColumns n k j dl pl )),
  (Int64Array.full dp ((n + 1 ) * W ) dl )
  **  ((( &( "ans" ) )) # Int64  |-> (Znth ((n * W ) + k ) dl 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
|--
  “ False ”
.

Definition solver_safety_wit_101 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= (((n - 2 ) * W ) + (k - 1 ) ))) (PreH2 : ((((n - 2 ) * W ) + (k - 1 ) ) < ((n + 1 ) * W ))) (PreH3 : (0 <= (((n - 2 ) * W ) + k ))) (PreH4 : ((((n - 2 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH5 : ((Znth ((n * W ) + k ) dl 0) <= INT64_MAX)) (PreH6 : ((Znth ((n * W ) + k ) dl 0) >= INT64_MIN)) (PreH7 : (n >= 2)) (PreH8 : (0 <= ((n * W ) + k ))) (PreH9 : (((n * W ) + k ) < ((n + 1 ) * W ))) (PreH10 : (j > k)) (PreH11 : (W = (k + 1 ))) (PreH12 : (2 <= n)) (PreH13 : (n <= 200000)) (PreH14 : (2 <= k)) (PreH15 : (k <= (Zmin (n) (10)))) (PreH16 : (0 <= ((n + 1 ) * W ))) (PreH17 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH18 : (2 <= j)) (PreH19 : (j <= (k + 1 ))) (PreH20 : (P082ColumnsState n k j dl pl )) (PreH21 : (P082SemanticColumns n k j dl pl )),
  (Int64Array.full dp ((n + 1 ) * W ) dl )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "ans" ) )) # Int64  |-> (Znth ((n * W ) + k ) dl 0))
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
|--
  “ (((((Znth ((n * W ) + k ) dl 0) + (Znth (((n - 2 ) * W ) + (k - 1 ) ) dl 0) ) + (Znth (((n - 2 ) * W ) + k ) dl 0) ) <> (INT64_MIN)) \/ (998244353 <> (-1))) ”
  &&  “ (998244353 <> 0) ”
.

Definition solver_safety_wit_102 :=
(
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= (((n - 2 ) * W ) + (k - 1 ) ))) (PreH2 : ((((n - 2 ) * W ) + (k - 1 ) ) < ((n + 1 ) * W ))) (PreH3 : (0 <= (((n - 2 ) * W ) + k ))) (PreH4 : ((((n - 2 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH5 : ((Znth ((n * W ) + k ) dl 0) <= INT64_MAX)) (PreH6 : ((Znth ((n * W ) + k ) dl 0) >= INT64_MIN)) (PreH7 : (n >= 2)) (PreH8 : (0 <= ((n * W ) + k ))) (PreH9 : (((n * W ) + k ) < ((n + 1 ) * W ))) (PreH10 : (j > k)) (PreH11 : (W = (k + 1 ))) (PreH12 : (2 <= n)) (PreH13 : (n <= 200000)) (PreH14 : (2 <= k)) (PreH15 : (k <= (Zmin (n) (10)))) (PreH16 : (0 <= ((n + 1 ) * W ))) (PreH17 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH18 : (2 <= j)) (PreH19 : (j <= (k + 1 ))) (PreH20 : (P082ColumnsState n k j dl pl )) (PreH21 : (P082SemanticColumns n k j dl pl )),
  (Int64Array.full dp ((n + 1 ) * W ) dl )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "ans" ) )) # Int64  |-> (Znth ((n * W ) + k ) dl 0))
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
|--
  “ ((((Znth ((n * W ) + k ) dl 0) + (Znth (((n - 2 ) * W ) + (k - 1 ) ) dl 0) ) + (Znth (((n - 2 ) * W ) + k ) dl 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (((Znth ((n * W ) + k ) dl 0) + (Znth (((n - 2 ) * W ) + (k - 1 ) ) dl 0) ) + (Znth (((n - 2 ) * W ) + k ) dl 0) )) ”
) \/
(
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= (((n - 2 ) * W ) + (k - 1 ) ))) (PreH2 : ((((n - 2 ) * W ) + (k - 1 ) ) < ((n + 1 ) * W ))) (PreH3 : (0 <= (((n - 2 ) * W ) + k ))) (PreH4 : ((((n - 2 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH5 : ((Znth ((n * W ) + k ) dl 0) <= INT64_MAX)) (PreH6 : ((Znth ((n * W ) + k ) dl 0) >= INT64_MIN)) (PreH7 : (n >= 2)) (PreH8 : (0 <= ((n * W ) + k ))) (PreH9 : (((n * W ) + k ) < ((n + 1 ) * W ))) (PreH10 : (j > k)) (PreH11 : (W = (k + 1 ))) (PreH12 : (2 <= n)) (PreH13 : (n <= 200000)) (PreH14 : (2 <= k)) (PreH15 : (k <= (Zmin (n) (10)))) (PreH16 : (0 <= ((n + 1 ) * W ))) (PreH17 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH18 : (2 <= j)) (PreH19 : (j <= (k + 1 ))) (PreH20 : (P082ColumnsState n k j dl pl )) (PreH21 : (P082SemanticColumns n k j dl pl )),
  (Int64Array.full dp ((n + 1 ) * W ) dl )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "ans" ) )) # Int64  |-> (Znth ((n * W ) + k ) dl 0))
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
|--
  “ ((((Znth ((n * W ) + k ) dl 0) + (Znth (((n - 2 ) * W ) + (k - 1 ) ) dl 0) ) + (Znth (((n - 2 ) * W ) + k ) dl 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (((Znth ((n * W ) + k ) dl 0) + (Znth (((n - 2 ) * W ) + (k - 1 ) ) dl 0) ) + (Znth (((n - 2 ) * W ) + k ) dl 0) )) ”
).

Definition solver_safety_wit_102_split_goal_1 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= (((n - 2 ) * W ) + (k - 1 ) ))) (PreH2 : ((((n - 2 ) * W ) + (k - 1 ) ) < ((n + 1 ) * W ))) (PreH3 : (0 <= (((n - 2 ) * W ) + k ))) (PreH4 : ((((n - 2 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH5 : ((Znth ((n * W ) + k ) dl 0) <= INT64_MAX)) (PreH6 : ((Znth ((n * W ) + k ) dl 0) >= INT64_MIN)) (PreH7 : (n >= 2)) (PreH8 : (0 <= ((n * W ) + k ))) (PreH9 : (((n * W ) + k ) < ((n + 1 ) * W ))) (PreH10 : (j > k)) (PreH11 : (W = (k + 1 ))) (PreH12 : (2 <= n)) (PreH13 : (n <= 200000)) (PreH14 : (2 <= k)) (PreH15 : (k <= (Zmin (n) (10)))) (PreH16 : (0 <= ((n + 1 ) * W ))) (PreH17 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH18 : (2 <= j)) (PreH19 : (j <= (k + 1 ))) (PreH20 : (P082ColumnsState n k j dl pl )) (PreH21 : (P082SemanticColumns n k j dl pl )),
  (Int64Array.full dp ((n + 1 ) * W ) dl )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "ans" ) )) # Int64  |-> (Znth ((n * W ) + k ) dl 0))
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
|--
  “ ((((Znth ((n * W ) + k ) dl 0) + (Znth (((n - 2 ) * W ) + (k - 1 ) ) dl 0) ) + (Znth (((n - 2 ) * W ) + k ) dl 0) ) <= INT64_MAX) ”
.

Definition solver_safety_wit_102_split_goal_2 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= (((n - 2 ) * W ) + (k - 1 ) ))) (PreH2 : ((((n - 2 ) * W ) + (k - 1 ) ) < ((n + 1 ) * W ))) (PreH3 : (0 <= (((n - 2 ) * W ) + k ))) (PreH4 : ((((n - 2 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH5 : ((Znth ((n * W ) + k ) dl 0) <= INT64_MAX)) (PreH6 : ((Znth ((n * W ) + k ) dl 0) >= INT64_MIN)) (PreH7 : (n >= 2)) (PreH8 : (0 <= ((n * W ) + k ))) (PreH9 : (((n * W ) + k ) < ((n + 1 ) * W ))) (PreH10 : (j > k)) (PreH11 : (W = (k + 1 ))) (PreH12 : (2 <= n)) (PreH13 : (n <= 200000)) (PreH14 : (2 <= k)) (PreH15 : (k <= (Zmin (n) (10)))) (PreH16 : (0 <= ((n + 1 ) * W ))) (PreH17 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH18 : (2 <= j)) (PreH19 : (j <= (k + 1 ))) (PreH20 : (P082ColumnsState n k j dl pl )) (PreH21 : (P082SemanticColumns n k j dl pl )),
  (Int64Array.full dp ((n + 1 ) * W ) dl )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "ans" ) )) # Int64  |-> (Znth ((n * W ) + k ) dl 0))
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
|--
  “ ((INT64_MIN) <= (((Znth ((n * W ) + k ) dl 0) + (Znth (((n - 2 ) * W ) + (k - 1 ) ) dl 0) ) + (Znth (((n - 2 ) * W ) + k ) dl 0) )) ”
.

Definition solver_safety_wit_103 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= (((n - 2 ) * W ) + (k - 1 ) ))) (PreH2 : ((((n - 2 ) * W ) + (k - 1 ) ) < ((n + 1 ) * W ))) (PreH3 : (0 <= (((n - 2 ) * W ) + k ))) (PreH4 : ((((n - 2 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH5 : ((Znth ((n * W ) + k ) dl 0) <= INT64_MAX)) (PreH6 : ((Znth ((n * W ) + k ) dl 0) >= INT64_MIN)) (PreH7 : (n >= 2)) (PreH8 : (0 <= ((n * W ) + k ))) (PreH9 : (((n * W ) + k ) < ((n + 1 ) * W ))) (PreH10 : (j > k)) (PreH11 : (W = (k + 1 ))) (PreH12 : (2 <= n)) (PreH13 : (n <= 200000)) (PreH14 : (2 <= k)) (PreH15 : (k <= (Zmin (n) (10)))) (PreH16 : (0 <= ((n + 1 ) * W ))) (PreH17 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH18 : (2 <= j)) (PreH19 : (j <= (k + 1 ))) (PreH20 : (P082ColumnsState n k j dl pl )) (PreH21 : (P082SemanticColumns n k j dl pl )),
  (Int64Array.full dp ((n + 1 ) * W ) dl )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "ans" ) )) # Int64  |-> (Znth ((n * W ) + k ) dl 0))
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
|--
  “ ((n - 2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n - 2 )) ”
.

Definition solver_safety_wit_104 :=
(
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= (((n - 2 ) * W ) + (k - 1 ) ))) (PreH2 : ((((n - 2 ) * W ) + (k - 1 ) ) < ((n + 1 ) * W ))) (PreH3 : (0 <= (((n - 2 ) * W ) + k ))) (PreH4 : ((((n - 2 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH5 : ((Znth ((n * W ) + k ) dl 0) <= INT64_MAX)) (PreH6 : ((Znth ((n * W ) + k ) dl 0) >= INT64_MIN)) (PreH7 : (n >= 2)) (PreH8 : (0 <= ((n * W ) + k ))) (PreH9 : (((n * W ) + k ) < ((n + 1 ) * W ))) (PreH10 : (j > k)) (PreH11 : (W = (k + 1 ))) (PreH12 : (2 <= n)) (PreH13 : (n <= 200000)) (PreH14 : (2 <= k)) (PreH15 : (k <= (Zmin (n) (10)))) (PreH16 : (0 <= ((n + 1 ) * W ))) (PreH17 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH18 : (2 <= j)) (PreH19 : (j <= (k + 1 ))) (PreH20 : (P082ColumnsState n k j dl pl )) (PreH21 : (P082SemanticColumns n k j dl pl )),
  (Int64Array.full dp ((n + 1 ) * W ) dl )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "ans" ) )) # Int64  |-> (Znth ((n * W ) + k ) dl 0))
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
|--
  “ (((Znth ((n * W ) + k ) dl 0) + (Znth (((n - 2 ) * W ) + (k - 1 ) ) dl 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth ((n * W ) + k ) dl 0) + (Znth (((n - 2 ) * W ) + (k - 1 ) ) dl 0) )) ”
) \/
(
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= (((n - 2 ) * W ) + (k - 1 ) ))) (PreH2 : ((((n - 2 ) * W ) + (k - 1 ) ) < ((n + 1 ) * W ))) (PreH3 : (0 <= (((n - 2 ) * W ) + k ))) (PreH4 : ((((n - 2 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH5 : ((Znth ((n * W ) + k ) dl 0) <= INT64_MAX)) (PreH6 : ((Znth ((n * W ) + k ) dl 0) >= INT64_MIN)) (PreH7 : (n >= 2)) (PreH8 : (0 <= ((n * W ) + k ))) (PreH9 : (((n * W ) + k ) < ((n + 1 ) * W ))) (PreH10 : (j > k)) (PreH11 : (W = (k + 1 ))) (PreH12 : (2 <= n)) (PreH13 : (n <= 200000)) (PreH14 : (2 <= k)) (PreH15 : (k <= (Zmin (n) (10)))) (PreH16 : (0 <= ((n + 1 ) * W ))) (PreH17 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH18 : (2 <= j)) (PreH19 : (j <= (k + 1 ))) (PreH20 : (P082ColumnsState n k j dl pl )) (PreH21 : (P082SemanticColumns n k j dl pl )),
  (Int64Array.full dp ((n + 1 ) * W ) dl )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "ans" ) )) # Int64  |-> (Znth ((n * W ) + k ) dl 0))
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
|--
  “ (((Znth ((n * W ) + k ) dl 0) + (Znth (((n - 2 ) * W ) + (k - 1 ) ) dl 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth ((n * W ) + k ) dl 0) + (Znth (((n - 2 ) * W ) + (k - 1 ) ) dl 0) )) ”
).

Definition solver_safety_wit_104_split_goal_1 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= (((n - 2 ) * W ) + (k - 1 ) ))) (PreH2 : ((((n - 2 ) * W ) + (k - 1 ) ) < ((n + 1 ) * W ))) (PreH3 : (0 <= (((n - 2 ) * W ) + k ))) (PreH4 : ((((n - 2 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH5 : ((Znth ((n * W ) + k ) dl 0) <= INT64_MAX)) (PreH6 : ((Znth ((n * W ) + k ) dl 0) >= INT64_MIN)) (PreH7 : (n >= 2)) (PreH8 : (0 <= ((n * W ) + k ))) (PreH9 : (((n * W ) + k ) < ((n + 1 ) * W ))) (PreH10 : (j > k)) (PreH11 : (W = (k + 1 ))) (PreH12 : (2 <= n)) (PreH13 : (n <= 200000)) (PreH14 : (2 <= k)) (PreH15 : (k <= (Zmin (n) (10)))) (PreH16 : (0 <= ((n + 1 ) * W ))) (PreH17 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH18 : (2 <= j)) (PreH19 : (j <= (k + 1 ))) (PreH20 : (P082ColumnsState n k j dl pl )) (PreH21 : (P082SemanticColumns n k j dl pl )),
  (Int64Array.full dp ((n + 1 ) * W ) dl )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "ans" ) )) # Int64  |-> (Znth ((n * W ) + k ) dl 0))
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
|--
  “ (((Znth ((n * W ) + k ) dl 0) + (Znth (((n - 2 ) * W ) + (k - 1 ) ) dl 0) ) <= INT64_MAX) ”
.

Definition solver_safety_wit_104_split_goal_2 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= (((n - 2 ) * W ) + (k - 1 ) ))) (PreH2 : ((((n - 2 ) * W ) + (k - 1 ) ) < ((n + 1 ) * W ))) (PreH3 : (0 <= (((n - 2 ) * W ) + k ))) (PreH4 : ((((n - 2 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH5 : ((Znth ((n * W ) + k ) dl 0) <= INT64_MAX)) (PreH6 : ((Znth ((n * W ) + k ) dl 0) >= INT64_MIN)) (PreH7 : (n >= 2)) (PreH8 : (0 <= ((n * W ) + k ))) (PreH9 : (((n * W ) + k ) < ((n + 1 ) * W ))) (PreH10 : (j > k)) (PreH11 : (W = (k + 1 ))) (PreH12 : (2 <= n)) (PreH13 : (n <= 200000)) (PreH14 : (2 <= k)) (PreH15 : (k <= (Zmin (n) (10)))) (PreH16 : (0 <= ((n + 1 ) * W ))) (PreH17 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH18 : (2 <= j)) (PreH19 : (j <= (k + 1 ))) (PreH20 : (P082ColumnsState n k j dl pl )) (PreH21 : (P082SemanticColumns n k j dl pl )),
  (Int64Array.full dp ((n + 1 ) * W ) dl )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "ans" ) )) # Int64  |-> (Znth ((n * W ) + k ) dl 0))
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
|--
  “ ((INT64_MIN) <= ((Znth ((n * W ) + k ) dl 0) + (Znth (((n - 2 ) * W ) + (k - 1 ) ) dl 0) )) ”
.

Definition solver_safety_wit_105 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= (((n - 2 ) * W ) + (k - 1 ) ))) (PreH2 : ((((n - 2 ) * W ) + (k - 1 ) ) < ((n + 1 ) * W ))) (PreH3 : (0 <= (((n - 2 ) * W ) + k ))) (PreH4 : ((((n - 2 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH5 : ((Znth ((n * W ) + k ) dl 0) <= INT64_MAX)) (PreH6 : ((Znth ((n * W ) + k ) dl 0) >= INT64_MIN)) (PreH7 : (n >= 2)) (PreH8 : (0 <= ((n * W ) + k ))) (PreH9 : (((n * W ) + k ) < ((n + 1 ) * W ))) (PreH10 : (j > k)) (PreH11 : (W = (k + 1 ))) (PreH12 : (2 <= n)) (PreH13 : (n <= 200000)) (PreH14 : (2 <= k)) (PreH15 : (k <= (Zmin (n) (10)))) (PreH16 : (0 <= ((n + 1 ) * W ))) (PreH17 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH18 : (2 <= j)) (PreH19 : (j <= (k + 1 ))) (PreH20 : (P082ColumnsState n k j dl pl )) (PreH21 : (P082SemanticColumns n k j dl pl )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (Int64Array.full dp ((n + 1 ) * W ) dl )
  **  ((( &( "ans" ) )) # Int64  |-> (Znth ((n * W ) + k ) dl 0))
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
|--
  “ ((k - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k - 1 )) ”
.

Definition solver_safety_wit_106 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= (((n - 2 ) * W ) + (k - 1 ) ))) (PreH2 : ((((n - 2 ) * W ) + (k - 1 ) ) < ((n + 1 ) * W ))) (PreH3 : (0 <= (((n - 2 ) * W ) + k ))) (PreH4 : ((((n - 2 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH5 : ((Znth ((n * W ) + k ) dl 0) <= INT64_MAX)) (PreH6 : ((Znth ((n * W ) + k ) dl 0) >= INT64_MIN)) (PreH7 : (n >= 2)) (PreH8 : (0 <= ((n * W ) + k ))) (PreH9 : (((n * W ) + k ) < ((n + 1 ) * W ))) (PreH10 : (j > k)) (PreH11 : (W = (k + 1 ))) (PreH12 : (2 <= n)) (PreH13 : (n <= 200000)) (PreH14 : (2 <= k)) (PreH15 : (k <= (Zmin (n) (10)))) (PreH16 : (0 <= ((n + 1 ) * W ))) (PreH17 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH18 : (2 <= j)) (PreH19 : (j <= (k + 1 ))) (PreH20 : (P082ColumnsState n k j dl pl )) (PreH21 : (P082SemanticColumns n k j dl pl )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (Int64Array.full dp ((n + 1 ) * W ) dl )
  **  ((( &( "ans" ) )) # Int64  |-> (Znth ((n * W ) + k ) dl 0))
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
|--
  “ ((n - 2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n - 2 )) ”
.

Definition solver_safety_wit_107 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= (((n - 2 ) * W ) + (k - 1 ) ))) (PreH2 : ((((n - 2 ) * W ) + (k - 1 ) ) < ((n + 1 ) * W ))) (PreH3 : (0 <= (((n - 2 ) * W ) + k ))) (PreH4 : ((((n - 2 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH5 : ((Znth ((n * W ) + k ) dl 0) <= INT64_MAX)) (PreH6 : ((Znth ((n * W ) + k ) dl 0) >= INT64_MIN)) (PreH7 : (n >= 2)) (PreH8 : (0 <= ((n * W ) + k ))) (PreH9 : (((n * W ) + k ) < ((n + 1 ) * W ))) (PreH10 : (j > k)) (PreH11 : (W = (k + 1 ))) (PreH12 : (2 <= n)) (PreH13 : (n <= 200000)) (PreH14 : (2 <= k)) (PreH15 : (k <= (Zmin (n) (10)))) (PreH16 : (0 <= ((n + 1 ) * W ))) (PreH17 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH18 : (2 <= j)) (PreH19 : (j <= (k + 1 ))) (PreH20 : (P082ColumnsState n k j dl pl )) (PreH21 : (P082SemanticColumns n k j dl pl )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (Int64Array.full dp ((n + 1 ) * W ) dl )
  **  ((( &( "ans" ) )) # Int64  |-> (Znth ((n * W ) + k ) dl 0))
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_108 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= (((n - 2 ) * W ) + (k - 1 ) ))) (PreH2 : ((((n - 2 ) * W ) + (k - 1 ) ) < ((n + 1 ) * W ))) (PreH3 : (0 <= (((n - 2 ) * W ) + k ))) (PreH4 : ((((n - 2 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH5 : ((Znth ((n * W ) + k ) dl 0) <= INT64_MAX)) (PreH6 : ((Znth ((n * W ) + k ) dl 0) >= INT64_MIN)) (PreH7 : (n >= 2)) (PreH8 : (0 <= ((n * W ) + k ))) (PreH9 : (((n * W ) + k ) < ((n + 1 ) * W ))) (PreH10 : (j > k)) (PreH11 : (W = (k + 1 ))) (PreH12 : (2 <= n)) (PreH13 : (n <= 200000)) (PreH14 : (2 <= k)) (PreH15 : (k <= (Zmin (n) (10)))) (PreH16 : (0 <= ((n + 1 ) * W ))) (PreH17 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH18 : (2 <= j)) (PreH19 : (j <= (k + 1 ))) (PreH20 : (P082ColumnsState n k j dl pl )) (PreH21 : (P082SemanticColumns n k j dl pl )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (Int64Array.full dp ((n + 1 ) * W ) dl )
  **  ((( &( "ans" ) )) # Int64  |-> (Znth ((n * W ) + k ) dl 0))
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_109 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= (((n - 2 ) * W ) + (k - 1 ) ))) (PreH2 : ((((n - 2 ) * W ) + (k - 1 ) ) < ((n + 1 ) * W ))) (PreH3 : (0 <= (((n - 2 ) * W ) + k ))) (PreH4 : ((((n - 2 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH5 : ((Znth ((n * W ) + k ) dl 0) <= INT64_MAX)) (PreH6 : ((Znth ((n * W ) + k ) dl 0) >= INT64_MIN)) (PreH7 : (n >= 2)) (PreH8 : (0 <= ((n * W ) + k ))) (PreH9 : (((n * W ) + k ) < ((n + 1 ) * W ))) (PreH10 : (j > k)) (PreH11 : (W = (k + 1 ))) (PreH12 : (2 <= n)) (PreH13 : (n <= 200000)) (PreH14 : (2 <= k)) (PreH15 : (k <= (Zmin (n) (10)))) (PreH16 : (0 <= ((n + 1 ) * W ))) (PreH17 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH18 : (2 <= j)) (PreH19 : (j <= (k + 1 ))) (PreH20 : (P082ColumnsState n k j dl pl )) (PreH21 : (P082SemanticColumns n k j dl pl )),
  (Int64Array.full dp ((n + 1 ) * W ) dl )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "ans" ) )) # Int64  |-> (Znth ((n * W ) + k ) dl 0))
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_110 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= (((n - 2 ) * W ) + (k - 1 ) ))) (PreH2 : ((((n - 2 ) * W ) + (k - 1 ) ) < ((n + 1 ) * W ))) (PreH3 : (0 <= (((n - 2 ) * W ) + k ))) (PreH4 : ((((n - 2 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH5 : ((Znth ((n * W ) + k ) dl 0) <= INT64_MAX)) (PreH6 : ((Znth ((n * W ) + k ) dl 0) >= INT64_MIN)) (PreH7 : (n >= 2)) (PreH8 : (0 <= ((n * W ) + k ))) (PreH9 : (((n * W ) + k ) < ((n + 1 ) * W ))) (PreH10 : (j > k)) (PreH11 : (W = (k + 1 ))) (PreH12 : (2 <= n)) (PreH13 : (n <= 200000)) (PreH14 : (2 <= k)) (PreH15 : (k <= (Zmin (n) (10)))) (PreH16 : (0 <= ((n + 1 ) * W ))) (PreH17 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH18 : (2 <= j)) (PreH19 : (j <= (k + 1 ))) (PreH20 : (P082ColumnsState n k j dl pl )) (PreH21 : (P082SemanticColumns n k j dl pl )),
  (Int64Array.full dp ((n + 1 ) * W ) dl )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "ans" ) )) # Int64  |-> (Znth ((n * W ) + k ) dl 0))
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
|--
  “ (998244353 <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= 998244353) ”
.

Definition solver_entail_wit_1 :=
(
forall (n: Z) (k: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (2 <= k)) (PreH6 : (k <= (Zmin (n) (10)))),
  (Int64Array.full retval_2 (unsigned_last_nbits (((n + 1 ) * (k + 1 ) )) (32)) ((@repeat_Z Z) (0) ((unsigned_last_nbits (((n + 1 ) * (k + 1 ) )) (32)))) )
  **  (Int64Array.full retval (unsigned_last_nbits (((n + 1 ) * (k + 1 ) )) (32)) ((@repeat_Z Z) (0) ((unsigned_last_nbits (((n + 1 ) * (k + 1 ) )) (32)))) )
|--
  EX (dl: (@list Z))  (pl: (@list Z)) ,
  “ ((k + 1 ) = (k + 1 )) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= (Zmin (n) (10))) ”
  &&  “ (0 <= ((n + 1 ) * (k + 1 ) )) ”
  &&  “ (((n + 1 ) * (k + 1 ) ) <= UINT_MAX) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= (n + 1 )) ”
  &&  “ (P082InitState n k 1 dl pl ) ”
  &&  “ (P082SemanticInit n k 1 dl pl ) ”
  &&  (Int64Array.full retval ((n + 1 ) * (k + 1 ) ) dl )
  **  (Int64Array.full retval_2 ((n + 1 ) * (k + 1 ) ) pl )
) \/
(
forall (n: Z) (k: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (2 <= k)) (PreH6 : (k <= (Zmin (n) (10)))),
  (Int64Array.full retval_2 (unsigned_last_nbits (((n + 1 ) * (k + 1 ) )) (32)) ((@repeat_Z Z) (0) ((unsigned_last_nbits (((n + 1 ) * (k + 1 ) )) (32)))) )
  **  (Int64Array.full retval (unsigned_last_nbits (((n + 1 ) * (k + 1 ) )) (32)) ((@repeat_Z Z) (0) ((unsigned_last_nbits (((n + 1 ) * (k + 1 ) )) (32)))) )
|--
  EX (dl: (@list Z))  (pl: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= (Zmin (n) (10))) ”
  &&  “ (0 <= ((n + 1 ) * (k + 1 ) )) ”
  &&  “ (((n + 1 ) * (k + 1 ) ) <= UINT_MAX) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= (n + 1 )) ”
  &&  “ (P082InitState n k 1 dl pl ) ”
  &&  “ (P082SemanticInit n k 1 dl pl ) ”
  &&  (Int64Array.full retval ((n + 1 ) * (k + 1 ) ) dl )
  **  (Int64Array.full retval_2 ((n + 1 ) * (k + 1 ) ) pl )
).

Definition solver_entail_wit_2 :=
(
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (i <= n)) (PreH2 : (W = (k + 1 ))) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (2 <= k)) (PreH6 : (k <= (Zmin (n) (10)))) (PreH7 : (0 <= ((n + 1 ) * W ))) (PreH8 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH9 : (1 <= i)) (PreH10 : (i <= (n + 1 ))) (PreH11 : (P082InitState n k i dl pl )) (PreH12 : (P082SemanticInit n k i dl pl )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  (Int64Array.full dp ((n + 1 ) * W ) dl )
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
|--
  “ (0 <= ((i * W ) + 1 )) ”
  &&  “ (((i * W ) + 1 ) < ((n + 1 ) * W )) ”
  &&  “ (0 <= (((i - 1 ) * W ) + 1 )) ”
  &&  “ ((((i - 1 ) * W ) + 1 ) < ((n + 1 ) * W )) ”
  &&  “ (k <= INT_MAX) ”
  &&  “ (k >= INT_MIN) ”
  &&  “ (i <= n) ”
  &&  “ (W = (k + 1 )) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= (Zmin (n) (10))) ”
  &&  “ (0 <= ((n + 1 ) * W )) ”
  &&  “ (((n + 1 ) * W ) <= UINT_MAX) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= (n + 1 )) ”
  &&  “ (P082InitState n k i dl pl ) ”
  &&  “ (P082SemanticInit n k i dl pl ) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  (Int64Array.full dp ((n + 1 ) * W ) dl )
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
) \/
(
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (i: Z)  (PreH1 : (i <= INT_MAX)) (PreH2 : (W <= INT_MAX)) (PreH3 : (k <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (i >= INT_MIN)) (PreH6 : (W >= INT_MIN)) (PreH7 : (k >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (i <= n)) (PreH10 : (W = (k + 1 ))) (PreH11 : (2 <= n)) (PreH12 : (n <= 200000)) (PreH13 : (2 <= k)) (PreH14 : (k <= (Zmin (n) (10)))) (PreH15 : (0 <= ((n + 1 ) * W ))) (PreH16 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH17 : (1 <= i)) (PreH18 : (i <= (n + 1 ))) (PreH19 : (P082InitState n k i dl pl )) (PreH20 : (P082SemanticInit n k i dl pl )),
  TT && emp 
|--
  “ ((((i - 1 ) * (k + 1 ) ) + 1 ) < ((n + 1 ) * (k + 1 ) )) ”
  &&  “ (((i * (k + 1 ) ) + 1 ) < ((n + 1 ) * (k + 1 ) )) ”
  &&  emp
).

Definition solver_entail_wit_2_split_goal_1 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (i: Z)  (PreH1 : (i <= INT_MAX)) (PreH2 : (W <= INT_MAX)) (PreH3 : (k <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (i >= INT_MIN)) (PreH6 : (W >= INT_MIN)) (PreH7 : (k >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (i <= n)) (PreH10 : (W = (k + 1 ))) (PreH11 : (2 <= n)) (PreH12 : (n <= 200000)) (PreH13 : (2 <= k)) (PreH14 : (k <= (Zmin (n) (10)))) (PreH15 : (0 <= ((n + 1 ) * W ))) (PreH16 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH17 : (1 <= i)) (PreH18 : (i <= (n + 1 ))) (PreH19 : (P082InitState n k i dl pl )) (PreH20 : (P082SemanticInit n k i dl pl )),
  ((((i - 1 ) * (k + 1 ) ) + 1 ) < ((n + 1 ) * (k + 1 ) ))
.

Definition solver_entail_wit_2_split_goal_2 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (i: Z)  (PreH1 : (i <= INT_MAX)) (PreH2 : (W <= INT_MAX)) (PreH3 : (k <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (i >= INT_MIN)) (PreH6 : (W >= INT_MIN)) (PreH7 : (k >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (i <= n)) (PreH10 : (W = (k + 1 ))) (PreH11 : (2 <= n)) (PreH12 : (n <= 200000)) (PreH13 : (2 <= k)) (PreH14 : (k <= (Zmin (n) (10)))) (PreH15 : (0 <= ((n + 1 ) * W ))) (PreH16 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH17 : (1 <= i)) (PreH18 : (i <= (n + 1 ))) (PreH19 : (P082InitState n k i dl pl )) (PreH20 : (P082SemanticInit n k i dl pl )),
  (((i * (k + 1 ) ) + 1 ) < ((n + 1 ) * (k + 1 ) ))
.

Definition solver_entail_wit_3 :=
(
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= ((i * W ) + 1 ))) (PreH2 : (((i * W ) + 1 ) < ((n + 1 ) * W ))) (PreH3 : (0 <= (((i - 1 ) * W ) + 1 ))) (PreH4 : ((((i - 1 ) * W ) + 1 ) < ((n + 1 ) * W ))) (PreH5 : (k <= INT_MAX)) (PreH6 : (k >= INT_MIN)) (PreH7 : (i <= n)) (PreH8 : (W = (k + 1 ))) (PreH9 : (2 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (2 <= k)) (PreH12 : (k <= (Zmin (n) (10)))) (PreH13 : (0 <= ((n + 1 ) * W ))) (PreH14 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH15 : (1 <= i)) (PreH16 : (i <= (n + 1 ))) (PreH17 : (P082InitState n k i dl pl )) (PreH18 : (P082SemanticInit n k i dl pl )),
  (Int64Array.full pref ((n + 1 ) * W ) ((@replace_Znth Z) (((i * W ) + 1 )) ((((Znth (((i - 1 ) * W ) + 1 ) pl 0) + 1 ) % ( 998244353 ) )) (pl)) )
  **  (Int64Array.full dp ((n + 1 ) * W ) ((@replace_Znth Z) (((i * W ) + 1 )) (1) (dl)) )
|--
  EX (dl_2: (@list Z))  (pl_2: (@list Z)) ,
  “ (W = (k + 1 )) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= (Zmin (n) (10))) ”
  &&  “ (0 <= ((n + 1 ) * W )) ”
  &&  “ (((n + 1 ) * W ) <= UINT_MAX) ”
  &&  “ (1 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= (n + 1 )) ”
  &&  “ (P082InitState n k (i + 1 ) dl_2 pl_2 ) ”
  &&  “ (P082SemanticInit n k (i + 1 ) dl_2 pl_2 ) ”
  &&  (Int64Array.full dp ((n + 1 ) * W ) dl_2 )
  **  (Int64Array.full pref ((n + 1 ) * W ) pl_2 )
) \/
(
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (i: Z)  (PreH1 : (0 <= ((i * W ) + 1 ))) (PreH2 : (((i * W ) + 1 ) < ((n + 1 ) * W ))) (PreH3 : (0 <= (((i - 1 ) * W ) + 1 ))) (PreH4 : ((((i - 1 ) * W ) + 1 ) < ((n + 1 ) * W ))) (PreH5 : (k <= INT_MAX)) (PreH6 : (k >= INT_MIN)) (PreH7 : (i <= n)) (PreH8 : (W = (k + 1 ))) (PreH9 : (2 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (2 <= k)) (PreH12 : (k <= (Zmin (n) (10)))) (PreH13 : (0 <= ((n + 1 ) * W ))) (PreH14 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH15 : (1 <= i)) (PreH16 : (i <= (n + 1 ))) (PreH17 : (P082InitState n k i dl pl )) (PreH18 : (P082SemanticInit n k i dl pl )),
  TT && emp 
|--
  “ (P082SemanticInit n k (i + 1 ) ((@replace_Znth Z) (((i * (k + 1 ) ) + 1 )) (1) (dl)) ((@replace_Znth Z) (((i * (k + 1 ) ) + 1 )) ((((Znth (((i - 1 ) * (k + 1 ) ) + 1 ) pl 0) + 1 ) % ( 998244353 ) )) (pl)) ) ”
  &&  “ (P082InitState n k (i + 1 ) ((@replace_Znth Z) (((i * (k + 1 ) ) + 1 )) (1) (dl)) ((@replace_Znth Z) (((i * (k + 1 ) ) + 1 )) ((((Znth (((i - 1 ) * (k + 1 ) ) + 1 ) pl 0) + 1 ) % ( 998244353 ) )) (pl)) ) ”
  &&  emp
).

Definition solver_entail_wit_3_split_goal_1 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (i: Z)  (PreH1 : (0 <= ((i * W ) + 1 ))) (PreH2 : (((i * W ) + 1 ) < ((n + 1 ) * W ))) (PreH3 : (0 <= (((i - 1 ) * W ) + 1 ))) (PreH4 : ((((i - 1 ) * W ) + 1 ) < ((n + 1 ) * W ))) (PreH5 : (k <= INT_MAX)) (PreH6 : (k >= INT_MIN)) (PreH7 : (i <= n)) (PreH8 : (W = (k + 1 ))) (PreH9 : (2 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (2 <= k)) (PreH12 : (k <= (Zmin (n) (10)))) (PreH13 : (0 <= ((n + 1 ) * W ))) (PreH14 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH15 : (1 <= i)) (PreH16 : (i <= (n + 1 ))) (PreH17 : (P082InitState n k i dl pl )) (PreH18 : (P082SemanticInit n k i dl pl )),
  (P082SemanticInit n k (i + 1 ) ((@replace_Znth Z) (((i * (k + 1 ) ) + 1 )) (1) (dl)) ((@replace_Znth Z) (((i * (k + 1 ) ) + 1 )) ((((Znth (((i - 1 ) * (k + 1 ) ) + 1 ) pl 0) + 1 ) % ( 998244353 ) )) (pl)) )
.

Definition solver_entail_wit_3_split_goal_2 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (i: Z)  (PreH1 : (0 <= ((i * W ) + 1 ))) (PreH2 : (((i * W ) + 1 ) < ((n + 1 ) * W ))) (PreH3 : (0 <= (((i - 1 ) * W ) + 1 ))) (PreH4 : ((((i - 1 ) * W ) + 1 ) < ((n + 1 ) * W ))) (PreH5 : (k <= INT_MAX)) (PreH6 : (k >= INT_MIN)) (PreH7 : (i <= n)) (PreH8 : (W = (k + 1 ))) (PreH9 : (2 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (2 <= k)) (PreH12 : (k <= (Zmin (n) (10)))) (PreH13 : (0 <= ((n + 1 ) * W ))) (PreH14 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH15 : (1 <= i)) (PreH16 : (i <= (n + 1 ))) (PreH17 : (P082InitState n k i dl pl )) (PreH18 : (P082SemanticInit n k i dl pl )),
  (P082InitState n k (i + 1 ) ((@replace_Znth Z) (((i * (k + 1 ) ) + 1 )) (1) (dl)) ((@replace_Znth Z) (((i * (k + 1 ) ) + 1 )) ((((Znth (((i - 1 ) * (k + 1 ) ) + 1 ) pl 0) + 1 ) % ( 998244353 ) )) (pl)) )
.

Definition solver_entail_wit_4 :=
(
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (i > n)) (PreH2 : (W = (k + 1 ))) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (2 <= k)) (PreH6 : (k <= (Zmin (n) (10)))) (PreH7 : (0 <= ((n + 1 ) * W ))) (PreH8 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH9 : (1 <= i)) (PreH10 : (i <= (n + 1 ))) (PreH11 : (P082InitState n k i dl pl )) (PreH12 : (P082SemanticInit n k i dl pl )),
  (Int64Array.full dp ((n + 1 ) * W ) dl )
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
|--
  EX (dl_2: (@list Z))  (pl_2: (@list Z)) ,
  “ (W = (k + 1 )) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= (Zmin (n) (10))) ”
  &&  “ (0 <= ((n + 1 ) * W )) ”
  &&  “ (((n + 1 ) * W ) <= UINT_MAX) ”
  &&  “ (2 <= 2) ”
  &&  “ (2 <= (k + 1 )) ”
  &&  “ (P082ColumnsState n k 2 dl_2 pl_2 ) ”
  &&  “ (P082SemanticColumns n k 2 dl_2 pl_2 ) ”
  &&  (Int64Array.full dp ((n + 1 ) * W ) dl_2 )
  **  (Int64Array.full pref ((n + 1 ) * W ) pl_2 )
) \/
(
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (i: Z)  (PreH1 : (i > n)) (PreH2 : (W = (k + 1 ))) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (2 <= k)) (PreH6 : (k <= (Zmin (n) (10)))) (PreH7 : (0 <= ((n + 1 ) * W ))) (PreH8 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH9 : (1 <= i)) (PreH10 : (i <= (n + 1 ))) (PreH11 : (P082InitState n k i dl pl )) (PreH12 : (P082SemanticInit n k i dl pl )),
  TT && emp 
|--
  “ (P082SemanticColumns n k 2 dl pl ) ”
  &&  “ (P082ColumnsState n k 2 dl pl ) ”
  &&  emp
).

Definition solver_entail_wit_4_split_goal_1 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (i: Z)  (PreH1 : (i > n)) (PreH2 : (W = (k + 1 ))) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (2 <= k)) (PreH6 : (k <= (Zmin (n) (10)))) (PreH7 : (0 <= ((n + 1 ) * W ))) (PreH8 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH9 : (1 <= i)) (PreH10 : (i <= (n + 1 ))) (PreH11 : (P082InitState n k i dl pl )) (PreH12 : (P082SemanticInit n k i dl pl )),
  (P082SemanticColumns n k 2 dl pl )
.

Definition solver_entail_wit_4_split_goal_2 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (i: Z)  (PreH1 : (i > n)) (PreH2 : (W = (k + 1 ))) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (2 <= k)) (PreH6 : (k <= (Zmin (n) (10)))) (PreH7 : (0 <= ((n + 1 ) * W ))) (PreH8 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH9 : (1 <= i)) (PreH10 : (i <= (n + 1 ))) (PreH11 : (P082InitState n k i dl pl )) (PreH12 : (P082SemanticInit n k i dl pl )),
  (P082ColumnsState n k 2 dl pl )
.

Definition solver_entail_wit_5 :=
(
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (dp: Z) (pref: Z)  (PreH1 : (j <= k)) (PreH2 : (W = (k + 1 ))) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (2 <= k)) (PreH6 : (k <= (Zmin (n) (10)))) (PreH7 : (0 <= ((n + 1 ) * W ))) (PreH8 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH9 : (2 <= j)) (PreH10 : (j <= (k + 1 ))) (PreH11 : (P082ColumnsState n k j dl pl )) (PreH12 : (P082SemanticColumns n k j dl pl )),
  (Int64Array.full dp ((n + 1 ) * W ) dl )
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
|--
  EX (dl_2: (@list Z))  (pl_2: (@list Z)) ,
  “ (W = (k + 1 )) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= (Zmin (n) (10))) ”
  &&  “ (0 <= ((n + 1 ) * W )) ”
  &&  “ (((n + 1 ) * W ) <= UINT_MAX) ”
  &&  “ (2 <= j) ”
  &&  “ (j <= k) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= (n + 1 )) ”
  &&  “ (P082ColumnProgress n k j 1 dl_2 pl_2 ) ”
  &&  “ (P082SemanticProgress n k j 1 dl_2 pl_2 ) ”
  &&  (Int64Array.full dp ((n + 1 ) * W ) dl_2 )
  **  (Int64Array.full pref ((n + 1 ) * W ) pl_2 )
) \/
(
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z)  (PreH1 : (j <= k)) (PreH2 : (W = (k + 1 ))) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (2 <= k)) (PreH6 : (k <= (Zmin (n) (10)))) (PreH7 : (0 <= ((n + 1 ) * W ))) (PreH8 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH9 : (2 <= j)) (PreH10 : (j <= (k + 1 ))) (PreH11 : (P082ColumnsState n k j dl pl )) (PreH12 : (P082SemanticColumns n k j dl pl )),
  TT && emp 
|--
  “ (P082SemanticProgress n k j 1 dl pl ) ”
  &&  “ (P082ColumnProgress n k j 1 dl pl ) ”
  &&  emp
).

Definition solver_entail_wit_5_split_goal_1 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z)  (PreH1 : (j <= k)) (PreH2 : (W = (k + 1 ))) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (2 <= k)) (PreH6 : (k <= (Zmin (n) (10)))) (PreH7 : (0 <= ((n + 1 ) * W ))) (PreH8 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH9 : (2 <= j)) (PreH10 : (j <= (k + 1 ))) (PreH11 : (P082ColumnsState n k j dl pl )) (PreH12 : (P082SemanticColumns n k j dl pl )),
  (P082SemanticProgress n k j 1 dl pl )
.

Definition solver_entail_wit_5_split_goal_2 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z)  (PreH1 : (j <= k)) (PreH2 : (W = (k + 1 ))) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (2 <= k)) (PreH6 : (k <= (Zmin (n) (10)))) (PreH7 : (0 <= ((n + 1 ) * W ))) (PreH8 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH9 : (2 <= j)) (PreH10 : (j <= (k + 1 ))) (PreH11 : (P082ColumnsState n k j dl pl )) (PreH12 : (P082SemanticColumns n k j dl pl )),
  (P082ColumnProgress n k j 1 dl pl )
.

Definition solver_entail_wit_6 :=
(
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (i <= n)) (PreH2 : (W = (k + 1 ))) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (2 <= k)) (PreH6 : (k <= (Zmin (n) (10)))) (PreH7 : (0 <= ((n + 1 ) * W ))) (PreH8 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH9 : (2 <= j)) (PreH10 : (j <= k)) (PreH11 : (1 <= i)) (PreH12 : (i <= (n + 1 ))) (PreH13 : (P082ColumnProgress n k j i dl pl )) (PreH14 : (P082SemanticProgress n k j i dl pl )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  (Int64Array.full dp ((n + 1 ) * W ) dl )
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
|--
  “ (0 <= (((i - 1 ) * W ) + (j - 1 ) )) ”
  &&  “ ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W )) ”
  &&  “ (k <= INT_MAX) ”
  &&  “ (k >= INT_MIN) ”
  &&  “ (i <= n) ”
  &&  “ (W = (k + 1 )) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= (Zmin (n) (10))) ”
  &&  “ (0 <= ((n + 1 ) * W )) ”
  &&  “ (((n + 1 ) * W ) <= UINT_MAX) ”
  &&  “ (2 <= j) ”
  &&  “ (j <= k) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= (n + 1 )) ”
  &&  “ (P082ColumnProgress n k j i dl pl ) ”
  &&  “ (P082SemanticProgress n k j i dl pl ) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  (Int64Array.full dp ((n + 1 ) * W ) dl )
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
) \/
(
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z)  (PreH1 : (i <= INT_MAX)) (PreH2 : (j <= INT_MAX)) (PreH3 : (W <= INT_MAX)) (PreH4 : (k <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (i >= INT_MIN)) (PreH7 : (j >= INT_MIN)) (PreH8 : (W >= INT_MIN)) (PreH9 : (k >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (i <= n)) (PreH12 : (W = (k + 1 ))) (PreH13 : (2 <= n)) (PreH14 : (n <= 200000)) (PreH15 : (2 <= k)) (PreH16 : (k <= (Zmin (n) (10)))) (PreH17 : (0 <= ((n + 1 ) * W ))) (PreH18 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH19 : (2 <= j)) (PreH20 : (j <= k)) (PreH21 : (1 <= i)) (PreH22 : (i <= (n + 1 ))) (PreH23 : (P082ColumnProgress n k j i dl pl )) (PreH24 : (P082SemanticProgress n k j i dl pl )),
  TT && emp 
|--
  “ ((((i - 1 ) * (k + 1 ) ) + (j - 1 ) ) < ((n + 1 ) * (k + 1 ) )) ”
  &&  emp
).

Definition solver_entail_wit_6_split_goal_1 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z)  (PreH1 : (i <= INT_MAX)) (PreH2 : (j <= INT_MAX)) (PreH3 : (W <= INT_MAX)) (PreH4 : (k <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (i >= INT_MIN)) (PreH7 : (j >= INT_MIN)) (PreH8 : (W >= INT_MIN)) (PreH9 : (k >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (i <= n)) (PreH12 : (W = (k + 1 ))) (PreH13 : (2 <= n)) (PreH14 : (n <= 200000)) (PreH15 : (2 <= k)) (PreH16 : (k <= (Zmin (n) (10)))) (PreH17 : (0 <= ((n + 1 ) * W ))) (PreH18 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH19 : (2 <= j)) (PreH20 : (j <= k)) (PreH21 : (1 <= i)) (PreH22 : (i <= (n + 1 ))) (PreH23 : (P082ColumnProgress n k j i dl pl )) (PreH24 : (P082SemanticProgress n k j i dl pl )),
  ((((i - 1 ) * (k + 1 ) ) + (j - 1 ) ) < ((n + 1 ) * (k + 1 ) ))
.

Definition solver_entail_wit_7 :=
(
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (i >= 3)) (PreH2 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH3 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH4 : (k <= INT_MAX)) (PreH5 : (k >= INT_MIN)) (PreH6 : (i <= n)) (PreH7 : (W = (k + 1 ))) (PreH8 : (2 <= n)) (PreH9 : (n <= 200000)) (PreH10 : (2 <= k)) (PreH11 : (k <= (Zmin (n) (10)))) (PreH12 : (0 <= ((n + 1 ) * W ))) (PreH13 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH14 : (2 <= j)) (PreH15 : (j <= k)) (PreH16 : (1 <= i)) (PreH17 : (i <= (n + 1 ))) (PreH18 : (P082ColumnProgress n k j i dl pl )) (PreH19 : (P082SemanticProgress n k j i dl pl )),
  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  ((( &( "val" ) )) # Int64  |-> (Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  (Int64Array.full dp ((n + 1 ) * W ) dl )
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ (0 <= (((i - 2 ) * W ) + (j - 1 ) )) ”
  &&  “ ((((i - 2 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W )) ”
  &&  “ ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX) ”
  &&  “ ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN) ”
  &&  “ (i >= 3) ”
  &&  “ (0 <= (((i - 1 ) * W ) + (j - 1 ) )) ”
  &&  “ ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W )) ”
  &&  “ (k <= INT_MAX) ”
  &&  “ (k >= INT_MIN) ”
  &&  “ (i <= n) ”
  &&  “ (W = (k + 1 )) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= (Zmin (n) (10))) ”
  &&  “ (0 <= ((n + 1 ) * W )) ”
  &&  “ (((n + 1 ) * W ) <= UINT_MAX) ”
  &&  “ (2 <= j) ”
  &&  “ (j <= k) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= (n + 1 )) ”
  &&  “ (P082ColumnProgress n k j i dl pl ) ”
  &&  “ (P082SemanticProgress n k j i dl pl ) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  ((( &( "val" ) )) # Int64  |-> (Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0))
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  (Int64Array.full dp ((n + 1 ) * W ) dl )
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
) \/
(
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z)  (PreH1 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH2 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH3 : (n <= INT_MAX)) (PreH4 : (j <= INT_MAX)) (PreH5 : (W <= INT_MAX)) (PreH6 : (i <= INT_MAX)) (PreH7 : (n >= INT_MIN)) (PreH8 : (j >= INT_MIN)) (PreH9 : (W >= INT_MIN)) (PreH10 : (i >= INT_MIN)) (PreH11 : (i >= 3)) (PreH12 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH13 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH14 : (k <= INT_MAX)) (PreH15 : (k >= INT_MIN)) (PreH16 : (i <= n)) (PreH17 : (W = (k + 1 ))) (PreH18 : (2 <= n)) (PreH19 : (n <= 200000)) (PreH20 : (2 <= k)) (PreH21 : (k <= (Zmin (n) (10)))) (PreH22 : (0 <= ((n + 1 ) * W ))) (PreH23 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH24 : (2 <= j)) (PreH25 : (j <= k)) (PreH26 : (1 <= i)) (PreH27 : (i <= (n + 1 ))) (PreH28 : (P082ColumnProgress n k j i dl pl )) (PreH29 : (P082SemanticProgress n k j i dl pl )),
  TT && emp 
|--
  “ ((((i - 2 ) * (k + 1 ) ) + (j - 1 ) ) < ((n + 1 ) * (k + 1 ) )) ”
  &&  emp
).

Definition solver_entail_wit_7_split_goal_1 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z)  (PreH1 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH2 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH3 : (n <= INT_MAX)) (PreH4 : (j <= INT_MAX)) (PreH5 : (W <= INT_MAX)) (PreH6 : (i <= INT_MAX)) (PreH7 : (n >= INT_MIN)) (PreH8 : (j >= INT_MIN)) (PreH9 : (W >= INT_MIN)) (PreH10 : (i >= INT_MIN)) (PreH11 : (i >= 3)) (PreH12 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH13 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH14 : (k <= INT_MAX)) (PreH15 : (k >= INT_MIN)) (PreH16 : (i <= n)) (PreH17 : (W = (k + 1 ))) (PreH18 : (2 <= n)) (PreH19 : (n <= 200000)) (PreH20 : (2 <= k)) (PreH21 : (k <= (Zmin (n) (10)))) (PreH22 : (0 <= ((n + 1 ) * W ))) (PreH23 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH24 : (2 <= j)) (PreH25 : (j <= k)) (PreH26 : (1 <= i)) (PreH27 : (i <= (n + 1 ))) (PreH28 : (P082ColumnProgress n k j i dl pl )) (PreH29 : (P082SemanticProgress n k j i dl pl )),
  ((((i - 2 ) * (k + 1 ) ) + (j - 1 ) ) < ((n + 1 ) * (k + 1 ) ))
.

Definition solver_entail_wit_8_1 :=
(
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (j = k)) (PreH2 : (0 <= (((i - 2 ) * W ) + (j - 1 ) ))) (PreH3 : ((((i - 2 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH4 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH5 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH6 : (i >= 3)) (PreH7 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH8 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH9 : (k <= INT_MAX)) (PreH10 : (k >= INT_MIN)) (PreH11 : (i <= n)) (PreH12 : (W = (k + 1 ))) (PreH13 : (2 <= n)) (PreH14 : (n <= 200000)) (PreH15 : (2 <= k)) (PreH16 : (k <= (Zmin (n) (10)))) (PreH17 : (0 <= ((n + 1 ) * W ))) (PreH18 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH19 : (2 <= j)) (PreH20 : (j <= k)) (PreH21 : (1 <= i)) (PreH22 : (i <= (n + 1 ))) (PreH23 : (P082ColumnProgress n k j i dl pl )) (PreH24 : (P082SemanticProgress n k j i dl pl )),
  (Int64Array.full dp ((n + 1 ) * W ) dl )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  ((( &( "val" ) )) # Int64  |-> ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ))
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ (0 <= (((i - 1 ) * W ) + k )) ”
  &&  “ ((((i - 1 ) * W ) + k ) < ((n + 1 ) * W )) ”
  &&  “ (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) <= INT64_MAX) ”
  &&  “ (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) >= INT64_MIN) ”
  &&  “ (j <= INT_MAX) ”
  &&  “ (j >= INT_MIN) ”
  &&  “ (j = k) ”
  &&  “ (0 <= (((i - 2 ) * W ) + (j - 1 ) )) ”
  &&  “ ((((i - 2 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W )) ”
  &&  “ ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX) ”
  &&  “ ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN) ”
  &&  “ (i >= 3) ”
  &&  “ (0 <= (((i - 1 ) * W ) + (j - 1 ) )) ”
  &&  “ ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W )) ”
  &&  “ (k <= INT_MAX) ”
  &&  “ (k >= INT_MIN) ”
  &&  “ (i <= n) ”
  &&  “ (W = (k + 1 )) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= (Zmin (n) (10))) ”
  &&  “ (0 <= ((n + 1 ) * W )) ”
  &&  “ (((n + 1 ) * W ) <= UINT_MAX) ”
  &&  “ (2 <= j) ”
  &&  “ (j <= k) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= (n + 1 )) ”
  &&  “ (P082ColumnProgress n k j i dl pl ) ”
  &&  “ (P082SemanticProgress n k j i dl pl ) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (Int64Array.full dp ((n + 1 ) * W ) dl )
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  ((( &( "val" ) )) # Int64  |-> ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ))
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
) \/
(
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z)  (PreH1 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) <= INT64_MAX)) (PreH2 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) >= INT64_MIN)) (PreH3 : (n <= INT_MAX)) (PreH4 : (j <= INT_MAX)) (PreH5 : (W <= INT_MAX)) (PreH6 : (i <= INT_MAX)) (PreH7 : (n >= INT_MIN)) (PreH8 : (j >= INT_MIN)) (PreH9 : (W >= INT_MIN)) (PreH10 : (i >= INT_MIN)) (PreH11 : (j = k)) (PreH12 : (0 <= (((i - 2 ) * W ) + (j - 1 ) ))) (PreH13 : ((((i - 2 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH14 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH15 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH16 : (i >= 3)) (PreH17 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH18 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH19 : (k <= INT_MAX)) (PreH20 : (k >= INT_MIN)) (PreH21 : (i <= n)) (PreH22 : (W = (k + 1 ))) (PreH23 : (2 <= n)) (PreH24 : (n <= 200000)) (PreH25 : (2 <= k)) (PreH26 : (k <= (Zmin (n) (10)))) (PreH27 : (0 <= ((n + 1 ) * W ))) (PreH28 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH29 : (2 <= j)) (PreH30 : (j <= k)) (PreH31 : (1 <= i)) (PreH32 : (i <= (n + 1 ))) (PreH33 : (P082ColumnProgress n k j i dl pl )) (PreH34 : (P082SemanticProgress n k j i dl pl )),
  TT && emp 
|--
  “ ((((i - 1 ) * (k + 1 ) ) + k ) < ((n + 1 ) * (k + 1 ) )) ”
  &&  emp
).

Definition solver_entail_wit_8_1_split_goal_1 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z)  (PreH1 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) <= INT64_MAX)) (PreH2 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) >= INT64_MIN)) (PreH3 : (n <= INT_MAX)) (PreH4 : (j <= INT_MAX)) (PreH5 : (W <= INT_MAX)) (PreH6 : (i <= INT_MAX)) (PreH7 : (n >= INT_MIN)) (PreH8 : (j >= INT_MIN)) (PreH9 : (W >= INT_MIN)) (PreH10 : (i >= INT_MIN)) (PreH11 : (j = k)) (PreH12 : (0 <= (((i - 2 ) * W ) + (j - 1 ) ))) (PreH13 : ((((i - 2 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH14 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH15 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH16 : (i >= 3)) (PreH17 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH18 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH19 : (k <= INT_MAX)) (PreH20 : (k >= INT_MIN)) (PreH21 : (i <= n)) (PreH22 : (W = (k + 1 ))) (PreH23 : (2 <= n)) (PreH24 : (n <= 200000)) (PreH25 : (2 <= k)) (PreH26 : (k <= (Zmin (n) (10)))) (PreH27 : (0 <= ((n + 1 ) * W ))) (PreH28 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH29 : (2 <= j)) (PreH30 : (j <= k)) (PreH31 : (1 <= i)) (PreH32 : (i <= (n + 1 ))) (PreH33 : (P082ColumnProgress n k j i dl pl )) (PreH34 : (P082SemanticProgress n k j i dl pl )),
  ((((i - 1 ) * (k + 1 ) ) + k ) < ((n + 1 ) * (k + 1 ) ))
.

Definition solver_entail_wit_8_2 :=
(
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (j = k)) (PreH2 : (i < 3)) (PreH3 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH4 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH5 : (k <= INT_MAX)) (PreH6 : (k >= INT_MIN)) (PreH7 : (i <= n)) (PreH8 : (W = (k + 1 ))) (PreH9 : (2 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (2 <= k)) (PreH12 : (k <= (Zmin (n) (10)))) (PreH13 : (0 <= ((n + 1 ) * W ))) (PreH14 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH15 : (2 <= j)) (PreH16 : (j <= k)) (PreH17 : (1 <= i)) (PreH18 : (i <= (n + 1 ))) (PreH19 : (P082ColumnProgress n k j i dl pl )) (PreH20 : (P082SemanticProgress n k j i dl pl )),
  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  ((( &( "val" ) )) # Int64  |-> (Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  (Int64Array.full dp ((n + 1 ) * W ) dl )
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ (0 <= (((i - 1 ) * W ) + k )) ”
  &&  “ ((((i - 1 ) * W ) + k ) < ((n + 1 ) * W )) ”
  &&  “ ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX) ”
  &&  “ ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN) ”
  &&  “ (j <= INT_MAX) ”
  &&  “ (j >= INT_MIN) ”
  &&  “ (j = k) ”
  &&  “ (i < 3) ”
  &&  “ (0 <= (((i - 1 ) * W ) + (j - 1 ) )) ”
  &&  “ ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W )) ”
  &&  “ (k <= INT_MAX) ”
  &&  “ (k >= INT_MIN) ”
  &&  “ (i <= n) ”
  &&  “ (W = (k + 1 )) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= (Zmin (n) (10))) ”
  &&  “ (0 <= ((n + 1 ) * W )) ”
  &&  “ (((n + 1 ) * W ) <= UINT_MAX) ”
  &&  “ (2 <= j) ”
  &&  “ (j <= k) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= (n + 1 )) ”
  &&  “ (P082ColumnProgress n k j i dl pl ) ”
  &&  “ (P082SemanticProgress n k j i dl pl ) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  ((( &( "val" ) )) # Int64  |-> (Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0))
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  (Int64Array.full dp ((n + 1 ) * W ) dl )
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
) \/
(
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z)  (PreH1 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH2 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH3 : (n <= INT_MAX)) (PreH4 : (j <= INT_MAX)) (PreH5 : (W <= INT_MAX)) (PreH6 : (i <= INT_MAX)) (PreH7 : (n >= INT_MIN)) (PreH8 : (j >= INT_MIN)) (PreH9 : (W >= INT_MIN)) (PreH10 : (i >= INT_MIN)) (PreH11 : (j = k)) (PreH12 : (i < 3)) (PreH13 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH14 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH15 : (k <= INT_MAX)) (PreH16 : (k >= INT_MIN)) (PreH17 : (i <= n)) (PreH18 : (W = (k + 1 ))) (PreH19 : (2 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (2 <= k)) (PreH22 : (k <= (Zmin (n) (10)))) (PreH23 : (0 <= ((n + 1 ) * W ))) (PreH24 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH25 : (2 <= j)) (PreH26 : (j <= k)) (PreH27 : (1 <= i)) (PreH28 : (i <= (n + 1 ))) (PreH29 : (P082ColumnProgress n k j i dl pl )) (PreH30 : (P082SemanticProgress n k j i dl pl )),
  TT && emp 
|--
  “ ((((i - 1 ) * (k + 1 ) ) + k ) < ((n + 1 ) * (k + 1 ) )) ”
  &&  emp
).

Definition solver_entail_wit_8_2_split_goal_1 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z)  (PreH1 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH2 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH3 : (n <= INT_MAX)) (PreH4 : (j <= INT_MAX)) (PreH5 : (W <= INT_MAX)) (PreH6 : (i <= INT_MAX)) (PreH7 : (n >= INT_MIN)) (PreH8 : (j >= INT_MIN)) (PreH9 : (W >= INT_MIN)) (PreH10 : (i >= INT_MIN)) (PreH11 : (j = k)) (PreH12 : (i < 3)) (PreH13 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH14 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH15 : (k <= INT_MAX)) (PreH16 : (k >= INT_MIN)) (PreH17 : (i <= n)) (PreH18 : (W = (k + 1 ))) (PreH19 : (2 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (2 <= k)) (PreH22 : (k <= (Zmin (n) (10)))) (PreH23 : (0 <= ((n + 1 ) * W ))) (PreH24 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH25 : (2 <= j)) (PreH26 : (j <= k)) (PreH27 : (1 <= i)) (PreH28 : (i <= (n + 1 ))) (PreH29 : (P082ColumnProgress n k j i dl pl )) (PreH30 : (P082SemanticProgress n k j i dl pl )),
  ((((i - 1 ) * (k + 1 ) ) + k ) < ((n + 1 ) * (k + 1 ) ))
.

Definition solver_entail_wit_9 :=
(
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (i >= 3)) (PreH2 : (0 <= (((i - 1 ) * W ) + k ))) (PreH3 : ((((i - 1 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH4 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) <= INT64_MAX)) (PreH5 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) >= INT64_MIN)) (PreH6 : (j <= INT_MAX)) (PreH7 : (j >= INT_MIN)) (PreH8 : (j = k)) (PreH9 : (0 <= (((i - 2 ) * W ) + (j - 1 ) ))) (PreH10 : ((((i - 2 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH11 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH12 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH13 : (i >= 3)) (PreH14 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH15 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH16 : (k <= INT_MAX)) (PreH17 : (k >= INT_MIN)) (PreH18 : (i <= n)) (PreH19 : (W = (k + 1 ))) (PreH20 : (2 <= n)) (PreH21 : (n <= 200000)) (PreH22 : (2 <= k)) (PreH23 : (k <= (Zmin (n) (10)))) (PreH24 : (0 <= ((n + 1 ) * W ))) (PreH25 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH26 : (2 <= j)) (PreH27 : (j <= k)) (PreH28 : (1 <= i)) (PreH29 : (i <= (n + 1 ))) (PreH30 : (P082ColumnProgress n k j i dl pl )) (PreH31 : (P082SemanticProgress n k j i dl pl )),
  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (Int64Array.full dp ((n + 1 ) * W ) dl )
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "val" ) )) # Int64  |-> (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ))
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ (0 <= (((i - 2 ) * W ) + k )) ”
  &&  “ ((((i - 2 ) * W ) + k ) < ((n + 1 ) * W )) ”
  &&  “ ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) <= INT64_MAX) ”
  &&  “ ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) >= INT64_MIN) ”
  &&  “ (i >= 3) ”
  &&  “ (0 <= (((i - 1 ) * W ) + k )) ”
  &&  “ ((((i - 1 ) * W ) + k ) < ((n + 1 ) * W )) ”
  &&  “ (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) <= INT64_MAX) ”
  &&  “ (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) >= INT64_MIN) ”
  &&  “ (j <= INT_MAX) ”
  &&  “ (j >= INT_MIN) ”
  &&  “ (j = k) ”
  &&  “ (0 <= (((i - 2 ) * W ) + (j - 1 ) )) ”
  &&  “ ((((i - 2 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W )) ”
  &&  “ ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX) ”
  &&  “ ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN) ”
  &&  “ (i >= 3) ”
  &&  “ (0 <= (((i - 1 ) * W ) + (j - 1 ) )) ”
  &&  “ ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W )) ”
  &&  “ (k <= INT_MAX) ”
  &&  “ (k >= INT_MIN) ”
  &&  “ (i <= n) ”
  &&  “ (W = (k + 1 )) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= (Zmin (n) (10))) ”
  &&  “ (0 <= ((n + 1 ) * W )) ”
  &&  “ (((n + 1 ) * W ) <= UINT_MAX) ”
  &&  “ (2 <= j) ”
  &&  “ (j <= k) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= (n + 1 )) ”
  &&  “ (P082ColumnProgress n k j i dl pl ) ”
  &&  “ (P082SemanticProgress n k j i dl pl ) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  (Int64Array.full dp ((n + 1 ) * W ) dl )
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "val" ) )) # Int64  |-> (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ))
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
) \/
(
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z)  (PreH1 : ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) <= INT64_MAX)) (PreH2 : ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) >= INT64_MIN)) (PreH3 : (n <= INT_MAX)) (PreH4 : (W <= INT_MAX)) (PreH5 : (i <= INT_MAX)) (PreH6 : (n >= INT_MIN)) (PreH7 : (W >= INT_MIN)) (PreH8 : (i >= INT_MIN)) (PreH9 : (i >= 3)) (PreH10 : (0 <= (((i - 1 ) * W ) + k ))) (PreH11 : ((((i - 1 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH12 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) <= INT64_MAX)) (PreH13 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) >= INT64_MIN)) (PreH14 : (j <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (j = k)) (PreH17 : (0 <= (((i - 2 ) * W ) + (j - 1 ) ))) (PreH18 : ((((i - 2 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH19 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH20 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH21 : (i >= 3)) (PreH22 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH23 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH24 : (k <= INT_MAX)) (PreH25 : (k >= INT_MIN)) (PreH26 : (i <= n)) (PreH27 : (W = (k + 1 ))) (PreH28 : (2 <= n)) (PreH29 : (n <= 200000)) (PreH30 : (2 <= k)) (PreH31 : (k <= (Zmin (n) (10)))) (PreH32 : (0 <= ((n + 1 ) * W ))) (PreH33 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH34 : (2 <= j)) (PreH35 : (j <= k)) (PreH36 : (1 <= i)) (PreH37 : (i <= (n + 1 ))) (PreH38 : (P082ColumnProgress n k j i dl pl )) (PreH39 : (P082SemanticProgress n k j i dl pl )),
  TT && emp 
|--
  “ ((((i - 2 ) * (k + 1 ) ) + k ) < ((n + 1 ) * (k + 1 ) )) ”
  &&  emp
).

Definition solver_entail_wit_9_split_goal_1 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z)  (PreH1 : ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) <= INT64_MAX)) (PreH2 : ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) >= INT64_MIN)) (PreH3 : (n <= INT_MAX)) (PreH4 : (W <= INT_MAX)) (PreH5 : (i <= INT_MAX)) (PreH6 : (n >= INT_MIN)) (PreH7 : (W >= INT_MIN)) (PreH8 : (i >= INT_MIN)) (PreH9 : (i >= 3)) (PreH10 : (0 <= (((i - 1 ) * W ) + k ))) (PreH11 : ((((i - 1 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH12 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) <= INT64_MAX)) (PreH13 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) >= INT64_MIN)) (PreH14 : (j <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (j = k)) (PreH17 : (0 <= (((i - 2 ) * W ) + (j - 1 ) ))) (PreH18 : ((((i - 2 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH19 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH20 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH21 : (i >= 3)) (PreH22 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH23 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH24 : (k <= INT_MAX)) (PreH25 : (k >= INT_MIN)) (PreH26 : (i <= n)) (PreH27 : (W = (k + 1 ))) (PreH28 : (2 <= n)) (PreH29 : (n <= 200000)) (PreH30 : (2 <= k)) (PreH31 : (k <= (Zmin (n) (10)))) (PreH32 : (0 <= ((n + 1 ) * W ))) (PreH33 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH34 : (2 <= j)) (PreH35 : (j <= k)) (PreH36 : (1 <= i)) (PreH37 : (i <= (n + 1 ))) (PreH38 : (P082ColumnProgress n k j i dl pl )) (PreH39 : (P082SemanticProgress n k j i dl pl )),
  ((((i - 2 ) * (k + 1 ) ) + k ) < ((n + 1 ) * (k + 1 ) ))
.

Definition solver_entail_wit_10_1 :=
(
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= (((i - 2 ) * W ) + k ))) (PreH2 : ((((i - 2 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH3 : ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) <= INT64_MAX)) (PreH4 : ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) >= INT64_MIN)) (PreH5 : (i >= 3)) (PreH6 : (0 <= (((i - 1 ) * W ) + k ))) (PreH7 : ((((i - 1 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH8 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) <= INT64_MAX)) (PreH9 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) >= INT64_MIN)) (PreH10 : (j <= INT_MAX)) (PreH11 : (j >= INT_MIN)) (PreH12 : (j = k)) (PreH13 : (0 <= (((i - 2 ) * W ) + (j - 1 ) ))) (PreH14 : ((((i - 2 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH15 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH16 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH17 : (i >= 3)) (PreH18 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH19 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH20 : (k <= INT_MAX)) (PreH21 : (k >= INT_MIN)) (PreH22 : (i <= n)) (PreH23 : (W = (k + 1 ))) (PreH24 : (2 <= n)) (PreH25 : (n <= 200000)) (PreH26 : (2 <= k)) (PreH27 : (k <= (Zmin (n) (10)))) (PreH28 : (0 <= ((n + 1 ) * W ))) (PreH29 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH30 : (2 <= j)) (PreH31 : (j <= k)) (PreH32 : (1 <= i)) (PreH33 : (i <= (n + 1 ))) (PreH34 : (P082ColumnProgress n k j i dl pl )) (PreH35 : (P082SemanticProgress n k j i dl pl )),
  (Int64Array.full dp ((n + 1 ) * W ) dl )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "val" ) )) # Int64  |-> ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ))
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ (0 <= ((i * W ) + j )) ”
  &&  “ (((i * W ) + j ) < ((n + 1 ) * W )) ”
  &&  “ (((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ) <= INT64_MAX) ”
  &&  “ (((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ) >= INT64_MIN) ”
  &&  “ (0 <= (((i - 2 ) * W ) + k )) ”
  &&  “ ((((i - 2 ) * W ) + k ) < ((n + 1 ) * W )) ”
  &&  “ ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) <= INT64_MAX) ”
  &&  “ ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) >= INT64_MIN) ”
  &&  “ (i >= 3) ”
  &&  “ (0 <= (((i - 1 ) * W ) + k )) ”
  &&  “ ((((i - 1 ) * W ) + k ) < ((n + 1 ) * W )) ”
  &&  “ (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) <= INT64_MAX) ”
  &&  “ (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) >= INT64_MIN) ”
  &&  “ (j <= INT_MAX) ”
  &&  “ (j >= INT_MIN) ”
  &&  “ (j = k) ”
  &&  “ (0 <= (((i - 2 ) * W ) + (j - 1 ) )) ”
  &&  “ ((((i - 2 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W )) ”
  &&  “ ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX) ”
  &&  “ ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN) ”
  &&  “ (i >= 3) ”
  &&  “ (0 <= (((i - 1 ) * W ) + (j - 1 ) )) ”
  &&  “ ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W )) ”
  &&  “ (k <= INT_MAX) ”
  &&  “ (k >= INT_MIN) ”
  &&  “ (i <= n) ”
  &&  “ (W = (k + 1 )) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= (Zmin (n) (10))) ”
  &&  “ (0 <= ((n + 1 ) * W )) ”
  &&  “ (((n + 1 ) * W ) <= UINT_MAX) ”
  &&  “ (2 <= j) ”
  &&  “ (j <= k) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= (n + 1 )) ”
  &&  “ (P082ColumnProgress n k j i dl pl ) ”
  &&  “ (P082SemanticProgress n k j i dl pl ) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (Int64Array.full dp ((n + 1 ) * W ) dl )
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  ((( &( "val" ) )) # Int64  |-> ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ))
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
) \/
(
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z)  (PreH1 : (((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ) <= INT64_MAX)) (PreH2 : (((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ) >= INT64_MIN)) (PreH3 : (n <= INT_MAX)) (PreH4 : (W <= INT_MAX)) (PreH5 : (i <= INT_MAX)) (PreH6 : (n >= INT_MIN)) (PreH7 : (W >= INT_MIN)) (PreH8 : (i >= INT_MIN)) (PreH9 : (0 <= (((i - 2 ) * W ) + k ))) (PreH10 : ((((i - 2 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH11 : ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) <= INT64_MAX)) (PreH12 : ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) >= INT64_MIN)) (PreH13 : (i >= 3)) (PreH14 : (0 <= (((i - 1 ) * W ) + k ))) (PreH15 : ((((i - 1 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH16 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) <= INT64_MAX)) (PreH17 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) >= INT64_MIN)) (PreH18 : (j <= INT_MAX)) (PreH19 : (j >= INT_MIN)) (PreH20 : (j = k)) (PreH21 : (0 <= (((i - 2 ) * W ) + (j - 1 ) ))) (PreH22 : ((((i - 2 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH23 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH24 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH25 : (i >= 3)) (PreH26 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH27 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH28 : (k <= INT_MAX)) (PreH29 : (k >= INT_MIN)) (PreH30 : (i <= n)) (PreH31 : (W = (k + 1 ))) (PreH32 : (2 <= n)) (PreH33 : (n <= 200000)) (PreH34 : (2 <= k)) (PreH35 : (k <= (Zmin (n) (10)))) (PreH36 : (0 <= ((n + 1 ) * W ))) (PreH37 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH38 : (2 <= j)) (PreH39 : (j <= k)) (PreH40 : (1 <= i)) (PreH41 : (i <= (n + 1 ))) (PreH42 : (P082ColumnProgress n k j i dl pl )) (PreH43 : (P082SemanticProgress n k j i dl pl )),
  TT && emp 
|--
  “ (((i * (k + 1 ) ) + k ) < ((n + 1 ) * (k + 1 ) )) ”
  &&  emp
).

Definition solver_entail_wit_10_1_split_goal_1 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z)  (PreH1 : (((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ) <= INT64_MAX)) (PreH2 : (((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ) >= INT64_MIN)) (PreH3 : (n <= INT_MAX)) (PreH4 : (W <= INT_MAX)) (PreH5 : (i <= INT_MAX)) (PreH6 : (n >= INT_MIN)) (PreH7 : (W >= INT_MIN)) (PreH8 : (i >= INT_MIN)) (PreH9 : (0 <= (((i - 2 ) * W ) + k ))) (PreH10 : ((((i - 2 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH11 : ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) <= INT64_MAX)) (PreH12 : ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) >= INT64_MIN)) (PreH13 : (i >= 3)) (PreH14 : (0 <= (((i - 1 ) * W ) + k ))) (PreH15 : ((((i - 1 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH16 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) <= INT64_MAX)) (PreH17 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) >= INT64_MIN)) (PreH18 : (j <= INT_MAX)) (PreH19 : (j >= INT_MIN)) (PreH20 : (j = k)) (PreH21 : (0 <= (((i - 2 ) * W ) + (j - 1 ) ))) (PreH22 : ((((i - 2 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH23 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH24 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH25 : (i >= 3)) (PreH26 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH27 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH28 : (k <= INT_MAX)) (PreH29 : (k >= INT_MIN)) (PreH30 : (i <= n)) (PreH31 : (W = (k + 1 ))) (PreH32 : (2 <= n)) (PreH33 : (n <= 200000)) (PreH34 : (2 <= k)) (PreH35 : (k <= (Zmin (n) (10)))) (PreH36 : (0 <= ((n + 1 ) * W ))) (PreH37 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH38 : (2 <= j)) (PreH39 : (j <= k)) (PreH40 : (1 <= i)) (PreH41 : (i <= (n + 1 ))) (PreH42 : (P082ColumnProgress n k j i dl pl )) (PreH43 : (P082SemanticProgress n k j i dl pl )),
  (((i * (k + 1 ) ) + k ) < ((n + 1 ) * (k + 1 ) ))
.

Definition solver_entail_wit_10_2 :=
(
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (i < 3)) (PreH2 : (0 <= (((i - 1 ) * W ) + k ))) (PreH3 : ((((i - 1 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH4 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH5 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH6 : (j <= INT_MAX)) (PreH7 : (j >= INT_MIN)) (PreH8 : (j = k)) (PreH9 : (i < 3)) (PreH10 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH11 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH12 : (k <= INT_MAX)) (PreH13 : (k >= INT_MIN)) (PreH14 : (i <= n)) (PreH15 : (W = (k + 1 ))) (PreH16 : (2 <= n)) (PreH17 : (n <= 200000)) (PreH18 : (2 <= k)) (PreH19 : (k <= (Zmin (n) (10)))) (PreH20 : (0 <= ((n + 1 ) * W ))) (PreH21 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH22 : (2 <= j)) (PreH23 : (j <= k)) (PreH24 : (1 <= i)) (PreH25 : (i <= (n + 1 ))) (PreH26 : (P082ColumnProgress n k j i dl pl )) (PreH27 : (P082SemanticProgress n k j i dl pl )),
  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "val" ) )) # Int64  |-> ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ))
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  (Int64Array.full dp ((n + 1 ) * W ) dl )
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ (0 <= ((i * W ) + j )) ”
  &&  “ (((i * W ) + j ) < ((n + 1 ) * W )) ”
  &&  “ (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) <= INT64_MAX) ”
  &&  “ (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) >= INT64_MIN) ”
  &&  “ (i < 3) ”
  &&  “ (0 <= (((i - 1 ) * W ) + k )) ”
  &&  “ ((((i - 1 ) * W ) + k ) < ((n + 1 ) * W )) ”
  &&  “ ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX) ”
  &&  “ ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN) ”
  &&  “ (j <= INT_MAX) ”
  &&  “ (j >= INT_MIN) ”
  &&  “ (j = k) ”
  &&  “ (i < 3) ”
  &&  “ (0 <= (((i - 1 ) * W ) + (j - 1 ) )) ”
  &&  “ ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W )) ”
  &&  “ (k <= INT_MAX) ”
  &&  “ (k >= INT_MIN) ”
  &&  “ (i <= n) ”
  &&  “ (W = (k + 1 )) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= (Zmin (n) (10))) ”
  &&  “ (0 <= ((n + 1 ) * W )) ”
  &&  “ (((n + 1 ) * W ) <= UINT_MAX) ”
  &&  “ (2 <= j) ”
  &&  “ (j <= k) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= (n + 1 )) ”
  &&  “ (P082ColumnProgress n k j i dl pl ) ”
  &&  “ (P082SemanticProgress n k j i dl pl ) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "val" ) )) # Int64  |-> ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ))
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  (Int64Array.full dp ((n + 1 ) * W ) dl )
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
) \/
(
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z)  (PreH1 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) <= INT64_MAX)) (PreH2 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) >= INT64_MIN)) (PreH3 : (n <= INT_MAX)) (PreH4 : (W <= INT_MAX)) (PreH5 : (i <= INT_MAX)) (PreH6 : (n >= INT_MIN)) (PreH7 : (W >= INT_MIN)) (PreH8 : (i >= INT_MIN)) (PreH9 : (i < 3)) (PreH10 : (0 <= (((i - 1 ) * W ) + k ))) (PreH11 : ((((i - 1 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH12 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH13 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH14 : (j <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (j = k)) (PreH17 : (i < 3)) (PreH18 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH19 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH20 : (k <= INT_MAX)) (PreH21 : (k >= INT_MIN)) (PreH22 : (i <= n)) (PreH23 : (W = (k + 1 ))) (PreH24 : (2 <= n)) (PreH25 : (n <= 200000)) (PreH26 : (2 <= k)) (PreH27 : (k <= (Zmin (n) (10)))) (PreH28 : (0 <= ((n + 1 ) * W ))) (PreH29 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH30 : (2 <= j)) (PreH31 : (j <= k)) (PreH32 : (1 <= i)) (PreH33 : (i <= (n + 1 ))) (PreH34 : (P082ColumnProgress n k j i dl pl )) (PreH35 : (P082SemanticProgress n k j i dl pl )),
  TT && emp 
|--
  “ (((i * (k + 1 ) ) + k ) < ((n + 1 ) * (k + 1 ) )) ”
  &&  emp
).

Definition solver_entail_wit_10_2_split_goal_1 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z)  (PreH1 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) <= INT64_MAX)) (PreH2 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) >= INT64_MIN)) (PreH3 : (n <= INT_MAX)) (PreH4 : (W <= INT_MAX)) (PreH5 : (i <= INT_MAX)) (PreH6 : (n >= INT_MIN)) (PreH7 : (W >= INT_MIN)) (PreH8 : (i >= INT_MIN)) (PreH9 : (i < 3)) (PreH10 : (0 <= (((i - 1 ) * W ) + k ))) (PreH11 : ((((i - 1 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH12 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH13 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH14 : (j <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (j = k)) (PreH17 : (i < 3)) (PreH18 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH19 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH20 : (k <= INT_MAX)) (PreH21 : (k >= INT_MIN)) (PreH22 : (i <= n)) (PreH23 : (W = (k + 1 ))) (PreH24 : (2 <= n)) (PreH25 : (n <= 200000)) (PreH26 : (2 <= k)) (PreH27 : (k <= (Zmin (n) (10)))) (PreH28 : (0 <= ((n + 1 ) * W ))) (PreH29 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH30 : (2 <= j)) (PreH31 : (j <= k)) (PreH32 : (1 <= i)) (PreH33 : (i <= (n + 1 ))) (PreH34 : (P082ColumnProgress n k j i dl pl )) (PreH35 : (P082SemanticProgress n k j i dl pl )),
  (((i * (k + 1 ) ) + k ) < ((n + 1 ) * (k + 1 ) ))
.

Definition solver_entail_wit_10_3 :=
(
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (j <> k)) (PreH2 : (0 <= (((i - 2 ) * W ) + (j - 1 ) ))) (PreH3 : ((((i - 2 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH4 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH5 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH6 : (i >= 3)) (PreH7 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH8 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH9 : (k <= INT_MAX)) (PreH10 : (k >= INT_MIN)) (PreH11 : (i <= n)) (PreH12 : (W = (k + 1 ))) (PreH13 : (2 <= n)) (PreH14 : (n <= 200000)) (PreH15 : (2 <= k)) (PreH16 : (k <= (Zmin (n) (10)))) (PreH17 : (0 <= ((n + 1 ) * W ))) (PreH18 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH19 : (2 <= j)) (PreH20 : (j <= k)) (PreH21 : (1 <= i)) (PreH22 : (i <= (n + 1 ))) (PreH23 : (P082ColumnProgress n k j i dl pl )) (PreH24 : (P082SemanticProgress n k j i dl pl )),
  (Int64Array.full dp ((n + 1 ) * W ) dl )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  ((( &( "val" ) )) # Int64  |-> ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ))
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ (0 <= ((i * W ) + j )) ”
  &&  “ (((i * W ) + j ) < ((n + 1 ) * W )) ”
  &&  “ (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) <= INT64_MAX) ”
  &&  “ (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) >= INT64_MIN) ”
  &&  “ (j <> k) ”
  &&  “ (0 <= (((i - 2 ) * W ) + (j - 1 ) )) ”
  &&  “ ((((i - 2 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W )) ”
  &&  “ ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX) ”
  &&  “ ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN) ”
  &&  “ (i >= 3) ”
  &&  “ (0 <= (((i - 1 ) * W ) + (j - 1 ) )) ”
  &&  “ ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W )) ”
  &&  “ (k <= INT_MAX) ”
  &&  “ (k >= INT_MIN) ”
  &&  “ (i <= n) ”
  &&  “ (W = (k + 1 )) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= (Zmin (n) (10))) ”
  &&  “ (0 <= ((n + 1 ) * W )) ”
  &&  “ (((n + 1 ) * W ) <= UINT_MAX) ”
  &&  “ (2 <= j) ”
  &&  “ (j <= k) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= (n + 1 )) ”
  &&  “ (P082ColumnProgress n k j i dl pl ) ”
  &&  “ (P082SemanticProgress n k j i dl pl ) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (Int64Array.full dp ((n + 1 ) * W ) dl )
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  ((( &( "val" ) )) # Int64  |-> ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ))
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
) \/
(
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z)  (PreH1 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) <= INT64_MAX)) (PreH2 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) >= INT64_MIN)) (PreH3 : (n <= INT_MAX)) (PreH4 : (j <= INT_MAX)) (PreH5 : (W <= INT_MAX)) (PreH6 : (i <= INT_MAX)) (PreH7 : (n >= INT_MIN)) (PreH8 : (j >= INT_MIN)) (PreH9 : (W >= INT_MIN)) (PreH10 : (i >= INT_MIN)) (PreH11 : (j <> k)) (PreH12 : (0 <= (((i - 2 ) * W ) + (j - 1 ) ))) (PreH13 : ((((i - 2 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH14 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH15 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH16 : (i >= 3)) (PreH17 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH18 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH19 : (k <= INT_MAX)) (PreH20 : (k >= INT_MIN)) (PreH21 : (i <= n)) (PreH22 : (W = (k + 1 ))) (PreH23 : (2 <= n)) (PreH24 : (n <= 200000)) (PreH25 : (2 <= k)) (PreH26 : (k <= (Zmin (n) (10)))) (PreH27 : (0 <= ((n + 1 ) * W ))) (PreH28 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH29 : (2 <= j)) (PreH30 : (j <= k)) (PreH31 : (1 <= i)) (PreH32 : (i <= (n + 1 ))) (PreH33 : (P082ColumnProgress n k j i dl pl )) (PreH34 : (P082SemanticProgress n k j i dl pl )),
  TT && emp 
|--
  “ (((i * (k + 1 ) ) + j ) < ((n + 1 ) * (k + 1 ) )) ”
  &&  emp
).

Definition solver_entail_wit_10_3_split_goal_1 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z)  (PreH1 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) <= INT64_MAX)) (PreH2 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) >= INT64_MIN)) (PreH3 : (n <= INT_MAX)) (PreH4 : (j <= INT_MAX)) (PreH5 : (W <= INT_MAX)) (PreH6 : (i <= INT_MAX)) (PreH7 : (n >= INT_MIN)) (PreH8 : (j >= INT_MIN)) (PreH9 : (W >= INT_MIN)) (PreH10 : (i >= INT_MIN)) (PreH11 : (j <> k)) (PreH12 : (0 <= (((i - 2 ) * W ) + (j - 1 ) ))) (PreH13 : ((((i - 2 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH14 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH15 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH16 : (i >= 3)) (PreH17 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH18 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH19 : (k <= INT_MAX)) (PreH20 : (k >= INT_MIN)) (PreH21 : (i <= n)) (PreH22 : (W = (k + 1 ))) (PreH23 : (2 <= n)) (PreH24 : (n <= 200000)) (PreH25 : (2 <= k)) (PreH26 : (k <= (Zmin (n) (10)))) (PreH27 : (0 <= ((n + 1 ) * W ))) (PreH28 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH29 : (2 <= j)) (PreH30 : (j <= k)) (PreH31 : (1 <= i)) (PreH32 : (i <= (n + 1 ))) (PreH33 : (P082ColumnProgress n k j i dl pl )) (PreH34 : (P082SemanticProgress n k j i dl pl )),
  (((i * (k + 1 ) ) + j ) < ((n + 1 ) * (k + 1 ) ))
.

Definition solver_entail_wit_10_4 :=
(
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (j <> k)) (PreH2 : (i < 3)) (PreH3 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH4 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH5 : (k <= INT_MAX)) (PreH6 : (k >= INT_MIN)) (PreH7 : (i <= n)) (PreH8 : (W = (k + 1 ))) (PreH9 : (2 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (2 <= k)) (PreH12 : (k <= (Zmin (n) (10)))) (PreH13 : (0 <= ((n + 1 ) * W ))) (PreH14 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH15 : (2 <= j)) (PreH16 : (j <= k)) (PreH17 : (1 <= i)) (PreH18 : (i <= (n + 1 ))) (PreH19 : (P082ColumnProgress n k j i dl pl )) (PreH20 : (P082SemanticProgress n k j i dl pl )),
  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  ((( &( "val" ) )) # Int64  |-> (Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  (Int64Array.full dp ((n + 1 ) * W ) dl )
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ (0 <= ((i * W ) + j )) ”
  &&  “ (((i * W ) + j ) < ((n + 1 ) * W )) ”
  &&  “ ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX) ”
  &&  “ ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN) ”
  &&  “ (j <> k) ”
  &&  “ (i < 3) ”
  &&  “ (0 <= (((i - 1 ) * W ) + (j - 1 ) )) ”
  &&  “ ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W )) ”
  &&  “ (k <= INT_MAX) ”
  &&  “ (k >= INT_MIN) ”
  &&  “ (i <= n) ”
  &&  “ (W = (k + 1 )) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= (Zmin (n) (10))) ”
  &&  “ (0 <= ((n + 1 ) * W )) ”
  &&  “ (((n + 1 ) * W ) <= UINT_MAX) ”
  &&  “ (2 <= j) ”
  &&  “ (j <= k) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= (n + 1 )) ”
  &&  “ (P082ColumnProgress n k j i dl pl ) ”
  &&  “ (P082SemanticProgress n k j i dl pl ) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  ((( &( "val" ) )) # Int64  |-> (Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0))
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  (Int64Array.full dp ((n + 1 ) * W ) dl )
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
) \/
(
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z)  (PreH1 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH2 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH3 : (n <= INT_MAX)) (PreH4 : (j <= INT_MAX)) (PreH5 : (W <= INT_MAX)) (PreH6 : (i <= INT_MAX)) (PreH7 : (n >= INT_MIN)) (PreH8 : (j >= INT_MIN)) (PreH9 : (W >= INT_MIN)) (PreH10 : (i >= INT_MIN)) (PreH11 : (j <> k)) (PreH12 : (i < 3)) (PreH13 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH14 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH15 : (k <= INT_MAX)) (PreH16 : (k >= INT_MIN)) (PreH17 : (i <= n)) (PreH18 : (W = (k + 1 ))) (PreH19 : (2 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (2 <= k)) (PreH22 : (k <= (Zmin (n) (10)))) (PreH23 : (0 <= ((n + 1 ) * W ))) (PreH24 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH25 : (2 <= j)) (PreH26 : (j <= k)) (PreH27 : (1 <= i)) (PreH28 : (i <= (n + 1 ))) (PreH29 : (P082ColumnProgress n k j i dl pl )) (PreH30 : (P082SemanticProgress n k j i dl pl )),
  TT && emp 
|--
  “ (((i * (k + 1 ) ) + j ) < ((n + 1 ) * (k + 1 ) )) ”
  &&  emp
).

Definition solver_entail_wit_10_4_split_goal_1 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z)  (PreH1 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH2 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH3 : (n <= INT_MAX)) (PreH4 : (j <= INT_MAX)) (PreH5 : (W <= INT_MAX)) (PreH6 : (i <= INT_MAX)) (PreH7 : (n >= INT_MIN)) (PreH8 : (j >= INT_MIN)) (PreH9 : (W >= INT_MIN)) (PreH10 : (i >= INT_MIN)) (PreH11 : (j <> k)) (PreH12 : (i < 3)) (PreH13 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH14 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH15 : (k <= INT_MAX)) (PreH16 : (k >= INT_MIN)) (PreH17 : (i <= n)) (PreH18 : (W = (k + 1 ))) (PreH19 : (2 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (2 <= k)) (PreH22 : (k <= (Zmin (n) (10)))) (PreH23 : (0 <= ((n + 1 ) * W ))) (PreH24 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH25 : (2 <= j)) (PreH26 : (j <= k)) (PreH27 : (1 <= i)) (PreH28 : (i <= (n + 1 ))) (PreH29 : (P082ColumnProgress n k j i dl pl )) (PreH30 : (P082SemanticProgress n k j i dl pl )),
  (((i * (k + 1 ) ) + j ) < ((n + 1 ) * (k + 1 ) ))
.

Definition solver_entail_wit_11_1 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= ((i * W ) + j ))) (PreH2 : (((i * W ) + j ) < ((n + 1 ) * W ))) (PreH3 : (((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ) <= INT64_MAX)) (PreH4 : (((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ) >= INT64_MIN)) (PreH5 : (0 <= (((i - 2 ) * W ) + k ))) (PreH6 : ((((i - 2 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH7 : ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) <= INT64_MAX)) (PreH8 : ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) >= INT64_MIN)) (PreH9 : (i >= 3)) (PreH10 : (0 <= (((i - 1 ) * W ) + k ))) (PreH11 : ((((i - 1 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH12 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) <= INT64_MAX)) (PreH13 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) >= INT64_MIN)) (PreH14 : (j <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (j = k)) (PreH17 : (0 <= (((i - 2 ) * W ) + (j - 1 ) ))) (PreH18 : ((((i - 2 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH19 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH20 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH21 : (i >= 3)) (PreH22 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH23 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH24 : (k <= INT_MAX)) (PreH25 : (k >= INT_MIN)) (PreH26 : (i <= n)) (PreH27 : (W = (k + 1 ))) (PreH28 : (2 <= n)) (PreH29 : (n <= 200000)) (PreH30 : (2 <= k)) (PreH31 : (k <= (Zmin (n) (10)))) (PreH32 : (0 <= ((n + 1 ) * W ))) (PreH33 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH34 : (2 <= j)) (PreH35 : (j <= k)) (PreH36 : (1 <= i)) (PreH37 : (i <= (n + 1 ))) (PreH38 : (P082ColumnProgress n k j i dl pl )) (PreH39 : (P082SemanticProgress n k j i dl pl )),
  (Int64Array.full dp ((n + 1 ) * W ) ((@replace_Znth Z) (((i * W ) + j )) ((((((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  ((( &( "val" ) )) # Int64  |-> ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ))
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ (0 <= (((i - 1 ) * W ) + j )) ”
  &&  “ ((((i - 1 ) * W ) + j ) < ((n + 1 ) * W )) ”
  &&  “ (0 <= ((i * W ) + j )) ”
  &&  “ (((i * W ) + j ) < ((n + 1 ) * W )) ”
  &&  “ (((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ) <= INT64_MAX) ”
  &&  “ (((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ) >= INT64_MIN) ”
  &&  “ (0 <= (((i - 2 ) * W ) + k )) ”
  &&  “ ((((i - 2 ) * W ) + k ) < ((n + 1 ) * W )) ”
  &&  “ ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) <= INT64_MAX) ”
  &&  “ ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) >= INT64_MIN) ”
  &&  “ (i >= 3) ”
  &&  “ (0 <= (((i - 1 ) * W ) + k )) ”
  &&  “ ((((i - 1 ) * W ) + k ) < ((n + 1 ) * W )) ”
  &&  “ (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) <= INT64_MAX) ”
  &&  “ (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) >= INT64_MIN) ”
  &&  “ (j <= INT_MAX) ”
  &&  “ (j >= INT_MIN) ”
  &&  “ (j = k) ”
  &&  “ (0 <= (((i - 2 ) * W ) + (j - 1 ) )) ”
  &&  “ ((((i - 2 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W )) ”
  &&  “ ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX) ”
  &&  “ ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN) ”
  &&  “ (i >= 3) ”
  &&  “ (0 <= (((i - 1 ) * W ) + (j - 1 ) )) ”
  &&  “ ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W )) ”
  &&  “ (k <= INT_MAX) ”
  &&  “ (k >= INT_MIN) ”
  &&  “ (i <= n) ”
  &&  “ (W = (k + 1 )) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= (Zmin (n) (10))) ”
  &&  “ (0 <= ((n + 1 ) * W )) ”
  &&  “ (((n + 1 ) * W ) <= UINT_MAX) ”
  &&  “ (2 <= j) ”
  &&  “ (j <= k) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= (n + 1 )) ”
  &&  “ (P082ColumnProgress n k j i dl pl ) ”
  &&  “ (P082SemanticProgress n k j i dl pl ) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (Int64Array.full dp ((n + 1 ) * W ) ((@replace_Znth Z) (((i * W ) + j )) ((((((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) )
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  ((( &( "val" ) )) # Int64  |-> ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ))
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
.

Definition solver_entail_wit_11_2 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= ((i * W ) + j ))) (PreH2 : (((i * W ) + j ) < ((n + 1 ) * W ))) (PreH3 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) <= INT64_MAX)) (PreH4 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) >= INT64_MIN)) (PreH5 : (i < 3)) (PreH6 : (0 <= (((i - 1 ) * W ) + k ))) (PreH7 : ((((i - 1 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH8 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH9 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH10 : (j <= INT_MAX)) (PreH11 : (j >= INT_MIN)) (PreH12 : (j = k)) (PreH13 : (i < 3)) (PreH14 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH15 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH16 : (k <= INT_MAX)) (PreH17 : (k >= INT_MIN)) (PreH18 : (i <= n)) (PreH19 : (W = (k + 1 ))) (PreH20 : (2 <= n)) (PreH21 : (n <= 200000)) (PreH22 : (2 <= k)) (PreH23 : (k <= (Zmin (n) (10)))) (PreH24 : (0 <= ((n + 1 ) * W ))) (PreH25 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH26 : (2 <= j)) (PreH27 : (j <= k)) (PreH28 : (1 <= i)) (PreH29 : (i <= (n + 1 ))) (PreH30 : (P082ColumnProgress n k j i dl pl )) (PreH31 : (P082SemanticProgress n k j i dl pl )),
  (Int64Array.full dp ((n + 1 ) * W ) ((@replace_Znth Z) (((i * W ) + j )) ((((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "val" ) )) # Int64  |-> ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ))
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ (0 <= (((i - 1 ) * W ) + j )) ”
  &&  “ ((((i - 1 ) * W ) + j ) < ((n + 1 ) * W )) ”
  &&  “ (0 <= ((i * W ) + j )) ”
  &&  “ (((i * W ) + j ) < ((n + 1 ) * W )) ”
  &&  “ (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) <= INT64_MAX) ”
  &&  “ (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) >= INT64_MIN) ”
  &&  “ (i < 3) ”
  &&  “ (0 <= (((i - 1 ) * W ) + k )) ”
  &&  “ ((((i - 1 ) * W ) + k ) < ((n + 1 ) * W )) ”
  &&  “ ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX) ”
  &&  “ ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN) ”
  &&  “ (j <= INT_MAX) ”
  &&  “ (j >= INT_MIN) ”
  &&  “ (j = k) ”
  &&  “ (i < 3) ”
  &&  “ (0 <= (((i - 1 ) * W ) + (j - 1 ) )) ”
  &&  “ ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W )) ”
  &&  “ (k <= INT_MAX) ”
  &&  “ (k >= INT_MIN) ”
  &&  “ (i <= n) ”
  &&  “ (W = (k + 1 )) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= (Zmin (n) (10))) ”
  &&  “ (0 <= ((n + 1 ) * W )) ”
  &&  “ (((n + 1 ) * W ) <= UINT_MAX) ”
  &&  “ (2 <= j) ”
  &&  “ (j <= k) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= (n + 1 )) ”
  &&  “ (P082ColumnProgress n k j i dl pl ) ”
  &&  “ (P082SemanticProgress n k j i dl pl ) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (Int64Array.full dp ((n + 1 ) * W ) ((@replace_Znth Z) (((i * W ) + j )) ((((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) )
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "val" ) )) # Int64  |-> ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ))
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
.

Definition solver_entail_wit_11_3 :=
(
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= ((i * W ) + j ))) (PreH2 : (((i * W ) + j ) < ((n + 1 ) * W ))) (PreH3 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) <= INT64_MAX)) (PreH4 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) >= INT64_MIN)) (PreH5 : (j <> k)) (PreH6 : (0 <= (((i - 2 ) * W ) + (j - 1 ) ))) (PreH7 : ((((i - 2 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH8 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH9 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH10 : (i >= 3)) (PreH11 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH12 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH13 : (k <= INT_MAX)) (PreH14 : (k >= INT_MIN)) (PreH15 : (i <= n)) (PreH16 : (W = (k + 1 ))) (PreH17 : (2 <= n)) (PreH18 : (n <= 200000)) (PreH19 : (2 <= k)) (PreH20 : (k <= (Zmin (n) (10)))) (PreH21 : (0 <= ((n + 1 ) * W ))) (PreH22 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH23 : (2 <= j)) (PreH24 : (j <= k)) (PreH25 : (1 <= i)) (PreH26 : (i <= (n + 1 ))) (PreH27 : (P082ColumnProgress n k j i dl pl )) (PreH28 : (P082SemanticProgress n k j i dl pl )),
  (Int64Array.full dp ((n + 1 ) * W ) ((@replace_Znth Z) (((i * W ) + j )) ((((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  ((( &( "val" ) )) # Int64  |-> ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ))
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ (0 <= (((i - 1 ) * W ) + j )) ”
  &&  “ ((((i - 1 ) * W ) + j ) < ((n + 1 ) * W )) ”
  &&  “ (0 <= ((i * W ) + j )) ”
  &&  “ (((i * W ) + j ) < ((n + 1 ) * W )) ”
  &&  “ (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) <= INT64_MAX) ”
  &&  “ (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) >= INT64_MIN) ”
  &&  “ (j <> k) ”
  &&  “ (0 <= (((i - 2 ) * W ) + (j - 1 ) )) ”
  &&  “ ((((i - 2 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W )) ”
  &&  “ ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX) ”
  &&  “ ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN) ”
  &&  “ (i >= 3) ”
  &&  “ (0 <= (((i - 1 ) * W ) + (j - 1 ) )) ”
  &&  “ ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W )) ”
  &&  “ (k <= INT_MAX) ”
  &&  “ (k >= INT_MIN) ”
  &&  “ (i <= n) ”
  &&  “ (W = (k + 1 )) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= (Zmin (n) (10))) ”
  &&  “ (0 <= ((n + 1 ) * W )) ”
  &&  “ (((n + 1 ) * W ) <= UINT_MAX) ”
  &&  “ (2 <= j) ”
  &&  “ (j <= k) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= (n + 1 )) ”
  &&  “ (P082ColumnProgress n k j i dl pl ) ”
  &&  “ (P082SemanticProgress n k j i dl pl ) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (Int64Array.full dp ((n + 1 ) * W ) ((@replace_Znth Z) (((i * W ) + j )) ((((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) )
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  ((( &( "val" ) )) # Int64  |-> ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ))
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
) \/
(
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z)  (PreH1 : (n <= INT_MAX)) (PreH2 : (j <= INT_MAX)) (PreH3 : (W <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : (n >= INT_MIN)) (PreH6 : (j >= INT_MIN)) (PreH7 : (W >= INT_MIN)) (PreH8 : (i >= INT_MIN)) (PreH9 : (0 <= ((i * W ) + j ))) (PreH10 : (((i * W ) + j ) < ((n + 1 ) * W ))) (PreH11 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) <= INT64_MAX)) (PreH12 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) >= INT64_MIN)) (PreH13 : (j <> k)) (PreH14 : (0 <= (((i - 2 ) * W ) + (j - 1 ) ))) (PreH15 : ((((i - 2 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH16 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH17 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH18 : (i >= 3)) (PreH19 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH20 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH21 : (k <= INT_MAX)) (PreH22 : (k >= INT_MIN)) (PreH23 : (i <= n)) (PreH24 : (W = (k + 1 ))) (PreH25 : (2 <= n)) (PreH26 : (n <= 200000)) (PreH27 : (2 <= k)) (PreH28 : (k <= (Zmin (n) (10)))) (PreH29 : (0 <= ((n + 1 ) * W ))) (PreH30 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH31 : (2 <= j)) (PreH32 : (j <= k)) (PreH33 : (1 <= i)) (PreH34 : (i <= (n + 1 ))) (PreH35 : (P082ColumnProgress n k j i dl pl )) (PreH36 : (P082SemanticProgress n k j i dl pl )),
  TT && emp 
|--
  “ ((((i - 1 ) * (k + 1 ) ) + j ) < ((n + 1 ) * (k + 1 ) )) ”
  &&  emp
).

Definition solver_entail_wit_11_3_split_goal_1 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z)  (PreH1 : (n <= INT_MAX)) (PreH2 : (j <= INT_MAX)) (PreH3 : (W <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : (n >= INT_MIN)) (PreH6 : (j >= INT_MIN)) (PreH7 : (W >= INT_MIN)) (PreH8 : (i >= INT_MIN)) (PreH9 : (0 <= ((i * W ) + j ))) (PreH10 : (((i * W ) + j ) < ((n + 1 ) * W ))) (PreH11 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) <= INT64_MAX)) (PreH12 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) >= INT64_MIN)) (PreH13 : (j <> k)) (PreH14 : (0 <= (((i - 2 ) * W ) + (j - 1 ) ))) (PreH15 : ((((i - 2 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH16 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH17 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH18 : (i >= 3)) (PreH19 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH20 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH21 : (k <= INT_MAX)) (PreH22 : (k >= INT_MIN)) (PreH23 : (i <= n)) (PreH24 : (W = (k + 1 ))) (PreH25 : (2 <= n)) (PreH26 : (n <= 200000)) (PreH27 : (2 <= k)) (PreH28 : (k <= (Zmin (n) (10)))) (PreH29 : (0 <= ((n + 1 ) * W ))) (PreH30 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH31 : (2 <= j)) (PreH32 : (j <= k)) (PreH33 : (1 <= i)) (PreH34 : (i <= (n + 1 ))) (PreH35 : (P082ColumnProgress n k j i dl pl )) (PreH36 : (P082SemanticProgress n k j i dl pl )),
  ((((i - 1 ) * (k + 1 ) ) + j ) < ((n + 1 ) * (k + 1 ) ))
.

Definition solver_entail_wit_11_4 :=
(
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= ((i * W ) + j ))) (PreH2 : (((i * W ) + j ) < ((n + 1 ) * W ))) (PreH3 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH4 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH5 : (j <> k)) (PreH6 : (i < 3)) (PreH7 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH8 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH9 : (k <= INT_MAX)) (PreH10 : (k >= INT_MIN)) (PreH11 : (i <= n)) (PreH12 : (W = (k + 1 ))) (PreH13 : (2 <= n)) (PreH14 : (n <= 200000)) (PreH15 : (2 <= k)) (PreH16 : (k <= (Zmin (n) (10)))) (PreH17 : (0 <= ((n + 1 ) * W ))) (PreH18 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH19 : (2 <= j)) (PreH20 : (j <= k)) (PreH21 : (1 <= i)) (PreH22 : (i <= (n + 1 ))) (PreH23 : (P082ColumnProgress n k j i dl pl )) (PreH24 : (P082SemanticProgress n k j i dl pl )),
  (Int64Array.full dp ((n + 1 ) * W ) ((@replace_Znth Z) (((i * W ) + j )) (((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  ((( &( "val" ) )) # Int64  |-> (Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0))
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ (0 <= (((i - 1 ) * W ) + j )) ”
  &&  “ ((((i - 1 ) * W ) + j ) < ((n + 1 ) * W )) ”
  &&  “ (0 <= ((i * W ) + j )) ”
  &&  “ (((i * W ) + j ) < ((n + 1 ) * W )) ”
  &&  “ ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX) ”
  &&  “ ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN) ”
  &&  “ (j <> k) ”
  &&  “ (i < 3) ”
  &&  “ (0 <= (((i - 1 ) * W ) + (j - 1 ) )) ”
  &&  “ ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W )) ”
  &&  “ (k <= INT_MAX) ”
  &&  “ (k >= INT_MIN) ”
  &&  “ (i <= n) ”
  &&  “ (W = (k + 1 )) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= (Zmin (n) (10))) ”
  &&  “ (0 <= ((n + 1 ) * W )) ”
  &&  “ (((n + 1 ) * W ) <= UINT_MAX) ”
  &&  “ (2 <= j) ”
  &&  “ (j <= k) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= (n + 1 )) ”
  &&  “ (P082ColumnProgress n k j i dl pl ) ”
  &&  “ (P082SemanticProgress n k j i dl pl ) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (Int64Array.full dp ((n + 1 ) * W ) ((@replace_Znth Z) (((i * W ) + j )) (((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) )
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  ((( &( "val" ) )) # Int64  |-> (Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0))
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
) \/
(
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z)  (PreH1 : (n <= INT_MAX)) (PreH2 : (j <= INT_MAX)) (PreH3 : (W <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : (n >= INT_MIN)) (PreH6 : (j >= INT_MIN)) (PreH7 : (W >= INT_MIN)) (PreH8 : (i >= INT_MIN)) (PreH9 : (0 <= ((i * W ) + j ))) (PreH10 : (((i * W ) + j ) < ((n + 1 ) * W ))) (PreH11 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH12 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH13 : (j <> k)) (PreH14 : (i < 3)) (PreH15 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH16 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH17 : (k <= INT_MAX)) (PreH18 : (k >= INT_MIN)) (PreH19 : (i <= n)) (PreH20 : (W = (k + 1 ))) (PreH21 : (2 <= n)) (PreH22 : (n <= 200000)) (PreH23 : (2 <= k)) (PreH24 : (k <= (Zmin (n) (10)))) (PreH25 : (0 <= ((n + 1 ) * W ))) (PreH26 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH27 : (2 <= j)) (PreH28 : (j <= k)) (PreH29 : (1 <= i)) (PreH30 : (i <= (n + 1 ))) (PreH31 : (P082ColumnProgress n k j i dl pl )) (PreH32 : (P082SemanticProgress n k j i dl pl )),
  TT && emp 
|--
  “ ((((i - 1 ) * (k + 1 ) ) + j ) < ((n + 1 ) * (k + 1 ) )) ”
  &&  emp
).

Definition solver_entail_wit_11_4_split_goal_1 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z)  (PreH1 : (n <= INT_MAX)) (PreH2 : (j <= INT_MAX)) (PreH3 : (W <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : (n >= INT_MIN)) (PreH6 : (j >= INT_MIN)) (PreH7 : (W >= INT_MIN)) (PreH8 : (i >= INT_MIN)) (PreH9 : (0 <= ((i * W ) + j ))) (PreH10 : (((i * W ) + j ) < ((n + 1 ) * W ))) (PreH11 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH12 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH13 : (j <> k)) (PreH14 : (i < 3)) (PreH15 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH16 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH17 : (k <= INT_MAX)) (PreH18 : (k >= INT_MIN)) (PreH19 : (i <= n)) (PreH20 : (W = (k + 1 ))) (PreH21 : (2 <= n)) (PreH22 : (n <= 200000)) (PreH23 : (2 <= k)) (PreH24 : (k <= (Zmin (n) (10)))) (PreH25 : (0 <= ((n + 1 ) * W ))) (PreH26 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH27 : (2 <= j)) (PreH28 : (j <= k)) (PreH29 : (1 <= i)) (PreH30 : (i <= (n + 1 ))) (PreH31 : (P082ColumnProgress n k j i dl pl )) (PreH32 : (P082SemanticProgress n k j i dl pl )),
  ((((i - 1 ) * (k + 1 ) ) + j ) < ((n + 1 ) * (k + 1 ) ))
.

Definition solver_entail_wit_12_1 :=
(
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= (((i - 1 ) * W ) + j ))) (PreH2 : ((((i - 1 ) * W ) + j ) < ((n + 1 ) * W ))) (PreH3 : (0 <= ((i * W ) + j ))) (PreH4 : (((i * W ) + j ) < ((n + 1 ) * W ))) (PreH5 : (((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ) <= INT64_MAX)) (PreH6 : (((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ) >= INT64_MIN)) (PreH7 : (0 <= (((i - 2 ) * W ) + k ))) (PreH8 : ((((i - 2 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH9 : ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) <= INT64_MAX)) (PreH10 : ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) >= INT64_MIN)) (PreH11 : (i >= 3)) (PreH12 : (0 <= (((i - 1 ) * W ) + k ))) (PreH13 : ((((i - 1 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH14 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) <= INT64_MAX)) (PreH15 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) >= INT64_MIN)) (PreH16 : (j <= INT_MAX)) (PreH17 : (j >= INT_MIN)) (PreH18 : (j = k)) (PreH19 : (0 <= (((i - 2 ) * W ) + (j - 1 ) ))) (PreH20 : ((((i - 2 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH21 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH22 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH23 : (i >= 3)) (PreH24 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH25 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH26 : (k <= INT_MAX)) (PreH27 : (k >= INT_MIN)) (PreH28 : (i <= n)) (PreH29 : (W = (k + 1 ))) (PreH30 : (2 <= n)) (PreH31 : (n <= 200000)) (PreH32 : (2 <= k)) (PreH33 : (k <= (Zmin (n) (10)))) (PreH34 : (0 <= ((n + 1 ) * W ))) (PreH35 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH36 : (2 <= j)) (PreH37 : (j <= k)) (PreH38 : (1 <= i)) (PreH39 : (i <= (n + 1 ))) (PreH40 : (P082ColumnProgress n k j i dl pl )) (PreH41 : (P082SemanticProgress n k j i dl pl )),
  (Int64Array.full pref ((n + 1 ) * W ) ((@replace_Znth Z) (((i * W ) + j )) ((((Znth (((i - 1 ) * W ) + j ) pl 0) + (Znth ((i * W ) + j ) ((@replace_Znth Z) (((i * W ) + j )) ((((((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) 0) ) % ( 998244353 ) )) (pl)) )
  **  (Int64Array.full dp ((n + 1 ) * W ) ((@replace_Znth Z) (((i * W ) + j )) ((((((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) )
|--
  EX (dl_2: (@list Z))  (pl_2: (@list Z)) ,
  “ (W = (k + 1 )) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= (Zmin (n) (10))) ”
  &&  “ (0 <= ((n + 1 ) * W )) ”
  &&  “ (((n + 1 ) * W ) <= UINT_MAX) ”
  &&  “ (2 <= j) ”
  &&  “ (j <= k) ”
  &&  “ (1 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= (n + 1 )) ”
  &&  “ (P082ColumnProgress n k j (i + 1 ) dl_2 pl_2 ) ”
  &&  “ (P082SemanticProgress n k j (i + 1 ) dl_2 pl_2 ) ”
  &&  (Int64Array.full dp ((n + 1 ) * W ) dl_2 )
  **  (Int64Array.full pref ((n + 1 ) * W ) pl_2 )
) \/
(
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z)  (PreH1 : (0 <= (((i - 1 ) * W ) + j ))) (PreH2 : ((((i - 1 ) * W ) + j ) < ((n + 1 ) * W ))) (PreH3 : (0 <= ((i * W ) + j ))) (PreH4 : (((i * W ) + j ) < ((n + 1 ) * W ))) (PreH5 : (((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ) <= INT64_MAX)) (PreH6 : (((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ) >= INT64_MIN)) (PreH7 : (0 <= (((i - 2 ) * W ) + k ))) (PreH8 : ((((i - 2 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH9 : ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) <= INT64_MAX)) (PreH10 : ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) >= INT64_MIN)) (PreH11 : (i >= 3)) (PreH12 : (0 <= (((i - 1 ) * W ) + k ))) (PreH13 : ((((i - 1 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH14 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) <= INT64_MAX)) (PreH15 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) >= INT64_MIN)) (PreH16 : (j <= INT_MAX)) (PreH17 : (j >= INT_MIN)) (PreH18 : (j = k)) (PreH19 : (0 <= (((i - 2 ) * W ) + (j - 1 ) ))) (PreH20 : ((((i - 2 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH21 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH22 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH23 : (i >= 3)) (PreH24 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH25 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH26 : (k <= INT_MAX)) (PreH27 : (k >= INT_MIN)) (PreH28 : (i <= n)) (PreH29 : (W = (k + 1 ))) (PreH30 : (2 <= n)) (PreH31 : (n <= 200000)) (PreH32 : (2 <= k)) (PreH33 : (k <= (Zmin (n) (10)))) (PreH34 : (0 <= ((n + 1 ) * W ))) (PreH35 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH36 : (2 <= j)) (PreH37 : (j <= k)) (PreH38 : (1 <= i)) (PreH39 : (i <= (n + 1 ))) (PreH40 : (P082ColumnProgress n k j i dl pl )) (PreH41 : (P082SemanticProgress n k j i dl pl )),
  TT && emp 
|--
  “ (P082SemanticProgress n k k (i + 1 ) ((@replace_Znth Z) (((i * (k + 1 ) ) + k )) ((((((((Znth (((i - 1 ) * (k + 1 ) ) + (k - 1 ) ) pl 0) - (Znth (((i - 2 ) * (k + 1 ) ) + (k - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * (k + 1 ) ) + k ) pl 0) ) - (Znth (((i - 2 ) * (k + 1 ) ) + k ) dl 0) ) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) ((@replace_Znth Z) (((i * (k + 1 ) ) + k )) ((((Znth (((i - 1 ) * (k + 1 ) ) + k ) pl 0) + (Znth ((i * (k + 1 ) ) + k ) ((@replace_Znth Z) (((i * (k + 1 ) ) + k )) ((((((((Znth (((i - 1 ) * (k + 1 ) ) + (k - 1 ) ) pl 0) - (Znth (((i - 2 ) * (k + 1 ) ) + (k - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * (k + 1 ) ) + k ) pl 0) ) - (Znth (((i - 2 ) * (k + 1 ) ) + k ) dl 0) ) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) 0) ) % ( 998244353 ) )) (pl)) ) ”
  &&  “ (P082ColumnProgress n k k (i + 1 ) ((@replace_Znth Z) (((i * (k + 1 ) ) + k )) ((((((((Znth (((i - 1 ) * (k + 1 ) ) + (k - 1 ) ) pl 0) - (Znth (((i - 2 ) * (k + 1 ) ) + (k - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * (k + 1 ) ) + k ) pl 0) ) - (Znth (((i - 2 ) * (k + 1 ) ) + k ) dl 0) ) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) ((@replace_Znth Z) (((i * (k + 1 ) ) + k )) ((((Znth (((i - 1 ) * (k + 1 ) ) + k ) pl 0) + (Znth ((i * (k + 1 ) ) + k ) ((@replace_Znth Z) (((i * (k + 1 ) ) + k )) ((((((((Znth (((i - 1 ) * (k + 1 ) ) + (k - 1 ) ) pl 0) - (Znth (((i - 2 ) * (k + 1 ) ) + (k - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * (k + 1 ) ) + k ) pl 0) ) - (Znth (((i - 2 ) * (k + 1 ) ) + k ) dl 0) ) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) 0) ) % ( 998244353 ) )) (pl)) ) ”
  &&  emp
).

Definition solver_entail_wit_12_1_split_goal_1 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z)  (PreH1 : (0 <= (((i - 1 ) * W ) + j ))) (PreH2 : ((((i - 1 ) * W ) + j ) < ((n + 1 ) * W ))) (PreH3 : (0 <= ((i * W ) + j ))) (PreH4 : (((i * W ) + j ) < ((n + 1 ) * W ))) (PreH5 : (((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ) <= INT64_MAX)) (PreH6 : (((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ) >= INT64_MIN)) (PreH7 : (0 <= (((i - 2 ) * W ) + k ))) (PreH8 : ((((i - 2 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH9 : ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) <= INT64_MAX)) (PreH10 : ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) >= INT64_MIN)) (PreH11 : (i >= 3)) (PreH12 : (0 <= (((i - 1 ) * W ) + k ))) (PreH13 : ((((i - 1 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH14 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) <= INT64_MAX)) (PreH15 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) >= INT64_MIN)) (PreH16 : (j <= INT_MAX)) (PreH17 : (j >= INT_MIN)) (PreH18 : (j = k)) (PreH19 : (0 <= (((i - 2 ) * W ) + (j - 1 ) ))) (PreH20 : ((((i - 2 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH21 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH22 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH23 : (i >= 3)) (PreH24 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH25 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH26 : (k <= INT_MAX)) (PreH27 : (k >= INT_MIN)) (PreH28 : (i <= n)) (PreH29 : (W = (k + 1 ))) (PreH30 : (2 <= n)) (PreH31 : (n <= 200000)) (PreH32 : (2 <= k)) (PreH33 : (k <= (Zmin (n) (10)))) (PreH34 : (0 <= ((n + 1 ) * W ))) (PreH35 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH36 : (2 <= j)) (PreH37 : (j <= k)) (PreH38 : (1 <= i)) (PreH39 : (i <= (n + 1 ))) (PreH40 : (P082ColumnProgress n k j i dl pl )) (PreH41 : (P082SemanticProgress n k j i dl pl )),
  (P082SemanticProgress n k k (i + 1 ) ((@replace_Znth Z) (((i * (k + 1 ) ) + k )) ((((((((Znth (((i - 1 ) * (k + 1 ) ) + (k - 1 ) ) pl 0) - (Znth (((i - 2 ) * (k + 1 ) ) + (k - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * (k + 1 ) ) + k ) pl 0) ) - (Znth (((i - 2 ) * (k + 1 ) ) + k ) dl 0) ) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) ((@replace_Znth Z) (((i * (k + 1 ) ) + k )) ((((Znth (((i - 1 ) * (k + 1 ) ) + k ) pl 0) + (Znth ((i * (k + 1 ) ) + k ) ((@replace_Znth Z) (((i * (k + 1 ) ) + k )) ((((((((Znth (((i - 1 ) * (k + 1 ) ) + (k - 1 ) ) pl 0) - (Znth (((i - 2 ) * (k + 1 ) ) + (k - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * (k + 1 ) ) + k ) pl 0) ) - (Znth (((i - 2 ) * (k + 1 ) ) + k ) dl 0) ) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) 0) ) % ( 998244353 ) )) (pl)) )
.

Definition solver_entail_wit_12_1_split_goal_2 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z)  (PreH1 : (0 <= (((i - 1 ) * W ) + j ))) (PreH2 : ((((i - 1 ) * W ) + j ) < ((n + 1 ) * W ))) (PreH3 : (0 <= ((i * W ) + j ))) (PreH4 : (((i * W ) + j ) < ((n + 1 ) * W ))) (PreH5 : (((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ) <= INT64_MAX)) (PreH6 : (((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ) >= INT64_MIN)) (PreH7 : (0 <= (((i - 2 ) * W ) + k ))) (PreH8 : ((((i - 2 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH9 : ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) <= INT64_MAX)) (PreH10 : ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) >= INT64_MIN)) (PreH11 : (i >= 3)) (PreH12 : (0 <= (((i - 1 ) * W ) + k ))) (PreH13 : ((((i - 1 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH14 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) <= INT64_MAX)) (PreH15 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) >= INT64_MIN)) (PreH16 : (j <= INT_MAX)) (PreH17 : (j >= INT_MIN)) (PreH18 : (j = k)) (PreH19 : (0 <= (((i - 2 ) * W ) + (j - 1 ) ))) (PreH20 : ((((i - 2 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH21 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH22 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH23 : (i >= 3)) (PreH24 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH25 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH26 : (k <= INT_MAX)) (PreH27 : (k >= INT_MIN)) (PreH28 : (i <= n)) (PreH29 : (W = (k + 1 ))) (PreH30 : (2 <= n)) (PreH31 : (n <= 200000)) (PreH32 : (2 <= k)) (PreH33 : (k <= (Zmin (n) (10)))) (PreH34 : (0 <= ((n + 1 ) * W ))) (PreH35 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH36 : (2 <= j)) (PreH37 : (j <= k)) (PreH38 : (1 <= i)) (PreH39 : (i <= (n + 1 ))) (PreH40 : (P082ColumnProgress n k j i dl pl )) (PreH41 : (P082SemanticProgress n k j i dl pl )),
  (P082ColumnProgress n k k (i + 1 ) ((@replace_Znth Z) (((i * (k + 1 ) ) + k )) ((((((((Znth (((i - 1 ) * (k + 1 ) ) + (k - 1 ) ) pl 0) - (Znth (((i - 2 ) * (k + 1 ) ) + (k - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * (k + 1 ) ) + k ) pl 0) ) - (Znth (((i - 2 ) * (k + 1 ) ) + k ) dl 0) ) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) ((@replace_Znth Z) (((i * (k + 1 ) ) + k )) ((((Znth (((i - 1 ) * (k + 1 ) ) + k ) pl 0) + (Znth ((i * (k + 1 ) ) + k ) ((@replace_Znth Z) (((i * (k + 1 ) ) + k )) ((((((((Znth (((i - 1 ) * (k + 1 ) ) + (k - 1 ) ) pl 0) - (Znth (((i - 2 ) * (k + 1 ) ) + (k - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * (k + 1 ) ) + k ) pl 0) ) - (Znth (((i - 2 ) * (k + 1 ) ) + k ) dl 0) ) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) 0) ) % ( 998244353 ) )) (pl)) )
.

Definition solver_entail_wit_12_2 :=
(
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= (((i - 1 ) * W ) + j ))) (PreH2 : ((((i - 1 ) * W ) + j ) < ((n + 1 ) * W ))) (PreH3 : (0 <= ((i * W ) + j ))) (PreH4 : (((i * W ) + j ) < ((n + 1 ) * W ))) (PreH5 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) <= INT64_MAX)) (PreH6 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) >= INT64_MIN)) (PreH7 : (i < 3)) (PreH8 : (0 <= (((i - 1 ) * W ) + k ))) (PreH9 : ((((i - 1 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH10 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH11 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH12 : (j <= INT_MAX)) (PreH13 : (j >= INT_MIN)) (PreH14 : (j = k)) (PreH15 : (i < 3)) (PreH16 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH17 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH18 : (k <= INT_MAX)) (PreH19 : (k >= INT_MIN)) (PreH20 : (i <= n)) (PreH21 : (W = (k + 1 ))) (PreH22 : (2 <= n)) (PreH23 : (n <= 200000)) (PreH24 : (2 <= k)) (PreH25 : (k <= (Zmin (n) (10)))) (PreH26 : (0 <= ((n + 1 ) * W ))) (PreH27 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH28 : (2 <= j)) (PreH29 : (j <= k)) (PreH30 : (1 <= i)) (PreH31 : (i <= (n + 1 ))) (PreH32 : (P082ColumnProgress n k j i dl pl )) (PreH33 : (P082SemanticProgress n k j i dl pl )),
  (Int64Array.full pref ((n + 1 ) * W ) ((@replace_Znth Z) (((i * W ) + j )) ((((Znth (((i - 1 ) * W ) + j ) pl 0) + (Znth ((i * W ) + j ) ((@replace_Znth Z) (((i * W ) + j )) ((((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) 0) ) % ( 998244353 ) )) (pl)) )
  **  (Int64Array.full dp ((n + 1 ) * W ) ((@replace_Znth Z) (((i * W ) + j )) ((((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) )
|--
  EX (dl_2: (@list Z))  (pl_2: (@list Z)) ,
  “ (W = (k + 1 )) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= (Zmin (n) (10))) ”
  &&  “ (0 <= ((n + 1 ) * W )) ”
  &&  “ (((n + 1 ) * W ) <= UINT_MAX) ”
  &&  “ (2 <= j) ”
  &&  “ (j <= k) ”
  &&  “ (1 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= (n + 1 )) ”
  &&  “ (P082ColumnProgress n k j (i + 1 ) dl_2 pl_2 ) ”
  &&  “ (P082SemanticProgress n k j (i + 1 ) dl_2 pl_2 ) ”
  &&  (Int64Array.full dp ((n + 1 ) * W ) dl_2 )
  **  (Int64Array.full pref ((n + 1 ) * W ) pl_2 )
) \/
(
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z)  (PreH1 : (0 <= (((i - 1 ) * W ) + j ))) (PreH2 : ((((i - 1 ) * W ) + j ) < ((n + 1 ) * W ))) (PreH3 : (0 <= ((i * W ) + j ))) (PreH4 : (((i * W ) + j ) < ((n + 1 ) * W ))) (PreH5 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) <= INT64_MAX)) (PreH6 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) >= INT64_MIN)) (PreH7 : (i < 3)) (PreH8 : (0 <= (((i - 1 ) * W ) + k ))) (PreH9 : ((((i - 1 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH10 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH11 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH12 : (j <= INT_MAX)) (PreH13 : (j >= INT_MIN)) (PreH14 : (j = k)) (PreH15 : (i < 3)) (PreH16 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH17 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH18 : (k <= INT_MAX)) (PreH19 : (k >= INT_MIN)) (PreH20 : (i <= n)) (PreH21 : (W = (k + 1 ))) (PreH22 : (2 <= n)) (PreH23 : (n <= 200000)) (PreH24 : (2 <= k)) (PreH25 : (k <= (Zmin (n) (10)))) (PreH26 : (0 <= ((n + 1 ) * W ))) (PreH27 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH28 : (2 <= j)) (PreH29 : (j <= k)) (PreH30 : (1 <= i)) (PreH31 : (i <= (n + 1 ))) (PreH32 : (P082ColumnProgress n k j i dl pl )) (PreH33 : (P082SemanticProgress n k j i dl pl )),
  TT && emp 
|--
  “ (P082SemanticProgress n k k (i + 1 ) ((@replace_Znth Z) (((i * (k + 1 ) ) + k )) ((((((Znth (((i - 1 ) * (k + 1 ) ) + (k - 1 ) ) pl 0) + (Znth (((i - 1 ) * (k + 1 ) ) + k ) pl 0) ) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) ((@replace_Znth Z) (((i * (k + 1 ) ) + k )) ((((Znth (((i - 1 ) * (k + 1 ) ) + k ) pl 0) + (Znth ((i * (k + 1 ) ) + k ) ((@replace_Znth Z) (((i * (k + 1 ) ) + k )) ((((((Znth (((i - 1 ) * (k + 1 ) ) + (k - 1 ) ) pl 0) + (Znth (((i - 1 ) * (k + 1 ) ) + k ) pl 0) ) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) 0) ) % ( 998244353 ) )) (pl)) ) ”
  &&  “ (P082ColumnProgress n k k (i + 1 ) ((@replace_Znth Z) (((i * (k + 1 ) ) + k )) ((((((Znth (((i - 1 ) * (k + 1 ) ) + (k - 1 ) ) pl 0) + (Znth (((i - 1 ) * (k + 1 ) ) + k ) pl 0) ) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) ((@replace_Znth Z) (((i * (k + 1 ) ) + k )) ((((Znth (((i - 1 ) * (k + 1 ) ) + k ) pl 0) + (Znth ((i * (k + 1 ) ) + k ) ((@replace_Znth Z) (((i * (k + 1 ) ) + k )) ((((((Znth (((i - 1 ) * (k + 1 ) ) + (k - 1 ) ) pl 0) + (Znth (((i - 1 ) * (k + 1 ) ) + k ) pl 0) ) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) 0) ) % ( 998244353 ) )) (pl)) ) ”
  &&  emp
).

Definition solver_entail_wit_12_2_split_goal_1 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z)  (PreH1 : (0 <= (((i - 1 ) * W ) + j ))) (PreH2 : ((((i - 1 ) * W ) + j ) < ((n + 1 ) * W ))) (PreH3 : (0 <= ((i * W ) + j ))) (PreH4 : (((i * W ) + j ) < ((n + 1 ) * W ))) (PreH5 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) <= INT64_MAX)) (PreH6 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) >= INT64_MIN)) (PreH7 : (i < 3)) (PreH8 : (0 <= (((i - 1 ) * W ) + k ))) (PreH9 : ((((i - 1 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH10 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH11 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH12 : (j <= INT_MAX)) (PreH13 : (j >= INT_MIN)) (PreH14 : (j = k)) (PreH15 : (i < 3)) (PreH16 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH17 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH18 : (k <= INT_MAX)) (PreH19 : (k >= INT_MIN)) (PreH20 : (i <= n)) (PreH21 : (W = (k + 1 ))) (PreH22 : (2 <= n)) (PreH23 : (n <= 200000)) (PreH24 : (2 <= k)) (PreH25 : (k <= (Zmin (n) (10)))) (PreH26 : (0 <= ((n + 1 ) * W ))) (PreH27 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH28 : (2 <= j)) (PreH29 : (j <= k)) (PreH30 : (1 <= i)) (PreH31 : (i <= (n + 1 ))) (PreH32 : (P082ColumnProgress n k j i dl pl )) (PreH33 : (P082SemanticProgress n k j i dl pl )),
  (P082SemanticProgress n k k (i + 1 ) ((@replace_Znth Z) (((i * (k + 1 ) ) + k )) ((((((Znth (((i - 1 ) * (k + 1 ) ) + (k - 1 ) ) pl 0) + (Znth (((i - 1 ) * (k + 1 ) ) + k ) pl 0) ) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) ((@replace_Znth Z) (((i * (k + 1 ) ) + k )) ((((Znth (((i - 1 ) * (k + 1 ) ) + k ) pl 0) + (Znth ((i * (k + 1 ) ) + k ) ((@replace_Znth Z) (((i * (k + 1 ) ) + k )) ((((((Znth (((i - 1 ) * (k + 1 ) ) + (k - 1 ) ) pl 0) + (Znth (((i - 1 ) * (k + 1 ) ) + k ) pl 0) ) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) 0) ) % ( 998244353 ) )) (pl)) )
.

Definition solver_entail_wit_12_2_split_goal_2 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z)  (PreH1 : (0 <= (((i - 1 ) * W ) + j ))) (PreH2 : ((((i - 1 ) * W ) + j ) < ((n + 1 ) * W ))) (PreH3 : (0 <= ((i * W ) + j ))) (PreH4 : (((i * W ) + j ) < ((n + 1 ) * W ))) (PreH5 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) <= INT64_MAX)) (PreH6 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) >= INT64_MIN)) (PreH7 : (i < 3)) (PreH8 : (0 <= (((i - 1 ) * W ) + k ))) (PreH9 : ((((i - 1 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH10 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH11 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH12 : (j <= INT_MAX)) (PreH13 : (j >= INT_MIN)) (PreH14 : (j = k)) (PreH15 : (i < 3)) (PreH16 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH17 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH18 : (k <= INT_MAX)) (PreH19 : (k >= INT_MIN)) (PreH20 : (i <= n)) (PreH21 : (W = (k + 1 ))) (PreH22 : (2 <= n)) (PreH23 : (n <= 200000)) (PreH24 : (2 <= k)) (PreH25 : (k <= (Zmin (n) (10)))) (PreH26 : (0 <= ((n + 1 ) * W ))) (PreH27 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH28 : (2 <= j)) (PreH29 : (j <= k)) (PreH30 : (1 <= i)) (PreH31 : (i <= (n + 1 ))) (PreH32 : (P082ColumnProgress n k j i dl pl )) (PreH33 : (P082SemanticProgress n k j i dl pl )),
  (P082ColumnProgress n k k (i + 1 ) ((@replace_Znth Z) (((i * (k + 1 ) ) + k )) ((((((Znth (((i - 1 ) * (k + 1 ) ) + (k - 1 ) ) pl 0) + (Znth (((i - 1 ) * (k + 1 ) ) + k ) pl 0) ) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) ((@replace_Znth Z) (((i * (k + 1 ) ) + k )) ((((Znth (((i - 1 ) * (k + 1 ) ) + k ) pl 0) + (Znth ((i * (k + 1 ) ) + k ) ((@replace_Znth Z) (((i * (k + 1 ) ) + k )) ((((((Znth (((i - 1 ) * (k + 1 ) ) + (k - 1 ) ) pl 0) + (Znth (((i - 1 ) * (k + 1 ) ) + k ) pl 0) ) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) 0) ) % ( 998244353 ) )) (pl)) )
.

Definition solver_entail_wit_12_3 :=
(
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= (((i - 1 ) * W ) + j ))) (PreH2 : ((((i - 1 ) * W ) + j ) < ((n + 1 ) * W ))) (PreH3 : (0 <= ((i * W ) + j ))) (PreH4 : (((i * W ) + j ) < ((n + 1 ) * W ))) (PreH5 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) <= INT64_MAX)) (PreH6 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) >= INT64_MIN)) (PreH7 : (j <> k)) (PreH8 : (0 <= (((i - 2 ) * W ) + (j - 1 ) ))) (PreH9 : ((((i - 2 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH10 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH11 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH12 : (i >= 3)) (PreH13 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH14 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH15 : (k <= INT_MAX)) (PreH16 : (k >= INT_MIN)) (PreH17 : (i <= n)) (PreH18 : (W = (k + 1 ))) (PreH19 : (2 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (2 <= k)) (PreH22 : (k <= (Zmin (n) (10)))) (PreH23 : (0 <= ((n + 1 ) * W ))) (PreH24 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH25 : (2 <= j)) (PreH26 : (j <= k)) (PreH27 : (1 <= i)) (PreH28 : (i <= (n + 1 ))) (PreH29 : (P082ColumnProgress n k j i dl pl )) (PreH30 : (P082SemanticProgress n k j i dl pl )),
  (Int64Array.full pref ((n + 1 ) * W ) ((@replace_Znth Z) (((i * W ) + j )) ((((Znth (((i - 1 ) * W ) + j ) pl 0) + (Znth ((i * W ) + j ) ((@replace_Znth Z) (((i * W ) + j )) ((((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) 0) ) % ( 998244353 ) )) (pl)) )
  **  (Int64Array.full dp ((n + 1 ) * W ) ((@replace_Znth Z) (((i * W ) + j )) ((((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) )
|--
  EX (dl_2: (@list Z))  (pl_2: (@list Z)) ,
  “ (W = (k + 1 )) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= (Zmin (n) (10))) ”
  &&  “ (0 <= ((n + 1 ) * W )) ”
  &&  “ (((n + 1 ) * W ) <= UINT_MAX) ”
  &&  “ (2 <= j) ”
  &&  “ (j <= k) ”
  &&  “ (1 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= (n + 1 )) ”
  &&  “ (P082ColumnProgress n k j (i + 1 ) dl_2 pl_2 ) ”
  &&  “ (P082SemanticProgress n k j (i + 1 ) dl_2 pl_2 ) ”
  &&  (Int64Array.full dp ((n + 1 ) * W ) dl_2 )
  **  (Int64Array.full pref ((n + 1 ) * W ) pl_2 )
) \/
(
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z)  (PreH1 : (0 <= (((i - 1 ) * W ) + j ))) (PreH2 : ((((i - 1 ) * W ) + j ) < ((n + 1 ) * W ))) (PreH3 : (0 <= ((i * W ) + j ))) (PreH4 : (((i * W ) + j ) < ((n + 1 ) * W ))) (PreH5 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) <= INT64_MAX)) (PreH6 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) >= INT64_MIN)) (PreH7 : (j <> k)) (PreH8 : (0 <= (((i - 2 ) * W ) + (j - 1 ) ))) (PreH9 : ((((i - 2 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH10 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH11 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH12 : (i >= 3)) (PreH13 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH14 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH15 : (k <= INT_MAX)) (PreH16 : (k >= INT_MIN)) (PreH17 : (i <= n)) (PreH18 : (W = (k + 1 ))) (PreH19 : (2 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (2 <= k)) (PreH22 : (k <= (Zmin (n) (10)))) (PreH23 : (0 <= ((n + 1 ) * W ))) (PreH24 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH25 : (2 <= j)) (PreH26 : (j <= k)) (PreH27 : (1 <= i)) (PreH28 : (i <= (n + 1 ))) (PreH29 : (P082ColumnProgress n k j i dl pl )) (PreH30 : (P082SemanticProgress n k j i dl pl )),
  TT && emp 
|--
  “ (P082SemanticProgress n k j (i + 1 ) ((@replace_Znth Z) (((i * (k + 1 ) ) + j )) ((((((Znth (((i - 1 ) * (k + 1 ) ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * (k + 1 ) ) + (j - 1 ) ) dl 0) ) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) ((@replace_Znth Z) (((i * (k + 1 ) ) + j )) ((((Znth (((i - 1 ) * (k + 1 ) ) + j ) pl 0) + (Znth ((i * (k + 1 ) ) + j ) ((@replace_Znth Z) (((i * (k + 1 ) ) + j )) ((((((Znth (((i - 1 ) * (k + 1 ) ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * (k + 1 ) ) + (j - 1 ) ) dl 0) ) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) 0) ) % ( 998244353 ) )) (pl)) ) ”
  &&  “ (P082ColumnProgress n k j (i + 1 ) ((@replace_Znth Z) (((i * (k + 1 ) ) + j )) ((((((Znth (((i - 1 ) * (k + 1 ) ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * (k + 1 ) ) + (j - 1 ) ) dl 0) ) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) ((@replace_Znth Z) (((i * (k + 1 ) ) + j )) ((((Znth (((i - 1 ) * (k + 1 ) ) + j ) pl 0) + (Znth ((i * (k + 1 ) ) + j ) ((@replace_Znth Z) (((i * (k + 1 ) ) + j )) ((((((Znth (((i - 1 ) * (k + 1 ) ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * (k + 1 ) ) + (j - 1 ) ) dl 0) ) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) 0) ) % ( 998244353 ) )) (pl)) ) ”
  &&  emp
).

Definition solver_entail_wit_12_3_split_goal_1 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z)  (PreH1 : (0 <= (((i - 1 ) * W ) + j ))) (PreH2 : ((((i - 1 ) * W ) + j ) < ((n + 1 ) * W ))) (PreH3 : (0 <= ((i * W ) + j ))) (PreH4 : (((i * W ) + j ) < ((n + 1 ) * W ))) (PreH5 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) <= INT64_MAX)) (PreH6 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) >= INT64_MIN)) (PreH7 : (j <> k)) (PreH8 : (0 <= (((i - 2 ) * W ) + (j - 1 ) ))) (PreH9 : ((((i - 2 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH10 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH11 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH12 : (i >= 3)) (PreH13 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH14 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH15 : (k <= INT_MAX)) (PreH16 : (k >= INT_MIN)) (PreH17 : (i <= n)) (PreH18 : (W = (k + 1 ))) (PreH19 : (2 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (2 <= k)) (PreH22 : (k <= (Zmin (n) (10)))) (PreH23 : (0 <= ((n + 1 ) * W ))) (PreH24 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH25 : (2 <= j)) (PreH26 : (j <= k)) (PreH27 : (1 <= i)) (PreH28 : (i <= (n + 1 ))) (PreH29 : (P082ColumnProgress n k j i dl pl )) (PreH30 : (P082SemanticProgress n k j i dl pl )),
  (P082SemanticProgress n k j (i + 1 ) ((@replace_Znth Z) (((i * (k + 1 ) ) + j )) ((((((Znth (((i - 1 ) * (k + 1 ) ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * (k + 1 ) ) + (j - 1 ) ) dl 0) ) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) ((@replace_Znth Z) (((i * (k + 1 ) ) + j )) ((((Znth (((i - 1 ) * (k + 1 ) ) + j ) pl 0) + (Znth ((i * (k + 1 ) ) + j ) ((@replace_Znth Z) (((i * (k + 1 ) ) + j )) ((((((Znth (((i - 1 ) * (k + 1 ) ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * (k + 1 ) ) + (j - 1 ) ) dl 0) ) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) 0) ) % ( 998244353 ) )) (pl)) )
.

Definition solver_entail_wit_12_3_split_goal_2 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z)  (PreH1 : (0 <= (((i - 1 ) * W ) + j ))) (PreH2 : ((((i - 1 ) * W ) + j ) < ((n + 1 ) * W ))) (PreH3 : (0 <= ((i * W ) + j ))) (PreH4 : (((i * W ) + j ) < ((n + 1 ) * W ))) (PreH5 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) <= INT64_MAX)) (PreH6 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) >= INT64_MIN)) (PreH7 : (j <> k)) (PreH8 : (0 <= (((i - 2 ) * W ) + (j - 1 ) ))) (PreH9 : ((((i - 2 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH10 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH11 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH12 : (i >= 3)) (PreH13 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH14 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH15 : (k <= INT_MAX)) (PreH16 : (k >= INT_MIN)) (PreH17 : (i <= n)) (PreH18 : (W = (k + 1 ))) (PreH19 : (2 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (2 <= k)) (PreH22 : (k <= (Zmin (n) (10)))) (PreH23 : (0 <= ((n + 1 ) * W ))) (PreH24 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH25 : (2 <= j)) (PreH26 : (j <= k)) (PreH27 : (1 <= i)) (PreH28 : (i <= (n + 1 ))) (PreH29 : (P082ColumnProgress n k j i dl pl )) (PreH30 : (P082SemanticProgress n k j i dl pl )),
  (P082ColumnProgress n k j (i + 1 ) ((@replace_Znth Z) (((i * (k + 1 ) ) + j )) ((((((Znth (((i - 1 ) * (k + 1 ) ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * (k + 1 ) ) + (j - 1 ) ) dl 0) ) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) ((@replace_Znth Z) (((i * (k + 1 ) ) + j )) ((((Znth (((i - 1 ) * (k + 1 ) ) + j ) pl 0) + (Znth ((i * (k + 1 ) ) + j ) ((@replace_Znth Z) (((i * (k + 1 ) ) + j )) ((((((Znth (((i - 1 ) * (k + 1 ) ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * (k + 1 ) ) + (j - 1 ) ) dl 0) ) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) 0) ) % ( 998244353 ) )) (pl)) )
.

Definition solver_entail_wit_12_4 :=
(
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= (((i - 1 ) * W ) + j ))) (PreH2 : ((((i - 1 ) * W ) + j ) < ((n + 1 ) * W ))) (PreH3 : (0 <= ((i * W ) + j ))) (PreH4 : (((i * W ) + j ) < ((n + 1 ) * W ))) (PreH5 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH6 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH7 : (j <> k)) (PreH8 : (i < 3)) (PreH9 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH10 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH11 : (k <= INT_MAX)) (PreH12 : (k >= INT_MIN)) (PreH13 : (i <= n)) (PreH14 : (W = (k + 1 ))) (PreH15 : (2 <= n)) (PreH16 : (n <= 200000)) (PreH17 : (2 <= k)) (PreH18 : (k <= (Zmin (n) (10)))) (PreH19 : (0 <= ((n + 1 ) * W ))) (PreH20 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH21 : (2 <= j)) (PreH22 : (j <= k)) (PreH23 : (1 <= i)) (PreH24 : (i <= (n + 1 ))) (PreH25 : (P082ColumnProgress n k j i dl pl )) (PreH26 : (P082SemanticProgress n k j i dl pl )),
  (Int64Array.full pref ((n + 1 ) * W ) ((@replace_Znth Z) (((i * W ) + j )) ((((Znth (((i - 1 ) * W ) + j ) pl 0) + (Znth ((i * W ) + j ) ((@replace_Znth Z) (((i * W ) + j )) (((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) 0) ) % ( 998244353 ) )) (pl)) )
  **  (Int64Array.full dp ((n + 1 ) * W ) ((@replace_Znth Z) (((i * W ) + j )) (((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) )
|--
  EX (dl_2: (@list Z))  (pl_2: (@list Z)) ,
  “ (W = (k + 1 )) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= (Zmin (n) (10))) ”
  &&  “ (0 <= ((n + 1 ) * W )) ”
  &&  “ (((n + 1 ) * W ) <= UINT_MAX) ”
  &&  “ (2 <= j) ”
  &&  “ (j <= k) ”
  &&  “ (1 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= (n + 1 )) ”
  &&  “ (P082ColumnProgress n k j (i + 1 ) dl_2 pl_2 ) ”
  &&  “ (P082SemanticProgress n k j (i + 1 ) dl_2 pl_2 ) ”
  &&  (Int64Array.full dp ((n + 1 ) * W ) dl_2 )
  **  (Int64Array.full pref ((n + 1 ) * W ) pl_2 )
) \/
(
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z)  (PreH1 : (0 <= (((i - 1 ) * W ) + j ))) (PreH2 : ((((i - 1 ) * W ) + j ) < ((n + 1 ) * W ))) (PreH3 : (0 <= ((i * W ) + j ))) (PreH4 : (((i * W ) + j ) < ((n + 1 ) * W ))) (PreH5 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH6 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH7 : (j <> k)) (PreH8 : (i < 3)) (PreH9 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH10 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH11 : (k <= INT_MAX)) (PreH12 : (k >= INT_MIN)) (PreH13 : (i <= n)) (PreH14 : (W = (k + 1 ))) (PreH15 : (2 <= n)) (PreH16 : (n <= 200000)) (PreH17 : (2 <= k)) (PreH18 : (k <= (Zmin (n) (10)))) (PreH19 : (0 <= ((n + 1 ) * W ))) (PreH20 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH21 : (2 <= j)) (PreH22 : (j <= k)) (PreH23 : (1 <= i)) (PreH24 : (i <= (n + 1 ))) (PreH25 : (P082ColumnProgress n k j i dl pl )) (PreH26 : (P082SemanticProgress n k j i dl pl )),
  TT && emp 
|--
  “ (P082SemanticProgress n k j (i + 1 ) ((@replace_Znth Z) (((i * (k + 1 ) ) + j )) (((((Znth (((i - 1 ) * (k + 1 ) ) + (j - 1 ) ) pl 0) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) ((@replace_Znth Z) (((i * (k + 1 ) ) + j )) ((((Znth (((i - 1 ) * (k + 1 ) ) + j ) pl 0) + (Znth ((i * (k + 1 ) ) + j ) ((@replace_Znth Z) (((i * (k + 1 ) ) + j )) (((((Znth (((i - 1 ) * (k + 1 ) ) + (j - 1 ) ) pl 0) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) 0) ) % ( 998244353 ) )) (pl)) ) ”
  &&  “ (P082ColumnProgress n k j (i + 1 ) ((@replace_Znth Z) (((i * (k + 1 ) ) + j )) (((((Znth (((i - 1 ) * (k + 1 ) ) + (j - 1 ) ) pl 0) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) ((@replace_Znth Z) (((i * (k + 1 ) ) + j )) ((((Znth (((i - 1 ) * (k + 1 ) ) + j ) pl 0) + (Znth ((i * (k + 1 ) ) + j ) ((@replace_Znth Z) (((i * (k + 1 ) ) + j )) (((((Znth (((i - 1 ) * (k + 1 ) ) + (j - 1 ) ) pl 0) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) 0) ) % ( 998244353 ) )) (pl)) ) ”
  &&  emp
).

Definition solver_entail_wit_12_4_split_goal_1 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z)  (PreH1 : (0 <= (((i - 1 ) * W ) + j ))) (PreH2 : ((((i - 1 ) * W ) + j ) < ((n + 1 ) * W ))) (PreH3 : (0 <= ((i * W ) + j ))) (PreH4 : (((i * W ) + j ) < ((n + 1 ) * W ))) (PreH5 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH6 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH7 : (j <> k)) (PreH8 : (i < 3)) (PreH9 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH10 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH11 : (k <= INT_MAX)) (PreH12 : (k >= INT_MIN)) (PreH13 : (i <= n)) (PreH14 : (W = (k + 1 ))) (PreH15 : (2 <= n)) (PreH16 : (n <= 200000)) (PreH17 : (2 <= k)) (PreH18 : (k <= (Zmin (n) (10)))) (PreH19 : (0 <= ((n + 1 ) * W ))) (PreH20 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH21 : (2 <= j)) (PreH22 : (j <= k)) (PreH23 : (1 <= i)) (PreH24 : (i <= (n + 1 ))) (PreH25 : (P082ColumnProgress n k j i dl pl )) (PreH26 : (P082SemanticProgress n k j i dl pl )),
  (P082SemanticProgress n k j (i + 1 ) ((@replace_Znth Z) (((i * (k + 1 ) ) + j )) (((((Znth (((i - 1 ) * (k + 1 ) ) + (j - 1 ) ) pl 0) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) ((@replace_Znth Z) (((i * (k + 1 ) ) + j )) ((((Znth (((i - 1 ) * (k + 1 ) ) + j ) pl 0) + (Znth ((i * (k + 1 ) ) + j ) ((@replace_Znth Z) (((i * (k + 1 ) ) + j )) (((((Znth (((i - 1 ) * (k + 1 ) ) + (j - 1 ) ) pl 0) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) 0) ) % ( 998244353 ) )) (pl)) )
.

Definition solver_entail_wit_12_4_split_goal_2 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z)  (PreH1 : (0 <= (((i - 1 ) * W ) + j ))) (PreH2 : ((((i - 1 ) * W ) + j ) < ((n + 1 ) * W ))) (PreH3 : (0 <= ((i * W ) + j ))) (PreH4 : (((i * W ) + j ) < ((n + 1 ) * W ))) (PreH5 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH6 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH7 : (j <> k)) (PreH8 : (i < 3)) (PreH9 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH10 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH11 : (k <= INT_MAX)) (PreH12 : (k >= INT_MIN)) (PreH13 : (i <= n)) (PreH14 : (W = (k + 1 ))) (PreH15 : (2 <= n)) (PreH16 : (n <= 200000)) (PreH17 : (2 <= k)) (PreH18 : (k <= (Zmin (n) (10)))) (PreH19 : (0 <= ((n + 1 ) * W ))) (PreH20 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH21 : (2 <= j)) (PreH22 : (j <= k)) (PreH23 : (1 <= i)) (PreH24 : (i <= (n + 1 ))) (PreH25 : (P082ColumnProgress n k j i dl pl )) (PreH26 : (P082SemanticProgress n k j i dl pl )),
  (P082ColumnProgress n k j (i + 1 ) ((@replace_Znth Z) (((i * (k + 1 ) ) + j )) (((((Znth (((i - 1 ) * (k + 1 ) ) + (j - 1 ) ) pl 0) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) ((@replace_Znth Z) (((i * (k + 1 ) ) + j )) ((((Znth (((i - 1 ) * (k + 1 ) ) + j ) pl 0) + (Znth ((i * (k + 1 ) ) + j ) ((@replace_Znth Z) (((i * (k + 1 ) ) + j )) (((((Znth (((i - 1 ) * (k + 1 ) ) + (j - 1 ) ) pl 0) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) 0) ) % ( 998244353 ) )) (pl)) )
.

Definition solver_entail_wit_13 :=
(
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (i > n)) (PreH2 : (W = (k + 1 ))) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (2 <= k)) (PreH6 : (k <= (Zmin (n) (10)))) (PreH7 : (0 <= ((n + 1 ) * W ))) (PreH8 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH9 : (2 <= j)) (PreH10 : (j <= k)) (PreH11 : (1 <= i)) (PreH12 : (i <= (n + 1 ))) (PreH13 : (P082ColumnProgress n k j i dl pl )) (PreH14 : (P082SemanticProgress n k j i dl pl )),
  (Int64Array.full dp ((n + 1 ) * W ) dl )
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
|--
  EX (dl_2: (@list Z))  (pl_2: (@list Z)) ,
  “ (W = (k + 1 )) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= (Zmin (n) (10))) ”
  &&  “ (0 <= ((n + 1 ) * W )) ”
  &&  “ (((n + 1 ) * W ) <= UINT_MAX) ”
  &&  “ (2 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= (k + 1 )) ”
  &&  “ (P082ColumnsState n k (j + 1 ) dl_2 pl_2 ) ”
  &&  “ (P082SemanticColumns n k (j + 1 ) dl_2 pl_2 ) ”
  &&  (Int64Array.full dp ((n + 1 ) * W ) dl_2 )
  **  (Int64Array.full pref ((n + 1 ) * W ) pl_2 )
) \/
(
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z)  (PreH1 : (i > n)) (PreH2 : (W = (k + 1 ))) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (2 <= k)) (PreH6 : (k <= (Zmin (n) (10)))) (PreH7 : (0 <= ((n + 1 ) * W ))) (PreH8 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH9 : (2 <= j)) (PreH10 : (j <= k)) (PreH11 : (1 <= i)) (PreH12 : (i <= (n + 1 ))) (PreH13 : (P082ColumnProgress n k j i dl pl )) (PreH14 : (P082SemanticProgress n k j i dl pl )),
  TT && emp 
|--
  “ (P082SemanticColumns n k (j + 1 ) dl pl ) ”
  &&  “ (P082ColumnsState n k (j + 1 ) dl pl ) ”
  &&  emp
).

Definition solver_entail_wit_13_split_goal_1 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z)  (PreH1 : (i > n)) (PreH2 : (W = (k + 1 ))) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (2 <= k)) (PreH6 : (k <= (Zmin (n) (10)))) (PreH7 : (0 <= ((n + 1 ) * W ))) (PreH8 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH9 : (2 <= j)) (PreH10 : (j <= k)) (PreH11 : (1 <= i)) (PreH12 : (i <= (n + 1 ))) (PreH13 : (P082ColumnProgress n k j i dl pl )) (PreH14 : (P082SemanticProgress n k j i dl pl )),
  (P082SemanticColumns n k (j + 1 ) dl pl )
.

Definition solver_entail_wit_13_split_goal_2 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z)  (PreH1 : (i > n)) (PreH2 : (W = (k + 1 ))) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (2 <= k)) (PreH6 : (k <= (Zmin (n) (10)))) (PreH7 : (0 <= ((n + 1 ) * W ))) (PreH8 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH9 : (2 <= j)) (PreH10 : (j <= k)) (PreH11 : (1 <= i)) (PreH12 : (i <= (n + 1 ))) (PreH13 : (P082ColumnProgress n k j i dl pl )) (PreH14 : (P082SemanticProgress n k j i dl pl )),
  (P082ColumnsState n k (j + 1 ) dl pl )
.

Definition solver_entail_wit_14 :=
(
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (dp: Z) (pref: Z)  (PreH1 : (j > k)) (PreH2 : (W = (k + 1 ))) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (2 <= k)) (PreH6 : (k <= (Zmin (n) (10)))) (PreH7 : (0 <= ((n + 1 ) * W ))) (PreH8 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH9 : (2 <= j)) (PreH10 : (j <= (k + 1 ))) (PreH11 : (P082ColumnsState n k j dl pl )) (PreH12 : (P082SemanticColumns n k j dl pl )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  (Int64Array.full dp ((n + 1 ) * W ) dl )
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
|--
  “ (0 <= ((n * W ) + k )) ”
  &&  “ (((n * W ) + k ) < ((n + 1 ) * W )) ”
  &&  “ (j > k) ”
  &&  “ (W = (k + 1 )) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= (Zmin (n) (10))) ”
  &&  “ (0 <= ((n + 1 ) * W )) ”
  &&  “ (((n + 1 ) * W ) <= UINT_MAX) ”
  &&  “ (2 <= j) ”
  &&  “ (j <= (k + 1 )) ”
  &&  “ (P082ColumnsState n k j dl pl ) ”
  &&  “ (P082SemanticColumns n k j dl pl ) ”
  &&  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  (Int64Array.full dp ((n + 1 ) * W ) dl )
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
) \/
(
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z)  (PreH1 : (W <= INT_MAX)) (PreH2 : (k <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (W >= INT_MIN)) (PreH5 : (k >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (j > k)) (PreH8 : (W = (k + 1 ))) (PreH9 : (2 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (2 <= k)) (PreH12 : (k <= (Zmin (n) (10)))) (PreH13 : (0 <= ((n + 1 ) * W ))) (PreH14 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH15 : (2 <= j)) (PreH16 : (j <= (k + 1 ))) (PreH17 : (P082ColumnsState n k j dl pl )) (PreH18 : (P082SemanticColumns n k j dl pl )),
  TT && emp 
|--
  “ (((n * (k + 1 ) ) + k ) < ((n + 1 ) * (k + 1 ) )) ”
  &&  emp
).

Definition solver_entail_wit_14_split_goal_1 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z)  (PreH1 : (W <= INT_MAX)) (PreH2 : (k <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (W >= INT_MIN)) (PreH5 : (k >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (j > k)) (PreH8 : (W = (k + 1 ))) (PreH9 : (2 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (2 <= k)) (PreH12 : (k <= (Zmin (n) (10)))) (PreH13 : (0 <= ((n + 1 ) * W ))) (PreH14 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH15 : (2 <= j)) (PreH16 : (j <= (k + 1 ))) (PreH17 : (P082ColumnsState n k j dl pl )) (PreH18 : (P082SemanticColumns n k j dl pl )),
  (((n * (k + 1 ) ) + k ) < ((n + 1 ) * (k + 1 ) ))
.

Definition solver_entail_wit_15 :=
(
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (dp: Z) (pref: Z)  (PreH1 : (n >= 2)) (PreH2 : (0 <= ((n * W ) + k ))) (PreH3 : (((n * W ) + k ) < ((n + 1 ) * W ))) (PreH4 : (j > k)) (PreH5 : (W = (k + 1 ))) (PreH6 : (2 <= n)) (PreH7 : (n <= 200000)) (PreH8 : (2 <= k)) (PreH9 : (k <= (Zmin (n) (10)))) (PreH10 : (0 <= ((n + 1 ) * W ))) (PreH11 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH12 : (2 <= j)) (PreH13 : (j <= (k + 1 ))) (PreH14 : (P082ColumnsState n k j dl pl )) (PreH15 : (P082SemanticColumns n k j dl pl )),
  (Int64Array.full dp ((n + 1 ) * W ) dl )
  **  ((( &( "ans" ) )) # Int64  |-> (Znth ((n * W ) + k ) dl 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
|--
  “ (0 <= (((n - 2 ) * W ) + (k - 1 ) )) ”
  &&  “ ((((n - 2 ) * W ) + (k - 1 ) ) < ((n + 1 ) * W )) ”
  &&  “ (0 <= (((n - 2 ) * W ) + k )) ”
  &&  “ ((((n - 2 ) * W ) + k ) < ((n + 1 ) * W )) ”
  &&  “ ((Znth ((n * W ) + k ) dl 0) <= INT64_MAX) ”
  &&  “ ((Znth ((n * W ) + k ) dl 0) >= INT64_MIN) ”
  &&  “ (n >= 2) ”
  &&  “ (0 <= ((n * W ) + k )) ”
  &&  “ (((n * W ) + k ) < ((n + 1 ) * W )) ”
  &&  “ (j > k) ”
  &&  “ (W = (k + 1 )) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= (Zmin (n) (10))) ”
  &&  “ (0 <= ((n + 1 ) * W )) ”
  &&  “ (((n + 1 ) * W ) <= UINT_MAX) ”
  &&  “ (2 <= j) ”
  &&  “ (j <= (k + 1 )) ”
  &&  “ (P082ColumnsState n k j dl pl ) ”
  &&  “ (P082SemanticColumns n k j dl pl ) ”
  &&  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (Int64Array.full dp ((n + 1 ) * W ) dl )
  **  ((( &( "ans" ) )) # Int64  |-> (Znth ((n * W ) + k ) dl 0))
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
) \/
(
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z)  (PreH1 : ((Znth ((n * W ) + k ) dl 0) <= INT64_MAX)) (PreH2 : ((Znth ((n * W ) + k ) dl 0) >= INT64_MIN)) (PreH3 : (k <= INT_MAX)) (PreH4 : (W <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (k >= INT_MIN)) (PreH7 : (W >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (n >= 2)) (PreH10 : (0 <= ((n * W ) + k ))) (PreH11 : (((n * W ) + k ) < ((n + 1 ) * W ))) (PreH12 : (j > k)) (PreH13 : (W = (k + 1 ))) (PreH14 : (2 <= n)) (PreH15 : (n <= 200000)) (PreH16 : (2 <= k)) (PreH17 : (k <= (Zmin (n) (10)))) (PreH18 : (0 <= ((n + 1 ) * W ))) (PreH19 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH20 : (2 <= j)) (PreH21 : (j <= (k + 1 ))) (PreH22 : (P082ColumnsState n k j dl pl )) (PreH23 : (P082SemanticColumns n k j dl pl )),
  TT && emp 
|--
  “ ((((n - 2 ) * (k + 1 ) ) + k ) < ((n + 1 ) * (k + 1 ) )) ”
  &&  “ ((((n - 2 ) * (k + 1 ) ) + (k - 1 ) ) < ((n + 1 ) * (k + 1 ) )) ”
  &&  emp
).

Definition solver_entail_wit_15_split_goal_1 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z)  (PreH1 : ((Znth ((n * W ) + k ) dl 0) <= INT64_MAX)) (PreH2 : ((Znth ((n * W ) + k ) dl 0) >= INT64_MIN)) (PreH3 : (k <= INT_MAX)) (PreH4 : (W <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (k >= INT_MIN)) (PreH7 : (W >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (n >= 2)) (PreH10 : (0 <= ((n * W ) + k ))) (PreH11 : (((n * W ) + k ) < ((n + 1 ) * W ))) (PreH12 : (j > k)) (PreH13 : (W = (k + 1 ))) (PreH14 : (2 <= n)) (PreH15 : (n <= 200000)) (PreH16 : (2 <= k)) (PreH17 : (k <= (Zmin (n) (10)))) (PreH18 : (0 <= ((n + 1 ) * W ))) (PreH19 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH20 : (2 <= j)) (PreH21 : (j <= (k + 1 ))) (PreH22 : (P082ColumnsState n k j dl pl )) (PreH23 : (P082SemanticColumns n k j dl pl )),
  ((((n - 2 ) * (k + 1 ) ) + k ) < ((n + 1 ) * (k + 1 ) ))
.

Definition solver_entail_wit_15_split_goal_2 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z)  (PreH1 : ((Znth ((n * W ) + k ) dl 0) <= INT64_MAX)) (PreH2 : ((Znth ((n * W ) + k ) dl 0) >= INT64_MIN)) (PreH3 : (k <= INT_MAX)) (PreH4 : (W <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (k >= INT_MIN)) (PreH7 : (W >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (n >= 2)) (PreH10 : (0 <= ((n * W ) + k ))) (PreH11 : (((n * W ) + k ) < ((n + 1 ) * W ))) (PreH12 : (j > k)) (PreH13 : (W = (k + 1 ))) (PreH14 : (2 <= n)) (PreH15 : (n <= 200000)) (PreH16 : (2 <= k)) (PreH17 : (k <= (Zmin (n) (10)))) (PreH18 : (0 <= ((n + 1 ) * W ))) (PreH19 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH20 : (2 <= j)) (PreH21 : (j <= (k + 1 ))) (PreH22 : (P082ColumnsState n k j dl pl )) (PreH23 : (P082SemanticColumns n k j dl pl )),
  ((((n - 2 ) * (k + 1 ) ) + (k - 1 ) ) < ((n + 1 ) * (k + 1 ) ))
.

Definition solver_entail_wit_16 :=
(
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= (((n - 2 ) * W ) + (k - 1 ) ))) (PreH2 : ((((n - 2 ) * W ) + (k - 1 ) ) < ((n + 1 ) * W ))) (PreH3 : (0 <= (((n - 2 ) * W ) + k ))) (PreH4 : ((((n - 2 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH5 : ((Znth ((n * W ) + k ) dl 0) <= INT64_MAX)) (PreH6 : ((Znth ((n * W ) + k ) dl 0) >= INT64_MIN)) (PreH7 : (n >= 2)) (PreH8 : (0 <= ((n * W ) + k ))) (PreH9 : (((n * W ) + k ) < ((n + 1 ) * W ))) (PreH10 : (j > k)) (PreH11 : (W = (k + 1 ))) (PreH12 : (2 <= n)) (PreH13 : (n <= 200000)) (PreH14 : (2 <= k)) (PreH15 : (k <= (Zmin (n) (10)))) (PreH16 : (0 <= ((n + 1 ) * W ))) (PreH17 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH18 : (2 <= j)) (PreH19 : (j <= (k + 1 ))) (PreH20 : (P082ColumnsState n k j dl pl )) (PreH21 : (P082SemanticColumns n k j dl pl )),
  (Int64Array.full dp ((n + 1 ) * W ) dl )
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
|--
  EX (dl_2: (@list Z))  (pl_2: (@list Z)) ,
  “ (W = (k + 1 )) ”
  &&  “ (P082FinalValue n k dl_2 ((((Znth ((n * W ) + k ) dl 0) + (Znth (((n - 2 ) * W ) + (k - 1 ) ) dl 0) ) + (Znth (((n - 2 ) * W ) + k ) dl 0) ) % ( 998244353 ) ) ) ”
  &&  (Int64Array.full dp ((n + 1 ) * W ) dl_2 )
  **  (Int64Array.full pref ((n + 1 ) * W ) pl_2 )
) \/
(
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z)  (PreH1 : (0 <= (((n - 2 ) * W ) + (k - 1 ) ))) (PreH2 : ((((n - 2 ) * W ) + (k - 1 ) ) < ((n + 1 ) * W ))) (PreH3 : (0 <= (((n - 2 ) * W ) + k ))) (PreH4 : ((((n - 2 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH5 : ((Znth ((n * W ) + k ) dl 0) <= INT64_MAX)) (PreH6 : ((Znth ((n * W ) + k ) dl 0) >= INT64_MIN)) (PreH7 : (n >= 2)) (PreH8 : (0 <= ((n * W ) + k ))) (PreH9 : (((n * W ) + k ) < ((n + 1 ) * W ))) (PreH10 : (j > k)) (PreH11 : (W = (k + 1 ))) (PreH12 : (2 <= n)) (PreH13 : (n <= 200000)) (PreH14 : (2 <= k)) (PreH15 : (k <= (Zmin (n) (10)))) (PreH16 : (0 <= ((n + 1 ) * W ))) (PreH17 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH18 : (2 <= j)) (PreH19 : (j <= (k + 1 ))) (PreH20 : (P082ColumnsState n k j dl pl )) (PreH21 : (P082SemanticColumns n k j dl pl )),
  TT && emp 
|--
  “ (P082FinalValue n k dl ((((Znth ((n * (k + 1 ) ) + k ) dl 0) + (Znth (((n - 2 ) * (k + 1 ) ) + (k - 1 ) ) dl 0) ) + (Znth (((n - 2 ) * (k + 1 ) ) + k ) dl 0) ) % ( 998244353 ) ) ) ”
  &&  emp
).

Definition solver_entail_wit_16_split_goal_1 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z)  (PreH1 : (0 <= (((n - 2 ) * W ) + (k - 1 ) ))) (PreH2 : ((((n - 2 ) * W ) + (k - 1 ) ) < ((n + 1 ) * W ))) (PreH3 : (0 <= (((n - 2 ) * W ) + k ))) (PreH4 : ((((n - 2 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH5 : ((Znth ((n * W ) + k ) dl 0) <= INT64_MAX)) (PreH6 : ((Znth ((n * W ) + k ) dl 0) >= INT64_MIN)) (PreH7 : (n >= 2)) (PreH8 : (0 <= ((n * W ) + k ))) (PreH9 : (((n * W ) + k ) < ((n + 1 ) * W ))) (PreH10 : (j > k)) (PreH11 : (W = (k + 1 ))) (PreH12 : (2 <= n)) (PreH13 : (n <= 200000)) (PreH14 : (2 <= k)) (PreH15 : (k <= (Zmin (n) (10)))) (PreH16 : (0 <= ((n + 1 ) * W ))) (PreH17 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH18 : (2 <= j)) (PreH19 : (j <= (k + 1 ))) (PreH20 : (P082ColumnsState n k j dl pl )) (PreH21 : (P082SemanticColumns n k j dl pl )),
  (P082FinalValue n k dl ((((Znth ((n * (k + 1 ) ) + k ) dl 0) + (Znth (((n - 2 ) * (k + 1 ) ) + (k - 1 ) ) dl 0) ) + (Znth (((n - 2 ) * (k + 1 ) ) + k ) dl 0) ) % ( 998244353 ) ) )
.

Definition solver_return_wit_1 :=
(
forall (n: Z) (k: Z) (dl: (@list Z)) (W: Z) (ans: Z)  (PreH1 : (W = (k + 1 ))) (PreH2 : (P082FinalValue n k dl ans )),
  TT && emp 
|--
  “ (Spec n k ans ) ”
  &&  emp
) \/
(
forall (n: Z) (k: Z) (dl: (@list Z)) (W: Z) (ans: Z)  (PreH1 : (W = (k + 1 ))) (PreH2 : (P082FinalValue n k dl ans )),
  TT && emp 
|--
  “ (Spec n k ans ) ”
  &&  emp
).

Definition solver_return_wit_1_split_goal_1 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (W: Z) (ans: Z)  (PreH1 : (W = (k + 1 ))) (PreH2 : (P082FinalValue n k dl ans )),
  (Spec n k ans )
.

Definition solver_partial_solve_wit_1_pure :=
(
forall (n: Z) (k: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (2 <= k)) (PreH5 : (k <= (Zmin (n) (10)))),
  ((( &( "pref" ) )) # Ptr  |->_)
  **  (Int64Array.full retval (unsigned_last_nbits (((n + 1 ) * (k + 1 ) )) (32)) ((@repeat_Z Z) (0) ((unsigned_last_nbits (((n + 1 ) * (k + 1 ) )) (32)))) )
  **  ((( &( "dp" ) )) # Ptr  |-> retval)
  **  ((( &( "W" ) )) # Int  |-> (k + 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (0 <= (unsigned_last_nbits (((n + 1 ) * (k + 1 ) )) (32))) ”
) \/
(
forall (n: Z) (k: Z) (retval: Z)  (PreH1 : (k <= INT_MAX)) (PreH2 : (n <= INT_MAX)) (PreH3 : ((k + 1 ) <= INT_MAX)) (PreH4 : (k >= INT_MIN)) (PreH5 : (n >= INT_MIN)) (PreH6 : ((k + 1 ) >= INT_MIN)) (PreH7 : (retval <> 0)) (PreH8 : (2 <= n)) (PreH9 : (n <= 200000)) (PreH10 : (2 <= k)) (PreH11 : (k <= (Zmin (n) (10)))),
  ((( &( "pref" ) )) # Ptr  |->_)
  **  (Int64Array.full retval (unsigned_last_nbits (((n + 1 ) * (k + 1 ) )) (32)) ((@repeat_Z Z) (0) ((unsigned_last_nbits (((n + 1 ) * (k + 1 ) )) (32)))) )
  **  ((( &( "dp" ) )) # Ptr  |-> retval)
  **  ((( &( "W" ) )) # Int  |-> (k + 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (0 <= (unsigned_last_nbits (((n + 1 ) * (k + 1 ) )) (32))) ”
).

Definition solver_partial_solve_wit_1_pure_split_goal_1 :=
forall (n: Z) (k: Z) (retval: Z)  (PreH1 : (k <= INT_MAX)) (PreH2 : (n <= INT_MAX)) (PreH3 : ((k + 1 ) <= INT_MAX)) (PreH4 : (k >= INT_MIN)) (PreH5 : (n >= INT_MIN)) (PreH6 : ((k + 1 ) >= INT_MIN)) (PreH7 : (retval <> 0)) (PreH8 : (2 <= n)) (PreH9 : (n <= 200000)) (PreH10 : (2 <= k)) (PreH11 : (k <= (Zmin (n) (10)))),
  ((( &( "pref" ) )) # Ptr  |->_)
  **  (Int64Array.full retval (unsigned_last_nbits (((n + 1 ) * (k + 1 ) )) (32)) ((@repeat_Z Z) (0) ((unsigned_last_nbits (((n + 1 ) * (k + 1 ) )) (32)))) )
  **  ((( &( "dp" ) )) # Ptr  |-> retval)
  **  ((( &( "W" ) )) # Int  |-> (k + 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (0 <= (unsigned_last_nbits (((n + 1 ) * (k + 1 ) )) (32))) ”
.

Definition solver_partial_solve_wit_1_aux :=
forall (n: Z) (k: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (2 <= k)) (PreH5 : (k <= (Zmin (n) (10)))),
  (Int64Array.full retval (unsigned_last_nbits (((n + 1 ) * (k + 1 ) )) (32)) ((@repeat_Z Z) (0) ((unsigned_last_nbits (((n + 1 ) * (k + 1 ) )) (32)))) )
|--
  “ (0 <= (unsigned_last_nbits (((n + 1 ) * (k + 1 ) )) (32))) ”
  &&  “ (sizeof(INT64) = sizeof(INT64)) ”
  &&  “ (retval <> 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= (Zmin (n) (10))) ”
  &&  (Int64Array.full retval (unsigned_last_nbits (((n + 1 ) * (k + 1 ) )) (32)) ((@repeat_Z Z) (0) ((unsigned_last_nbits (((n + 1 ) * (k + 1 ) )) (32)))) )
.

Definition solver_partial_solve_wit_1 := solver_partial_solve_wit_1_pure -> solver_partial_solve_wit_1_aux.

Definition solver_partial_solve_wit_2_pure :=
(
forall (n: Z) (k: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (2 <= k)) (PreH4 : (k <= (Zmin (n) (10)))),
  ((( &( "dp" ) )) # Ptr  |->_)
  **  ((( &( "W" ) )) # Int  |-> (k + 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (0 <= (unsigned_last_nbits (((n + 1 ) * (k + 1 ) )) (32))) ”
) \/
(
forall (n: Z) (k: Z)  (PreH1 : (k <= INT_MAX)) (PreH2 : (n <= INT_MAX)) (PreH3 : ((k + 1 ) <= INT_MAX)) (PreH4 : (k >= INT_MIN)) (PreH5 : (n >= INT_MIN)) (PreH6 : ((k + 1 ) >= INT_MIN)) (PreH7 : (2 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (2 <= k)) (PreH10 : (k <= (Zmin (n) (10)))),
  ((( &( "dp" ) )) # Ptr  |->_)
  **  ((( &( "W" ) )) # Int  |-> (k + 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (0 <= (unsigned_last_nbits (((n + 1 ) * (k + 1 ) )) (32))) ”
).

Definition solver_partial_solve_wit_2_pure_split_goal_1 :=
forall (n: Z) (k: Z)  (PreH1 : (k <= INT_MAX)) (PreH2 : (n <= INT_MAX)) (PreH3 : ((k + 1 ) <= INT_MAX)) (PreH4 : (k >= INT_MIN)) (PreH5 : (n >= INT_MIN)) (PreH6 : ((k + 1 ) >= INT_MIN)) (PreH7 : (2 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (2 <= k)) (PreH10 : (k <= (Zmin (n) (10)))),
  ((( &( "dp" ) )) # Ptr  |->_)
  **  ((( &( "W" ) )) # Int  |-> (k + 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (0 <= (unsigned_last_nbits (((n + 1 ) * (k + 1 ) )) (32))) ”
.

Definition solver_partial_solve_wit_2_aux :=
forall (n: Z) (k: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (2 <= k)) (PreH4 : (k <= (Zmin (n) (10)))),
  TT && emp 
|--
  “ (0 <= (unsigned_last_nbits (((n + 1 ) * (k + 1 ) )) (32))) ”
  &&  “ (sizeof(INT64) = sizeof(INT64)) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= (Zmin (n) (10))) ”
  &&  emp
.

Definition solver_partial_solve_wit_2 := solver_partial_solve_wit_2_pure -> solver_partial_solve_wit_2_aux.

Definition solver_partial_solve_wit_3 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= ((i * W ) + 1 ))) (PreH2 : (((i * W ) + 1 ) < ((n + 1 ) * W ))) (PreH3 : (0 <= (((i - 1 ) * W ) + 1 ))) (PreH4 : ((((i - 1 ) * W ) + 1 ) < ((n + 1 ) * W ))) (PreH5 : (k <= INT_MAX)) (PreH6 : (k >= INT_MIN)) (PreH7 : (i <= n)) (PreH8 : (W = (k + 1 ))) (PreH9 : (2 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (2 <= k)) (PreH12 : (k <= (Zmin (n) (10)))) (PreH13 : (0 <= ((n + 1 ) * W ))) (PreH14 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH15 : (1 <= i)) (PreH16 : (i <= (n + 1 ))) (PreH17 : (P082InitState n k i dl pl )) (PreH18 : (P082SemanticInit n k i dl pl )),
  (Int64Array.full dp ((n + 1 ) * W ) dl )
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
|--
  “ (0 <= ((i * W ) + 1 )) ”
  &&  “ (((i * W ) + 1 ) < ((n + 1 ) * W )) ”
  &&  “ (0 <= (((i - 1 ) * W ) + 1 )) ”
  &&  “ ((((i - 1 ) * W ) + 1 ) < ((n + 1 ) * W )) ”
  &&  “ (k <= INT_MAX) ”
  &&  “ (k >= INT_MIN) ”
  &&  “ (i <= n) ”
  &&  “ (W = (k + 1 )) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= (Zmin (n) (10))) ”
  &&  “ (0 <= ((n + 1 ) * W )) ”
  &&  “ (((n + 1 ) * W ) <= UINT_MAX) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= (n + 1 )) ”
  &&  “ (P082InitState n k i dl pl ) ”
  &&  “ (P082SemanticInit n k i dl pl ) ”
  &&  (((dp + (((i * W ) + 1 ) * sizeof(INT64)))) # Int64  |->_)
  **  (Int64Array.missing_i dp ((i * W ) + 1 ) 0 ((n + 1 ) * W ) dl )
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
.

Definition solver_partial_solve_wit_4 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= ((i * W ) + 1 ))) (PreH2 : (((i * W ) + 1 ) < ((n + 1 ) * W ))) (PreH3 : (0 <= (((i - 1 ) * W ) + 1 ))) (PreH4 : ((((i - 1 ) * W ) + 1 ) < ((n + 1 ) * W ))) (PreH5 : (k <= INT_MAX)) (PreH6 : (k >= INT_MIN)) (PreH7 : (i <= n)) (PreH8 : (W = (k + 1 ))) (PreH9 : (2 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (2 <= k)) (PreH12 : (k <= (Zmin (n) (10)))) (PreH13 : (0 <= ((n + 1 ) * W ))) (PreH14 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH15 : (1 <= i)) (PreH16 : (i <= (n + 1 ))) (PreH17 : (P082InitState n k i dl pl )) (PreH18 : (P082SemanticInit n k i dl pl )),
  (Int64Array.full dp ((n + 1 ) * W ) ((@replace_Znth Z) (((i * W ) + 1 )) (1) (dl)) )
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
|--
  “ (0 <= ((i * W ) + 1 )) ”
  &&  “ (((i * W ) + 1 ) < ((n + 1 ) * W )) ”
  &&  “ (0 <= (((i - 1 ) * W ) + 1 )) ”
  &&  “ ((((i - 1 ) * W ) + 1 ) < ((n + 1 ) * W )) ”
  &&  “ (k <= INT_MAX) ”
  &&  “ (k >= INT_MIN) ”
  &&  “ (i <= n) ”
  &&  “ (W = (k + 1 )) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= (Zmin (n) (10))) ”
  &&  “ (0 <= ((n + 1 ) * W )) ”
  &&  “ (((n + 1 ) * W ) <= UINT_MAX) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= (n + 1 )) ”
  &&  “ (P082InitState n k i dl pl ) ”
  &&  “ (P082SemanticInit n k i dl pl ) ”
  &&  (((pref + ((((i - 1 ) * W ) + 1 ) * sizeof(INT64)))) # Int64  |-> (Znth (((i - 1 ) * W ) + 1 ) pl 0))
  **  (Int64Array.missing_i pref (((i - 1 ) * W ) + 1 ) 0 ((n + 1 ) * W ) pl )
  **  (Int64Array.full dp ((n + 1 ) * W ) ((@replace_Znth Z) (((i * W ) + 1 )) (1) (dl)) )
.

Definition solver_partial_solve_wit_5 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= ((i * W ) + 1 ))) (PreH2 : (((i * W ) + 1 ) < ((n + 1 ) * W ))) (PreH3 : (0 <= (((i - 1 ) * W ) + 1 ))) (PreH4 : ((((i - 1 ) * W ) + 1 ) < ((n + 1 ) * W ))) (PreH5 : (k <= INT_MAX)) (PreH6 : (k >= INT_MIN)) (PreH7 : (i <= n)) (PreH8 : (W = (k + 1 ))) (PreH9 : (2 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (2 <= k)) (PreH12 : (k <= (Zmin (n) (10)))) (PreH13 : (0 <= ((n + 1 ) * W ))) (PreH14 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH15 : (1 <= i)) (PreH16 : (i <= (n + 1 ))) (PreH17 : (P082InitState n k i dl pl )) (PreH18 : (P082SemanticInit n k i dl pl )),
  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  (Int64Array.full dp ((n + 1 ) * W ) ((@replace_Znth Z) (((i * W ) + 1 )) (1) (dl)) )
|--
  “ (0 <= ((i * W ) + 1 )) ”
  &&  “ (((i * W ) + 1 ) < ((n + 1 ) * W )) ”
  &&  “ (0 <= (((i - 1 ) * W ) + 1 )) ”
  &&  “ ((((i - 1 ) * W ) + 1 ) < ((n + 1 ) * W )) ”
  &&  “ (k <= INT_MAX) ”
  &&  “ (k >= INT_MIN) ”
  &&  “ (i <= n) ”
  &&  “ (W = (k + 1 )) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= (Zmin (n) (10))) ”
  &&  “ (0 <= ((n + 1 ) * W )) ”
  &&  “ (((n + 1 ) * W ) <= UINT_MAX) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= (n + 1 )) ”
  &&  “ (P082InitState n k i dl pl ) ”
  &&  “ (P082SemanticInit n k i dl pl ) ”
  &&  (((pref + (((i * W ) + 1 ) * sizeof(INT64)))) # Int64  |->_)
  **  (Int64Array.missing_i pref ((i * W ) + 1 ) 0 ((n + 1 ) * W ) pl )
  **  (Int64Array.full dp ((n + 1 ) * W ) ((@replace_Znth Z) (((i * W ) + 1 )) (1) (dl)) )
.

Definition solver_partial_solve_wit_6 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH2 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH3 : (k <= INT_MAX)) (PreH4 : (k >= INT_MIN)) (PreH5 : (i <= n)) (PreH6 : (W = (k + 1 ))) (PreH7 : (2 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (2 <= k)) (PreH10 : (k <= (Zmin (n) (10)))) (PreH11 : (0 <= ((n + 1 ) * W ))) (PreH12 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH13 : (2 <= j)) (PreH14 : (j <= k)) (PreH15 : (1 <= i)) (PreH16 : (i <= (n + 1 ))) (PreH17 : (P082ColumnProgress n k j i dl pl )) (PreH18 : (P082SemanticProgress n k j i dl pl )),
  (Int64Array.full dp ((n + 1 ) * W ) dl )
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
|--
  “ (0 <= (((i - 1 ) * W ) + (j - 1 ) )) ”
  &&  “ ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W )) ”
  &&  “ (k <= INT_MAX) ”
  &&  “ (k >= INT_MIN) ”
  &&  “ (i <= n) ”
  &&  “ (W = (k + 1 )) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= (Zmin (n) (10))) ”
  &&  “ (0 <= ((n + 1 ) * W )) ”
  &&  “ (((n + 1 ) * W ) <= UINT_MAX) ”
  &&  “ (2 <= j) ”
  &&  “ (j <= k) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= (n + 1 )) ”
  &&  “ (P082ColumnProgress n k j i dl pl ) ”
  &&  “ (P082SemanticProgress n k j i dl pl ) ”
  &&  (((pref + ((((i - 1 ) * W ) + (j - 1 ) ) * sizeof(INT64)))) # Int64  |-> (Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0))
  **  (Int64Array.missing_i pref (((i - 1 ) * W ) + (j - 1 ) ) 0 ((n + 1 ) * W ) pl )
  **  (Int64Array.full dp ((n + 1 ) * W ) dl )
.

Definition solver_partial_solve_wit_7 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= (((i - 2 ) * W ) + (j - 1 ) ))) (PreH2 : ((((i - 2 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH3 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH4 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH5 : (i >= 3)) (PreH6 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH7 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH8 : (k <= INT_MAX)) (PreH9 : (k >= INT_MIN)) (PreH10 : (i <= n)) (PreH11 : (W = (k + 1 ))) (PreH12 : (2 <= n)) (PreH13 : (n <= 200000)) (PreH14 : (2 <= k)) (PreH15 : (k <= (Zmin (n) (10)))) (PreH16 : (0 <= ((n + 1 ) * W ))) (PreH17 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH18 : (2 <= j)) (PreH19 : (j <= k)) (PreH20 : (1 <= i)) (PreH21 : (i <= (n + 1 ))) (PreH22 : (P082ColumnProgress n k j i dl pl )) (PreH23 : (P082SemanticProgress n k j i dl pl )),
  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  (Int64Array.full dp ((n + 1 ) * W ) dl )
|--
  “ (0 <= (((i - 2 ) * W ) + (j - 1 ) )) ”
  &&  “ ((((i - 2 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W )) ”
  &&  “ ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX) ”
  &&  “ ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN) ”
  &&  “ (i >= 3) ”
  &&  “ (0 <= (((i - 1 ) * W ) + (j - 1 ) )) ”
  &&  “ ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W )) ”
  &&  “ (k <= INT_MAX) ”
  &&  “ (k >= INT_MIN) ”
  &&  “ (i <= n) ”
  &&  “ (W = (k + 1 )) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= (Zmin (n) (10))) ”
  &&  “ (0 <= ((n + 1 ) * W )) ”
  &&  “ (((n + 1 ) * W ) <= UINT_MAX) ”
  &&  “ (2 <= j) ”
  &&  “ (j <= k) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= (n + 1 )) ”
  &&  “ (P082ColumnProgress n k j i dl pl ) ”
  &&  “ (P082SemanticProgress n k j i dl pl ) ”
  &&  (((dp + ((((i - 2 ) * W ) + (j - 1 ) ) * sizeof(INT64)))) # Int64  |-> (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0))
  **  (Int64Array.missing_i dp (((i - 2 ) * W ) + (j - 1 ) ) 0 ((n + 1 ) * W ) dl )
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
.

Definition solver_partial_solve_wit_8 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= (((i - 1 ) * W ) + k ))) (PreH2 : ((((i - 1 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH3 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) <= INT64_MAX)) (PreH4 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) >= INT64_MIN)) (PreH5 : (j <= INT_MAX)) (PreH6 : (j >= INT_MIN)) (PreH7 : (j = k)) (PreH8 : (0 <= (((i - 2 ) * W ) + (j - 1 ) ))) (PreH9 : ((((i - 2 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH10 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH11 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH12 : (i >= 3)) (PreH13 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH14 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH15 : (k <= INT_MAX)) (PreH16 : (k >= INT_MIN)) (PreH17 : (i <= n)) (PreH18 : (W = (k + 1 ))) (PreH19 : (2 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (2 <= k)) (PreH22 : (k <= (Zmin (n) (10)))) (PreH23 : (0 <= ((n + 1 ) * W ))) (PreH24 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH25 : (2 <= j)) (PreH26 : (j <= k)) (PreH27 : (1 <= i)) (PreH28 : (i <= (n + 1 ))) (PreH29 : (P082ColumnProgress n k j i dl pl )) (PreH30 : (P082SemanticProgress n k j i dl pl )),
  (Int64Array.full dp ((n + 1 ) * W ) dl )
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
|--
  “ (0 <= (((i - 1 ) * W ) + k )) ”
  &&  “ ((((i - 1 ) * W ) + k ) < ((n + 1 ) * W )) ”
  &&  “ (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) <= INT64_MAX) ”
  &&  “ (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) >= INT64_MIN) ”
  &&  “ (j <= INT_MAX) ”
  &&  “ (j >= INT_MIN) ”
  &&  “ (j = k) ”
  &&  “ (0 <= (((i - 2 ) * W ) + (j - 1 ) )) ”
  &&  “ ((((i - 2 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W )) ”
  &&  “ ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX) ”
  &&  “ ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN) ”
  &&  “ (i >= 3) ”
  &&  “ (0 <= (((i - 1 ) * W ) + (j - 1 ) )) ”
  &&  “ ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W )) ”
  &&  “ (k <= INT_MAX) ”
  &&  “ (k >= INT_MIN) ”
  &&  “ (i <= n) ”
  &&  “ (W = (k + 1 )) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= (Zmin (n) (10))) ”
  &&  “ (0 <= ((n + 1 ) * W )) ”
  &&  “ (((n + 1 ) * W ) <= UINT_MAX) ”
  &&  “ (2 <= j) ”
  &&  “ (j <= k) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= (n + 1 )) ”
  &&  “ (P082ColumnProgress n k j i dl pl ) ”
  &&  “ (P082SemanticProgress n k j i dl pl ) ”
  &&  (((pref + ((((i - 1 ) * W ) + k ) * sizeof(INT64)))) # Int64  |-> (Znth (((i - 1 ) * W ) + k ) pl 0))
  **  (Int64Array.missing_i pref (((i - 1 ) * W ) + k ) 0 ((n + 1 ) * W ) pl )
  **  (Int64Array.full dp ((n + 1 ) * W ) dl )
.

Definition solver_partial_solve_wit_9 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= (((i - 1 ) * W ) + k ))) (PreH2 : ((((i - 1 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH3 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH4 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH5 : (j <= INT_MAX)) (PreH6 : (j >= INT_MIN)) (PreH7 : (j = k)) (PreH8 : (i < 3)) (PreH9 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH10 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH11 : (k <= INT_MAX)) (PreH12 : (k >= INT_MIN)) (PreH13 : (i <= n)) (PreH14 : (W = (k + 1 ))) (PreH15 : (2 <= n)) (PreH16 : (n <= 200000)) (PreH17 : (2 <= k)) (PreH18 : (k <= (Zmin (n) (10)))) (PreH19 : (0 <= ((n + 1 ) * W ))) (PreH20 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH21 : (2 <= j)) (PreH22 : (j <= k)) (PreH23 : (1 <= i)) (PreH24 : (i <= (n + 1 ))) (PreH25 : (P082ColumnProgress n k j i dl pl )) (PreH26 : (P082SemanticProgress n k j i dl pl )),
  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  (Int64Array.full dp ((n + 1 ) * W ) dl )
|--
  “ (0 <= (((i - 1 ) * W ) + k )) ”
  &&  “ ((((i - 1 ) * W ) + k ) < ((n + 1 ) * W )) ”
  &&  “ ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX) ”
  &&  “ ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN) ”
  &&  “ (j <= INT_MAX) ”
  &&  “ (j >= INT_MIN) ”
  &&  “ (j = k) ”
  &&  “ (i < 3) ”
  &&  “ (0 <= (((i - 1 ) * W ) + (j - 1 ) )) ”
  &&  “ ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W )) ”
  &&  “ (k <= INT_MAX) ”
  &&  “ (k >= INT_MIN) ”
  &&  “ (i <= n) ”
  &&  “ (W = (k + 1 )) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= (Zmin (n) (10))) ”
  &&  “ (0 <= ((n + 1 ) * W )) ”
  &&  “ (((n + 1 ) * W ) <= UINT_MAX) ”
  &&  “ (2 <= j) ”
  &&  “ (j <= k) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= (n + 1 )) ”
  &&  “ (P082ColumnProgress n k j i dl pl ) ”
  &&  “ (P082SemanticProgress n k j i dl pl ) ”
  &&  (((pref + ((((i - 1 ) * W ) + k ) * sizeof(INT64)))) # Int64  |-> (Znth (((i - 1 ) * W ) + k ) pl 0))
  **  (Int64Array.missing_i pref (((i - 1 ) * W ) + k ) 0 ((n + 1 ) * W ) pl )
  **  (Int64Array.full dp ((n + 1 ) * W ) dl )
.

Definition solver_partial_solve_wit_10 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= (((i - 2 ) * W ) + k ))) (PreH2 : ((((i - 2 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH3 : ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) <= INT64_MAX)) (PreH4 : ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) >= INT64_MIN)) (PreH5 : (i >= 3)) (PreH6 : (0 <= (((i - 1 ) * W ) + k ))) (PreH7 : ((((i - 1 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH8 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) <= INT64_MAX)) (PreH9 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) >= INT64_MIN)) (PreH10 : (j <= INT_MAX)) (PreH11 : (j >= INT_MIN)) (PreH12 : (j = k)) (PreH13 : (0 <= (((i - 2 ) * W ) + (j - 1 ) ))) (PreH14 : ((((i - 2 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH15 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH16 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH17 : (i >= 3)) (PreH18 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH19 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH20 : (k <= INT_MAX)) (PreH21 : (k >= INT_MIN)) (PreH22 : (i <= n)) (PreH23 : (W = (k + 1 ))) (PreH24 : (2 <= n)) (PreH25 : (n <= 200000)) (PreH26 : (2 <= k)) (PreH27 : (k <= (Zmin (n) (10)))) (PreH28 : (0 <= ((n + 1 ) * W ))) (PreH29 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH30 : (2 <= j)) (PreH31 : (j <= k)) (PreH32 : (1 <= i)) (PreH33 : (i <= (n + 1 ))) (PreH34 : (P082ColumnProgress n k j i dl pl )) (PreH35 : (P082SemanticProgress n k j i dl pl )),
  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  (Int64Array.full dp ((n + 1 ) * W ) dl )
|--
  “ (0 <= (((i - 2 ) * W ) + k )) ”
  &&  “ ((((i - 2 ) * W ) + k ) < ((n + 1 ) * W )) ”
  &&  “ ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) <= INT64_MAX) ”
  &&  “ ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) >= INT64_MIN) ”
  &&  “ (i >= 3) ”
  &&  “ (0 <= (((i - 1 ) * W ) + k )) ”
  &&  “ ((((i - 1 ) * W ) + k ) < ((n + 1 ) * W )) ”
  &&  “ (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) <= INT64_MAX) ”
  &&  “ (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) >= INT64_MIN) ”
  &&  “ (j <= INT_MAX) ”
  &&  “ (j >= INT_MIN) ”
  &&  “ (j = k) ”
  &&  “ (0 <= (((i - 2 ) * W ) + (j - 1 ) )) ”
  &&  “ ((((i - 2 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W )) ”
  &&  “ ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX) ”
  &&  “ ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN) ”
  &&  “ (i >= 3) ”
  &&  “ (0 <= (((i - 1 ) * W ) + (j - 1 ) )) ”
  &&  “ ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W )) ”
  &&  “ (k <= INT_MAX) ”
  &&  “ (k >= INT_MIN) ”
  &&  “ (i <= n) ”
  &&  “ (W = (k + 1 )) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= (Zmin (n) (10))) ”
  &&  “ (0 <= ((n + 1 ) * W )) ”
  &&  “ (((n + 1 ) * W ) <= UINT_MAX) ”
  &&  “ (2 <= j) ”
  &&  “ (j <= k) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= (n + 1 )) ”
  &&  “ (P082ColumnProgress n k j i dl pl ) ”
  &&  “ (P082SemanticProgress n k j i dl pl ) ”
  &&  (((dp + ((((i - 2 ) * W ) + k ) * sizeof(INT64)))) # Int64  |-> (Znth (((i - 2 ) * W ) + k ) dl 0))
  **  (Int64Array.missing_i dp (((i - 2 ) * W ) + k ) 0 ((n + 1 ) * W ) dl )
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
.

Definition solver_partial_solve_wit_11 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= ((i * W ) + j ))) (PreH2 : (((i * W ) + j ) < ((n + 1 ) * W ))) (PreH3 : (((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ) <= INT64_MAX)) (PreH4 : (((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ) >= INT64_MIN)) (PreH5 : (0 <= (((i - 2 ) * W ) + k ))) (PreH6 : ((((i - 2 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH7 : ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) <= INT64_MAX)) (PreH8 : ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) >= INT64_MIN)) (PreH9 : (i >= 3)) (PreH10 : (0 <= (((i - 1 ) * W ) + k ))) (PreH11 : ((((i - 1 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH12 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) <= INT64_MAX)) (PreH13 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) >= INT64_MIN)) (PreH14 : (j <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (j = k)) (PreH17 : (0 <= (((i - 2 ) * W ) + (j - 1 ) ))) (PreH18 : ((((i - 2 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH19 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH20 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH21 : (i >= 3)) (PreH22 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH23 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH24 : (k <= INT_MAX)) (PreH25 : (k >= INT_MIN)) (PreH26 : (i <= n)) (PreH27 : (W = (k + 1 ))) (PreH28 : (2 <= n)) (PreH29 : (n <= 200000)) (PreH30 : (2 <= k)) (PreH31 : (k <= (Zmin (n) (10)))) (PreH32 : (0 <= ((n + 1 ) * W ))) (PreH33 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH34 : (2 <= j)) (PreH35 : (j <= k)) (PreH36 : (1 <= i)) (PreH37 : (i <= (n + 1 ))) (PreH38 : (P082ColumnProgress n k j i dl pl )) (PreH39 : (P082SemanticProgress n k j i dl pl )),
  (Int64Array.full dp ((n + 1 ) * W ) dl )
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
|--
  “ (0 <= ((i * W ) + j )) ”
  &&  “ (((i * W ) + j ) < ((n + 1 ) * W )) ”
  &&  “ (((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ) <= INT64_MAX) ”
  &&  “ (((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ) >= INT64_MIN) ”
  &&  “ (0 <= (((i - 2 ) * W ) + k )) ”
  &&  “ ((((i - 2 ) * W ) + k ) < ((n + 1 ) * W )) ”
  &&  “ ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) <= INT64_MAX) ”
  &&  “ ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) >= INT64_MIN) ”
  &&  “ (i >= 3) ”
  &&  “ (0 <= (((i - 1 ) * W ) + k )) ”
  &&  “ ((((i - 1 ) * W ) + k ) < ((n + 1 ) * W )) ”
  &&  “ (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) <= INT64_MAX) ”
  &&  “ (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) >= INT64_MIN) ”
  &&  “ (j <= INT_MAX) ”
  &&  “ (j >= INT_MIN) ”
  &&  “ (j = k) ”
  &&  “ (0 <= (((i - 2 ) * W ) + (j - 1 ) )) ”
  &&  “ ((((i - 2 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W )) ”
  &&  “ ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX) ”
  &&  “ ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN) ”
  &&  “ (i >= 3) ”
  &&  “ (0 <= (((i - 1 ) * W ) + (j - 1 ) )) ”
  &&  “ ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W )) ”
  &&  “ (k <= INT_MAX) ”
  &&  “ (k >= INT_MIN) ”
  &&  “ (i <= n) ”
  &&  “ (W = (k + 1 )) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= (Zmin (n) (10))) ”
  &&  “ (0 <= ((n + 1 ) * W )) ”
  &&  “ (((n + 1 ) * W ) <= UINT_MAX) ”
  &&  “ (2 <= j) ”
  &&  “ (j <= k) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= (n + 1 )) ”
  &&  “ (P082ColumnProgress n k j i dl pl ) ”
  &&  “ (P082SemanticProgress n k j i dl pl ) ”
  &&  (((dp + (((i * W ) + j ) * sizeof(INT64)))) # Int64  |->_)
  **  (Int64Array.missing_i dp ((i * W ) + j ) 0 ((n + 1 ) * W ) dl )
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
.

Definition solver_partial_solve_wit_12 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= ((i * W ) + j ))) (PreH2 : (((i * W ) + j ) < ((n + 1 ) * W ))) (PreH3 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) <= INT64_MAX)) (PreH4 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) >= INT64_MIN)) (PreH5 : (i < 3)) (PreH6 : (0 <= (((i - 1 ) * W ) + k ))) (PreH7 : ((((i - 1 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH8 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH9 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH10 : (j <= INT_MAX)) (PreH11 : (j >= INT_MIN)) (PreH12 : (j = k)) (PreH13 : (i < 3)) (PreH14 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH15 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH16 : (k <= INT_MAX)) (PreH17 : (k >= INT_MIN)) (PreH18 : (i <= n)) (PreH19 : (W = (k + 1 ))) (PreH20 : (2 <= n)) (PreH21 : (n <= 200000)) (PreH22 : (2 <= k)) (PreH23 : (k <= (Zmin (n) (10)))) (PreH24 : (0 <= ((n + 1 ) * W ))) (PreH25 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH26 : (2 <= j)) (PreH27 : (j <= k)) (PreH28 : (1 <= i)) (PreH29 : (i <= (n + 1 ))) (PreH30 : (P082ColumnProgress n k j i dl pl )) (PreH31 : (P082SemanticProgress n k j i dl pl )),
  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  (Int64Array.full dp ((n + 1 ) * W ) dl )
|--
  “ (0 <= ((i * W ) + j )) ”
  &&  “ (((i * W ) + j ) < ((n + 1 ) * W )) ”
  &&  “ (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) <= INT64_MAX) ”
  &&  “ (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) >= INT64_MIN) ”
  &&  “ (i < 3) ”
  &&  “ (0 <= (((i - 1 ) * W ) + k )) ”
  &&  “ ((((i - 1 ) * W ) + k ) < ((n + 1 ) * W )) ”
  &&  “ ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX) ”
  &&  “ ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN) ”
  &&  “ (j <= INT_MAX) ”
  &&  “ (j >= INT_MIN) ”
  &&  “ (j = k) ”
  &&  “ (i < 3) ”
  &&  “ (0 <= (((i - 1 ) * W ) + (j - 1 ) )) ”
  &&  “ ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W )) ”
  &&  “ (k <= INT_MAX) ”
  &&  “ (k >= INT_MIN) ”
  &&  “ (i <= n) ”
  &&  “ (W = (k + 1 )) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= (Zmin (n) (10))) ”
  &&  “ (0 <= ((n + 1 ) * W )) ”
  &&  “ (((n + 1 ) * W ) <= UINT_MAX) ”
  &&  “ (2 <= j) ”
  &&  “ (j <= k) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= (n + 1 )) ”
  &&  “ (P082ColumnProgress n k j i dl pl ) ”
  &&  “ (P082SemanticProgress n k j i dl pl ) ”
  &&  (((dp + (((i * W ) + j ) * sizeof(INT64)))) # Int64  |->_)
  **  (Int64Array.missing_i dp ((i * W ) + j ) 0 ((n + 1 ) * W ) dl )
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
.

Definition solver_partial_solve_wit_13 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= ((i * W ) + j ))) (PreH2 : (((i * W ) + j ) < ((n + 1 ) * W ))) (PreH3 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) <= INT64_MAX)) (PreH4 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) >= INT64_MIN)) (PreH5 : (j <> k)) (PreH6 : (0 <= (((i - 2 ) * W ) + (j - 1 ) ))) (PreH7 : ((((i - 2 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH8 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH9 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH10 : (i >= 3)) (PreH11 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH12 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH13 : (k <= INT_MAX)) (PreH14 : (k >= INT_MIN)) (PreH15 : (i <= n)) (PreH16 : (W = (k + 1 ))) (PreH17 : (2 <= n)) (PreH18 : (n <= 200000)) (PreH19 : (2 <= k)) (PreH20 : (k <= (Zmin (n) (10)))) (PreH21 : (0 <= ((n + 1 ) * W ))) (PreH22 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH23 : (2 <= j)) (PreH24 : (j <= k)) (PreH25 : (1 <= i)) (PreH26 : (i <= (n + 1 ))) (PreH27 : (P082ColumnProgress n k j i dl pl )) (PreH28 : (P082SemanticProgress n k j i dl pl )),
  (Int64Array.full dp ((n + 1 ) * W ) dl )
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
|--
  “ (0 <= ((i * W ) + j )) ”
  &&  “ (((i * W ) + j ) < ((n + 1 ) * W )) ”
  &&  “ (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) <= INT64_MAX) ”
  &&  “ (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) >= INT64_MIN) ”
  &&  “ (j <> k) ”
  &&  “ (0 <= (((i - 2 ) * W ) + (j - 1 ) )) ”
  &&  “ ((((i - 2 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W )) ”
  &&  “ ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX) ”
  &&  “ ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN) ”
  &&  “ (i >= 3) ”
  &&  “ (0 <= (((i - 1 ) * W ) + (j - 1 ) )) ”
  &&  “ ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W )) ”
  &&  “ (k <= INT_MAX) ”
  &&  “ (k >= INT_MIN) ”
  &&  “ (i <= n) ”
  &&  “ (W = (k + 1 )) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= (Zmin (n) (10))) ”
  &&  “ (0 <= ((n + 1 ) * W )) ”
  &&  “ (((n + 1 ) * W ) <= UINT_MAX) ”
  &&  “ (2 <= j) ”
  &&  “ (j <= k) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= (n + 1 )) ”
  &&  “ (P082ColumnProgress n k j i dl pl ) ”
  &&  “ (P082SemanticProgress n k j i dl pl ) ”
  &&  (((dp + (((i * W ) + j ) * sizeof(INT64)))) # Int64  |->_)
  **  (Int64Array.missing_i dp ((i * W ) + j ) 0 ((n + 1 ) * W ) dl )
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
.

Definition solver_partial_solve_wit_14 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= ((i * W ) + j ))) (PreH2 : (((i * W ) + j ) < ((n + 1 ) * W ))) (PreH3 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH4 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH5 : (j <> k)) (PreH6 : (i < 3)) (PreH7 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH8 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH9 : (k <= INT_MAX)) (PreH10 : (k >= INT_MIN)) (PreH11 : (i <= n)) (PreH12 : (W = (k + 1 ))) (PreH13 : (2 <= n)) (PreH14 : (n <= 200000)) (PreH15 : (2 <= k)) (PreH16 : (k <= (Zmin (n) (10)))) (PreH17 : (0 <= ((n + 1 ) * W ))) (PreH18 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH19 : (2 <= j)) (PreH20 : (j <= k)) (PreH21 : (1 <= i)) (PreH22 : (i <= (n + 1 ))) (PreH23 : (P082ColumnProgress n k j i dl pl )) (PreH24 : (P082SemanticProgress n k j i dl pl )),
  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  (Int64Array.full dp ((n + 1 ) * W ) dl )
|--
  “ (0 <= ((i * W ) + j )) ”
  &&  “ (((i * W ) + j ) < ((n + 1 ) * W )) ”
  &&  “ ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX) ”
  &&  “ ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN) ”
  &&  “ (j <> k) ”
  &&  “ (i < 3) ”
  &&  “ (0 <= (((i - 1 ) * W ) + (j - 1 ) )) ”
  &&  “ ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W )) ”
  &&  “ (k <= INT_MAX) ”
  &&  “ (k >= INT_MIN) ”
  &&  “ (i <= n) ”
  &&  “ (W = (k + 1 )) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= (Zmin (n) (10))) ”
  &&  “ (0 <= ((n + 1 ) * W )) ”
  &&  “ (((n + 1 ) * W ) <= UINT_MAX) ”
  &&  “ (2 <= j) ”
  &&  “ (j <= k) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= (n + 1 )) ”
  &&  “ (P082ColumnProgress n k j i dl pl ) ”
  &&  “ (P082SemanticProgress n k j i dl pl ) ”
  &&  (((dp + (((i * W ) + j ) * sizeof(INT64)))) # Int64  |->_)
  **  (Int64Array.missing_i dp ((i * W ) + j ) 0 ((n + 1 ) * W ) dl )
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
.

Definition solver_partial_solve_wit_15 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= (((i - 1 ) * W ) + j ))) (PreH2 : ((((i - 1 ) * W ) + j ) < ((n + 1 ) * W ))) (PreH3 : (0 <= ((i * W ) + j ))) (PreH4 : (((i * W ) + j ) < ((n + 1 ) * W ))) (PreH5 : (((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ) <= INT64_MAX)) (PreH6 : (((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ) >= INT64_MIN)) (PreH7 : (0 <= (((i - 2 ) * W ) + k ))) (PreH8 : ((((i - 2 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH9 : ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) <= INT64_MAX)) (PreH10 : ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) >= INT64_MIN)) (PreH11 : (i >= 3)) (PreH12 : (0 <= (((i - 1 ) * W ) + k ))) (PreH13 : ((((i - 1 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH14 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) <= INT64_MAX)) (PreH15 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) >= INT64_MIN)) (PreH16 : (j <= INT_MAX)) (PreH17 : (j >= INT_MIN)) (PreH18 : (j = k)) (PreH19 : (0 <= (((i - 2 ) * W ) + (j - 1 ) ))) (PreH20 : ((((i - 2 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH21 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH22 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH23 : (i >= 3)) (PreH24 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH25 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH26 : (k <= INT_MAX)) (PreH27 : (k >= INT_MIN)) (PreH28 : (i <= n)) (PreH29 : (W = (k + 1 ))) (PreH30 : (2 <= n)) (PreH31 : (n <= 200000)) (PreH32 : (2 <= k)) (PreH33 : (k <= (Zmin (n) (10)))) (PreH34 : (0 <= ((n + 1 ) * W ))) (PreH35 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH36 : (2 <= j)) (PreH37 : (j <= k)) (PreH38 : (1 <= i)) (PreH39 : (i <= (n + 1 ))) (PreH40 : (P082ColumnProgress n k j i dl pl )) (PreH41 : (P082SemanticProgress n k j i dl pl )),
  (Int64Array.full dp ((n + 1 ) * W ) ((@replace_Znth Z) (((i * W ) + j )) ((((((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) )
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
|--
  “ (0 <= (((i - 1 ) * W ) + j )) ”
  &&  “ ((((i - 1 ) * W ) + j ) < ((n + 1 ) * W )) ”
  &&  “ (0 <= ((i * W ) + j )) ”
  &&  “ (((i * W ) + j ) < ((n + 1 ) * W )) ”
  &&  “ (((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ) <= INT64_MAX) ”
  &&  “ (((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ) >= INT64_MIN) ”
  &&  “ (0 <= (((i - 2 ) * W ) + k )) ”
  &&  “ ((((i - 2 ) * W ) + k ) < ((n + 1 ) * W )) ”
  &&  “ ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) <= INT64_MAX) ”
  &&  “ ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) >= INT64_MIN) ”
  &&  “ (i >= 3) ”
  &&  “ (0 <= (((i - 1 ) * W ) + k )) ”
  &&  “ ((((i - 1 ) * W ) + k ) < ((n + 1 ) * W )) ”
  &&  “ (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) <= INT64_MAX) ”
  &&  “ (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) >= INT64_MIN) ”
  &&  “ (j <= INT_MAX) ”
  &&  “ (j >= INT_MIN) ”
  &&  “ (j = k) ”
  &&  “ (0 <= (((i - 2 ) * W ) + (j - 1 ) )) ”
  &&  “ ((((i - 2 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W )) ”
  &&  “ ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX) ”
  &&  “ ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN) ”
  &&  “ (i >= 3) ”
  &&  “ (0 <= (((i - 1 ) * W ) + (j - 1 ) )) ”
  &&  “ ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W )) ”
  &&  “ (k <= INT_MAX) ”
  &&  “ (k >= INT_MIN) ”
  &&  “ (i <= n) ”
  &&  “ (W = (k + 1 )) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= (Zmin (n) (10))) ”
  &&  “ (0 <= ((n + 1 ) * W )) ”
  &&  “ (((n + 1 ) * W ) <= UINT_MAX) ”
  &&  “ (2 <= j) ”
  &&  “ (j <= k) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= (n + 1 )) ”
  &&  “ (P082ColumnProgress n k j i dl pl ) ”
  &&  “ (P082SemanticProgress n k j i dl pl ) ”
  &&  (((pref + ((((i - 1 ) * W ) + j ) * sizeof(INT64)))) # Int64  |-> (Znth (((i - 1 ) * W ) + j ) pl 0))
  **  (Int64Array.missing_i pref (((i - 1 ) * W ) + j ) 0 ((n + 1 ) * W ) pl )
  **  (Int64Array.full dp ((n + 1 ) * W ) ((@replace_Znth Z) (((i * W ) + j )) ((((((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) )
.

Definition solver_partial_solve_wit_16 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= (((i - 1 ) * W ) + j ))) (PreH2 : ((((i - 1 ) * W ) + j ) < ((n + 1 ) * W ))) (PreH3 : (0 <= ((i * W ) + j ))) (PreH4 : (((i * W ) + j ) < ((n + 1 ) * W ))) (PreH5 : (((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ) <= INT64_MAX)) (PreH6 : (((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ) >= INT64_MIN)) (PreH7 : (0 <= (((i - 2 ) * W ) + k ))) (PreH8 : ((((i - 2 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH9 : ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) <= INT64_MAX)) (PreH10 : ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) >= INT64_MIN)) (PreH11 : (i >= 3)) (PreH12 : (0 <= (((i - 1 ) * W ) + k ))) (PreH13 : ((((i - 1 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH14 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) <= INT64_MAX)) (PreH15 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) >= INT64_MIN)) (PreH16 : (j <= INT_MAX)) (PreH17 : (j >= INT_MIN)) (PreH18 : (j = k)) (PreH19 : (0 <= (((i - 2 ) * W ) + (j - 1 ) ))) (PreH20 : ((((i - 2 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH21 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH22 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH23 : (i >= 3)) (PreH24 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH25 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH26 : (k <= INT_MAX)) (PreH27 : (k >= INT_MIN)) (PreH28 : (i <= n)) (PreH29 : (W = (k + 1 ))) (PreH30 : (2 <= n)) (PreH31 : (n <= 200000)) (PreH32 : (2 <= k)) (PreH33 : (k <= (Zmin (n) (10)))) (PreH34 : (0 <= ((n + 1 ) * W ))) (PreH35 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH36 : (2 <= j)) (PreH37 : (j <= k)) (PreH38 : (1 <= i)) (PreH39 : (i <= (n + 1 ))) (PreH40 : (P082ColumnProgress n k j i dl pl )) (PreH41 : (P082SemanticProgress n k j i dl pl )),
  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  (Int64Array.full dp ((n + 1 ) * W ) ((@replace_Znth Z) (((i * W ) + j )) ((((((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) )
|--
  “ (0 <= (((i - 1 ) * W ) + j )) ”
  &&  “ ((((i - 1 ) * W ) + j ) < ((n + 1 ) * W )) ”
  &&  “ (0 <= ((i * W ) + j )) ”
  &&  “ (((i * W ) + j ) < ((n + 1 ) * W )) ”
  &&  “ (((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ) <= INT64_MAX) ”
  &&  “ (((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ) >= INT64_MIN) ”
  &&  “ (0 <= (((i - 2 ) * W ) + k )) ”
  &&  “ ((((i - 2 ) * W ) + k ) < ((n + 1 ) * W )) ”
  &&  “ ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) <= INT64_MAX) ”
  &&  “ ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) >= INT64_MIN) ”
  &&  “ (i >= 3) ”
  &&  “ (0 <= (((i - 1 ) * W ) + k )) ”
  &&  “ ((((i - 1 ) * W ) + k ) < ((n + 1 ) * W )) ”
  &&  “ (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) <= INT64_MAX) ”
  &&  “ (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) >= INT64_MIN) ”
  &&  “ (j <= INT_MAX) ”
  &&  “ (j >= INT_MIN) ”
  &&  “ (j = k) ”
  &&  “ (0 <= (((i - 2 ) * W ) + (j - 1 ) )) ”
  &&  “ ((((i - 2 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W )) ”
  &&  “ ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX) ”
  &&  “ ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN) ”
  &&  “ (i >= 3) ”
  &&  “ (0 <= (((i - 1 ) * W ) + (j - 1 ) )) ”
  &&  “ ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W )) ”
  &&  “ (k <= INT_MAX) ”
  &&  “ (k >= INT_MIN) ”
  &&  “ (i <= n) ”
  &&  “ (W = (k + 1 )) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= (Zmin (n) (10))) ”
  &&  “ (0 <= ((n + 1 ) * W )) ”
  &&  “ (((n + 1 ) * W ) <= UINT_MAX) ”
  &&  “ (2 <= j) ”
  &&  “ (j <= k) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= (n + 1 )) ”
  &&  “ (P082ColumnProgress n k j i dl pl ) ”
  &&  “ (P082SemanticProgress n k j i dl pl ) ”
  &&  (((dp + (((i * W ) + j ) * sizeof(INT64)))) # Int64  |-> (Znth ((i * W ) + j ) ((@replace_Znth Z) (((i * W ) + j )) ((((((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) 0))
  **  (Int64Array.missing_i dp ((i * W ) + j ) 0 ((n + 1 ) * W ) ((@replace_Znth Z) (((i * W ) + j )) ((((((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) )
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
.

Definition solver_partial_solve_wit_17 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= (((i - 1 ) * W ) + j ))) (PreH2 : ((((i - 1 ) * W ) + j ) < ((n + 1 ) * W ))) (PreH3 : (0 <= ((i * W ) + j ))) (PreH4 : (((i * W ) + j ) < ((n + 1 ) * W ))) (PreH5 : (((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ) <= INT64_MAX)) (PreH6 : (((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ) >= INT64_MIN)) (PreH7 : (0 <= (((i - 2 ) * W ) + k ))) (PreH8 : ((((i - 2 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH9 : ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) <= INT64_MAX)) (PreH10 : ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) >= INT64_MIN)) (PreH11 : (i >= 3)) (PreH12 : (0 <= (((i - 1 ) * W ) + k ))) (PreH13 : ((((i - 1 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH14 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) <= INT64_MAX)) (PreH15 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) >= INT64_MIN)) (PreH16 : (j <= INT_MAX)) (PreH17 : (j >= INT_MIN)) (PreH18 : (j = k)) (PreH19 : (0 <= (((i - 2 ) * W ) + (j - 1 ) ))) (PreH20 : ((((i - 2 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH21 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH22 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH23 : (i >= 3)) (PreH24 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH25 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH26 : (k <= INT_MAX)) (PreH27 : (k >= INT_MIN)) (PreH28 : (i <= n)) (PreH29 : (W = (k + 1 ))) (PreH30 : (2 <= n)) (PreH31 : (n <= 200000)) (PreH32 : (2 <= k)) (PreH33 : (k <= (Zmin (n) (10)))) (PreH34 : (0 <= ((n + 1 ) * W ))) (PreH35 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH36 : (2 <= j)) (PreH37 : (j <= k)) (PreH38 : (1 <= i)) (PreH39 : (i <= (n + 1 ))) (PreH40 : (P082ColumnProgress n k j i dl pl )) (PreH41 : (P082SemanticProgress n k j i dl pl )),
  (Int64Array.full dp ((n + 1 ) * W ) ((@replace_Znth Z) (((i * W ) + j )) ((((((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) )
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
|--
  “ (0 <= (((i - 1 ) * W ) + j )) ”
  &&  “ ((((i - 1 ) * W ) + j ) < ((n + 1 ) * W )) ”
  &&  “ (0 <= ((i * W ) + j )) ”
  &&  “ (((i * W ) + j ) < ((n + 1 ) * W )) ”
  &&  “ (((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ) <= INT64_MAX) ”
  &&  “ (((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ) >= INT64_MIN) ”
  &&  “ (0 <= (((i - 2 ) * W ) + k )) ”
  &&  “ ((((i - 2 ) * W ) + k ) < ((n + 1 ) * W )) ”
  &&  “ ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) <= INT64_MAX) ”
  &&  “ ((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) >= INT64_MIN) ”
  &&  “ (i >= 3) ”
  &&  “ (0 <= (((i - 1 ) * W ) + k )) ”
  &&  “ ((((i - 1 ) * W ) + k ) < ((n + 1 ) * W )) ”
  &&  “ (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) <= INT64_MAX) ”
  &&  “ (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) >= INT64_MIN) ”
  &&  “ (j <= INT_MAX) ”
  &&  “ (j >= INT_MIN) ”
  &&  “ (j = k) ”
  &&  “ (0 <= (((i - 2 ) * W ) + (j - 1 ) )) ”
  &&  “ ((((i - 2 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W )) ”
  &&  “ ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX) ”
  &&  “ ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN) ”
  &&  “ (i >= 3) ”
  &&  “ (0 <= (((i - 1 ) * W ) + (j - 1 ) )) ”
  &&  “ ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W )) ”
  &&  “ (k <= INT_MAX) ”
  &&  “ (k >= INT_MIN) ”
  &&  “ (i <= n) ”
  &&  “ (W = (k + 1 )) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= (Zmin (n) (10))) ”
  &&  “ (0 <= ((n + 1 ) * W )) ”
  &&  “ (((n + 1 ) * W ) <= UINT_MAX) ”
  &&  “ (2 <= j) ”
  &&  “ (j <= k) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= (n + 1 )) ”
  &&  “ (P082ColumnProgress n k j i dl pl ) ”
  &&  “ (P082SemanticProgress n k j i dl pl ) ”
  &&  (((pref + (((i * W ) + j ) * sizeof(INT64)))) # Int64  |->_)
  **  (Int64Array.missing_i pref ((i * W ) + j ) 0 ((n + 1 ) * W ) pl )
  **  (Int64Array.full dp ((n + 1 ) * W ) ((@replace_Znth Z) (((i * W ) + j )) ((((((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) - (Znth (((i - 2 ) * W ) + k ) dl 0) ) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) )
.

Definition solver_partial_solve_wit_18 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= (((i - 1 ) * W ) + j ))) (PreH2 : ((((i - 1 ) * W ) + j ) < ((n + 1 ) * W ))) (PreH3 : (0 <= ((i * W ) + j ))) (PreH4 : (((i * W ) + j ) < ((n + 1 ) * W ))) (PreH5 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) <= INT64_MAX)) (PreH6 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) >= INT64_MIN)) (PreH7 : (i < 3)) (PreH8 : (0 <= (((i - 1 ) * W ) + k ))) (PreH9 : ((((i - 1 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH10 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH11 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH12 : (j <= INT_MAX)) (PreH13 : (j >= INT_MIN)) (PreH14 : (j = k)) (PreH15 : (i < 3)) (PreH16 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH17 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH18 : (k <= INT_MAX)) (PreH19 : (k >= INT_MIN)) (PreH20 : (i <= n)) (PreH21 : (W = (k + 1 ))) (PreH22 : (2 <= n)) (PreH23 : (n <= 200000)) (PreH24 : (2 <= k)) (PreH25 : (k <= (Zmin (n) (10)))) (PreH26 : (0 <= ((n + 1 ) * W ))) (PreH27 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH28 : (2 <= j)) (PreH29 : (j <= k)) (PreH30 : (1 <= i)) (PreH31 : (i <= (n + 1 ))) (PreH32 : (P082ColumnProgress n k j i dl pl )) (PreH33 : (P082SemanticProgress n k j i dl pl )),
  (Int64Array.full dp ((n + 1 ) * W ) ((@replace_Znth Z) (((i * W ) + j )) ((((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) )
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
|--
  “ (0 <= (((i - 1 ) * W ) + j )) ”
  &&  “ ((((i - 1 ) * W ) + j ) < ((n + 1 ) * W )) ”
  &&  “ (0 <= ((i * W ) + j )) ”
  &&  “ (((i * W ) + j ) < ((n + 1 ) * W )) ”
  &&  “ (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) <= INT64_MAX) ”
  &&  “ (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) >= INT64_MIN) ”
  &&  “ (i < 3) ”
  &&  “ (0 <= (((i - 1 ) * W ) + k )) ”
  &&  “ ((((i - 1 ) * W ) + k ) < ((n + 1 ) * W )) ”
  &&  “ ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX) ”
  &&  “ ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN) ”
  &&  “ (j <= INT_MAX) ”
  &&  “ (j >= INT_MIN) ”
  &&  “ (j = k) ”
  &&  “ (i < 3) ”
  &&  “ (0 <= (((i - 1 ) * W ) + (j - 1 ) )) ”
  &&  “ ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W )) ”
  &&  “ (k <= INT_MAX) ”
  &&  “ (k >= INT_MIN) ”
  &&  “ (i <= n) ”
  &&  “ (W = (k + 1 )) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= (Zmin (n) (10))) ”
  &&  “ (0 <= ((n + 1 ) * W )) ”
  &&  “ (((n + 1 ) * W ) <= UINT_MAX) ”
  &&  “ (2 <= j) ”
  &&  “ (j <= k) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= (n + 1 )) ”
  &&  “ (P082ColumnProgress n k j i dl pl ) ”
  &&  “ (P082SemanticProgress n k j i dl pl ) ”
  &&  (((pref + ((((i - 1 ) * W ) + j ) * sizeof(INT64)))) # Int64  |-> (Znth (((i - 1 ) * W ) + j ) pl 0))
  **  (Int64Array.missing_i pref (((i - 1 ) * W ) + j ) 0 ((n + 1 ) * W ) pl )
  **  (Int64Array.full dp ((n + 1 ) * W ) ((@replace_Znth Z) (((i * W ) + j )) ((((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) )
.

Definition solver_partial_solve_wit_19 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= (((i - 1 ) * W ) + j ))) (PreH2 : ((((i - 1 ) * W ) + j ) < ((n + 1 ) * W ))) (PreH3 : (0 <= ((i * W ) + j ))) (PreH4 : (((i * W ) + j ) < ((n + 1 ) * W ))) (PreH5 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) <= INT64_MAX)) (PreH6 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) >= INT64_MIN)) (PreH7 : (i < 3)) (PreH8 : (0 <= (((i - 1 ) * W ) + k ))) (PreH9 : ((((i - 1 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH10 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH11 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH12 : (j <= INT_MAX)) (PreH13 : (j >= INT_MIN)) (PreH14 : (j = k)) (PreH15 : (i < 3)) (PreH16 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH17 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH18 : (k <= INT_MAX)) (PreH19 : (k >= INT_MIN)) (PreH20 : (i <= n)) (PreH21 : (W = (k + 1 ))) (PreH22 : (2 <= n)) (PreH23 : (n <= 200000)) (PreH24 : (2 <= k)) (PreH25 : (k <= (Zmin (n) (10)))) (PreH26 : (0 <= ((n + 1 ) * W ))) (PreH27 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH28 : (2 <= j)) (PreH29 : (j <= k)) (PreH30 : (1 <= i)) (PreH31 : (i <= (n + 1 ))) (PreH32 : (P082ColumnProgress n k j i dl pl )) (PreH33 : (P082SemanticProgress n k j i dl pl )),
  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  (Int64Array.full dp ((n + 1 ) * W ) ((@replace_Znth Z) (((i * W ) + j )) ((((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) )
|--
  “ (0 <= (((i - 1 ) * W ) + j )) ”
  &&  “ ((((i - 1 ) * W ) + j ) < ((n + 1 ) * W )) ”
  &&  “ (0 <= ((i * W ) + j )) ”
  &&  “ (((i * W ) + j ) < ((n + 1 ) * W )) ”
  &&  “ (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) <= INT64_MAX) ”
  &&  “ (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) >= INT64_MIN) ”
  &&  “ (i < 3) ”
  &&  “ (0 <= (((i - 1 ) * W ) + k )) ”
  &&  “ ((((i - 1 ) * W ) + k ) < ((n + 1 ) * W )) ”
  &&  “ ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX) ”
  &&  “ ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN) ”
  &&  “ (j <= INT_MAX) ”
  &&  “ (j >= INT_MIN) ”
  &&  “ (j = k) ”
  &&  “ (i < 3) ”
  &&  “ (0 <= (((i - 1 ) * W ) + (j - 1 ) )) ”
  &&  “ ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W )) ”
  &&  “ (k <= INT_MAX) ”
  &&  “ (k >= INT_MIN) ”
  &&  “ (i <= n) ”
  &&  “ (W = (k + 1 )) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= (Zmin (n) (10))) ”
  &&  “ (0 <= ((n + 1 ) * W )) ”
  &&  “ (((n + 1 ) * W ) <= UINT_MAX) ”
  &&  “ (2 <= j) ”
  &&  “ (j <= k) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= (n + 1 )) ”
  &&  “ (P082ColumnProgress n k j i dl pl ) ”
  &&  “ (P082SemanticProgress n k j i dl pl ) ”
  &&  (((dp + (((i * W ) + j ) * sizeof(INT64)))) # Int64  |-> (Znth ((i * W ) + j ) ((@replace_Znth Z) (((i * W ) + j )) ((((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) 0))
  **  (Int64Array.missing_i dp ((i * W ) + j ) 0 ((n + 1 ) * W ) ((@replace_Znth Z) (((i * W ) + j )) ((((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) )
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
.

Definition solver_partial_solve_wit_20 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= (((i - 1 ) * W ) + j ))) (PreH2 : ((((i - 1 ) * W ) + j ) < ((n + 1 ) * W ))) (PreH3 : (0 <= ((i * W ) + j ))) (PreH4 : (((i * W ) + j ) < ((n + 1 ) * W ))) (PreH5 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) <= INT64_MAX)) (PreH6 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) >= INT64_MIN)) (PreH7 : (i < 3)) (PreH8 : (0 <= (((i - 1 ) * W ) + k ))) (PreH9 : ((((i - 1 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH10 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH11 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH12 : (j <= INT_MAX)) (PreH13 : (j >= INT_MIN)) (PreH14 : (j = k)) (PreH15 : (i < 3)) (PreH16 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH17 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH18 : (k <= INT_MAX)) (PreH19 : (k >= INT_MIN)) (PreH20 : (i <= n)) (PreH21 : (W = (k + 1 ))) (PreH22 : (2 <= n)) (PreH23 : (n <= 200000)) (PreH24 : (2 <= k)) (PreH25 : (k <= (Zmin (n) (10)))) (PreH26 : (0 <= ((n + 1 ) * W ))) (PreH27 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH28 : (2 <= j)) (PreH29 : (j <= k)) (PreH30 : (1 <= i)) (PreH31 : (i <= (n + 1 ))) (PreH32 : (P082ColumnProgress n k j i dl pl )) (PreH33 : (P082SemanticProgress n k j i dl pl )),
  (Int64Array.full dp ((n + 1 ) * W ) ((@replace_Znth Z) (((i * W ) + j )) ((((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) )
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
|--
  “ (0 <= (((i - 1 ) * W ) + j )) ”
  &&  “ ((((i - 1 ) * W ) + j ) < ((n + 1 ) * W )) ”
  &&  “ (0 <= ((i * W ) + j )) ”
  &&  “ (((i * W ) + j ) < ((n + 1 ) * W )) ”
  &&  “ (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) <= INT64_MAX) ”
  &&  “ (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) >= INT64_MIN) ”
  &&  “ (i < 3) ”
  &&  “ (0 <= (((i - 1 ) * W ) + k )) ”
  &&  “ ((((i - 1 ) * W ) + k ) < ((n + 1 ) * W )) ”
  &&  “ ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX) ”
  &&  “ ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN) ”
  &&  “ (j <= INT_MAX) ”
  &&  “ (j >= INT_MIN) ”
  &&  “ (j = k) ”
  &&  “ (i < 3) ”
  &&  “ (0 <= (((i - 1 ) * W ) + (j - 1 ) )) ”
  &&  “ ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W )) ”
  &&  “ (k <= INT_MAX) ”
  &&  “ (k >= INT_MIN) ”
  &&  “ (i <= n) ”
  &&  “ (W = (k + 1 )) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= (Zmin (n) (10))) ”
  &&  “ (0 <= ((n + 1 ) * W )) ”
  &&  “ (((n + 1 ) * W ) <= UINT_MAX) ”
  &&  “ (2 <= j) ”
  &&  “ (j <= k) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= (n + 1 )) ”
  &&  “ (P082ColumnProgress n k j i dl pl ) ”
  &&  “ (P082SemanticProgress n k j i dl pl ) ”
  &&  (((pref + (((i * W ) + j ) * sizeof(INT64)))) # Int64  |->_)
  **  (Int64Array.missing_i pref ((i * W ) + j ) 0 ((n + 1 ) * W ) pl )
  **  (Int64Array.full dp ((n + 1 ) * W ) ((@replace_Znth Z) (((i * W ) + j )) ((((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) + (Znth (((i - 1 ) * W ) + k ) pl 0) ) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) )
.

Definition solver_partial_solve_wit_21 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= (((i - 1 ) * W ) + j ))) (PreH2 : ((((i - 1 ) * W ) + j ) < ((n + 1 ) * W ))) (PreH3 : (0 <= ((i * W ) + j ))) (PreH4 : (((i * W ) + j ) < ((n + 1 ) * W ))) (PreH5 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) <= INT64_MAX)) (PreH6 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) >= INT64_MIN)) (PreH7 : (j <> k)) (PreH8 : (0 <= (((i - 2 ) * W ) + (j - 1 ) ))) (PreH9 : ((((i - 2 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH10 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH11 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH12 : (i >= 3)) (PreH13 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH14 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH15 : (k <= INT_MAX)) (PreH16 : (k >= INT_MIN)) (PreH17 : (i <= n)) (PreH18 : (W = (k + 1 ))) (PreH19 : (2 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (2 <= k)) (PreH22 : (k <= (Zmin (n) (10)))) (PreH23 : (0 <= ((n + 1 ) * W ))) (PreH24 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH25 : (2 <= j)) (PreH26 : (j <= k)) (PreH27 : (1 <= i)) (PreH28 : (i <= (n + 1 ))) (PreH29 : (P082ColumnProgress n k j i dl pl )) (PreH30 : (P082SemanticProgress n k j i dl pl )),
  (Int64Array.full dp ((n + 1 ) * W ) ((@replace_Znth Z) (((i * W ) + j )) ((((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) )
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
|--
  “ (0 <= (((i - 1 ) * W ) + j )) ”
  &&  “ ((((i - 1 ) * W ) + j ) < ((n + 1 ) * W )) ”
  &&  “ (0 <= ((i * W ) + j )) ”
  &&  “ (((i * W ) + j ) < ((n + 1 ) * W )) ”
  &&  “ (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) <= INT64_MAX) ”
  &&  “ (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) >= INT64_MIN) ”
  &&  “ (j <> k) ”
  &&  “ (0 <= (((i - 2 ) * W ) + (j - 1 ) )) ”
  &&  “ ((((i - 2 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W )) ”
  &&  “ ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX) ”
  &&  “ ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN) ”
  &&  “ (i >= 3) ”
  &&  “ (0 <= (((i - 1 ) * W ) + (j - 1 ) )) ”
  &&  “ ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W )) ”
  &&  “ (k <= INT_MAX) ”
  &&  “ (k >= INT_MIN) ”
  &&  “ (i <= n) ”
  &&  “ (W = (k + 1 )) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= (Zmin (n) (10))) ”
  &&  “ (0 <= ((n + 1 ) * W )) ”
  &&  “ (((n + 1 ) * W ) <= UINT_MAX) ”
  &&  “ (2 <= j) ”
  &&  “ (j <= k) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= (n + 1 )) ”
  &&  “ (P082ColumnProgress n k j i dl pl ) ”
  &&  “ (P082SemanticProgress n k j i dl pl ) ”
  &&  (((pref + ((((i - 1 ) * W ) + j ) * sizeof(INT64)))) # Int64  |-> (Znth (((i - 1 ) * W ) + j ) pl 0))
  **  (Int64Array.missing_i pref (((i - 1 ) * W ) + j ) 0 ((n + 1 ) * W ) pl )
  **  (Int64Array.full dp ((n + 1 ) * W ) ((@replace_Znth Z) (((i * W ) + j )) ((((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) )
.

Definition solver_partial_solve_wit_22 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= (((i - 1 ) * W ) + j ))) (PreH2 : ((((i - 1 ) * W ) + j ) < ((n + 1 ) * W ))) (PreH3 : (0 <= ((i * W ) + j ))) (PreH4 : (((i * W ) + j ) < ((n + 1 ) * W ))) (PreH5 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) <= INT64_MAX)) (PreH6 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) >= INT64_MIN)) (PreH7 : (j <> k)) (PreH8 : (0 <= (((i - 2 ) * W ) + (j - 1 ) ))) (PreH9 : ((((i - 2 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH10 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH11 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH12 : (i >= 3)) (PreH13 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH14 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH15 : (k <= INT_MAX)) (PreH16 : (k >= INT_MIN)) (PreH17 : (i <= n)) (PreH18 : (W = (k + 1 ))) (PreH19 : (2 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (2 <= k)) (PreH22 : (k <= (Zmin (n) (10)))) (PreH23 : (0 <= ((n + 1 ) * W ))) (PreH24 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH25 : (2 <= j)) (PreH26 : (j <= k)) (PreH27 : (1 <= i)) (PreH28 : (i <= (n + 1 ))) (PreH29 : (P082ColumnProgress n k j i dl pl )) (PreH30 : (P082SemanticProgress n k j i dl pl )),
  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  (Int64Array.full dp ((n + 1 ) * W ) ((@replace_Znth Z) (((i * W ) + j )) ((((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) )
|--
  “ (0 <= (((i - 1 ) * W ) + j )) ”
  &&  “ ((((i - 1 ) * W ) + j ) < ((n + 1 ) * W )) ”
  &&  “ (0 <= ((i * W ) + j )) ”
  &&  “ (((i * W ) + j ) < ((n + 1 ) * W )) ”
  &&  “ (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) <= INT64_MAX) ”
  &&  “ (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) >= INT64_MIN) ”
  &&  “ (j <> k) ”
  &&  “ (0 <= (((i - 2 ) * W ) + (j - 1 ) )) ”
  &&  “ ((((i - 2 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W )) ”
  &&  “ ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX) ”
  &&  “ ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN) ”
  &&  “ (i >= 3) ”
  &&  “ (0 <= (((i - 1 ) * W ) + (j - 1 ) )) ”
  &&  “ ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W )) ”
  &&  “ (k <= INT_MAX) ”
  &&  “ (k >= INT_MIN) ”
  &&  “ (i <= n) ”
  &&  “ (W = (k + 1 )) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= (Zmin (n) (10))) ”
  &&  “ (0 <= ((n + 1 ) * W )) ”
  &&  “ (((n + 1 ) * W ) <= UINT_MAX) ”
  &&  “ (2 <= j) ”
  &&  “ (j <= k) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= (n + 1 )) ”
  &&  “ (P082ColumnProgress n k j i dl pl ) ”
  &&  “ (P082SemanticProgress n k j i dl pl ) ”
  &&  (((dp + (((i * W ) + j ) * sizeof(INT64)))) # Int64  |-> (Znth ((i * W ) + j ) ((@replace_Znth Z) (((i * W ) + j )) ((((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) 0))
  **  (Int64Array.missing_i dp ((i * W ) + j ) 0 ((n + 1 ) * W ) ((@replace_Znth Z) (((i * W ) + j )) ((((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) )
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
.

Definition solver_partial_solve_wit_23 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= (((i - 1 ) * W ) + j ))) (PreH2 : ((((i - 1 ) * W ) + j ) < ((n + 1 ) * W ))) (PreH3 : (0 <= ((i * W ) + j ))) (PreH4 : (((i * W ) + j ) < ((n + 1 ) * W ))) (PreH5 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) <= INT64_MAX)) (PreH6 : (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) >= INT64_MIN)) (PreH7 : (j <> k)) (PreH8 : (0 <= (((i - 2 ) * W ) + (j - 1 ) ))) (PreH9 : ((((i - 2 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH10 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH11 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH12 : (i >= 3)) (PreH13 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH14 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH15 : (k <= INT_MAX)) (PreH16 : (k >= INT_MIN)) (PreH17 : (i <= n)) (PreH18 : (W = (k + 1 ))) (PreH19 : (2 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (2 <= k)) (PreH22 : (k <= (Zmin (n) (10)))) (PreH23 : (0 <= ((n + 1 ) * W ))) (PreH24 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH25 : (2 <= j)) (PreH26 : (j <= k)) (PreH27 : (1 <= i)) (PreH28 : (i <= (n + 1 ))) (PreH29 : (P082ColumnProgress n k j i dl pl )) (PreH30 : (P082SemanticProgress n k j i dl pl )),
  (Int64Array.full dp ((n + 1 ) * W ) ((@replace_Znth Z) (((i * W ) + j )) ((((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) )
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
|--
  “ (0 <= (((i - 1 ) * W ) + j )) ”
  &&  “ ((((i - 1 ) * W ) + j ) < ((n + 1 ) * W )) ”
  &&  “ (0 <= ((i * W ) + j )) ”
  &&  “ (((i * W ) + j ) < ((n + 1 ) * W )) ”
  &&  “ (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) <= INT64_MAX) ”
  &&  “ (((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) >= INT64_MIN) ”
  &&  “ (j <> k) ”
  &&  “ (0 <= (((i - 2 ) * W ) + (j - 1 ) )) ”
  &&  “ ((((i - 2 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W )) ”
  &&  “ ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX) ”
  &&  “ ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN) ”
  &&  “ (i >= 3) ”
  &&  “ (0 <= (((i - 1 ) * W ) + (j - 1 ) )) ”
  &&  “ ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W )) ”
  &&  “ (k <= INT_MAX) ”
  &&  “ (k >= INT_MIN) ”
  &&  “ (i <= n) ”
  &&  “ (W = (k + 1 )) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= (Zmin (n) (10))) ”
  &&  “ (0 <= ((n + 1 ) * W )) ”
  &&  “ (((n + 1 ) * W ) <= UINT_MAX) ”
  &&  “ (2 <= j) ”
  &&  “ (j <= k) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= (n + 1 )) ”
  &&  “ (P082ColumnProgress n k j i dl pl ) ”
  &&  “ (P082SemanticProgress n k j i dl pl ) ”
  &&  (((pref + (((i * W ) + j ) * sizeof(INT64)))) # Int64  |->_)
  **  (Int64Array.missing_i pref ((i * W ) + j ) 0 ((n + 1 ) * W ) pl )
  **  (Int64Array.full dp ((n + 1 ) * W ) ((@replace_Znth Z) (((i * W ) + j )) ((((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) - (Znth (((i - 2 ) * W ) + (j - 1 ) ) dl 0) ) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) )
.

Definition solver_partial_solve_wit_24 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= (((i - 1 ) * W ) + j ))) (PreH2 : ((((i - 1 ) * W ) + j ) < ((n + 1 ) * W ))) (PreH3 : (0 <= ((i * W ) + j ))) (PreH4 : (((i * W ) + j ) < ((n + 1 ) * W ))) (PreH5 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH6 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH7 : (j <> k)) (PreH8 : (i < 3)) (PreH9 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH10 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH11 : (k <= INT_MAX)) (PreH12 : (k >= INT_MIN)) (PreH13 : (i <= n)) (PreH14 : (W = (k + 1 ))) (PreH15 : (2 <= n)) (PreH16 : (n <= 200000)) (PreH17 : (2 <= k)) (PreH18 : (k <= (Zmin (n) (10)))) (PreH19 : (0 <= ((n + 1 ) * W ))) (PreH20 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH21 : (2 <= j)) (PreH22 : (j <= k)) (PreH23 : (1 <= i)) (PreH24 : (i <= (n + 1 ))) (PreH25 : (P082ColumnProgress n k j i dl pl )) (PreH26 : (P082SemanticProgress n k j i dl pl )),
  (Int64Array.full dp ((n + 1 ) * W ) ((@replace_Znth Z) (((i * W ) + j )) (((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) )
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
|--
  “ (0 <= (((i - 1 ) * W ) + j )) ”
  &&  “ ((((i - 1 ) * W ) + j ) < ((n + 1 ) * W )) ”
  &&  “ (0 <= ((i * W ) + j )) ”
  &&  “ (((i * W ) + j ) < ((n + 1 ) * W )) ”
  &&  “ ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX) ”
  &&  “ ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN) ”
  &&  “ (j <> k) ”
  &&  “ (i < 3) ”
  &&  “ (0 <= (((i - 1 ) * W ) + (j - 1 ) )) ”
  &&  “ ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W )) ”
  &&  “ (k <= INT_MAX) ”
  &&  “ (k >= INT_MIN) ”
  &&  “ (i <= n) ”
  &&  “ (W = (k + 1 )) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= (Zmin (n) (10))) ”
  &&  “ (0 <= ((n + 1 ) * W )) ”
  &&  “ (((n + 1 ) * W ) <= UINT_MAX) ”
  &&  “ (2 <= j) ”
  &&  “ (j <= k) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= (n + 1 )) ”
  &&  “ (P082ColumnProgress n k j i dl pl ) ”
  &&  “ (P082SemanticProgress n k j i dl pl ) ”
  &&  (((pref + ((((i - 1 ) * W ) + j ) * sizeof(INT64)))) # Int64  |-> (Znth (((i - 1 ) * W ) + j ) pl 0))
  **  (Int64Array.missing_i pref (((i - 1 ) * W ) + j ) 0 ((n + 1 ) * W ) pl )
  **  (Int64Array.full dp ((n + 1 ) * W ) ((@replace_Znth Z) (((i * W ) + j )) (((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) )
.

Definition solver_partial_solve_wit_25 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= (((i - 1 ) * W ) + j ))) (PreH2 : ((((i - 1 ) * W ) + j ) < ((n + 1 ) * W ))) (PreH3 : (0 <= ((i * W ) + j ))) (PreH4 : (((i * W ) + j ) < ((n + 1 ) * W ))) (PreH5 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH6 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH7 : (j <> k)) (PreH8 : (i < 3)) (PreH9 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH10 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH11 : (k <= INT_MAX)) (PreH12 : (k >= INT_MIN)) (PreH13 : (i <= n)) (PreH14 : (W = (k + 1 ))) (PreH15 : (2 <= n)) (PreH16 : (n <= 200000)) (PreH17 : (2 <= k)) (PreH18 : (k <= (Zmin (n) (10)))) (PreH19 : (0 <= ((n + 1 ) * W ))) (PreH20 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH21 : (2 <= j)) (PreH22 : (j <= k)) (PreH23 : (1 <= i)) (PreH24 : (i <= (n + 1 ))) (PreH25 : (P082ColumnProgress n k j i dl pl )) (PreH26 : (P082SemanticProgress n k j i dl pl )),
  (Int64Array.full pref ((n + 1 ) * W ) pl )
  **  (Int64Array.full dp ((n + 1 ) * W ) ((@replace_Znth Z) (((i * W ) + j )) (((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) )
|--
  “ (0 <= (((i - 1 ) * W ) + j )) ”
  &&  “ ((((i - 1 ) * W ) + j ) < ((n + 1 ) * W )) ”
  &&  “ (0 <= ((i * W ) + j )) ”
  &&  “ (((i * W ) + j ) < ((n + 1 ) * W )) ”
  &&  “ ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX) ”
  &&  “ ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN) ”
  &&  “ (j <> k) ”
  &&  “ (i < 3) ”
  &&  “ (0 <= (((i - 1 ) * W ) + (j - 1 ) )) ”
  &&  “ ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W )) ”
  &&  “ (k <= INT_MAX) ”
  &&  “ (k >= INT_MIN) ”
  &&  “ (i <= n) ”
  &&  “ (W = (k + 1 )) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= (Zmin (n) (10))) ”
  &&  “ (0 <= ((n + 1 ) * W )) ”
  &&  “ (((n + 1 ) * W ) <= UINT_MAX) ”
  &&  “ (2 <= j) ”
  &&  “ (j <= k) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= (n + 1 )) ”
  &&  “ (P082ColumnProgress n k j i dl pl ) ”
  &&  “ (P082SemanticProgress n k j i dl pl ) ”
  &&  (((dp + (((i * W ) + j ) * sizeof(INT64)))) # Int64  |-> (Znth ((i * W ) + j ) ((@replace_Znth Z) (((i * W ) + j )) (((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) 0))
  **  (Int64Array.missing_i dp ((i * W ) + j ) 0 ((n + 1 ) * W ) ((@replace_Znth Z) (((i * W ) + j )) (((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) )
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
.

Definition solver_partial_solve_wit_26 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (i: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= (((i - 1 ) * W ) + j ))) (PreH2 : ((((i - 1 ) * W ) + j ) < ((n + 1 ) * W ))) (PreH3 : (0 <= ((i * W ) + j ))) (PreH4 : (((i * W ) + j ) < ((n + 1 ) * W ))) (PreH5 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX)) (PreH6 : ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN)) (PreH7 : (j <> k)) (PreH8 : (i < 3)) (PreH9 : (0 <= (((i - 1 ) * W ) + (j - 1 ) ))) (PreH10 : ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W ))) (PreH11 : (k <= INT_MAX)) (PreH12 : (k >= INT_MIN)) (PreH13 : (i <= n)) (PreH14 : (W = (k + 1 ))) (PreH15 : (2 <= n)) (PreH16 : (n <= 200000)) (PreH17 : (2 <= k)) (PreH18 : (k <= (Zmin (n) (10)))) (PreH19 : (0 <= ((n + 1 ) * W ))) (PreH20 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH21 : (2 <= j)) (PreH22 : (j <= k)) (PreH23 : (1 <= i)) (PreH24 : (i <= (n + 1 ))) (PreH25 : (P082ColumnProgress n k j i dl pl )) (PreH26 : (P082SemanticProgress n k j i dl pl )),
  (Int64Array.full dp ((n + 1 ) * W ) ((@replace_Znth Z) (((i * W ) + j )) (((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) )
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
|--
  “ (0 <= (((i - 1 ) * W ) + j )) ”
  &&  “ ((((i - 1 ) * W ) + j ) < ((n + 1 ) * W )) ”
  &&  “ (0 <= ((i * W ) + j )) ”
  &&  “ (((i * W ) + j ) < ((n + 1 ) * W )) ”
  &&  “ ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) <= INT64_MAX) ”
  &&  “ ((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) >= INT64_MIN) ”
  &&  “ (j <> k) ”
  &&  “ (i < 3) ”
  &&  “ (0 <= (((i - 1 ) * W ) + (j - 1 ) )) ”
  &&  “ ((((i - 1 ) * W ) + (j - 1 ) ) < ((n + 1 ) * W )) ”
  &&  “ (k <= INT_MAX) ”
  &&  “ (k >= INT_MIN) ”
  &&  “ (i <= n) ”
  &&  “ (W = (k + 1 )) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= (Zmin (n) (10))) ”
  &&  “ (0 <= ((n + 1 ) * W )) ”
  &&  “ (((n + 1 ) * W ) <= UINT_MAX) ”
  &&  “ (2 <= j) ”
  &&  “ (j <= k) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= (n + 1 )) ”
  &&  “ (P082ColumnProgress n k j i dl pl ) ”
  &&  “ (P082SemanticProgress n k j i dl pl ) ”
  &&  (((pref + (((i * W ) + j ) * sizeof(INT64)))) # Int64  |->_)
  **  (Int64Array.missing_i pref ((i * W ) + j ) 0 ((n + 1 ) * W ) pl )
  **  (Int64Array.full dp ((n + 1 ) * W ) ((@replace_Znth Z) (((i * W ) + j )) (((((Znth (((i - 1 ) * W ) + (j - 1 ) ) pl 0) % ( 998244353 ) ) + 998244353 ) % ( 998244353 ) )) (dl)) )
.

Definition solver_partial_solve_wit_27 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= ((n * W ) + k ))) (PreH2 : (((n * W ) + k ) < ((n + 1 ) * W ))) (PreH3 : (j > k)) (PreH4 : (W = (k + 1 ))) (PreH5 : (2 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (2 <= k)) (PreH8 : (k <= (Zmin (n) (10)))) (PreH9 : (0 <= ((n + 1 ) * W ))) (PreH10 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH11 : (2 <= j)) (PreH12 : (j <= (k + 1 ))) (PreH13 : (P082ColumnsState n k j dl pl )) (PreH14 : (P082SemanticColumns n k j dl pl )),
  (Int64Array.full dp ((n + 1 ) * W ) dl )
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
|--
  “ (0 <= ((n * W ) + k )) ”
  &&  “ (((n * W ) + k ) < ((n + 1 ) * W )) ”
  &&  “ (j > k) ”
  &&  “ (W = (k + 1 )) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= (Zmin (n) (10))) ”
  &&  “ (0 <= ((n + 1 ) * W )) ”
  &&  “ (((n + 1 ) * W ) <= UINT_MAX) ”
  &&  “ (2 <= j) ”
  &&  “ (j <= (k + 1 )) ”
  &&  “ (P082ColumnsState n k j dl pl ) ”
  &&  “ (P082SemanticColumns n k j dl pl ) ”
  &&  (((dp + (((n * W ) + k ) * sizeof(INT64)))) # Int64  |-> (Znth ((n * W ) + k ) dl 0))
  **  (Int64Array.missing_i dp ((n * W ) + k ) 0 ((n + 1 ) * W ) dl )
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
.

Definition solver_partial_solve_wit_28 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= (((n - 2 ) * W ) + (k - 1 ) ))) (PreH2 : ((((n - 2 ) * W ) + (k - 1 ) ) < ((n + 1 ) * W ))) (PreH3 : (0 <= (((n - 2 ) * W ) + k ))) (PreH4 : ((((n - 2 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH5 : ((Znth ((n * W ) + k ) dl 0) <= INT64_MAX)) (PreH6 : ((Znth ((n * W ) + k ) dl 0) >= INT64_MIN)) (PreH7 : (n >= 2)) (PreH8 : (0 <= ((n * W ) + k ))) (PreH9 : (((n * W ) + k ) < ((n + 1 ) * W ))) (PreH10 : (j > k)) (PreH11 : (W = (k + 1 ))) (PreH12 : (2 <= n)) (PreH13 : (n <= 200000)) (PreH14 : (2 <= k)) (PreH15 : (k <= (Zmin (n) (10)))) (PreH16 : (0 <= ((n + 1 ) * W ))) (PreH17 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH18 : (2 <= j)) (PreH19 : (j <= (k + 1 ))) (PreH20 : (P082ColumnsState n k j dl pl )) (PreH21 : (P082SemanticColumns n k j dl pl )),
  (Int64Array.full dp ((n + 1 ) * W ) dl )
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
|--
  “ (0 <= (((n - 2 ) * W ) + (k - 1 ) )) ”
  &&  “ ((((n - 2 ) * W ) + (k - 1 ) ) < ((n + 1 ) * W )) ”
  &&  “ (0 <= (((n - 2 ) * W ) + k )) ”
  &&  “ ((((n - 2 ) * W ) + k ) < ((n + 1 ) * W )) ”
  &&  “ ((Znth ((n * W ) + k ) dl 0) <= INT64_MAX) ”
  &&  “ ((Znth ((n * W ) + k ) dl 0) >= INT64_MIN) ”
  &&  “ (n >= 2) ”
  &&  “ (0 <= ((n * W ) + k )) ”
  &&  “ (((n * W ) + k ) < ((n + 1 ) * W )) ”
  &&  “ (j > k) ”
  &&  “ (W = (k + 1 )) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= (Zmin (n) (10))) ”
  &&  “ (0 <= ((n + 1 ) * W )) ”
  &&  “ (((n + 1 ) * W ) <= UINT_MAX) ”
  &&  “ (2 <= j) ”
  &&  “ (j <= (k + 1 )) ”
  &&  “ (P082ColumnsState n k j dl pl ) ”
  &&  “ (P082SemanticColumns n k j dl pl ) ”
  &&  (((dp + ((((n - 2 ) * W ) + (k - 1 ) ) * sizeof(INT64)))) # Int64  |-> (Znth (((n - 2 ) * W ) + (k - 1 ) ) dl 0))
  **  (Int64Array.missing_i dp (((n - 2 ) * W ) + (k - 1 ) ) 0 ((n + 1 ) * W ) dl )
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
.

Definition solver_partial_solve_wit_29 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (j: Z) (dp: Z) (pref: Z)  (PreH1 : (0 <= (((n - 2 ) * W ) + (k - 1 ) ))) (PreH2 : ((((n - 2 ) * W ) + (k - 1 ) ) < ((n + 1 ) * W ))) (PreH3 : (0 <= (((n - 2 ) * W ) + k ))) (PreH4 : ((((n - 2 ) * W ) + k ) < ((n + 1 ) * W ))) (PreH5 : ((Znth ((n * W ) + k ) dl 0) <= INT64_MAX)) (PreH6 : ((Znth ((n * W ) + k ) dl 0) >= INT64_MIN)) (PreH7 : (n >= 2)) (PreH8 : (0 <= ((n * W ) + k ))) (PreH9 : (((n * W ) + k ) < ((n + 1 ) * W ))) (PreH10 : (j > k)) (PreH11 : (W = (k + 1 ))) (PreH12 : (2 <= n)) (PreH13 : (n <= 200000)) (PreH14 : (2 <= k)) (PreH15 : (k <= (Zmin (n) (10)))) (PreH16 : (0 <= ((n + 1 ) * W ))) (PreH17 : (((n + 1 ) * W ) <= UINT_MAX)) (PreH18 : (2 <= j)) (PreH19 : (j <= (k + 1 ))) (PreH20 : (P082ColumnsState n k j dl pl )) (PreH21 : (P082SemanticColumns n k j dl pl )),
  (Int64Array.full dp ((n + 1 ) * W ) dl )
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
|--
  “ (0 <= (((n - 2 ) * W ) + (k - 1 ) )) ”
  &&  “ ((((n - 2 ) * W ) + (k - 1 ) ) < ((n + 1 ) * W )) ”
  &&  “ (0 <= (((n - 2 ) * W ) + k )) ”
  &&  “ ((((n - 2 ) * W ) + k ) < ((n + 1 ) * W )) ”
  &&  “ ((Znth ((n * W ) + k ) dl 0) <= INT64_MAX) ”
  &&  “ ((Znth ((n * W ) + k ) dl 0) >= INT64_MIN) ”
  &&  “ (n >= 2) ”
  &&  “ (0 <= ((n * W ) + k )) ”
  &&  “ (((n * W ) + k ) < ((n + 1 ) * W )) ”
  &&  “ (j > k) ”
  &&  “ (W = (k + 1 )) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= (Zmin (n) (10))) ”
  &&  “ (0 <= ((n + 1 ) * W )) ”
  &&  “ (((n + 1 ) * W ) <= UINT_MAX) ”
  &&  “ (2 <= j) ”
  &&  “ (j <= (k + 1 )) ”
  &&  “ (P082ColumnsState n k j dl pl ) ”
  &&  “ (P082SemanticColumns n k j dl pl ) ”
  &&  (((dp + ((((n - 2 ) * W ) + k ) * sizeof(INT64)))) # Int64  |-> (Znth (((n - 2 ) * W ) + k ) dl 0))
  **  (Int64Array.missing_i dp (((n - 2 ) * W ) + k ) 0 ((n + 1 ) * W ) dl )
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
.

Definition solver_partial_solve_wit_30 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (ans: Z) (dp: Z) (pref: Z)  (PreH1 : (W = (k + 1 ))) (PreH2 : (P082FinalValue n k dl ans )),
  (Int64Array.full dp ((n + 1 ) * W ) dl )
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
|--
  “ (W = (k + 1 )) ”
  &&  “ (P082FinalValue n k dl ans ) ”
  &&  (Int64Array.full dp ((n + 1 ) * (k + 1 ) ) dl )
  **  (Int64Array.full pref ((n + 1 ) * W ) pl )
.

Definition solver_partial_solve_wit_31 :=
forall (n: Z) (k: Z) (dl: (@list Z)) (pl: (@list Z)) (W: Z) (ans: Z) (pref: Z)  (PreH1 : (W = (k + 1 ))) (PreH2 : (P082FinalValue n k dl ans )),
  (Int64Array.full pref ((n + 1 ) * W ) pl )
|--
  “ (W = (k + 1 )) ”
  &&  “ (P082FinalValue n k dl ans ) ”
  &&  (Int64Array.full pref ((n + 1 ) * (k + 1 ) ) pl )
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
Axiom proof_of_solver_safety_wit_93 : solver_safety_wit_93.
Axiom proof_of_solver_safety_wit_94 : solver_safety_wit_94.
Axiom proof_of_solver_safety_wit_95 : solver_safety_wit_95.
Axiom proof_of_solver_safety_wit_96 : solver_safety_wit_96.
Axiom proof_of_solver_safety_wit_97 : solver_safety_wit_97.
Axiom proof_of_solver_safety_wit_98 : solver_safety_wit_98.
Axiom proof_of_solver_safety_wit_99 : solver_safety_wit_99.
Axiom proof_of_solver_safety_wit_100 : solver_safety_wit_100.
Axiom proof_of_solver_safety_wit_101 : solver_safety_wit_101.
Axiom proof_of_solver_safety_wit_102 : solver_safety_wit_102.
Axiom proof_of_solver_safety_wit_103 : solver_safety_wit_103.
Axiom proof_of_solver_safety_wit_104 : solver_safety_wit_104.
Axiom proof_of_solver_safety_wit_105 : solver_safety_wit_105.
Axiom proof_of_solver_safety_wit_106 : solver_safety_wit_106.
Axiom proof_of_solver_safety_wit_107 : solver_safety_wit_107.
Axiom proof_of_solver_safety_wit_108 : solver_safety_wit_108.
Axiom proof_of_solver_safety_wit_109 : solver_safety_wit_109.
Axiom proof_of_solver_safety_wit_110 : solver_safety_wit_110.
Axiom proof_of_solver_entail_wit_1 : solver_entail_wit_1.
Axiom proof_of_solver_entail_wit_2 : solver_entail_wit_2.
Axiom proof_of_solver_entail_wit_3 : solver_entail_wit_3.
Axiom proof_of_solver_entail_wit_4 : solver_entail_wit_4.
Axiom proof_of_solver_entail_wit_5 : solver_entail_wit_5.
Axiom proof_of_solver_entail_wit_6 : solver_entail_wit_6.
Axiom proof_of_solver_entail_wit_7 : solver_entail_wit_7.
Axiom proof_of_solver_entail_wit_8_1 : solver_entail_wit_8_1.
Axiom proof_of_solver_entail_wit_8_2 : solver_entail_wit_8_2.
Axiom proof_of_solver_entail_wit_9 : solver_entail_wit_9.
Axiom proof_of_solver_entail_wit_10_1 : solver_entail_wit_10_1.
Axiom proof_of_solver_entail_wit_10_2 : solver_entail_wit_10_2.
Axiom proof_of_solver_entail_wit_10_3 : solver_entail_wit_10_3.
Axiom proof_of_solver_entail_wit_10_4 : solver_entail_wit_10_4.
Axiom proof_of_solver_entail_wit_11_1 : solver_entail_wit_11_1.
Axiom proof_of_solver_entail_wit_11_2 : solver_entail_wit_11_2.
Axiom proof_of_solver_entail_wit_11_3 : solver_entail_wit_11_3.
Axiom proof_of_solver_entail_wit_11_4 : solver_entail_wit_11_4.
Axiom proof_of_solver_entail_wit_12_1 : solver_entail_wit_12_1.
Axiom proof_of_solver_entail_wit_12_2 : solver_entail_wit_12_2.
Axiom proof_of_solver_entail_wit_12_3 : solver_entail_wit_12_3.
Axiom proof_of_solver_entail_wit_12_4 : solver_entail_wit_12_4.
Axiom proof_of_solver_entail_wit_13 : solver_entail_wit_13.
Axiom proof_of_solver_entail_wit_14 : solver_entail_wit_14.
Axiom proof_of_solver_entail_wit_15 : solver_entail_wit_15.
Axiom proof_of_solver_entail_wit_16 : solver_entail_wit_16.
Axiom proof_of_solver_return_wit_1 : solver_return_wit_1.
Axiom proof_of_solver_partial_solve_wit_1_pure : solver_partial_solve_wit_1_pure.
Axiom proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1.
Axiom proof_of_solver_partial_solve_wit_2_pure : solver_partial_solve_wit_2_pure.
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

End VC_Correct.
