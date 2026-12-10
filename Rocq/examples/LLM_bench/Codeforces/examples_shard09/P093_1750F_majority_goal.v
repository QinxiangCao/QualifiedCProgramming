From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_lib.
Local Open Scope sac.

Module Specs.
Module solver.
Definition default : naive_C_Rules.Spec ([i32; i64], i64)%ctype :=
  fun F =>
HoareFun ([i32; i64], i64)%ctype
  (fun '((_ as n), (_ as m)) =>
  (“ (1 <= n) ”
  &&  “ (n <= 5000) ”
  &&  “ (10 <= m) ”
  &&  “ (m <= 1000000000) ”
  &&  emp))
  (fun '((_ as n), (_ as m)) retval =>
  (“ (Spec n m retval ) ”
  &&  emp))
  F.
End solver.
Module free.
Definition default : naive_C_Rules.Spec ([ * void], void)%ctype :=
  fun F =>
ALL (count: Z),
ALL (cells: (@list (@option Z))),
HoareFun ([ * void], void)%ctype
  (fun ptr =>
  (“ (0 <= count) ”
  &&  “ (((@Zlength (@option Z)) (cells)) = count) ”
  &&  (Int64Array.mixed_full ptr count cells )))
  (fun ptr (_ : unit) =>
  (TT && emp ))
  F.
End free.
Module malloc.
Definition default : naive_C_Rules.Spec ([u32],  * void)%ctype :=
  fun F =>
ALL (count: Z),
HoareFun ([u32],  * void)%ctype
  (fun size =>
  (“ (0 <= count) ”
  &&  “ (size = (count * 8 )) ”
  &&  emp))
  (fun size retval =>
  ((Int64Array.undef_full retval count )))
  F.
End malloc.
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
Module malloc.
Definition default : Assertion :=
  func_ptr_spec ( &( "malloc" ) ) Specs.malloc.default.
End malloc.
End FnPtrSpec.

(*----- Function solver -----*)

Definition solver_safety_wit_1 :=
forall (n: Z) (m: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 5000)) (PreH3 : (10 <= m)) (PreH4 : (m <= 1000000000)),
  ((( &( "A" ) )) # Ptr  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
|--
  “ ((n + 2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n + 2 )) ”
.

Definition solver_safety_wit_2 :=
forall (n: Z) (m: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 5000)) (PreH3 : (10 <= m)) (PreH4 : (m <= 1000000000)),
  ((( &( "A" ) )) # Ptr  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_3 :=
forall (n: Z) (m: Z) (retval: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 5000)) (PreH3 : (10 <= m)) (PreH4 : (m <= 1000000000)),
  ((( &( "Q" ) )) # Ptr  |->_)
  **  (Int64Array.undef_full retval (n + 2 ) )
  **  ((( &( "A" ) )) # Ptr  |-> retval)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
|--
  “ (((2 * n ) + 4 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((2 * n ) + 4 )) ”
.

Definition solver_safety_wit_4 :=
forall (n: Z) (m: Z) (retval: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 5000)) (PreH3 : (10 <= m)) (PreH4 : (m <= 1000000000)),
  ((( &( "Q" ) )) # Ptr  |->_)
  **  (Int64Array.undef_full retval (n + 2 ) )
  **  ((( &( "A" ) )) # Ptr  |-> retval)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
|--
  “ ((2 * n ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (2 * n )) ”
.

Definition solver_safety_wit_5 :=
forall (n: Z) (m: Z) (retval: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 5000)) (PreH3 : (10 <= m)) (PreH4 : (m <= 1000000000)),
  ((( &( "Q" ) )) # Ptr  |->_)
  **  (Int64Array.undef_full retval (n + 2 ) )
  **  ((( &( "A" ) )) # Ptr  |-> retval)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_6 :=
forall (n: Z) (m: Z) (retval: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 5000)) (PreH3 : (10 <= m)) (PreH4 : (m <= 1000000000)),
  ((( &( "Q" ) )) # Ptr  |->_)
  **  (Int64Array.undef_full retval (n + 2 ) )
  **  ((( &( "A" ) )) # Ptr  |-> retval)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
|--
  “ (4 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 4) ”
.

Definition solver_safety_wit_7 :=
forall (n: Z) (m: Z) (retval: Z) (retval_2: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 5000)) (PreH3 : (10 <= m)) (PreH4 : (m <= 1000000000)),
  ((( &( "pow2" ) )) # Ptr  |->_)
  **  (Int64Array.undef_full retval_2 ((2 * n ) + 4 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> retval_2)
  **  (Int64Array.undef_full retval (n + 2 ) )
  **  ((( &( "A" ) )) # Ptr  |-> retval)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
|--
  “ ((n + 2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n + 2 )) ”
.

Definition solver_safety_wit_8 :=
forall (n: Z) (m: Z) (retval: Z) (retval_2: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 5000)) (PreH3 : (10 <= m)) (PreH4 : (m <= 1000000000)),
  ((( &( "pow2" ) )) # Ptr  |->_)
  **  (Int64Array.undef_full retval_2 ((2 * n ) + 4 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> retval_2)
  **  (Int64Array.undef_full retval (n + 2 ) )
  **  ((( &( "A" ) )) # Ptr  |-> retval)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_9 :=
forall (n: Z) (m: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 5000)) (PreH3 : (10 <= m)) (PreH4 : (m <= 1000000000)),
  ((( &( "Brow" ) )) # Ptr  |->_)
  **  (Int64Array.undef_full retval_3 (n + 2 ) )
  **  ((( &( "pow2" ) )) # Ptr  |-> retval_3)
  **  (Int64Array.undef_full retval_2 ((2 * n ) + 4 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> retval_2)
  **  (Int64Array.undef_full retval (n + 2 ) )
  **  ((( &( "A" ) )) # Ptr  |-> retval)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
|--
  “ ((n + 2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n + 2 )) ”
.

Definition solver_safety_wit_10 :=
forall (n: Z) (m: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 5000)) (PreH3 : (10 <= m)) (PreH4 : (m <= 1000000000)),
  ((( &( "Brow" ) )) # Ptr  |->_)
  **  (Int64Array.undef_full retval_3 (n + 2 ) )
  **  ((( &( "pow2" ) )) # Ptr  |-> retval_3)
  **  (Int64Array.undef_full retval_2 ((2 * n ) + 4 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> retval_2)
  **  (Int64Array.undef_full retval (n + 2 ) )
  **  ((( &( "A" ) )) # Ptr  |-> retval)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_11 :=
forall (n: Z) (m: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 5000)) (PreH3 : (10 <= m)) (PreH4 : (m <= 1000000000)),
  ((( &( "P" ) )) # Ptr  |->_)
  **  (Int64Array.undef_full retval_4 (n + 2 ) )
  **  ((( &( "Brow" ) )) # Ptr  |-> retval_4)
  **  (Int64Array.undef_full retval_3 (n + 2 ) )
  **  ((( &( "pow2" ) )) # Ptr  |-> retval_3)
  **  (Int64Array.undef_full retval_2 ((2 * n ) + 4 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> retval_2)
  **  (Int64Array.undef_full retval (n + 2 ) )
  **  ((( &( "A" ) )) # Ptr  |-> retval)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
|--
  “ ((n + 2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n + 2 )) ”
.

Definition solver_safety_wit_12 :=
forall (n: Z) (m: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 5000)) (PreH3 : (10 <= m)) (PreH4 : (m <= 1000000000)),
  ((( &( "P" ) )) # Ptr  |->_)
  **  (Int64Array.undef_full retval_4 (n + 2 ) )
  **  ((( &( "Brow" ) )) # Ptr  |-> retval_4)
  **  (Int64Array.undef_full retval_3 (n + 2 ) )
  **  ((( &( "pow2" ) )) # Ptr  |-> retval_3)
  **  (Int64Array.undef_full retval_2 ((2 * n ) + 4 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> retval_2)
  **  (Int64Array.undef_full retval (n + 2 ) )
  **  ((( &( "A" ) )) # Ptr  |-> retval)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_13 :=
forall (n: Z) (m: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 5000)) (PreH3 : (10 <= m)) (PreH4 : (m <= 1000000000)),
  ((( &( "i" ) )) # Int  |->_)
  **  (Int64Array.undef_full retval_5 (n + 2 ) )
  **  ((( &( "P" ) )) # Ptr  |-> retval_5)
  **  (Int64Array.undef_full retval_4 (n + 2 ) )
  **  ((( &( "Brow" ) )) # Ptr  |-> retval_4)
  **  (Int64Array.undef_full retval_3 (n + 2 ) )
  **  ((( &( "pow2" ) )) # Ptr  |-> retval_3)
  **  (Int64Array.undef_full retval_2 ((2 * n ) + 4 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> retval_2)
  **  (Int64Array.undef_full retval (n + 2 ) )
  **  ((( &( "A" ) )) # Ptr  |-> retval)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_14 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (A: Z) (Brow: Z) (P: Z) (Q: Z) (pow2: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 5000)) (PreH3 : (10 <= m)) (PreH4 : (m <= 1000000000)) (PreH5 : (0 <= i)) (PreH6 : (i <= (n + 2 ))) (PreH7 : (((@Zlength Z) (lA)) = i)) (PreH8 : (((@Zlength Z) (lBrow)) = i)) (PreH9 : (((@Zlength Z) (lP)) = i)) (PreH10 : (lA = (Zeros (i)))) (PreH11 : (lBrow = (Zeros (i)))) (PreH12 : (lP = (Zeros (i)))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  (Int64Array.full A i lA )
  **  (Int64Array.undef_seg A i (n + 2 ) )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow i lBrow )
  **  (Int64Array.undef_seg Brow i (n + 2 ) )
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P i lP )
  **  (Int64Array.undef_seg P i (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.undef_full Q ((2 * n ) + 4 ) )
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.undef_full pow2 (n + 2 ) )
|--
  “ ((n + 2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n + 2 )) ”
.

Definition solver_safety_wit_15 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (A: Z) (Brow: Z) (P: Z) (Q: Z) (pow2: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 5000)) (PreH3 : (10 <= m)) (PreH4 : (m <= 1000000000)) (PreH5 : (0 <= i)) (PreH6 : (i <= (n + 2 ))) (PreH7 : (((@Zlength Z) (lA)) = i)) (PreH8 : (((@Zlength Z) (lBrow)) = i)) (PreH9 : (((@Zlength Z) (lP)) = i)) (PreH10 : (lA = (Zeros (i)))) (PreH11 : (lBrow = (Zeros (i)))) (PreH12 : (lP = (Zeros (i)))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  (Int64Array.full A i lA )
  **  (Int64Array.undef_seg A i (n + 2 ) )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow i lBrow )
  **  (Int64Array.undef_seg Brow i (n + 2 ) )
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P i lP )
  **  (Int64Array.undef_seg P i (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.undef_full Q ((2 * n ) + 4 ) )
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.undef_full pow2 (n + 2 ) )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_16 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (A: Z) (Brow: Z) (P: Z) (Q: Z) (pow2: Z)  (PreH1 : (i < (n + 2 ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (0 <= i)) (PreH7 : (i <= (n + 2 ))) (PreH8 : (((@Zlength Z) (lA)) = i)) (PreH9 : (((@Zlength Z) (lBrow)) = i)) (PreH10 : (((@Zlength Z) (lP)) = i)) (PreH11 : (lA = (Zeros (i)))) (PreH12 : (lBrow = (Zeros (i)))) (PreH13 : (lP = (Zeros (i)))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  (Int64Array.full A i lA )
  **  (Int64Array.undef_seg A i (n + 2 ) )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow i lBrow )
  **  (Int64Array.undef_seg Brow i (n + 2 ) )
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P i lP )
  **  (Int64Array.undef_seg P i (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.undef_full Q ((2 * n ) + 4 ) )
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.undef_full pow2 (n + 2 ) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_17 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (A: Z) (Brow: Z) (P: Z) (Q: Z) (pow2: Z)  (PreH1 : (i < (n + 2 ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (0 <= i)) (PreH7 : (i <= (n + 2 ))) (PreH8 : (((@Zlength Z) (lA)) = i)) (PreH9 : (((@Zlength Z) (lBrow)) = i)) (PreH10 : (((@Zlength Z) (lP)) = i)) (PreH11 : (lA = (Zeros (i)))) (PreH12 : (lBrow = (Zeros (i)))) (PreH13 : (lP = (Zeros (i)))),
  (Int64Array.full A (i + 1 ) ((@app Z) (lA) (((@cons Z) (0) ((@nil Z))))) )
  **  (Int64Array.undef_seg A (i + 1 ) (n + 2 ) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow i lBrow )
  **  (Int64Array.undef_seg Brow i (n + 2 ) )
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P i lP )
  **  (Int64Array.undef_seg P i (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.undef_full Q ((2 * n ) + 4 ) )
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.undef_full pow2 (n + 2 ) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_18 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (A: Z) (Brow: Z) (P: Z) (Q: Z) (pow2: Z)  (PreH1 : (i < (n + 2 ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (0 <= i)) (PreH7 : (i <= (n + 2 ))) (PreH8 : (((@Zlength Z) (lA)) = i)) (PreH9 : (((@Zlength Z) (lBrow)) = i)) (PreH10 : (((@Zlength Z) (lP)) = i)) (PreH11 : (lA = (Zeros (i)))) (PreH12 : (lBrow = (Zeros (i)))) (PreH13 : (lP = (Zeros (i)))),
  (Int64Array.full Brow (i + 1 ) ((@app Z) (lBrow) (((@cons Z) (0) ((@nil Z))))) )
  **  (Int64Array.undef_seg Brow (i + 1 ) (n + 2 ) )
  **  (Int64Array.full A (i + 1 ) ((@app Z) (lA) (((@cons Z) (0) ((@nil Z))))) )
  **  (Int64Array.undef_seg A (i + 1 ) (n + 2 ) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P i lP )
  **  (Int64Array.undef_seg P i (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.undef_full Q ((2 * n ) + 4 ) )
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.undef_full pow2 (n + 2 ) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_19 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (A: Z) (Brow: Z) (P: Z) (Q: Z) (pow2: Z)  (PreH1 : (i < (n + 2 ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (0 <= i)) (PreH7 : (i <= (n + 2 ))) (PreH8 : (((@Zlength Z) (lA)) = i)) (PreH9 : (((@Zlength Z) (lBrow)) = i)) (PreH10 : (((@Zlength Z) (lP)) = i)) (PreH11 : (lA = (Zeros (i)))) (PreH12 : (lBrow = (Zeros (i)))) (PreH13 : (lP = (Zeros (i)))),
  (Int64Array.full P (i + 1 ) ((@app Z) (lP) (((@cons Z) (0) ((@nil Z))))) )
  **  (Int64Array.undef_seg P (i + 1 ) (n + 2 ) )
  **  (Int64Array.full Brow (i + 1 ) ((@app Z) (lBrow) (((@cons Z) (0) ((@nil Z))))) )
  **  (Int64Array.undef_seg Brow (i + 1 ) (n + 2 ) )
  **  (Int64Array.full A (i + 1 ) ((@app Z) (lA) (((@cons Z) (0) ((@nil Z))))) )
  **  (Int64Array.undef_seg A (i + 1 ) (n + 2 ) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.undef_full Q ((2 * n ) + 4 ) )
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.undef_full pow2 (n + 2 ) )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_20 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (A: Z) (Brow: Z) (P: Z) (Q: Z) (pow2: Z)  (PreH1 : (i < (n + 2 ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (0 <= i)) (PreH7 : (i <= (n + 2 ))) (PreH8 : (((@Zlength Z) (lA)) = i)) (PreH9 : (((@Zlength Z) (lBrow)) = i)) (PreH10 : (((@Zlength Z) (lP)) = i)) (PreH11 : (lA = (Zeros (i)))) (PreH12 : (lBrow = (Zeros (i)))) (PreH13 : (lP = (Zeros (i)))),
  (Int64Array.full P (i + 1 ) ((@app Z) (lP) (((@cons Z) (0) ((@nil Z))))) )
  **  (Int64Array.undef_seg P (i + 1 ) (n + 2 ) )
  **  (Int64Array.full Brow (i + 1 ) ((@app Z) (lBrow) (((@cons Z) (0) ((@nil Z))))) )
  **  (Int64Array.undef_seg Brow (i + 1 ) (n + 2 ) )
  **  (Int64Array.full A (i + 1 ) ((@app Z) (lA) (((@cons Z) (0) ((@nil Z))))) )
  **  (Int64Array.undef_seg A (i + 1 ) (n + 2 ) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.undef_full Q ((2 * n ) + 4 ) )
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.undef_full pow2 (n + 2 ) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_21 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (A: Z) (Brow: Z) (P: Z) (Q: Z) (pow2: Z)  (PreH1 : (i >= (n + 2 ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (0 <= i)) (PreH7 : (i <= (n + 2 ))) (PreH8 : (((@Zlength Z) (lA)) = i)) (PreH9 : (((@Zlength Z) (lBrow)) = i)) (PreH10 : (((@Zlength Z) (lP)) = i)) (PreH11 : (lA = (Zeros (i)))) (PreH12 : (lBrow = (Zeros (i)))) (PreH13 : (lP = (Zeros (i)))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  (Int64Array.full A i lA )
  **  (Int64Array.undef_seg A i (n + 2 ) )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow i lBrow )
  **  (Int64Array.undef_seg Brow i (n + 2 ) )
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P i lP )
  **  (Int64Array.undef_seg P i (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.undef_full Q ((2 * n ) + 4 ) )
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.undef_full pow2 (n + 2 ) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_22 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (lQ: (@list Z)) (i: Z) (A: Z) (Brow: Z) (P: Z) (Q: Z) (pow2: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 5000)) (PreH3 : (10 <= m)) (PreH4 : (m <= 1000000000)) (PreH5 : (0 <= i)) (PreH6 : (i <= ((2 * n ) + 4 ))) (PreH7 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH8 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH9 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH10 : (lA = (Zeros ((n + 2 ))))) (PreH11 : (lBrow = (Zeros ((n + 2 ))))) (PreH12 : (lP = (Zeros ((n + 2 ))))) (PreH13 : (((@Zlength Z) (lQ)) = i)) (PreH14 : (lQ = (Zeros (i)))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.full Q i lQ )
  **  (Int64Array.undef_seg Q i ((2 * n ) + 4 ) )
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.undef_full pow2 (n + 2 ) )
|--
  “ (((2 * n ) + 4 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((2 * n ) + 4 )) ”
.

Definition solver_safety_wit_23 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (lQ: (@list Z)) (i: Z) (A: Z) (Brow: Z) (P: Z) (Q: Z) (pow2: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 5000)) (PreH3 : (10 <= m)) (PreH4 : (m <= 1000000000)) (PreH5 : (0 <= i)) (PreH6 : (i <= ((2 * n ) + 4 ))) (PreH7 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH8 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH9 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH10 : (lA = (Zeros ((n + 2 ))))) (PreH11 : (lBrow = (Zeros ((n + 2 ))))) (PreH12 : (lP = (Zeros ((n + 2 ))))) (PreH13 : (((@Zlength Z) (lQ)) = i)) (PreH14 : (lQ = (Zeros (i)))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.full Q i lQ )
  **  (Int64Array.undef_seg Q i ((2 * n ) + 4 ) )
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.undef_full pow2 (n + 2 ) )
|--
  “ ((2 * n ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (2 * n )) ”
.

Definition solver_safety_wit_24 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (lQ: (@list Z)) (i: Z) (A: Z) (Brow: Z) (P: Z) (Q: Z) (pow2: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 5000)) (PreH3 : (10 <= m)) (PreH4 : (m <= 1000000000)) (PreH5 : (0 <= i)) (PreH6 : (i <= ((2 * n ) + 4 ))) (PreH7 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH8 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH9 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH10 : (lA = (Zeros ((n + 2 ))))) (PreH11 : (lBrow = (Zeros ((n + 2 ))))) (PreH12 : (lP = (Zeros ((n + 2 ))))) (PreH13 : (((@Zlength Z) (lQ)) = i)) (PreH14 : (lQ = (Zeros (i)))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.full Q i lQ )
  **  (Int64Array.undef_seg Q i ((2 * n ) + 4 ) )
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.undef_full pow2 (n + 2 ) )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_25 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (lQ: (@list Z)) (i: Z) (A: Z) (Brow: Z) (P: Z) (Q: Z) (pow2: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 5000)) (PreH3 : (10 <= m)) (PreH4 : (m <= 1000000000)) (PreH5 : (0 <= i)) (PreH6 : (i <= ((2 * n ) + 4 ))) (PreH7 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH8 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH9 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH10 : (lA = (Zeros ((n + 2 ))))) (PreH11 : (lBrow = (Zeros ((n + 2 ))))) (PreH12 : (lP = (Zeros ((n + 2 ))))) (PreH13 : (((@Zlength Z) (lQ)) = i)) (PreH14 : (lQ = (Zeros (i)))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.full Q i lQ )
  **  (Int64Array.undef_seg Q i ((2 * n ) + 4 ) )
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.undef_full pow2 (n + 2 ) )
|--
  “ (4 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 4) ”
.

Definition solver_safety_wit_26 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (lQ: (@list Z)) (i: Z) (A: Z) (Brow: Z) (P: Z) (Q: Z) (pow2: Z)  (PreH1 : (i < ((2 * n ) + 4 ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (0 <= i)) (PreH7 : (i <= ((2 * n ) + 4 ))) (PreH8 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH9 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH10 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH11 : (lA = (Zeros ((n + 2 ))))) (PreH12 : (lBrow = (Zeros ((n + 2 ))))) (PreH13 : (lP = (Zeros ((n + 2 ))))) (PreH14 : (((@Zlength Z) (lQ)) = i)) (PreH15 : (lQ = (Zeros (i)))),
  (Int64Array.full Q (i + 1 ) ((@app Z) (lQ) (((@cons Z) (0) ((@nil Z))))) )
  **  (Int64Array.undef_seg Q (i + 1 ) ((2 * n ) + 4 ) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.undef_full pow2 (n + 2 ) )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_27 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (lQ: (@list Z)) (i: Z) (A: Z) (Brow: Z) (P: Z) (Q: Z) (pow2: Z)  (PreH1 : (i < ((2 * n ) + 4 ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (0 <= i)) (PreH7 : (i <= ((2 * n ) + 4 ))) (PreH8 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH9 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH10 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH11 : (lA = (Zeros ((n + 2 ))))) (PreH12 : (lBrow = (Zeros ((n + 2 ))))) (PreH13 : (lP = (Zeros ((n + 2 ))))) (PreH14 : (((@Zlength Z) (lQ)) = i)) (PreH15 : (lQ = (Zeros (i)))),
  (Int64Array.full Q (i + 1 ) ((@app Z) (lQ) (((@cons Z) (0) ((@nil Z))))) )
  **  (Int64Array.undef_seg Q (i + 1 ) ((2 * n ) + 4 ) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.undef_full pow2 (n + 2 ) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_28 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (lQ: (@list Z)) (i: Z) (A: Z) (Brow: Z) (P: Z) (Q: Z) (pow2: Z)  (PreH1 : (i < ((2 * n ) + 4 ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (0 <= i)) (PreH7 : (i <= ((2 * n ) + 4 ))) (PreH8 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH9 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH10 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH11 : (lA = (Zeros ((n + 2 ))))) (PreH12 : (lBrow = (Zeros ((n + 2 ))))) (PreH13 : (lP = (Zeros ((n + 2 ))))) (PreH14 : (((@Zlength Z) (lQ)) = i)) (PreH15 : (lQ = (Zeros (i)))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.full Q i lQ )
  **  (Int64Array.undef_seg Q i ((2 * n ) + 4 ) )
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.undef_full pow2 (n + 2 ) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_29 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (lQ: (@list Z)) (i: Z) (A: Z) (Brow: Z) (P: Z) (Q: Z) (pow2: Z)  (PreH1 : (i >= ((2 * n ) + 4 ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (0 <= i)) (PreH7 : (i <= ((2 * n ) + 4 ))) (PreH8 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH9 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH10 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH11 : (lA = (Zeros ((n + 2 ))))) (PreH12 : (lBrow = (Zeros ((n + 2 ))))) (PreH13 : (lP = (Zeros ((n + 2 ))))) (PreH14 : (((@Zlength Z) (lQ)) = i)) (PreH15 : (lQ = (Zeros (i)))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.full Q i lQ )
  **  (Int64Array.undef_seg Q i ((2 * n ) + 4 ) )
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.undef_full pow2 (n + 2 ) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_30 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (lQ: (@list Z)) (i: Z) (A: Z) (Brow: Z) (P: Z) (Q: Z) (pow2: Z)  (PreH1 : (i >= ((2 * n ) + 4 ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (0 <= i)) (PreH7 : (i <= ((2 * n ) + 4 ))) (PreH8 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH9 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH10 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH11 : (lA = (Zeros ((n + 2 ))))) (PreH12 : (lBrow = (Zeros ((n + 2 ))))) (PreH13 : (lP = (Zeros ((n + 2 ))))) (PreH14 : (((@Zlength Z) (lQ)) = i)) (PreH15 : (lQ = (Zeros (i)))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.full Q i lQ )
  **  (Int64Array.undef_seg Q i ((2 * n ) + 4 ) )
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.undef_full pow2 (n + 2 ) )
|--
  “ ((1 <> (INT64_MIN)) \/ (m <> (-1))) ”
  &&  “ (m <> 0) ”
.

Definition solver_safety_wit_31 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (lQ: (@list Z)) (i: Z) (A: Z) (Brow: Z) (P: Z) (Q: Z) (pow2: Z)  (PreH1 : (i >= ((2 * n ) + 4 ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (0 <= i)) (PreH7 : (i <= ((2 * n ) + 4 ))) (PreH8 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH9 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH10 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH11 : (lA = (Zeros ((n + 2 ))))) (PreH12 : (lBrow = (Zeros ((n + 2 ))))) (PreH13 : (lP = (Zeros ((n + 2 ))))) (PreH14 : (((@Zlength Z) (lQ)) = i)) (PreH15 : (lQ = (Zeros (i)))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.full Q i lQ )
  **  (Int64Array.undef_seg Q i ((2 * n ) + 4 ) )
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.undef_full pow2 (n + 2 ) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_32 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (lQ: (@list Z)) (i: Z) (A: Z) (Brow: Z) (P: Z) (Q: Z) (pow2: Z)  (PreH1 : (i >= ((2 * n ) + 4 ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (0 <= i)) (PreH7 : (i <= ((2 * n ) + 4 ))) (PreH8 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH9 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH10 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH11 : (lA = (Zeros ((n + 2 ))))) (PreH12 : (lBrow = (Zeros ((n + 2 ))))) (PreH13 : (lP = (Zeros ((n + 2 ))))) (PreH14 : (((@Zlength Z) (lQ)) = i)) (PreH15 : (lQ = (Zeros (i)))),
  (((pow2 + (0 * sizeof(INT64)))) # Int64  |-> (1 % ( m ) ))
  **  (Int64Array.undef_seg pow2 1 (n + 2 ) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.full Q i lQ )
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_33 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (lQ: (@list Z)) (lpow2: (@list Z)) (i: Z) (A: Z) (Brow: Z) (P: Z) (Q: Z) (pow2: Z)  (PreH1 : (i <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= (n + 1 ))) (PreH8 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH9 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH10 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH11 : (lA = (Zeros ((n + 2 ))))) (PreH12 : (lBrow = (Zeros ((n + 2 ))))) (PreH13 : (lP = (Zeros ((n + 2 ))))) (PreH14 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH15 : (lQ = (Zeros (((2 * n ) + 4 ))))) (PreH16 : (((@Zlength Z) (lpow2)) = i)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))),
  (Int64Array.full pow2 (i + 1 ) ((@app Z) (lpow2) (((@cons Z) ((((Znth (i - 1 ) lpow2 0) * 2 ) % ( m ) )) ((@nil Z))))) )
  **  (Int64Array.undef_seg pow2 (i + 1 ) (n + 2 ) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_34 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (lQ: (@list Z)) (lpow2: (@list Z)) (i: Z) (A: Z) (Brow: Z) (P: Z) (Q: Z) (pow2: Z)  (PreH1 : (i <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= (n + 1 ))) (PreH8 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH9 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH10 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH11 : (lA = (Zeros ((n + 2 ))))) (PreH12 : (lBrow = (Zeros ((n + 2 ))))) (PreH13 : (lP = (Zeros ((n + 2 ))))) (PreH14 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH15 : (lQ = (Zeros (((2 * n ) + 4 ))))) (PreH16 : (((@Zlength Z) (lpow2)) = i)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))),
  (Int64Array.full pow2 (i + 1 ) ((@app Z) (lpow2) (((@cons Z) ((((Znth (i - 1 ) lpow2 0) * 2 ) % ( m ) )) ((@nil Z))))) )
  **  (Int64Array.undef_seg pow2 (i + 1 ) (n + 2 ) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_35 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (lQ: (@list Z)) (lpow2: (@list Z)) (i: Z) (A: Z) (Brow: Z) (P: Z) (Q: Z) (pow2: Z)  (PreH1 : (i <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= (n + 1 ))) (PreH8 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH9 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH10 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH11 : (lA = (Zeros ((n + 2 ))))) (PreH12 : (lBrow = (Zeros ((n + 2 ))))) (PreH13 : (lP = (Zeros ((n + 2 ))))) (PreH14 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH15 : (lQ = (Zeros (((2 * n ) + 4 ))))) (PreH16 : (((@Zlength Z) (lpow2)) = i)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))),
  (Int64Array.full pow2 i lpow2 )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.undef_seg pow2 i (n + 2 ) )
|--
  “ ((((Znth (i - 1 ) lpow2 0) * 2 ) <> (INT64_MIN)) \/ (m <> (-1))) ”
  &&  “ (m <> 0) ”
.

Definition solver_safety_wit_36 :=
(
forall (n: Z) (m: Z) (lA: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (lQ: (@list Z)) (lpow2: (@list Z)) (i: Z) (A: Z) (Brow: Z) (P: Z) (Q: Z) (pow2: Z)  (PreH1 : (i <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= (n + 1 ))) (PreH8 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH9 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH10 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH11 : (lA = (Zeros ((n + 2 ))))) (PreH12 : (lBrow = (Zeros ((n + 2 ))))) (PreH13 : (lP = (Zeros ((n + 2 ))))) (PreH14 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH15 : (lQ = (Zeros (((2 * n ) + 4 ))))) (PreH16 : (((@Zlength Z) (lpow2)) = i)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))),
  (Int64Array.full pow2 i lpow2 )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.undef_seg pow2 i (n + 2 ) )
|--
  “ (((Znth (i - 1 ) lpow2 0) * 2 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth (i - 1 ) lpow2 0) * 2 )) ”
) \/
(
forall (n: Z) (m: Z) (lA: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (lQ: (@list Z)) (lpow2: (@list Z)) (i: Z) (A: Z) (Brow: Z) (P: Z) (Q: Z) (pow2: Z)  (PreH1 : (i <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= (n + 1 ))) (PreH8 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH9 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH10 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH11 : (lA = (Zeros ((n + 2 ))))) (PreH12 : (lBrow = (Zeros ((n + 2 ))))) (PreH13 : (lP = (Zeros ((n + 2 ))))) (PreH14 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH15 : (lQ = (Zeros (((2 * n ) + 4 ))))) (PreH16 : (((@Zlength Z) (lpow2)) = i)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))),
  (Int64Array.full pow2 i lpow2 )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.undef_seg pow2 i (n + 2 ) )
|--
  “ (((Znth (i - 1 ) lpow2 0) * 2 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth (i - 1 ) lpow2 0) * 2 )) ”
).

Definition solver_safety_wit_36_split_goal_1 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (lQ: (@list Z)) (lpow2: (@list Z)) (i: Z) (A: Z) (Brow: Z) (P: Z) (Q: Z) (pow2: Z)  (PreH1 : (i <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= (n + 1 ))) (PreH8 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH9 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH10 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH11 : (lA = (Zeros ((n + 2 ))))) (PreH12 : (lBrow = (Zeros ((n + 2 ))))) (PreH13 : (lP = (Zeros ((n + 2 ))))) (PreH14 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH15 : (lQ = (Zeros (((2 * n ) + 4 ))))) (PreH16 : (((@Zlength Z) (lpow2)) = i)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))),
  (Int64Array.full pow2 i lpow2 )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.undef_seg pow2 i (n + 2 ) )
|--
  “ (((Znth (i - 1 ) lpow2 0) * 2 ) <= INT64_MAX) ”
.

Definition solver_safety_wit_36_split_goal_2 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (lQ: (@list Z)) (lpow2: (@list Z)) (i: Z) (A: Z) (Brow: Z) (P: Z) (Q: Z) (pow2: Z)  (PreH1 : (i <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= (n + 1 ))) (PreH8 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH9 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH10 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH11 : (lA = (Zeros ((n + 2 ))))) (PreH12 : (lBrow = (Zeros ((n + 2 ))))) (PreH13 : (lP = (Zeros ((n + 2 ))))) (PreH14 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH15 : (lQ = (Zeros (((2 * n ) + 4 ))))) (PreH16 : (((@Zlength Z) (lpow2)) = i)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))),
  (Int64Array.full pow2 i lpow2 )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.undef_seg pow2 i (n + 2 ) )
|--
  “ ((INT64_MIN) <= ((Znth (i - 1 ) lpow2 0) * 2 )) ”
.

Definition solver_safety_wit_37 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (lQ: (@list Z)) (lpow2: (@list Z)) (i: Z) (A: Z) (Brow: Z) (P: Z) (Q: Z) (pow2: Z)  (PreH1 : (i <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= (n + 1 ))) (PreH8 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH9 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH10 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH11 : (lA = (Zeros ((n + 2 ))))) (PreH12 : (lBrow = (Zeros ((n + 2 ))))) (PreH13 : (lP = (Zeros ((n + 2 ))))) (PreH14 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH15 : (lQ = (Zeros (((2 * n ) + 4 ))))) (PreH16 : (((@Zlength Z) (lpow2)) = i)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.full pow2 i lpow2 )
  **  (Int64Array.undef_seg pow2 i (n + 2 ) )
|--
  “ ((i - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i - 1 )) ”
.

Definition solver_safety_wit_38 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (lQ: (@list Z)) (lpow2: (@list Z)) (i: Z) (A: Z) (Brow: Z) (P: Z) (Q: Z) (pow2: Z)  (PreH1 : (i <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= (n + 1 ))) (PreH8 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH9 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH10 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH11 : (lA = (Zeros ((n + 2 ))))) (PreH12 : (lBrow = (Zeros ((n + 2 ))))) (PreH13 : (lP = (Zeros ((n + 2 ))))) (PreH14 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH15 : (lQ = (Zeros (((2 * n ) + 4 ))))) (PreH16 : (((@Zlength Z) (lpow2)) = i)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.full pow2 i lpow2 )
  **  (Int64Array.undef_seg pow2 i (n + 2 ) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_39 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (lQ: (@list Z)) (lpow2: (@list Z)) (i: Z) (A: Z) (Brow: Z) (P: Z) (Q: Z) (pow2: Z)  (PreH1 : (i <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= (n + 1 ))) (PreH8 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH9 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH10 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH11 : (lA = (Zeros ((n + 2 ))))) (PreH12 : (lBrow = (Zeros ((n + 2 ))))) (PreH13 : (lP = (Zeros ((n + 2 ))))) (PreH14 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH15 : (lQ = (Zeros (((2 * n ) + 4 ))))) (PreH16 : (((@Zlength Z) (lpow2)) = i)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))),
  (Int64Array.full pow2 i lpow2 )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.undef_seg pow2 i (n + 2 ) )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_40 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (lQ: (@list Z)) (lpow2: (@list Z)) (i: Z) (A: Z) (Brow: Z) (P: Z) (Q: Z) (pow2: Z)  (PreH1 : (i > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= (n + 1 ))) (PreH8 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH9 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH10 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH11 : (lA = (Zeros ((n + 2 ))))) (PreH12 : (lBrow = (Zeros ((n + 2 ))))) (PreH13 : (lP = (Zeros ((n + 2 ))))) (PreH14 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH15 : (lQ = (Zeros (((2 * n ) + 4 ))))) (PreH16 : (((@Zlength Z) (lpow2)) = i)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.full pow2 i lpow2 )
  **  (Int64Array.undef_seg pow2 i (n + 2 ) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_41 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (i <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= (n + 1 ))) (PreH8 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH9 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH10 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH11 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH12 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH14 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH15 : (lQ = (DPQ (m) (n) ((i - 1 ))))),
  ((( &( "blocked" ) )) # Int64  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_42 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (i <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= (n + 1 ))) (PreH8 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH9 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH10 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH11 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH12 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH14 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH15 : (lQ = (DPQ (m) (n) ((i - 1 ))))),
  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "blocked" ) )) # Int64  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_43 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (j < i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (1 <= j)) (PreH9 : (j <= i)) (PreH10 : (0 <= blocked)) (PreH11 : (blocked < m)) (PreH12 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH13 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH14 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH15 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH16 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH18 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH19 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH20 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH21 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  ((( &( "d" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ ((i - j ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i - j )) ”
.

Definition solver_safety_wit_44 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (j < i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (1 <= j)) (PreH9 : (j <= i)) (PreH10 : (0 <= blocked)) (PreH11 : (blocked < m)) (PreH12 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH13 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH14 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH15 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH16 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH18 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH19 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH20 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH21 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  ((( &( "w" ) )) # Int64  |->_)
  **  ((( &( "d" ) )) # Int  |-> (i - j ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ ((1 <> (INT64_MIN)) \/ (m <> (-1))) ”
  &&  “ (m <> 0) ”
.

Definition solver_safety_wit_45 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (j < i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (1 <= j)) (PreH9 : (j <= i)) (PreH10 : (0 <= blocked)) (PreH11 : (blocked < m)) (PreH12 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH13 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH14 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH15 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH16 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH18 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH19 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH20 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH21 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  ((( &( "w" ) )) # Int64  |->_)
  **  ((( &( "d" ) )) # Int  |-> (i - j ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_46 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (j < i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (1 <= j)) (PreH9 : (j <= i)) (PreH10 : (0 <= blocked)) (PreH11 : (blocked < m)) (PreH12 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH13 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH14 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH15 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH16 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH18 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH19 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH20 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH21 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  ((( &( "z0" ) )) # Int  |->_)
  **  ((( &( "w" ) )) # Int64  |-> (1 % ( m ) ))
  **  ((( &( "d" ) )) # Int  |-> (i - j ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ (((((i - j ) + j ) + 2 ) <> (INT_MIN)) \/ (2 <> (-1))) ”
  &&  “ (2 <> 0) ”
.

Definition solver_safety_wit_47 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (j < i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (1 <= j)) (PreH9 : (j <= i)) (PreH10 : (0 <= blocked)) (PreH11 : (blocked < m)) (PreH12 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH13 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH14 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH15 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH16 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH18 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH19 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH20 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH21 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  ((( &( "z0" ) )) # Int  |->_)
  **  ((( &( "w" ) )) # Int64  |-> (1 % ( m ) ))
  **  ((( &( "d" ) )) # Int  |-> (i - j ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ ((((i - j ) + j ) + 2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((i - j ) + j ) + 2 )) ”
.

Definition solver_safety_wit_48 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (j < i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (1 <= j)) (PreH9 : (j <= i)) (PreH10 : (0 <= blocked)) (PreH11 : (blocked < m)) (PreH12 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH13 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH14 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH15 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH16 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH18 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH19 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH20 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH21 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  ((( &( "z0" ) )) # Int  |->_)
  **  ((( &( "w" ) )) # Int64  |-> (1 % ( m ) ))
  **  ((( &( "d" ) )) # Int  |-> (i - j ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ (((i - j ) + j ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((i - j ) + j )) ”
.

Definition solver_safety_wit_49 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (j < i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (1 <= j)) (PreH9 : (j <= i)) (PreH10 : (0 <= blocked)) (PreH11 : (blocked < m)) (PreH12 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH13 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH14 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH15 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH16 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH18 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH19 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH20 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH21 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  ((( &( "z0" ) )) # Int  |->_)
  **  ((( &( "w" ) )) # Int64  |-> (1 % ( m ) ))
  **  ((( &( "d" ) )) # Int  |-> (i - j ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_50 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (j < i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (1 <= j)) (PreH9 : (j <= i)) (PreH10 : (0 <= blocked)) (PreH11 : (blocked < m)) (PreH12 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH13 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH14 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH15 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH16 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH18 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH19 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH20 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH21 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  ((( &( "z0" ) )) # Int  |->_)
  **  ((( &( "w" ) )) # Int64  |-> (1 % ( m ) ))
  **  ((( &( "d" ) )) # Int  |-> (i - j ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_51 :=
(
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (j < i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (1 <= j)) (PreH9 : (j <= i)) (PreH10 : (0 <= blocked)) (PreH11 : (blocked < m)) (PreH12 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH13 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH14 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH15 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH16 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH18 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH19 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH20 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH21 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  ((( &( "Lmax" ) )) # Int  |->_)
  **  ((( &( "z0" ) )) # Int  |-> ((((i - j ) + j ) + 2 ) ÷ 2 ))
  **  ((( &( "w" ) )) # Int64  |-> (1 % ( m ) ))
  **  ((( &( "d" ) )) # Int  |-> (i - j ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) )) ”
) \/
(
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (j < i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (1 <= j)) (PreH9 : (j <= i)) (PreH10 : (0 <= blocked)) (PreH11 : (blocked < m)) (PreH12 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH13 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH14 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH15 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH16 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH18 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH19 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH20 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH21 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  ((( &( "Lmax" ) )) # Int  |->_)
  **  ((( &( "z0" ) )) # Int  |-> ((((i - j ) + j ) + 2 ) ÷ 2 ))
  **  ((( &( "w" ) )) # Int64  |-> (1 % ( m ) ))
  **  ((( &( "d" ) )) # Int  |-> (i - j ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) )) ”
).

Definition solver_safety_wit_51_split_goal_1 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (j < i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (1 <= j)) (PreH9 : (j <= i)) (PreH10 : (0 <= blocked)) (PreH11 : (blocked < m)) (PreH12 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH13 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH14 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH15 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH16 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH18 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH19 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH20 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH21 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  ((( &( "Lmax" ) )) # Int  |->_)
  **  ((( &( "z0" ) )) # Int  |-> ((((i - j ) + j ) + 2 ) ÷ 2 ))
  **  ((( &( "w" ) )) # Int64  |-> (1 % ( m ) ))
  **  ((( &( "d" ) )) # Int  |-> (i - j ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) <= INT_MAX) ”
.

Definition solver_safety_wit_51_split_goal_2 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (j < i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (1 <= j)) (PreH9 : (j <= i)) (PreH10 : (0 <= blocked)) (PreH11 : (blocked < m)) (PreH12 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH13 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH14 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH15 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH16 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH18 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH19 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH20 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH21 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  ((( &( "Lmax" ) )) # Int  |->_)
  **  ((( &( "z0" ) )) # Int  |-> ((((i - j ) + j ) + 2 ) ÷ 2 ))
  **  ((( &( "w" ) )) # Int64  |-> (1 % ( m ) ))
  **  ((( &( "d" ) )) # Int  |-> (i - j ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ ((INT_MIN) <= ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) )) ”
.

Definition solver_safety_wit_52 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (j < i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (1 <= j)) (PreH9 : (j <= i)) (PreH10 : (0 <= blocked)) (PreH11 : (blocked < m)) (PreH12 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH13 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH14 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH15 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH16 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH18 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH19 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH20 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH21 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  ((( &( "Lmax" ) )) # Int  |-> ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))
  **  ((( &( "z0" ) )) # Int  |-> ((((i - j ) + j ) + 2 ) ÷ 2 ))
  **  ((( &( "w" ) )) # Int64  |-> (1 % ( m ) ))
  **  ((( &( "d" ) )) # Int  |-> (i - j ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_53 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (0 <= ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))) (PreH2 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < (n + 1 ))) (PreH3 : (blocked <= INT64_MAX)) (PreH4 : (m <= INT64_MAX)) (PreH5 : ((1 % ( m ) ) <= INT64_MAX)) (PreH6 : (blocked >= INT64_MIN)) (PreH7 : (m >= INT64_MIN)) (PreH8 : ((1 % ( m ) ) >= INT64_MIN)) (PreH9 : (j <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : ((i - j ) <= INT_MAX)) (PreH13 : (((((i - j ) + j ) + 2 ) ÷ 2 ) <= INT_MAX)) (PreH14 : (j >= INT_MIN)) (PreH15 : (i >= INT_MIN)) (PreH16 : (n >= INT_MIN)) (PreH17 : ((i - j ) >= INT_MIN)) (PreH18 : (((((i - j ) + j ) + 2 ) ÷ 2 ) >= INT_MIN)) (PreH19 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= 1)) (PreH20 : (j < i)) (PreH21 : (1 <= n)) (PreH22 : (n <= 5000)) (PreH23 : (10 <= m)) (PreH24 : (m <= 1000000000)) (PreH25 : (1 <= i)) (PreH26 : (i <= n)) (PreH27 : (1 <= j)) (PreH28 : (j <= i)) (PreH29 : (0 <= blocked)) (PreH30 : (blocked < m)) (PreH31 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH32 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH33 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH34 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH35 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH36 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH37 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH38 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH39 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH40 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  ((( &( "Lmax" ) )) # Int  |-> ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))
  **  ((( &( "z0" ) )) # Int  |-> ((((i - j ) + j ) + 2 ) ÷ 2 ))
  **  ((( &( "w" ) )) # Int64  |-> (1 % ( m ) ))
  **  ((( &( "d" ) )) # Int  |-> (i - j ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ ((((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) <> (INT64_MIN)) \/ (m <> (-1))) ”
  &&  “ (m <> 0) ”
.

Definition solver_safety_wit_54 :=
(
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (0 <= ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))) (PreH2 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < (n + 1 ))) (PreH3 : (blocked <= INT64_MAX)) (PreH4 : (m <= INT64_MAX)) (PreH5 : ((1 % ( m ) ) <= INT64_MAX)) (PreH6 : (blocked >= INT64_MIN)) (PreH7 : (m >= INT64_MIN)) (PreH8 : ((1 % ( m ) ) >= INT64_MIN)) (PreH9 : (j <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : ((i - j ) <= INT_MAX)) (PreH13 : (((((i - j ) + j ) + 2 ) ÷ 2 ) <= INT_MAX)) (PreH14 : (j >= INT_MIN)) (PreH15 : (i >= INT_MIN)) (PreH16 : (n >= INT_MIN)) (PreH17 : ((i - j ) >= INT_MIN)) (PreH18 : (((((i - j ) + j ) + 2 ) ÷ 2 ) >= INT_MIN)) (PreH19 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= 1)) (PreH20 : (j < i)) (PreH21 : (1 <= n)) (PreH22 : (n <= 5000)) (PreH23 : (10 <= m)) (PreH24 : (m <= 1000000000)) (PreH25 : (1 <= i)) (PreH26 : (i <= n)) (PreH27 : (1 <= j)) (PreH28 : (j <= i)) (PreH29 : (0 <= blocked)) (PreH30 : (blocked < m)) (PreH31 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH32 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH33 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH34 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH35 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH36 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH37 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH38 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH39 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH40 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  ((( &( "Lmax" ) )) # Int  |-> ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))
  **  ((( &( "z0" ) )) # Int  |-> ((((i - j ) + j ) + 2 ) ÷ 2 ))
  **  ((( &( "w" ) )) # Int64  |-> (1 % ( m ) ))
  **  ((( &( "d" ) )) # Int  |-> (i - j ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ (((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m )) ”
) \/
(
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (0 <= ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))) (PreH2 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < (n + 1 ))) (PreH3 : (blocked <= INT64_MAX)) (PreH4 : (m <= INT64_MAX)) (PreH5 : ((1 % ( m ) ) <= INT64_MAX)) (PreH6 : (blocked >= INT64_MIN)) (PreH7 : (m >= INT64_MIN)) (PreH8 : ((1 % ( m ) ) >= INT64_MIN)) (PreH9 : (j <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : ((i - j ) <= INT_MAX)) (PreH13 : (((((i - j ) + j ) + 2 ) ÷ 2 ) <= INT_MAX)) (PreH14 : (j >= INT_MIN)) (PreH15 : (i >= INT_MIN)) (PreH16 : (n >= INT_MIN)) (PreH17 : ((i - j ) >= INT_MIN)) (PreH18 : (((((i - j ) + j ) + 2 ) ÷ 2 ) >= INT_MIN)) (PreH19 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= 1)) (PreH20 : (j < i)) (PreH21 : (1 <= n)) (PreH22 : (n <= 5000)) (PreH23 : (10 <= m)) (PreH24 : (m <= 1000000000)) (PreH25 : (1 <= i)) (PreH26 : (i <= n)) (PreH27 : (1 <= j)) (PreH28 : (j <= i)) (PreH29 : (0 <= blocked)) (PreH30 : (blocked < m)) (PreH31 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH32 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH33 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH34 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH35 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH36 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH37 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH38 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH39 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH40 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  ((( &( "Lmax" ) )) # Int  |-> ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))
  **  ((( &( "z0" ) )) # Int  |-> ((((i - j ) + j ) + 2 ) ÷ 2 ))
  **  ((( &( "w" ) )) # Int64  |-> (1 % ( m ) ))
  **  ((( &( "d" ) )) # Int  |-> (i - j ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ (((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m )) ”
).

Definition solver_safety_wit_54_split_goal_1 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (0 <= ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))) (PreH2 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < (n + 1 ))) (PreH3 : (blocked <= INT64_MAX)) (PreH4 : (m <= INT64_MAX)) (PreH5 : ((1 % ( m ) ) <= INT64_MAX)) (PreH6 : (blocked >= INT64_MIN)) (PreH7 : (m >= INT64_MIN)) (PreH8 : ((1 % ( m ) ) >= INT64_MIN)) (PreH9 : (j <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : ((i - j ) <= INT_MAX)) (PreH13 : (((((i - j ) + j ) + 2 ) ÷ 2 ) <= INT_MAX)) (PreH14 : (j >= INT_MIN)) (PreH15 : (i >= INT_MIN)) (PreH16 : (n >= INT_MIN)) (PreH17 : ((i - j ) >= INT_MIN)) (PreH18 : (((((i - j ) + j ) + 2 ) ÷ 2 ) >= INT_MIN)) (PreH19 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= 1)) (PreH20 : (j < i)) (PreH21 : (1 <= n)) (PreH22 : (n <= 5000)) (PreH23 : (10 <= m)) (PreH24 : (m <= 1000000000)) (PreH25 : (1 <= i)) (PreH26 : (i <= n)) (PreH27 : (1 <= j)) (PreH28 : (j <= i)) (PreH29 : (0 <= blocked)) (PreH30 : (blocked < m)) (PreH31 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH32 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH33 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH34 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH35 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH36 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH37 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH38 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH39 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH40 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  ((( &( "Lmax" ) )) # Int  |-> ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))
  **  ((( &( "z0" ) )) # Int  |-> ((((i - j ) + j ) + 2 ) ÷ 2 ))
  **  ((( &( "w" ) )) # Int64  |-> (1 % ( m ) ))
  **  ((( &( "d" ) )) # Int  |-> (i - j ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ (((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) <= INT64_MAX) ”
.

Definition solver_safety_wit_54_split_goal_2 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (0 <= ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))) (PreH2 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < (n + 1 ))) (PreH3 : (blocked <= INT64_MAX)) (PreH4 : (m <= INT64_MAX)) (PreH5 : ((1 % ( m ) ) <= INT64_MAX)) (PreH6 : (blocked >= INT64_MIN)) (PreH7 : (m >= INT64_MIN)) (PreH8 : ((1 % ( m ) ) >= INT64_MIN)) (PreH9 : (j <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : ((i - j ) <= INT_MAX)) (PreH13 : (((((i - j ) + j ) + 2 ) ÷ 2 ) <= INT_MAX)) (PreH14 : (j >= INT_MIN)) (PreH15 : (i >= INT_MIN)) (PreH16 : (n >= INT_MIN)) (PreH17 : ((i - j ) >= INT_MIN)) (PreH18 : (((((i - j ) + j ) + 2 ) ÷ 2 ) >= INT_MIN)) (PreH19 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= 1)) (PreH20 : (j < i)) (PreH21 : (1 <= n)) (PreH22 : (n <= 5000)) (PreH23 : (10 <= m)) (PreH24 : (m <= 1000000000)) (PreH25 : (1 <= i)) (PreH26 : (i <= n)) (PreH27 : (1 <= j)) (PreH28 : (j <= i)) (PreH29 : (0 <= blocked)) (PreH30 : (blocked < m)) (PreH31 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH32 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH33 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH34 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH35 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH36 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH37 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH38 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH39 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH40 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  ((( &( "Lmax" ) )) # Int  |-> ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))
  **  ((( &( "z0" ) )) # Int  |-> ((((i - j ) + j ) + 2 ) ÷ 2 ))
  **  ((( &( "w" ) )) # Int64  |-> (1 % ( m ) ))
  **  ((( &( "d" ) )) # Int  |-> (i - j ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ ((INT64_MIN) <= ((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m )) ”
.

Definition solver_safety_wit_55 :=
(
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (0 <= ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))) (PreH2 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < (n + 1 ))) (PreH3 : (blocked <= INT64_MAX)) (PreH4 : (m <= INT64_MAX)) (PreH5 : ((1 % ( m ) ) <= INT64_MAX)) (PreH6 : (blocked >= INT64_MIN)) (PreH7 : (m >= INT64_MIN)) (PreH8 : ((1 % ( m ) ) >= INT64_MIN)) (PreH9 : (j <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : ((i - j ) <= INT_MAX)) (PreH13 : (((((i - j ) + j ) + 2 ) ÷ 2 ) <= INT_MAX)) (PreH14 : (j >= INT_MIN)) (PreH15 : (i >= INT_MIN)) (PreH16 : (n >= INT_MIN)) (PreH17 : ((i - j ) >= INT_MIN)) (PreH18 : (((((i - j ) + j ) + 2 ) ÷ 2 ) >= INT_MIN)) (PreH19 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= 1)) (PreH20 : (j < i)) (PreH21 : (1 <= n)) (PreH22 : (n <= 5000)) (PreH23 : (10 <= m)) (PreH24 : (m <= 1000000000)) (PreH25 : (1 <= i)) (PreH26 : (i <= n)) (PreH27 : (1 <= j)) (PreH28 : (j <= i)) (PreH29 : (0 <= blocked)) (PreH30 : (blocked < m)) (PreH31 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH32 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH33 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH34 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH35 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH36 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH37 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH38 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH39 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH40 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  ((( &( "Lmax" ) )) # Int  |-> ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))
  **  ((( &( "z0" ) )) # Int  |-> ((((i - j ) + j ) + 2 ) ÷ 2 ))
  **  ((( &( "w" ) )) # Int64  |-> (1 % ( m ) ))
  **  ((( &( "d" ) )) # Int  |-> (i - j ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ ((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) )) ”
) \/
(
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (0 <= ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))) (PreH2 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < (n + 1 ))) (PreH3 : (blocked <= INT64_MAX)) (PreH4 : (m <= INT64_MAX)) (PreH5 : ((1 % ( m ) ) <= INT64_MAX)) (PreH6 : (blocked >= INT64_MIN)) (PreH7 : (m >= INT64_MIN)) (PreH8 : ((1 % ( m ) ) >= INT64_MIN)) (PreH9 : (j <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : ((i - j ) <= INT_MAX)) (PreH13 : (((((i - j ) + j ) + 2 ) ÷ 2 ) <= INT_MAX)) (PreH14 : (j >= INT_MIN)) (PreH15 : (i >= INT_MIN)) (PreH16 : (n >= INT_MIN)) (PreH17 : ((i - j ) >= INT_MIN)) (PreH18 : (((((i - j ) + j ) + 2 ) ÷ 2 ) >= INT_MIN)) (PreH19 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= 1)) (PreH20 : (j < i)) (PreH21 : (1 <= n)) (PreH22 : (n <= 5000)) (PreH23 : (10 <= m)) (PreH24 : (m <= 1000000000)) (PreH25 : (1 <= i)) (PreH26 : (i <= n)) (PreH27 : (1 <= j)) (PreH28 : (j <= i)) (PreH29 : (0 <= blocked)) (PreH30 : (blocked < m)) (PreH31 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH32 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH33 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH34 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH35 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH36 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH37 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH38 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH39 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH40 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  ((( &( "Lmax" ) )) # Int  |-> ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))
  **  ((( &( "z0" ) )) # Int  |-> ((((i - j ) + j ) + 2 ) ÷ 2 ))
  **  ((( &( "w" ) )) # Int64  |-> (1 % ( m ) ))
  **  ((( &( "d" ) )) # Int  |-> (i - j ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ ((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) )) ”
).

Definition solver_safety_wit_55_split_goal_1 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (0 <= ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))) (PreH2 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < (n + 1 ))) (PreH3 : (blocked <= INT64_MAX)) (PreH4 : (m <= INT64_MAX)) (PreH5 : ((1 % ( m ) ) <= INT64_MAX)) (PreH6 : (blocked >= INT64_MIN)) (PreH7 : (m >= INT64_MIN)) (PreH8 : ((1 % ( m ) ) >= INT64_MIN)) (PreH9 : (j <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : ((i - j ) <= INT_MAX)) (PreH13 : (((((i - j ) + j ) + 2 ) ÷ 2 ) <= INT_MAX)) (PreH14 : (j >= INT_MIN)) (PreH15 : (i >= INT_MIN)) (PreH16 : (n >= INT_MIN)) (PreH17 : ((i - j ) >= INT_MIN)) (PreH18 : (((((i - j ) + j ) + 2 ) ÷ 2 ) >= INT_MIN)) (PreH19 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= 1)) (PreH20 : (j < i)) (PreH21 : (1 <= n)) (PreH22 : (n <= 5000)) (PreH23 : (10 <= m)) (PreH24 : (m <= 1000000000)) (PreH25 : (1 <= i)) (PreH26 : (i <= n)) (PreH27 : (1 <= j)) (PreH28 : (j <= i)) (PreH29 : (0 <= blocked)) (PreH30 : (blocked < m)) (PreH31 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH32 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH33 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH34 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH35 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH36 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH37 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH38 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH39 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH40 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  ((( &( "Lmax" ) )) # Int  |-> ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))
  **  ((( &( "z0" ) )) # Int  |-> ((((i - j ) + j ) + 2 ) ÷ 2 ))
  **  ((( &( "w" ) )) # Int64  |-> (1 % ( m ) ))
  **  ((( &( "d" ) )) # Int  |-> (i - j ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ ((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) <= INT64_MAX) ”
.

Definition solver_safety_wit_55_split_goal_2 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (0 <= ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))) (PreH2 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < (n + 1 ))) (PreH3 : (blocked <= INT64_MAX)) (PreH4 : (m <= INT64_MAX)) (PreH5 : ((1 % ( m ) ) <= INT64_MAX)) (PreH6 : (blocked >= INT64_MIN)) (PreH7 : (m >= INT64_MIN)) (PreH8 : ((1 % ( m ) ) >= INT64_MIN)) (PreH9 : (j <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : ((i - j ) <= INT_MAX)) (PreH13 : (((((i - j ) + j ) + 2 ) ÷ 2 ) <= INT_MAX)) (PreH14 : (j >= INT_MIN)) (PreH15 : (i >= INT_MIN)) (PreH16 : (n >= INT_MIN)) (PreH17 : ((i - j ) >= INT_MIN)) (PreH18 : (((((i - j ) + j ) + 2 ) ÷ 2 ) >= INT_MIN)) (PreH19 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= 1)) (PreH20 : (j < i)) (PreH21 : (1 <= n)) (PreH22 : (n <= 5000)) (PreH23 : (10 <= m)) (PreH24 : (m <= 1000000000)) (PreH25 : (1 <= i)) (PreH26 : (i <= n)) (PreH27 : (1 <= j)) (PreH28 : (j <= i)) (PreH29 : (0 <= blocked)) (PreH30 : (blocked < m)) (PreH31 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH32 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH33 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH34 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH35 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH36 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH37 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH38 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH39 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH40 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  ((( &( "Lmax" ) )) # Int  |-> ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))
  **  ((( &( "z0" ) )) # Int  |-> ((((i - j ) + j ) + 2 ) ÷ 2 ))
  **  ((( &( "w" ) )) # Int64  |-> (1 % ( m ) ))
  **  ((( &( "d" ) )) # Int  |-> (i - j ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ ((INT64_MIN) <= (((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) )) ”
.

Definition solver_safety_wit_56 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (0 <= ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))) (PreH2 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < (n + 1 ))) (PreH3 : (blocked <= INT64_MAX)) (PreH4 : (m <= INT64_MAX)) (PreH5 : ((1 % ( m ) ) <= INT64_MAX)) (PreH6 : (blocked >= INT64_MIN)) (PreH7 : (m >= INT64_MIN)) (PreH8 : ((1 % ( m ) ) >= INT64_MIN)) (PreH9 : (j <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : ((i - j ) <= INT_MAX)) (PreH13 : (((((i - j ) + j ) + 2 ) ÷ 2 ) <= INT_MAX)) (PreH14 : (j >= INT_MIN)) (PreH15 : (i >= INT_MIN)) (PreH16 : (n >= INT_MIN)) (PreH17 : ((i - j ) >= INT_MIN)) (PreH18 : (((((i - j ) + j ) + 2 ) ÷ 2 ) >= INT_MIN)) (PreH19 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= 1)) (PreH20 : (j < i)) (PreH21 : (1 <= n)) (PreH22 : (n <= 5000)) (PreH23 : (10 <= m)) (PreH24 : (m <= 1000000000)) (PreH25 : (1 <= i)) (PreH26 : (i <= n)) (PreH27 : (1 <= j)) (PreH28 : (j <= i)) (PreH29 : (0 <= blocked)) (PreH30 : (blocked < m)) (PreH31 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH32 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH33 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH34 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH35 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH36 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH37 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH38 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH39 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH40 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  ((( &( "Lmax" ) )) # Int  |-> ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))
  **  ((( &( "z0" ) )) # Int  |-> ((((i - j ) + j ) + 2 ) ÷ 2 ))
  **  ((( &( "w" ) )) # Int64  |-> (1 % ( m ) ))
  **  ((( &( "d" ) )) # Int  |-> (i - j ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ ((1 <> (INT64_MIN)) \/ (m <> (-1))) ”
  &&  “ (m <> 0) ”
.

Definition solver_safety_wit_57 :=
(
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (0 <= ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))) (PreH2 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < (n + 1 ))) (PreH3 : (blocked <= INT64_MAX)) (PreH4 : (m <= INT64_MAX)) (PreH5 : ((1 % ( m ) ) <= INT64_MAX)) (PreH6 : (blocked >= INT64_MIN)) (PreH7 : (m >= INT64_MIN)) (PreH8 : ((1 % ( m ) ) >= INT64_MIN)) (PreH9 : (j <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : ((i - j ) <= INT_MAX)) (PreH13 : (((((i - j ) + j ) + 2 ) ÷ 2 ) <= INT_MAX)) (PreH14 : (j >= INT_MIN)) (PreH15 : (i >= INT_MIN)) (PreH16 : (n >= INT_MIN)) (PreH17 : ((i - j ) >= INT_MIN)) (PreH18 : (((((i - j ) + j ) + 2 ) ÷ 2 ) >= INT_MIN)) (PreH19 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= 1)) (PreH20 : (j < i)) (PreH21 : (1 <= n)) (PreH22 : (n <= 5000)) (PreH23 : (10 <= m)) (PreH24 : (m <= 1000000000)) (PreH25 : (1 <= i)) (PreH26 : (i <= n)) (PreH27 : (1 <= j)) (PreH28 : (j <= i)) (PreH29 : (0 <= blocked)) (PreH30 : (blocked < m)) (PreH31 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH32 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH33 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH34 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH35 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH36 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH37 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH38 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH39 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH40 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  ((( &( "Lmax" ) )) # Int  |-> ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))
  **  ((( &( "z0" ) )) # Int  |-> ((((i - j ) + j ) + 2 ) ÷ 2 ))
  **  ((( &( "w" ) )) # Int64  |-> (1 % ( m ) ))
  **  ((( &( "d" ) )) # Int  |-> (i - j ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ (((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) )) ”
) \/
(
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (0 <= ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))) (PreH2 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < (n + 1 ))) (PreH3 : (blocked <= INT64_MAX)) (PreH4 : (m <= INT64_MAX)) (PreH5 : ((1 % ( m ) ) <= INT64_MAX)) (PreH6 : (blocked >= INT64_MIN)) (PreH7 : (m >= INT64_MIN)) (PreH8 : ((1 % ( m ) ) >= INT64_MIN)) (PreH9 : (j <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : ((i - j ) <= INT_MAX)) (PreH13 : (((((i - j ) + j ) + 2 ) ÷ 2 ) <= INT_MAX)) (PreH14 : (j >= INT_MIN)) (PreH15 : (i >= INT_MIN)) (PreH16 : (n >= INT_MIN)) (PreH17 : ((i - j ) >= INT_MIN)) (PreH18 : (((((i - j ) + j ) + 2 ) ÷ 2 ) >= INT_MIN)) (PreH19 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= 1)) (PreH20 : (j < i)) (PreH21 : (1 <= n)) (PreH22 : (n <= 5000)) (PreH23 : (10 <= m)) (PreH24 : (m <= 1000000000)) (PreH25 : (1 <= i)) (PreH26 : (i <= n)) (PreH27 : (1 <= j)) (PreH28 : (j <= i)) (PreH29 : (0 <= blocked)) (PreH30 : (blocked < m)) (PreH31 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH32 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH33 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH34 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH35 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH36 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH37 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH38 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH39 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH40 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  ((( &( "Lmax" ) )) # Int  |-> ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))
  **  ((( &( "z0" ) )) # Int  |-> ((((i - j ) + j ) + 2 ) ÷ 2 ))
  **  ((( &( "w" ) )) # Int64  |-> (1 % ( m ) ))
  **  ((( &( "d" ) )) # Int  |-> (i - j ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ (((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) )) ”
).

Definition solver_safety_wit_57_split_goal_1 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (0 <= ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))) (PreH2 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < (n + 1 ))) (PreH3 : (blocked <= INT64_MAX)) (PreH4 : (m <= INT64_MAX)) (PreH5 : ((1 % ( m ) ) <= INT64_MAX)) (PreH6 : (blocked >= INT64_MIN)) (PreH7 : (m >= INT64_MIN)) (PreH8 : ((1 % ( m ) ) >= INT64_MIN)) (PreH9 : (j <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : ((i - j ) <= INT_MAX)) (PreH13 : (((((i - j ) + j ) + 2 ) ÷ 2 ) <= INT_MAX)) (PreH14 : (j >= INT_MIN)) (PreH15 : (i >= INT_MIN)) (PreH16 : (n >= INT_MIN)) (PreH17 : ((i - j ) >= INT_MIN)) (PreH18 : (((((i - j ) + j ) + 2 ) ÷ 2 ) >= INT_MIN)) (PreH19 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= 1)) (PreH20 : (j < i)) (PreH21 : (1 <= n)) (PreH22 : (n <= 5000)) (PreH23 : (10 <= m)) (PreH24 : (m <= 1000000000)) (PreH25 : (1 <= i)) (PreH26 : (i <= n)) (PreH27 : (1 <= j)) (PreH28 : (j <= i)) (PreH29 : (0 <= blocked)) (PreH30 : (blocked < m)) (PreH31 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH32 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH33 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH34 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH35 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH36 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH37 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH38 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH39 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH40 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  ((( &( "Lmax" ) )) # Int  |-> ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))
  **  ((( &( "z0" ) )) # Int  |-> ((((i - j ) + j ) + 2 ) ÷ 2 ))
  **  ((( &( "w" ) )) # Int64  |-> (1 % ( m ) ))
  **  ((( &( "d" ) )) # Int  |-> (i - j ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ (((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) <= INT64_MAX) ”
.

Definition solver_safety_wit_57_split_goal_2 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (0 <= ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))) (PreH2 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < (n + 1 ))) (PreH3 : (blocked <= INT64_MAX)) (PreH4 : (m <= INT64_MAX)) (PreH5 : ((1 % ( m ) ) <= INT64_MAX)) (PreH6 : (blocked >= INT64_MIN)) (PreH7 : (m >= INT64_MIN)) (PreH8 : ((1 % ( m ) ) >= INT64_MIN)) (PreH9 : (j <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : ((i - j ) <= INT_MAX)) (PreH13 : (((((i - j ) + j ) + 2 ) ÷ 2 ) <= INT_MAX)) (PreH14 : (j >= INT_MIN)) (PreH15 : (i >= INT_MIN)) (PreH16 : (n >= INT_MIN)) (PreH17 : ((i - j ) >= INT_MIN)) (PreH18 : (((((i - j ) + j ) + 2 ) ÷ 2 ) >= INT_MIN)) (PreH19 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= 1)) (PreH20 : (j < i)) (PreH21 : (1 <= n)) (PreH22 : (n <= 5000)) (PreH23 : (10 <= m)) (PreH24 : (m <= 1000000000)) (PreH25 : (1 <= i)) (PreH26 : (i <= n)) (PreH27 : (1 <= j)) (PreH28 : (j <= i)) (PreH29 : (0 <= blocked)) (PreH30 : (blocked < m)) (PreH31 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH32 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH33 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH34 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH35 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH36 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH37 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH38 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH39 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH40 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  ((( &( "Lmax" ) )) # Int  |-> ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))
  **  ((( &( "z0" ) )) # Int  |-> ((((i - j ) + j ) + 2 ) ÷ 2 ))
  **  ((( &( "w" ) )) # Int64  |-> (1 % ( m ) ))
  **  ((( &( "d" ) )) # Int  |-> (i - j ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ ((INT64_MIN) <= ((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) )) ”
.

Definition solver_safety_wit_58 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (0 <= ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))) (PreH2 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < (n + 1 ))) (PreH3 : (blocked <= INT64_MAX)) (PreH4 : (m <= INT64_MAX)) (PreH5 : ((1 % ( m ) ) <= INT64_MAX)) (PreH6 : (blocked >= INT64_MIN)) (PreH7 : (m >= INT64_MIN)) (PreH8 : ((1 % ( m ) ) >= INT64_MIN)) (PreH9 : (j <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : ((i - j ) <= INT_MAX)) (PreH13 : (((((i - j ) + j ) + 2 ) ÷ 2 ) <= INT_MAX)) (PreH14 : (j >= INT_MIN)) (PreH15 : (i >= INT_MIN)) (PreH16 : (n >= INT_MIN)) (PreH17 : ((i - j ) >= INT_MIN)) (PreH18 : (((((i - j ) + j ) + 2 ) ÷ 2 ) >= INT_MIN)) (PreH19 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= 1)) (PreH20 : (j < i)) (PreH21 : (1 <= n)) (PreH22 : (n <= 5000)) (PreH23 : (10 <= m)) (PreH24 : (m <= 1000000000)) (PreH25 : (1 <= i)) (PreH26 : (i <= n)) (PreH27 : (1 <= j)) (PreH28 : (j <= i)) (PreH29 : (0 <= blocked)) (PreH30 : (blocked < m)) (PreH31 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH32 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH33 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH34 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH35 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH36 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH37 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH38 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH39 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH40 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  ((( &( "Lmax" ) )) # Int  |-> ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))
  **  ((( &( "z0" ) )) # Int  |-> ((((i - j ) + j ) + 2 ) ÷ 2 ))
  **  ((( &( "w" ) )) # Int64  |-> (1 % ( m ) ))
  **  ((( &( "d" ) )) # Int  |-> (i - j ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_59 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (0 <= ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))) (PreH2 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < (n + 1 ))) (PreH3 : (blocked <= INT64_MAX)) (PreH4 : (m <= INT64_MAX)) (PreH5 : ((1 % ( m ) ) <= INT64_MAX)) (PreH6 : (blocked >= INT64_MIN)) (PreH7 : (m >= INT64_MIN)) (PreH8 : ((1 % ( m ) ) >= INT64_MIN)) (PreH9 : (j <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : ((i - j ) <= INT_MAX)) (PreH13 : (((((i - j ) + j ) + 2 ) ÷ 2 ) <= INT_MAX)) (PreH14 : (j >= INT_MIN)) (PreH15 : (i >= INT_MIN)) (PreH16 : (n >= INT_MIN)) (PreH17 : ((i - j ) >= INT_MIN)) (PreH18 : (((((i - j ) + j ) + 2 ) ÷ 2 ) >= INT_MIN)) (PreH19 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= 1)) (PreH20 : (j < i)) (PreH21 : (1 <= n)) (PreH22 : (n <= 5000)) (PreH23 : (10 <= m)) (PreH24 : (m <= 1000000000)) (PreH25 : (1 <= i)) (PreH26 : (i <= n)) (PreH27 : (1 <= j)) (PreH28 : (j <= i)) (PreH29 : (0 <= blocked)) (PreH30 : (blocked < m)) (PreH31 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH32 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH33 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH34 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH35 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH36 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH37 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH38 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH39 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH40 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  ((( &( "D" ) )) # Int  |->_)
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  ((( &( "Lmax" ) )) # Int  |-> ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))
  **  ((( &( "z0" ) )) # Int  |-> ((((i - j ) + j ) + 2 ) ÷ 2 ))
  **  ((( &( "w" ) )) # Int64  |-> (((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ))
  **  ((( &( "d" ) )) # Int  |-> (i - j ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ ((((i - j ) - j ) - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((i - j ) - j ) - 1 )) ”
.

Definition solver_safety_wit_60 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (0 <= ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))) (PreH2 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < (n + 1 ))) (PreH3 : (blocked <= INT64_MAX)) (PreH4 : (m <= INT64_MAX)) (PreH5 : ((1 % ( m ) ) <= INT64_MAX)) (PreH6 : (blocked >= INT64_MIN)) (PreH7 : (m >= INT64_MIN)) (PreH8 : ((1 % ( m ) ) >= INT64_MIN)) (PreH9 : (j <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : ((i - j ) <= INT_MAX)) (PreH13 : (((((i - j ) + j ) + 2 ) ÷ 2 ) <= INT_MAX)) (PreH14 : (j >= INT_MIN)) (PreH15 : (i >= INT_MIN)) (PreH16 : (n >= INT_MIN)) (PreH17 : ((i - j ) >= INT_MIN)) (PreH18 : (((((i - j ) + j ) + 2 ) ÷ 2 ) >= INT_MIN)) (PreH19 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= 1)) (PreH20 : (j < i)) (PreH21 : (1 <= n)) (PreH22 : (n <= 5000)) (PreH23 : (10 <= m)) (PreH24 : (m <= 1000000000)) (PreH25 : (1 <= i)) (PreH26 : (i <= n)) (PreH27 : (1 <= j)) (PreH28 : (j <= i)) (PreH29 : (0 <= blocked)) (PreH30 : (blocked < m)) (PreH31 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH32 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH33 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH34 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH35 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH36 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH37 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH38 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH39 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH40 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  ((( &( "D" ) )) # Int  |->_)
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  ((( &( "Lmax" ) )) # Int  |-> ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))
  **  ((( &( "z0" ) )) # Int  |-> ((((i - j ) + j ) + 2 ) ÷ 2 ))
  **  ((( &( "w" ) )) # Int64  |-> (((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ))
  **  ((( &( "d" ) )) # Int  |-> (i - j ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ (((i - j ) - j ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((i - j ) - j )) ”
.

Definition solver_safety_wit_61 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (0 <= ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))) (PreH2 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < (n + 1 ))) (PreH3 : (blocked <= INT64_MAX)) (PreH4 : (m <= INT64_MAX)) (PreH5 : ((1 % ( m ) ) <= INT64_MAX)) (PreH6 : (blocked >= INT64_MIN)) (PreH7 : (m >= INT64_MIN)) (PreH8 : ((1 % ( m ) ) >= INT64_MIN)) (PreH9 : (j <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : ((i - j ) <= INT_MAX)) (PreH13 : (((((i - j ) + j ) + 2 ) ÷ 2 ) <= INT_MAX)) (PreH14 : (j >= INT_MIN)) (PreH15 : (i >= INT_MIN)) (PreH16 : (n >= INT_MIN)) (PreH17 : ((i - j ) >= INT_MIN)) (PreH18 : (((((i - j ) + j ) + 2 ) ÷ 2 ) >= INT_MIN)) (PreH19 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= 1)) (PreH20 : (j < i)) (PreH21 : (1 <= n)) (PreH22 : (n <= 5000)) (PreH23 : (10 <= m)) (PreH24 : (m <= 1000000000)) (PreH25 : (1 <= i)) (PreH26 : (i <= n)) (PreH27 : (1 <= j)) (PreH28 : (j <= i)) (PreH29 : (0 <= blocked)) (PreH30 : (blocked < m)) (PreH31 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH32 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH33 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH34 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH35 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH36 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH37 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH38 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH39 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH40 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  ((( &( "D" ) )) # Int  |->_)
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  ((( &( "Lmax" ) )) # Int  |-> ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))
  **  ((( &( "z0" ) )) # Int  |-> ((((i - j ) + j ) + 2 ) ÷ 2 ))
  **  ((( &( "w" ) )) # Int64  |-> (((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ))
  **  ((( &( "d" ) )) # Int  |-> (i - j ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_62 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < 1)) (PreH2 : (j < i)) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (10 <= m)) (PreH6 : (m <= 1000000000)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (1 <= j)) (PreH10 : (j <= i)) (PreH11 : (0 <= blocked)) (PreH12 : (blocked < m)) (PreH13 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH14 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH15 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH16 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH17 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH19 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH20 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH21 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH22 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  ((( &( "D" ) )) # Int  |->_)
  **  ((( &( "Lmax" ) )) # Int  |-> ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))
  **  ((( &( "z0" ) )) # Int  |-> ((((i - j ) + j ) + 2 ) ÷ 2 ))
  **  ((( &( "w" ) )) # Int64  |-> (1 % ( m ) ))
  **  ((( &( "d" ) )) # Int  |-> (i - j ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ ((((i - j ) - j ) - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((i - j ) - j ) - 1 )) ”
.

Definition solver_safety_wit_63 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < 1)) (PreH2 : (j < i)) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (10 <= m)) (PreH6 : (m <= 1000000000)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (1 <= j)) (PreH10 : (j <= i)) (PreH11 : (0 <= blocked)) (PreH12 : (blocked < m)) (PreH13 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH14 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH15 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH16 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH17 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH19 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH20 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH21 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH22 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  ((( &( "D" ) )) # Int  |->_)
  **  ((( &( "Lmax" ) )) # Int  |-> ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))
  **  ((( &( "z0" ) )) # Int  |-> ((((i - j ) + j ) + 2 ) ÷ 2 ))
  **  ((( &( "w" ) )) # Int64  |-> (1 % ( m ) ))
  **  ((( &( "d" ) )) # Int  |-> (i - j ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ (((i - j ) - j ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((i - j ) - j )) ”
.

Definition solver_safety_wit_64 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < 1)) (PreH2 : (j < i)) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (10 <= m)) (PreH6 : (m <= 1000000000)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (1 <= j)) (PreH10 : (j <= i)) (PreH11 : (0 <= blocked)) (PreH12 : (blocked < m)) (PreH13 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH14 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH15 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH16 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH17 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH19 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH20 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH21 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH22 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  ((( &( "D" ) )) # Int  |->_)
  **  ((( &( "Lmax" ) )) # Int  |-> ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))
  **  ((( &( "z0" ) )) # Int  |-> ((((i - j ) + j ) + 2 ) ÷ 2 ))
  **  ((( &( "w" ) )) # Int64  |-> (1 % ( m ) ))
  **  ((( &( "d" ) )) # Int  |-> (i - j ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_65 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (0 <= ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))) (PreH2 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < (n + 1 ))) (PreH3 : (blocked <= INT64_MAX)) (PreH4 : (m <= INT64_MAX)) (PreH5 : ((1 % ( m ) ) <= INT64_MAX)) (PreH6 : (blocked >= INT64_MIN)) (PreH7 : (m >= INT64_MIN)) (PreH8 : ((1 % ( m ) ) >= INT64_MIN)) (PreH9 : (j <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : ((i - j ) <= INT_MAX)) (PreH13 : (((((i - j ) + j ) + 2 ) ÷ 2 ) <= INT_MAX)) (PreH14 : (j >= INT_MIN)) (PreH15 : (i >= INT_MIN)) (PreH16 : (n >= INT_MIN)) (PreH17 : ((i - j ) >= INT_MIN)) (PreH18 : (((((i - j ) + j ) + 2 ) ÷ 2 ) >= INT_MIN)) (PreH19 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= 1)) (PreH20 : (j < i)) (PreH21 : (1 <= n)) (PreH22 : (n <= 5000)) (PreH23 : (10 <= m)) (PreH24 : (m <= 1000000000)) (PreH25 : (1 <= i)) (PreH26 : (i <= n)) (PreH27 : (1 <= j)) (PreH28 : (j <= i)) (PreH29 : (0 <= blocked)) (PreH30 : (blocked < m)) (PreH31 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH32 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH33 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH34 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH35 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH36 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH37 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH38 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH39 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH40 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  ((( &( "D" ) )) # Int  |-> (((i - j ) - j ) - 1 ))
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  ((( &( "Lmax" ) )) # Int  |-> ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))
  **  ((( &( "z0" ) )) # Int  |-> ((((i - j ) + j ) + 2 ) ÷ 2 ))
  **  ((( &( "w" ) )) # Int64  |-> (((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ))
  **  ((( &( "d" ) )) # Int  |-> (i - j ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_66 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < 1)) (PreH2 : (j < i)) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (10 <= m)) (PreH6 : (m <= 1000000000)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (1 <= j)) (PreH10 : (j <= i)) (PreH11 : (0 <= blocked)) (PreH12 : (blocked < m)) (PreH13 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH14 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH15 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH16 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH17 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH19 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH20 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH21 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH22 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  ((( &( "D" ) )) # Int  |-> (((i - j ) - j ) - 1 ))
  **  ((( &( "Lmax" ) )) # Int  |-> ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))
  **  ((( &( "z0" ) )) # Int  |-> ((((i - j ) + j ) + 2 ) ÷ 2 ))
  **  ((( &( "w" ) )) # Int64  |-> (1 % ( m ) ))
  **  ((( &( "d" ) )) # Int  |-> (i - j ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_67 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (0 <= (((i - j ) - j ) - 1 ))) (PreH2 : ((((i - j ) - j ) - 1 ) < ((2 * n ) + 4 ))) (PreH3 : ((((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) <= INT64_MAX)) (PreH4 : ((((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) >= INT64_MIN)) (PreH5 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) <= INT_MAX)) (PreH6 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= INT_MIN)) (PreH7 : ((((i - j ) - j ) - 1 ) >= 0)) (PreH8 : (0 <= ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))) (PreH9 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < (n + 1 ))) (PreH10 : (blocked <= INT64_MAX)) (PreH11 : (m <= INT64_MAX)) (PreH12 : ((1 % ( m ) ) <= INT64_MAX)) (PreH13 : (blocked >= INT64_MIN)) (PreH14 : (m >= INT64_MIN)) (PreH15 : ((1 % ( m ) ) >= INT64_MIN)) (PreH16 : (j <= INT_MAX)) (PreH17 : (i <= INT_MAX)) (PreH18 : (n <= INT_MAX)) (PreH19 : ((i - j ) <= INT_MAX)) (PreH20 : (((((i - j ) + j ) + 2 ) ÷ 2 ) <= INT_MAX)) (PreH21 : (j >= INT_MIN)) (PreH22 : (i >= INT_MIN)) (PreH23 : (n >= INT_MIN)) (PreH24 : ((i - j ) >= INT_MIN)) (PreH25 : (((((i - j ) + j ) + 2 ) ÷ 2 ) >= INT_MIN)) (PreH26 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= 1)) (PreH27 : (j < i)) (PreH28 : (1 <= n)) (PreH29 : (n <= 5000)) (PreH30 : (10 <= m)) (PreH31 : (m <= 1000000000)) (PreH32 : (1 <= i)) (PreH33 : (i <= n)) (PreH34 : (1 <= j)) (PreH35 : (j <= i)) (PreH36 : (0 <= blocked)) (PreH37 : (blocked < m)) (PreH38 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH39 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH40 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH41 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH42 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH43 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH44 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH45 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH46 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH47 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "D" ) )) # Int  |-> (((i - j ) - j ) - 1 ))
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  ((( &( "Lmax" ) )) # Int  |-> ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))
  **  ((( &( "z0" ) )) # Int  |-> ((((i - j ) + j ) + 2 ) ÷ 2 ))
  **  ((( &( "w" ) )) # Int64  |-> (((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ))
  **  ((( &( "d" ) )) # Int  |-> (i - j ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ ((((((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) + (Znth (((i - j ) - j ) - 1 ) lQ 0) ) <> (INT64_MIN)) \/ (m <> (-1))) ”
  &&  “ (m <> 0) ”
.

Definition solver_safety_wit_68 :=
(
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (0 <= (((i - j ) - j ) - 1 ))) (PreH2 : ((((i - j ) - j ) - 1 ) < ((2 * n ) + 4 ))) (PreH3 : ((((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) <= INT64_MAX)) (PreH4 : ((((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) >= INT64_MIN)) (PreH5 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) <= INT_MAX)) (PreH6 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= INT_MIN)) (PreH7 : ((((i - j ) - j ) - 1 ) >= 0)) (PreH8 : (0 <= ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))) (PreH9 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < (n + 1 ))) (PreH10 : (blocked <= INT64_MAX)) (PreH11 : (m <= INT64_MAX)) (PreH12 : ((1 % ( m ) ) <= INT64_MAX)) (PreH13 : (blocked >= INT64_MIN)) (PreH14 : (m >= INT64_MIN)) (PreH15 : ((1 % ( m ) ) >= INT64_MIN)) (PreH16 : (j <= INT_MAX)) (PreH17 : (i <= INT_MAX)) (PreH18 : (n <= INT_MAX)) (PreH19 : ((i - j ) <= INT_MAX)) (PreH20 : (((((i - j ) + j ) + 2 ) ÷ 2 ) <= INT_MAX)) (PreH21 : (j >= INT_MIN)) (PreH22 : (i >= INT_MIN)) (PreH23 : (n >= INT_MIN)) (PreH24 : ((i - j ) >= INT_MIN)) (PreH25 : (((((i - j ) + j ) + 2 ) ÷ 2 ) >= INT_MIN)) (PreH26 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= 1)) (PreH27 : (j < i)) (PreH28 : (1 <= n)) (PreH29 : (n <= 5000)) (PreH30 : (10 <= m)) (PreH31 : (m <= 1000000000)) (PreH32 : (1 <= i)) (PreH33 : (i <= n)) (PreH34 : (1 <= j)) (PreH35 : (j <= i)) (PreH36 : (0 <= blocked)) (PreH37 : (blocked < m)) (PreH38 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH39 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH40 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH41 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH42 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH43 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH44 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH45 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH46 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH47 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "D" ) )) # Int  |-> (((i - j ) - j ) - 1 ))
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  ((( &( "Lmax" ) )) # Int  |-> ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))
  **  ((( &( "z0" ) )) # Int  |-> ((((i - j ) + j ) + 2 ) ÷ 2 ))
  **  ((( &( "w" ) )) # Int64  |-> (((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ))
  **  ((( &( "d" ) )) # Int  |-> (i - j ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ (((((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) + (Znth (((i - j ) - j ) - 1 ) lQ 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) + (Znth (((i - j ) - j ) - 1 ) lQ 0) )) ”
) \/
(
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (0 <= (((i - j ) - j ) - 1 ))) (PreH2 : ((((i - j ) - j ) - 1 ) < ((2 * n ) + 4 ))) (PreH3 : ((((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) <= INT64_MAX)) (PreH4 : ((((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) >= INT64_MIN)) (PreH5 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) <= INT_MAX)) (PreH6 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= INT_MIN)) (PreH7 : ((((i - j ) - j ) - 1 ) >= 0)) (PreH8 : (0 <= ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))) (PreH9 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < (n + 1 ))) (PreH10 : (blocked <= INT64_MAX)) (PreH11 : (m <= INT64_MAX)) (PreH12 : ((1 % ( m ) ) <= INT64_MAX)) (PreH13 : (blocked >= INT64_MIN)) (PreH14 : (m >= INT64_MIN)) (PreH15 : ((1 % ( m ) ) >= INT64_MIN)) (PreH16 : (j <= INT_MAX)) (PreH17 : (i <= INT_MAX)) (PreH18 : (n <= INT_MAX)) (PreH19 : ((i - j ) <= INT_MAX)) (PreH20 : (((((i - j ) + j ) + 2 ) ÷ 2 ) <= INT_MAX)) (PreH21 : (j >= INT_MIN)) (PreH22 : (i >= INT_MIN)) (PreH23 : (n >= INT_MIN)) (PreH24 : ((i - j ) >= INT_MIN)) (PreH25 : (((((i - j ) + j ) + 2 ) ÷ 2 ) >= INT_MIN)) (PreH26 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= 1)) (PreH27 : (j < i)) (PreH28 : (1 <= n)) (PreH29 : (n <= 5000)) (PreH30 : (10 <= m)) (PreH31 : (m <= 1000000000)) (PreH32 : (1 <= i)) (PreH33 : (i <= n)) (PreH34 : (1 <= j)) (PreH35 : (j <= i)) (PreH36 : (0 <= blocked)) (PreH37 : (blocked < m)) (PreH38 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH39 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH40 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH41 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH42 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH43 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH44 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH45 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH46 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH47 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "D" ) )) # Int  |-> (((i - j ) - j ) - 1 ))
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  ((( &( "Lmax" ) )) # Int  |-> ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))
  **  ((( &( "z0" ) )) # Int  |-> ((((i - j ) + j ) + 2 ) ÷ 2 ))
  **  ((( &( "w" ) )) # Int64  |-> (((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ))
  **  ((( &( "d" ) )) # Int  |-> (i - j ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ (((((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) + (Znth (((i - j ) - j ) - 1 ) lQ 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) + (Znth (((i - j ) - j ) - 1 ) lQ 0) )) ”
).

Definition solver_safety_wit_68_split_goal_1 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (0 <= (((i - j ) - j ) - 1 ))) (PreH2 : ((((i - j ) - j ) - 1 ) < ((2 * n ) + 4 ))) (PreH3 : ((((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) <= INT64_MAX)) (PreH4 : ((((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) >= INT64_MIN)) (PreH5 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) <= INT_MAX)) (PreH6 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= INT_MIN)) (PreH7 : ((((i - j ) - j ) - 1 ) >= 0)) (PreH8 : (0 <= ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))) (PreH9 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < (n + 1 ))) (PreH10 : (blocked <= INT64_MAX)) (PreH11 : (m <= INT64_MAX)) (PreH12 : ((1 % ( m ) ) <= INT64_MAX)) (PreH13 : (blocked >= INT64_MIN)) (PreH14 : (m >= INT64_MIN)) (PreH15 : ((1 % ( m ) ) >= INT64_MIN)) (PreH16 : (j <= INT_MAX)) (PreH17 : (i <= INT_MAX)) (PreH18 : (n <= INT_MAX)) (PreH19 : ((i - j ) <= INT_MAX)) (PreH20 : (((((i - j ) + j ) + 2 ) ÷ 2 ) <= INT_MAX)) (PreH21 : (j >= INT_MIN)) (PreH22 : (i >= INT_MIN)) (PreH23 : (n >= INT_MIN)) (PreH24 : ((i - j ) >= INT_MIN)) (PreH25 : (((((i - j ) + j ) + 2 ) ÷ 2 ) >= INT_MIN)) (PreH26 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= 1)) (PreH27 : (j < i)) (PreH28 : (1 <= n)) (PreH29 : (n <= 5000)) (PreH30 : (10 <= m)) (PreH31 : (m <= 1000000000)) (PreH32 : (1 <= i)) (PreH33 : (i <= n)) (PreH34 : (1 <= j)) (PreH35 : (j <= i)) (PreH36 : (0 <= blocked)) (PreH37 : (blocked < m)) (PreH38 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH39 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH40 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH41 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH42 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH43 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH44 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH45 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH46 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH47 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "D" ) )) # Int  |-> (((i - j ) - j ) - 1 ))
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  ((( &( "Lmax" ) )) # Int  |-> ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))
  **  ((( &( "z0" ) )) # Int  |-> ((((i - j ) + j ) + 2 ) ÷ 2 ))
  **  ((( &( "w" ) )) # Int64  |-> (((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ))
  **  ((( &( "d" ) )) # Int  |-> (i - j ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ (((((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) + (Znth (((i - j ) - j ) - 1 ) lQ 0) ) <= INT64_MAX) ”
.

Definition solver_safety_wit_68_split_goal_2 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (0 <= (((i - j ) - j ) - 1 ))) (PreH2 : ((((i - j ) - j ) - 1 ) < ((2 * n ) + 4 ))) (PreH3 : ((((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) <= INT64_MAX)) (PreH4 : ((((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) >= INT64_MIN)) (PreH5 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) <= INT_MAX)) (PreH6 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= INT_MIN)) (PreH7 : ((((i - j ) - j ) - 1 ) >= 0)) (PreH8 : (0 <= ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))) (PreH9 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < (n + 1 ))) (PreH10 : (blocked <= INT64_MAX)) (PreH11 : (m <= INT64_MAX)) (PreH12 : ((1 % ( m ) ) <= INT64_MAX)) (PreH13 : (blocked >= INT64_MIN)) (PreH14 : (m >= INT64_MIN)) (PreH15 : ((1 % ( m ) ) >= INT64_MIN)) (PreH16 : (j <= INT_MAX)) (PreH17 : (i <= INT_MAX)) (PreH18 : (n <= INT_MAX)) (PreH19 : ((i - j ) <= INT_MAX)) (PreH20 : (((((i - j ) + j ) + 2 ) ÷ 2 ) <= INT_MAX)) (PreH21 : (j >= INT_MIN)) (PreH22 : (i >= INT_MIN)) (PreH23 : (n >= INT_MIN)) (PreH24 : ((i - j ) >= INT_MIN)) (PreH25 : (((((i - j ) + j ) + 2 ) ÷ 2 ) >= INT_MIN)) (PreH26 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= 1)) (PreH27 : (j < i)) (PreH28 : (1 <= n)) (PreH29 : (n <= 5000)) (PreH30 : (10 <= m)) (PreH31 : (m <= 1000000000)) (PreH32 : (1 <= i)) (PreH33 : (i <= n)) (PreH34 : (1 <= j)) (PreH35 : (j <= i)) (PreH36 : (0 <= blocked)) (PreH37 : (blocked < m)) (PreH38 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH39 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH40 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH41 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH42 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH43 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH44 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH45 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH46 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH47 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "D" ) )) # Int  |-> (((i - j ) - j ) - 1 ))
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  ((( &( "Lmax" ) )) # Int  |-> ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))
  **  ((( &( "z0" ) )) # Int  |-> ((((i - j ) + j ) + 2 ) ÷ 2 ))
  **  ((( &( "w" ) )) # Int64  |-> (((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ))
  **  ((( &( "d" ) )) # Int  |-> (i - j ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ ((INT64_MIN) <= ((((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) + (Znth (((i - j ) - j ) - 1 ) lQ 0) )) ”
.

Definition solver_safety_wit_69 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (0 <= (((i - j ) - j ) - 1 ))) (PreH2 : ((((i - j ) - j ) - 1 ) < ((2 * n ) + 4 ))) (PreH3 : (blocked <= INT64_MAX)) (PreH4 : (m <= INT64_MAX)) (PreH5 : ((1 % ( m ) ) <= INT64_MAX)) (PreH6 : (blocked >= INT64_MIN)) (PreH7 : (m >= INT64_MIN)) (PreH8 : ((1 % ( m ) ) >= INT64_MIN)) (PreH9 : (j <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : ((i - j ) <= INT_MAX)) (PreH13 : (((((i - j ) + j ) + 2 ) ÷ 2 ) <= INT_MAX)) (PreH14 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : ((i - j ) >= INT_MIN)) (PreH19 : (((((i - j ) + j ) + 2 ) ÷ 2 ) >= INT_MIN)) (PreH20 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= INT_MIN)) (PreH21 : ((((i - j ) - j ) - 1 ) >= 0)) (PreH22 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < 1)) (PreH23 : (j < i)) (PreH24 : (1 <= n)) (PreH25 : (n <= 5000)) (PreH26 : (10 <= m)) (PreH27 : (m <= 1000000000)) (PreH28 : (1 <= i)) (PreH29 : (i <= n)) (PreH30 : (1 <= j)) (PreH31 : (j <= i)) (PreH32 : (0 <= blocked)) (PreH33 : (blocked < m)) (PreH34 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH35 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH36 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH37 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH38 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH39 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH40 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH41 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH42 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH43 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "D" ) )) # Int  |-> (((i - j ) - j ) - 1 ))
  **  ((( &( "Lmax" ) )) # Int  |-> ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))
  **  ((( &( "z0" ) )) # Int  |-> ((((i - j ) + j ) + 2 ) ÷ 2 ))
  **  ((( &( "w" ) )) # Int64  |-> (1 % ( m ) ))
  **  ((( &( "d" ) )) # Int  |-> (i - j ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ ((((1 % ( m ) ) + (Znth (((i - j ) - j ) - 1 ) lQ 0) ) <> (INT64_MIN)) \/ (m <> (-1))) ”
  &&  “ (m <> 0) ”
.

Definition solver_safety_wit_70 :=
(
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (0 <= (((i - j ) - j ) - 1 ))) (PreH2 : ((((i - j ) - j ) - 1 ) < ((2 * n ) + 4 ))) (PreH3 : (blocked <= INT64_MAX)) (PreH4 : (m <= INT64_MAX)) (PreH5 : ((1 % ( m ) ) <= INT64_MAX)) (PreH6 : (blocked >= INT64_MIN)) (PreH7 : (m >= INT64_MIN)) (PreH8 : ((1 % ( m ) ) >= INT64_MIN)) (PreH9 : (j <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : ((i - j ) <= INT_MAX)) (PreH13 : (((((i - j ) + j ) + 2 ) ÷ 2 ) <= INT_MAX)) (PreH14 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : ((i - j ) >= INT_MIN)) (PreH19 : (((((i - j ) + j ) + 2 ) ÷ 2 ) >= INT_MIN)) (PreH20 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= INT_MIN)) (PreH21 : ((((i - j ) - j ) - 1 ) >= 0)) (PreH22 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < 1)) (PreH23 : (j < i)) (PreH24 : (1 <= n)) (PreH25 : (n <= 5000)) (PreH26 : (10 <= m)) (PreH27 : (m <= 1000000000)) (PreH28 : (1 <= i)) (PreH29 : (i <= n)) (PreH30 : (1 <= j)) (PreH31 : (j <= i)) (PreH32 : (0 <= blocked)) (PreH33 : (blocked < m)) (PreH34 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH35 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH36 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH37 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH38 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH39 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH40 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH41 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH42 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH43 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "D" ) )) # Int  |-> (((i - j ) - j ) - 1 ))
  **  ((( &( "Lmax" ) )) # Int  |-> ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))
  **  ((( &( "z0" ) )) # Int  |-> ((((i - j ) + j ) + 2 ) ÷ 2 ))
  **  ((( &( "w" ) )) # Int64  |-> (1 % ( m ) ))
  **  ((( &( "d" ) )) # Int  |-> (i - j ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ (((1 % ( m ) ) + (Znth (((i - j ) - j ) - 1 ) lQ 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((1 % ( m ) ) + (Znth (((i - j ) - j ) - 1 ) lQ 0) )) ”
) \/
(
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (0 <= (((i - j ) - j ) - 1 ))) (PreH2 : ((((i - j ) - j ) - 1 ) < ((2 * n ) + 4 ))) (PreH3 : (blocked <= INT64_MAX)) (PreH4 : (m <= INT64_MAX)) (PreH5 : ((1 % ( m ) ) <= INT64_MAX)) (PreH6 : (blocked >= INT64_MIN)) (PreH7 : (m >= INT64_MIN)) (PreH8 : ((1 % ( m ) ) >= INT64_MIN)) (PreH9 : (j <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : ((i - j ) <= INT_MAX)) (PreH13 : (((((i - j ) + j ) + 2 ) ÷ 2 ) <= INT_MAX)) (PreH14 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : ((i - j ) >= INT_MIN)) (PreH19 : (((((i - j ) + j ) + 2 ) ÷ 2 ) >= INT_MIN)) (PreH20 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= INT_MIN)) (PreH21 : ((((i - j ) - j ) - 1 ) >= 0)) (PreH22 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < 1)) (PreH23 : (j < i)) (PreH24 : (1 <= n)) (PreH25 : (n <= 5000)) (PreH26 : (10 <= m)) (PreH27 : (m <= 1000000000)) (PreH28 : (1 <= i)) (PreH29 : (i <= n)) (PreH30 : (1 <= j)) (PreH31 : (j <= i)) (PreH32 : (0 <= blocked)) (PreH33 : (blocked < m)) (PreH34 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH35 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH36 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH37 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH38 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH39 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH40 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH41 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH42 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH43 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "D" ) )) # Int  |-> (((i - j ) - j ) - 1 ))
  **  ((( &( "Lmax" ) )) # Int  |-> ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))
  **  ((( &( "z0" ) )) # Int  |-> ((((i - j ) + j ) + 2 ) ÷ 2 ))
  **  ((( &( "w" ) )) # Int64  |-> (1 % ( m ) ))
  **  ((( &( "d" ) )) # Int  |-> (i - j ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ (((1 % ( m ) ) + (Znth (((i - j ) - j ) - 1 ) lQ 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((1 % ( m ) ) + (Znth (((i - j ) - j ) - 1 ) lQ 0) )) ”
).

Definition solver_safety_wit_70_split_goal_1 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (0 <= (((i - j ) - j ) - 1 ))) (PreH2 : ((((i - j ) - j ) - 1 ) < ((2 * n ) + 4 ))) (PreH3 : (blocked <= INT64_MAX)) (PreH4 : (m <= INT64_MAX)) (PreH5 : ((1 % ( m ) ) <= INT64_MAX)) (PreH6 : (blocked >= INT64_MIN)) (PreH7 : (m >= INT64_MIN)) (PreH8 : ((1 % ( m ) ) >= INT64_MIN)) (PreH9 : (j <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : ((i - j ) <= INT_MAX)) (PreH13 : (((((i - j ) + j ) + 2 ) ÷ 2 ) <= INT_MAX)) (PreH14 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : ((i - j ) >= INT_MIN)) (PreH19 : (((((i - j ) + j ) + 2 ) ÷ 2 ) >= INT_MIN)) (PreH20 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= INT_MIN)) (PreH21 : ((((i - j ) - j ) - 1 ) >= 0)) (PreH22 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < 1)) (PreH23 : (j < i)) (PreH24 : (1 <= n)) (PreH25 : (n <= 5000)) (PreH26 : (10 <= m)) (PreH27 : (m <= 1000000000)) (PreH28 : (1 <= i)) (PreH29 : (i <= n)) (PreH30 : (1 <= j)) (PreH31 : (j <= i)) (PreH32 : (0 <= blocked)) (PreH33 : (blocked < m)) (PreH34 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH35 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH36 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH37 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH38 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH39 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH40 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH41 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH42 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH43 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "D" ) )) # Int  |-> (((i - j ) - j ) - 1 ))
  **  ((( &( "Lmax" ) )) # Int  |-> ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))
  **  ((( &( "z0" ) )) # Int  |-> ((((i - j ) + j ) + 2 ) ÷ 2 ))
  **  ((( &( "w" ) )) # Int64  |-> (1 % ( m ) ))
  **  ((( &( "d" ) )) # Int  |-> (i - j ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ (((1 % ( m ) ) + (Znth (((i - j ) - j ) - 1 ) lQ 0) ) <= INT64_MAX) ”
.

Definition solver_safety_wit_70_split_goal_2 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (0 <= (((i - j ) - j ) - 1 ))) (PreH2 : ((((i - j ) - j ) - 1 ) < ((2 * n ) + 4 ))) (PreH3 : (blocked <= INT64_MAX)) (PreH4 : (m <= INT64_MAX)) (PreH5 : ((1 % ( m ) ) <= INT64_MAX)) (PreH6 : (blocked >= INT64_MIN)) (PreH7 : (m >= INT64_MIN)) (PreH8 : ((1 % ( m ) ) >= INT64_MIN)) (PreH9 : (j <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : ((i - j ) <= INT_MAX)) (PreH13 : (((((i - j ) + j ) + 2 ) ÷ 2 ) <= INT_MAX)) (PreH14 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : ((i - j ) >= INT_MIN)) (PreH19 : (((((i - j ) + j ) + 2 ) ÷ 2 ) >= INT_MIN)) (PreH20 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= INT_MIN)) (PreH21 : ((((i - j ) - j ) - 1 ) >= 0)) (PreH22 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < 1)) (PreH23 : (j < i)) (PreH24 : (1 <= n)) (PreH25 : (n <= 5000)) (PreH26 : (10 <= m)) (PreH27 : (m <= 1000000000)) (PreH28 : (1 <= i)) (PreH29 : (i <= n)) (PreH30 : (1 <= j)) (PreH31 : (j <= i)) (PreH32 : (0 <= blocked)) (PreH33 : (blocked < m)) (PreH34 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH35 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH36 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH37 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH38 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH39 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH40 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH41 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH42 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH43 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "D" ) )) # Int  |-> (((i - j ) - j ) - 1 ))
  **  ((( &( "Lmax" ) )) # Int  |-> ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))
  **  ((( &( "z0" ) )) # Int  |-> ((((i - j ) + j ) + 2 ) ÷ 2 ))
  **  ((( &( "w" ) )) # Int64  |-> (1 % ( m ) ))
  **  ((( &( "d" ) )) # Int  |-> (i - j ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ ((INT64_MIN) <= ((1 % ( m ) ) + (Znth (((i - j ) - j ) - 1 ) lQ 0) )) ”
.

Definition solver_safety_wit_71 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (0 <= (((i - j ) - j ) - 1 ))) (PreH2 : ((((i - j ) - j ) - 1 ) < ((2 * n ) + 4 ))) (PreH3 : ((((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) <= INT64_MAX)) (PreH4 : ((((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) >= INT64_MIN)) (PreH5 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) <= INT_MAX)) (PreH6 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= INT_MIN)) (PreH7 : ((((i - j ) - j ) - 1 ) >= 0)) (PreH8 : (0 <= ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))) (PreH9 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < (n + 1 ))) (PreH10 : (blocked <= INT64_MAX)) (PreH11 : (m <= INT64_MAX)) (PreH12 : ((1 % ( m ) ) <= INT64_MAX)) (PreH13 : (blocked >= INT64_MIN)) (PreH14 : (m >= INT64_MIN)) (PreH15 : ((1 % ( m ) ) >= INT64_MIN)) (PreH16 : (j <= INT_MAX)) (PreH17 : (i <= INT_MAX)) (PreH18 : (n <= INT_MAX)) (PreH19 : ((i - j ) <= INT_MAX)) (PreH20 : (((((i - j ) + j ) + 2 ) ÷ 2 ) <= INT_MAX)) (PreH21 : (j >= INT_MIN)) (PreH22 : (i >= INT_MIN)) (PreH23 : (n >= INT_MIN)) (PreH24 : ((i - j ) >= INT_MIN)) (PreH25 : (((((i - j ) + j ) + 2 ) ÷ 2 ) >= INT_MIN)) (PreH26 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= 1)) (PreH27 : (j < i)) (PreH28 : (1 <= n)) (PreH29 : (n <= 5000)) (PreH30 : (10 <= m)) (PreH31 : (m <= 1000000000)) (PreH32 : (1 <= i)) (PreH33 : (i <= n)) (PreH34 : (1 <= j)) (PreH35 : (j <= i)) (PreH36 : (0 <= blocked)) (PreH37 : (blocked < m)) (PreH38 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH39 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH40 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH41 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH42 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH43 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH44 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH45 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH46 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH47 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (Int64Array.full A (n + 2 ) lA )
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "D" ) )) # Int  |-> (((i - j ) - j ) - 1 ))
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  ((( &( "Lmax" ) )) # Int  |-> ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))
  **  ((( &( "z0" ) )) # Int  |-> ((((i - j ) + j ) + 2 ) ÷ 2 ))
  **  ((( &( "w" ) )) # Int64  |-> (((((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) + (Znth (((i - j ) - j ) - 1 ) lQ 0) ) % ( m ) ))
  **  ((( &( "d" ) )) # Int  |-> (i - j ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ ((((Znth j lA 0) * (((((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) + (Znth (((i - j ) - j ) - 1 ) lQ 0) ) % ( m ) ) ) <> (INT64_MIN)) \/ (m <> (-1))) ”
  &&  “ (m <> 0) ”
.

Definition solver_safety_wit_72 :=
(
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (0 <= (((i - j ) - j ) - 1 ))) (PreH2 : ((((i - j ) - j ) - 1 ) < ((2 * n ) + 4 ))) (PreH3 : ((((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) <= INT64_MAX)) (PreH4 : ((((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) >= INT64_MIN)) (PreH5 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) <= INT_MAX)) (PreH6 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= INT_MIN)) (PreH7 : ((((i - j ) - j ) - 1 ) >= 0)) (PreH8 : (0 <= ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))) (PreH9 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < (n + 1 ))) (PreH10 : (blocked <= INT64_MAX)) (PreH11 : (m <= INT64_MAX)) (PreH12 : ((1 % ( m ) ) <= INT64_MAX)) (PreH13 : (blocked >= INT64_MIN)) (PreH14 : (m >= INT64_MIN)) (PreH15 : ((1 % ( m ) ) >= INT64_MIN)) (PreH16 : (j <= INT_MAX)) (PreH17 : (i <= INT_MAX)) (PreH18 : (n <= INT_MAX)) (PreH19 : ((i - j ) <= INT_MAX)) (PreH20 : (((((i - j ) + j ) + 2 ) ÷ 2 ) <= INT_MAX)) (PreH21 : (j >= INT_MIN)) (PreH22 : (i >= INT_MIN)) (PreH23 : (n >= INT_MIN)) (PreH24 : ((i - j ) >= INT_MIN)) (PreH25 : (((((i - j ) + j ) + 2 ) ÷ 2 ) >= INT_MIN)) (PreH26 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= 1)) (PreH27 : (j < i)) (PreH28 : (1 <= n)) (PreH29 : (n <= 5000)) (PreH30 : (10 <= m)) (PreH31 : (m <= 1000000000)) (PreH32 : (1 <= i)) (PreH33 : (i <= n)) (PreH34 : (1 <= j)) (PreH35 : (j <= i)) (PreH36 : (0 <= blocked)) (PreH37 : (blocked < m)) (PreH38 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH39 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH40 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH41 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH42 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH43 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH44 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH45 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH46 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH47 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (Int64Array.full A (n + 2 ) lA )
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "D" ) )) # Int  |-> (((i - j ) - j ) - 1 ))
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  ((( &( "Lmax" ) )) # Int  |-> ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))
  **  ((( &( "z0" ) )) # Int  |-> ((((i - j ) + j ) + 2 ) ÷ 2 ))
  **  ((( &( "w" ) )) # Int64  |-> (((((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) + (Znth (((i - j ) - j ) - 1 ) lQ 0) ) % ( m ) ))
  **  ((( &( "d" ) )) # Int  |-> (i - j ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ (((Znth j lA 0) * (((((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) + (Znth (((i - j ) - j ) - 1 ) lQ 0) ) % ( m ) ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth j lA 0) * (((((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) + (Znth (((i - j ) - j ) - 1 ) lQ 0) ) % ( m ) ) )) ”
) \/
(
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (0 <= (((i - j ) - j ) - 1 ))) (PreH2 : ((((i - j ) - j ) - 1 ) < ((2 * n ) + 4 ))) (PreH3 : ((((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) <= INT64_MAX)) (PreH4 : ((((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) >= INT64_MIN)) (PreH5 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) <= INT_MAX)) (PreH6 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= INT_MIN)) (PreH7 : ((((i - j ) - j ) - 1 ) >= 0)) (PreH8 : (0 <= ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))) (PreH9 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < (n + 1 ))) (PreH10 : (blocked <= INT64_MAX)) (PreH11 : (m <= INT64_MAX)) (PreH12 : ((1 % ( m ) ) <= INT64_MAX)) (PreH13 : (blocked >= INT64_MIN)) (PreH14 : (m >= INT64_MIN)) (PreH15 : ((1 % ( m ) ) >= INT64_MIN)) (PreH16 : (j <= INT_MAX)) (PreH17 : (i <= INT_MAX)) (PreH18 : (n <= INT_MAX)) (PreH19 : ((i - j ) <= INT_MAX)) (PreH20 : (((((i - j ) + j ) + 2 ) ÷ 2 ) <= INT_MAX)) (PreH21 : (j >= INT_MIN)) (PreH22 : (i >= INT_MIN)) (PreH23 : (n >= INT_MIN)) (PreH24 : ((i - j ) >= INT_MIN)) (PreH25 : (((((i - j ) + j ) + 2 ) ÷ 2 ) >= INT_MIN)) (PreH26 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= 1)) (PreH27 : (j < i)) (PreH28 : (1 <= n)) (PreH29 : (n <= 5000)) (PreH30 : (10 <= m)) (PreH31 : (m <= 1000000000)) (PreH32 : (1 <= i)) (PreH33 : (i <= n)) (PreH34 : (1 <= j)) (PreH35 : (j <= i)) (PreH36 : (0 <= blocked)) (PreH37 : (blocked < m)) (PreH38 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH39 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH40 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH41 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH42 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH43 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH44 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH45 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH46 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH47 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (Int64Array.full A (n + 2 ) lA )
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "D" ) )) # Int  |-> (((i - j ) - j ) - 1 ))
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  ((( &( "Lmax" ) )) # Int  |-> ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))
  **  ((( &( "z0" ) )) # Int  |-> ((((i - j ) + j ) + 2 ) ÷ 2 ))
  **  ((( &( "w" ) )) # Int64  |-> (((((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) + (Znth (((i - j ) - j ) - 1 ) lQ 0) ) % ( m ) ))
  **  ((( &( "d" ) )) # Int  |-> (i - j ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ (((Znth j lA 0) * (((((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) + (Znth (((i - j ) - j ) - 1 ) lQ 0) ) % ( m ) ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth j lA 0) * (((((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) + (Znth (((i - j ) - j ) - 1 ) lQ 0) ) % ( m ) ) )) ”
).

Definition solver_safety_wit_72_split_goal_1 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (0 <= (((i - j ) - j ) - 1 ))) (PreH2 : ((((i - j ) - j ) - 1 ) < ((2 * n ) + 4 ))) (PreH3 : ((((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) <= INT64_MAX)) (PreH4 : ((((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) >= INT64_MIN)) (PreH5 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) <= INT_MAX)) (PreH6 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= INT_MIN)) (PreH7 : ((((i - j ) - j ) - 1 ) >= 0)) (PreH8 : (0 <= ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))) (PreH9 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < (n + 1 ))) (PreH10 : (blocked <= INT64_MAX)) (PreH11 : (m <= INT64_MAX)) (PreH12 : ((1 % ( m ) ) <= INT64_MAX)) (PreH13 : (blocked >= INT64_MIN)) (PreH14 : (m >= INT64_MIN)) (PreH15 : ((1 % ( m ) ) >= INT64_MIN)) (PreH16 : (j <= INT_MAX)) (PreH17 : (i <= INT_MAX)) (PreH18 : (n <= INT_MAX)) (PreH19 : ((i - j ) <= INT_MAX)) (PreH20 : (((((i - j ) + j ) + 2 ) ÷ 2 ) <= INT_MAX)) (PreH21 : (j >= INT_MIN)) (PreH22 : (i >= INT_MIN)) (PreH23 : (n >= INT_MIN)) (PreH24 : ((i - j ) >= INT_MIN)) (PreH25 : (((((i - j ) + j ) + 2 ) ÷ 2 ) >= INT_MIN)) (PreH26 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= 1)) (PreH27 : (j < i)) (PreH28 : (1 <= n)) (PreH29 : (n <= 5000)) (PreH30 : (10 <= m)) (PreH31 : (m <= 1000000000)) (PreH32 : (1 <= i)) (PreH33 : (i <= n)) (PreH34 : (1 <= j)) (PreH35 : (j <= i)) (PreH36 : (0 <= blocked)) (PreH37 : (blocked < m)) (PreH38 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH39 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH40 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH41 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH42 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH43 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH44 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH45 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH46 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH47 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (Int64Array.full A (n + 2 ) lA )
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "D" ) )) # Int  |-> (((i - j ) - j ) - 1 ))
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  ((( &( "Lmax" ) )) # Int  |-> ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))
  **  ((( &( "z0" ) )) # Int  |-> ((((i - j ) + j ) + 2 ) ÷ 2 ))
  **  ((( &( "w" ) )) # Int64  |-> (((((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) + (Znth (((i - j ) - j ) - 1 ) lQ 0) ) % ( m ) ))
  **  ((( &( "d" ) )) # Int  |-> (i - j ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ (((Znth j lA 0) * (((((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) + (Znth (((i - j ) - j ) - 1 ) lQ 0) ) % ( m ) ) ) <= INT64_MAX) ”
.

Definition solver_safety_wit_72_split_goal_2 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (0 <= (((i - j ) - j ) - 1 ))) (PreH2 : ((((i - j ) - j ) - 1 ) < ((2 * n ) + 4 ))) (PreH3 : ((((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) <= INT64_MAX)) (PreH4 : ((((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) >= INT64_MIN)) (PreH5 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) <= INT_MAX)) (PreH6 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= INT_MIN)) (PreH7 : ((((i - j ) - j ) - 1 ) >= 0)) (PreH8 : (0 <= ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))) (PreH9 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < (n + 1 ))) (PreH10 : (blocked <= INT64_MAX)) (PreH11 : (m <= INT64_MAX)) (PreH12 : ((1 % ( m ) ) <= INT64_MAX)) (PreH13 : (blocked >= INT64_MIN)) (PreH14 : (m >= INT64_MIN)) (PreH15 : ((1 % ( m ) ) >= INT64_MIN)) (PreH16 : (j <= INT_MAX)) (PreH17 : (i <= INT_MAX)) (PreH18 : (n <= INT_MAX)) (PreH19 : ((i - j ) <= INT_MAX)) (PreH20 : (((((i - j ) + j ) + 2 ) ÷ 2 ) <= INT_MAX)) (PreH21 : (j >= INT_MIN)) (PreH22 : (i >= INT_MIN)) (PreH23 : (n >= INT_MIN)) (PreH24 : ((i - j ) >= INT_MIN)) (PreH25 : (((((i - j ) + j ) + 2 ) ÷ 2 ) >= INT_MIN)) (PreH26 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= 1)) (PreH27 : (j < i)) (PreH28 : (1 <= n)) (PreH29 : (n <= 5000)) (PreH30 : (10 <= m)) (PreH31 : (m <= 1000000000)) (PreH32 : (1 <= i)) (PreH33 : (i <= n)) (PreH34 : (1 <= j)) (PreH35 : (j <= i)) (PreH36 : (0 <= blocked)) (PreH37 : (blocked < m)) (PreH38 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH39 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH40 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH41 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH42 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH43 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH44 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH45 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH46 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH47 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (Int64Array.full A (n + 2 ) lA )
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "D" ) )) # Int  |-> (((i - j ) - j ) - 1 ))
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  ((( &( "Lmax" ) )) # Int  |-> ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))
  **  ((( &( "z0" ) )) # Int  |-> ((((i - j ) + j ) + 2 ) ÷ 2 ))
  **  ((( &( "w" ) )) # Int64  |-> (((((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) + (Znth (((i - j ) - j ) - 1 ) lQ 0) ) % ( m ) ))
  **  ((( &( "d" ) )) # Int  |-> (i - j ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ ((INT64_MIN) <= ((Znth j lA 0) * (((((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) + (Znth (((i - j ) - j ) - 1 ) lQ 0) ) % ( m ) ) )) ”
.

Definition solver_safety_wit_73 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (0 <= (((i - j ) - j ) - 1 ))) (PreH2 : ((((i - j ) - j ) - 1 ) < ((2 * n ) + 4 ))) (PreH3 : (blocked <= INT64_MAX)) (PreH4 : (m <= INT64_MAX)) (PreH5 : ((1 % ( m ) ) <= INT64_MAX)) (PreH6 : (blocked >= INT64_MIN)) (PreH7 : (m >= INT64_MIN)) (PreH8 : ((1 % ( m ) ) >= INT64_MIN)) (PreH9 : (j <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : ((i - j ) <= INT_MAX)) (PreH13 : (((((i - j ) + j ) + 2 ) ÷ 2 ) <= INT_MAX)) (PreH14 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : ((i - j ) >= INT_MIN)) (PreH19 : (((((i - j ) + j ) + 2 ) ÷ 2 ) >= INT_MIN)) (PreH20 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= INT_MIN)) (PreH21 : ((((i - j ) - j ) - 1 ) >= 0)) (PreH22 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < 1)) (PreH23 : (j < i)) (PreH24 : (1 <= n)) (PreH25 : (n <= 5000)) (PreH26 : (10 <= m)) (PreH27 : (m <= 1000000000)) (PreH28 : (1 <= i)) (PreH29 : (i <= n)) (PreH30 : (1 <= j)) (PreH31 : (j <= i)) (PreH32 : (0 <= blocked)) (PreH33 : (blocked < m)) (PreH34 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH35 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH36 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH37 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH38 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH39 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH40 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH41 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH42 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH43 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (Int64Array.full A (n + 2 ) lA )
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "D" ) )) # Int  |-> (((i - j ) - j ) - 1 ))
  **  ((( &( "Lmax" ) )) # Int  |-> ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))
  **  ((( &( "z0" ) )) # Int  |-> ((((i - j ) + j ) + 2 ) ÷ 2 ))
  **  ((( &( "w" ) )) # Int64  |-> (((1 % ( m ) ) + (Znth (((i - j ) - j ) - 1 ) lQ 0) ) % ( m ) ))
  **  ((( &( "d" ) )) # Int  |-> (i - j ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ ((((Znth j lA 0) * (((1 % ( m ) ) + (Znth (((i - j ) - j ) - 1 ) lQ 0) ) % ( m ) ) ) <> (INT64_MIN)) \/ (m <> (-1))) ”
  &&  “ (m <> 0) ”
.

Definition solver_safety_wit_74 :=
(
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (0 <= (((i - j ) - j ) - 1 ))) (PreH2 : ((((i - j ) - j ) - 1 ) < ((2 * n ) + 4 ))) (PreH3 : (blocked <= INT64_MAX)) (PreH4 : (m <= INT64_MAX)) (PreH5 : ((1 % ( m ) ) <= INT64_MAX)) (PreH6 : (blocked >= INT64_MIN)) (PreH7 : (m >= INT64_MIN)) (PreH8 : ((1 % ( m ) ) >= INT64_MIN)) (PreH9 : (j <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : ((i - j ) <= INT_MAX)) (PreH13 : (((((i - j ) + j ) + 2 ) ÷ 2 ) <= INT_MAX)) (PreH14 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : ((i - j ) >= INT_MIN)) (PreH19 : (((((i - j ) + j ) + 2 ) ÷ 2 ) >= INT_MIN)) (PreH20 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= INT_MIN)) (PreH21 : ((((i - j ) - j ) - 1 ) >= 0)) (PreH22 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < 1)) (PreH23 : (j < i)) (PreH24 : (1 <= n)) (PreH25 : (n <= 5000)) (PreH26 : (10 <= m)) (PreH27 : (m <= 1000000000)) (PreH28 : (1 <= i)) (PreH29 : (i <= n)) (PreH30 : (1 <= j)) (PreH31 : (j <= i)) (PreH32 : (0 <= blocked)) (PreH33 : (blocked < m)) (PreH34 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH35 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH36 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH37 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH38 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH39 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH40 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH41 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH42 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH43 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (Int64Array.full A (n + 2 ) lA )
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "D" ) )) # Int  |-> (((i - j ) - j ) - 1 ))
  **  ((( &( "Lmax" ) )) # Int  |-> ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))
  **  ((( &( "z0" ) )) # Int  |-> ((((i - j ) + j ) + 2 ) ÷ 2 ))
  **  ((( &( "w" ) )) # Int64  |-> (((1 % ( m ) ) + (Znth (((i - j ) - j ) - 1 ) lQ 0) ) % ( m ) ))
  **  ((( &( "d" ) )) # Int  |-> (i - j ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ (((Znth j lA 0) * (((1 % ( m ) ) + (Znth (((i - j ) - j ) - 1 ) lQ 0) ) % ( m ) ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth j lA 0) * (((1 % ( m ) ) + (Znth (((i - j ) - j ) - 1 ) lQ 0) ) % ( m ) ) )) ”
) \/
(
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (0 <= (((i - j ) - j ) - 1 ))) (PreH2 : ((((i - j ) - j ) - 1 ) < ((2 * n ) + 4 ))) (PreH3 : (blocked <= INT64_MAX)) (PreH4 : (m <= INT64_MAX)) (PreH5 : ((1 % ( m ) ) <= INT64_MAX)) (PreH6 : (blocked >= INT64_MIN)) (PreH7 : (m >= INT64_MIN)) (PreH8 : ((1 % ( m ) ) >= INT64_MIN)) (PreH9 : (j <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : ((i - j ) <= INT_MAX)) (PreH13 : (((((i - j ) + j ) + 2 ) ÷ 2 ) <= INT_MAX)) (PreH14 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : ((i - j ) >= INT_MIN)) (PreH19 : (((((i - j ) + j ) + 2 ) ÷ 2 ) >= INT_MIN)) (PreH20 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= INT_MIN)) (PreH21 : ((((i - j ) - j ) - 1 ) >= 0)) (PreH22 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < 1)) (PreH23 : (j < i)) (PreH24 : (1 <= n)) (PreH25 : (n <= 5000)) (PreH26 : (10 <= m)) (PreH27 : (m <= 1000000000)) (PreH28 : (1 <= i)) (PreH29 : (i <= n)) (PreH30 : (1 <= j)) (PreH31 : (j <= i)) (PreH32 : (0 <= blocked)) (PreH33 : (blocked < m)) (PreH34 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH35 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH36 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH37 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH38 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH39 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH40 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH41 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH42 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH43 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (Int64Array.full A (n + 2 ) lA )
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "D" ) )) # Int  |-> (((i - j ) - j ) - 1 ))
  **  ((( &( "Lmax" ) )) # Int  |-> ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))
  **  ((( &( "z0" ) )) # Int  |-> ((((i - j ) + j ) + 2 ) ÷ 2 ))
  **  ((( &( "w" ) )) # Int64  |-> (((1 % ( m ) ) + (Znth (((i - j ) - j ) - 1 ) lQ 0) ) % ( m ) ))
  **  ((( &( "d" ) )) # Int  |-> (i - j ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ (((Znth j lA 0) * (((1 % ( m ) ) + (Znth (((i - j ) - j ) - 1 ) lQ 0) ) % ( m ) ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth j lA 0) * (((1 % ( m ) ) + (Znth (((i - j ) - j ) - 1 ) lQ 0) ) % ( m ) ) )) ”
).

Definition solver_safety_wit_74_split_goal_1 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (0 <= (((i - j ) - j ) - 1 ))) (PreH2 : ((((i - j ) - j ) - 1 ) < ((2 * n ) + 4 ))) (PreH3 : (blocked <= INT64_MAX)) (PreH4 : (m <= INT64_MAX)) (PreH5 : ((1 % ( m ) ) <= INT64_MAX)) (PreH6 : (blocked >= INT64_MIN)) (PreH7 : (m >= INT64_MIN)) (PreH8 : ((1 % ( m ) ) >= INT64_MIN)) (PreH9 : (j <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : ((i - j ) <= INT_MAX)) (PreH13 : (((((i - j ) + j ) + 2 ) ÷ 2 ) <= INT_MAX)) (PreH14 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : ((i - j ) >= INT_MIN)) (PreH19 : (((((i - j ) + j ) + 2 ) ÷ 2 ) >= INT_MIN)) (PreH20 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= INT_MIN)) (PreH21 : ((((i - j ) - j ) - 1 ) >= 0)) (PreH22 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < 1)) (PreH23 : (j < i)) (PreH24 : (1 <= n)) (PreH25 : (n <= 5000)) (PreH26 : (10 <= m)) (PreH27 : (m <= 1000000000)) (PreH28 : (1 <= i)) (PreH29 : (i <= n)) (PreH30 : (1 <= j)) (PreH31 : (j <= i)) (PreH32 : (0 <= blocked)) (PreH33 : (blocked < m)) (PreH34 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH35 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH36 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH37 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH38 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH39 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH40 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH41 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH42 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH43 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (Int64Array.full A (n + 2 ) lA )
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "D" ) )) # Int  |-> (((i - j ) - j ) - 1 ))
  **  ((( &( "Lmax" ) )) # Int  |-> ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))
  **  ((( &( "z0" ) )) # Int  |-> ((((i - j ) + j ) + 2 ) ÷ 2 ))
  **  ((( &( "w" ) )) # Int64  |-> (((1 % ( m ) ) + (Znth (((i - j ) - j ) - 1 ) lQ 0) ) % ( m ) ))
  **  ((( &( "d" ) )) # Int  |-> (i - j ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ (((Znth j lA 0) * (((1 % ( m ) ) + (Znth (((i - j ) - j ) - 1 ) lQ 0) ) % ( m ) ) ) <= INT64_MAX) ”
.

Definition solver_safety_wit_74_split_goal_2 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (0 <= (((i - j ) - j ) - 1 ))) (PreH2 : ((((i - j ) - j ) - 1 ) < ((2 * n ) + 4 ))) (PreH3 : (blocked <= INT64_MAX)) (PreH4 : (m <= INT64_MAX)) (PreH5 : ((1 % ( m ) ) <= INT64_MAX)) (PreH6 : (blocked >= INT64_MIN)) (PreH7 : (m >= INT64_MIN)) (PreH8 : ((1 % ( m ) ) >= INT64_MIN)) (PreH9 : (j <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : ((i - j ) <= INT_MAX)) (PreH13 : (((((i - j ) + j ) + 2 ) ÷ 2 ) <= INT_MAX)) (PreH14 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : ((i - j ) >= INT_MIN)) (PreH19 : (((((i - j ) + j ) + 2 ) ÷ 2 ) >= INT_MIN)) (PreH20 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= INT_MIN)) (PreH21 : ((((i - j ) - j ) - 1 ) >= 0)) (PreH22 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < 1)) (PreH23 : (j < i)) (PreH24 : (1 <= n)) (PreH25 : (n <= 5000)) (PreH26 : (10 <= m)) (PreH27 : (m <= 1000000000)) (PreH28 : (1 <= i)) (PreH29 : (i <= n)) (PreH30 : (1 <= j)) (PreH31 : (j <= i)) (PreH32 : (0 <= blocked)) (PreH33 : (blocked < m)) (PreH34 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH35 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH36 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH37 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH38 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH39 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH40 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH41 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH42 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH43 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (Int64Array.full A (n + 2 ) lA )
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "D" ) )) # Int  |-> (((i - j ) - j ) - 1 ))
  **  ((( &( "Lmax" ) )) # Int  |-> ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))
  **  ((( &( "z0" ) )) # Int  |-> ((((i - j ) + j ) + 2 ) ÷ 2 ))
  **  ((( &( "w" ) )) # Int64  |-> (((1 % ( m ) ) + (Znth (((i - j ) - j ) - 1 ) lQ 0) ) % ( m ) ))
  **  ((( &( "d" ) )) # Int  |-> (i - j ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ ((INT64_MIN) <= ((Znth j lA 0) * (((1 % ( m ) ) + (Znth (((i - j ) - j ) - 1 ) lQ 0) ) % ( m ) ) )) ”
.

Definition solver_safety_wit_75 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : ((((i - j ) - j ) - 1 ) < 0)) (PreH2 : (0 <= ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))) (PreH3 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < (n + 1 ))) (PreH4 : (blocked <= INT64_MAX)) (PreH5 : (m <= INT64_MAX)) (PreH6 : ((1 % ( m ) ) <= INT64_MAX)) (PreH7 : (blocked >= INT64_MIN)) (PreH8 : (m >= INT64_MIN)) (PreH9 : ((1 % ( m ) ) >= INT64_MIN)) (PreH10 : (j <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : ((i - j ) <= INT_MAX)) (PreH14 : (((((i - j ) + j ) + 2 ) ÷ 2 ) <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : ((i - j ) >= INT_MIN)) (PreH19 : (((((i - j ) + j ) + 2 ) ÷ 2 ) >= INT_MIN)) (PreH20 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= 1)) (PreH21 : (j < i)) (PreH22 : (1 <= n)) (PreH23 : (n <= 5000)) (PreH24 : (10 <= m)) (PreH25 : (m <= 1000000000)) (PreH26 : (1 <= i)) (PreH27 : (i <= n)) (PreH28 : (1 <= j)) (PreH29 : (j <= i)) (PreH30 : (0 <= blocked)) (PreH31 : (blocked < m)) (PreH32 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH33 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH34 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH35 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH36 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH37 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH38 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH39 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH40 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH41 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "D" ) )) # Int  |-> (((i - j ) - j ) - 1 ))
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  ((( &( "Lmax" ) )) # Int  |-> ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))
  **  ((( &( "z0" ) )) # Int  |-> ((((i - j ) + j ) + 2 ) ÷ 2 ))
  **  ((( &( "w" ) )) # Int64  |-> (((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ))
  **  ((( &( "d" ) )) # Int  |-> (i - j ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ ((((Znth j lA 0) * (((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) ) <> (INT64_MIN)) \/ (m <> (-1))) ”
  &&  “ (m <> 0) ”
.

Definition solver_safety_wit_76 :=
(
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : ((((i - j ) - j ) - 1 ) < 0)) (PreH2 : (0 <= ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))) (PreH3 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < (n + 1 ))) (PreH4 : (blocked <= INT64_MAX)) (PreH5 : (m <= INT64_MAX)) (PreH6 : ((1 % ( m ) ) <= INT64_MAX)) (PreH7 : (blocked >= INT64_MIN)) (PreH8 : (m >= INT64_MIN)) (PreH9 : ((1 % ( m ) ) >= INT64_MIN)) (PreH10 : (j <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : ((i - j ) <= INT_MAX)) (PreH14 : (((((i - j ) + j ) + 2 ) ÷ 2 ) <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : ((i - j ) >= INT_MIN)) (PreH19 : (((((i - j ) + j ) + 2 ) ÷ 2 ) >= INT_MIN)) (PreH20 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= 1)) (PreH21 : (j < i)) (PreH22 : (1 <= n)) (PreH23 : (n <= 5000)) (PreH24 : (10 <= m)) (PreH25 : (m <= 1000000000)) (PreH26 : (1 <= i)) (PreH27 : (i <= n)) (PreH28 : (1 <= j)) (PreH29 : (j <= i)) (PreH30 : (0 <= blocked)) (PreH31 : (blocked < m)) (PreH32 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH33 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH34 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH35 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH36 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH37 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH38 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH39 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH40 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH41 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "D" ) )) # Int  |-> (((i - j ) - j ) - 1 ))
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  ((( &( "Lmax" ) )) # Int  |-> ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))
  **  ((( &( "z0" ) )) # Int  |-> ((((i - j ) + j ) + 2 ) ÷ 2 ))
  **  ((( &( "w" ) )) # Int64  |-> (((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ))
  **  ((( &( "d" ) )) # Int  |-> (i - j ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ (((Znth j lA 0) * (((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth j lA 0) * (((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) )) ”
) \/
(
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : ((((i - j ) - j ) - 1 ) < 0)) (PreH2 : (0 <= ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))) (PreH3 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < (n + 1 ))) (PreH4 : (blocked <= INT64_MAX)) (PreH5 : (m <= INT64_MAX)) (PreH6 : ((1 % ( m ) ) <= INT64_MAX)) (PreH7 : (blocked >= INT64_MIN)) (PreH8 : (m >= INT64_MIN)) (PreH9 : ((1 % ( m ) ) >= INT64_MIN)) (PreH10 : (j <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : ((i - j ) <= INT_MAX)) (PreH14 : (((((i - j ) + j ) + 2 ) ÷ 2 ) <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : ((i - j ) >= INT_MIN)) (PreH19 : (((((i - j ) + j ) + 2 ) ÷ 2 ) >= INT_MIN)) (PreH20 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= 1)) (PreH21 : (j < i)) (PreH22 : (1 <= n)) (PreH23 : (n <= 5000)) (PreH24 : (10 <= m)) (PreH25 : (m <= 1000000000)) (PreH26 : (1 <= i)) (PreH27 : (i <= n)) (PreH28 : (1 <= j)) (PreH29 : (j <= i)) (PreH30 : (0 <= blocked)) (PreH31 : (blocked < m)) (PreH32 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH33 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH34 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH35 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH36 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH37 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH38 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH39 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH40 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH41 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "D" ) )) # Int  |-> (((i - j ) - j ) - 1 ))
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  ((( &( "Lmax" ) )) # Int  |-> ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))
  **  ((( &( "z0" ) )) # Int  |-> ((((i - j ) + j ) + 2 ) ÷ 2 ))
  **  ((( &( "w" ) )) # Int64  |-> (((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ))
  **  ((( &( "d" ) )) # Int  |-> (i - j ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ (((Znth j lA 0) * (((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth j lA 0) * (((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) )) ”
).

Definition solver_safety_wit_76_split_goal_1 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : ((((i - j ) - j ) - 1 ) < 0)) (PreH2 : (0 <= ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))) (PreH3 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < (n + 1 ))) (PreH4 : (blocked <= INT64_MAX)) (PreH5 : (m <= INT64_MAX)) (PreH6 : ((1 % ( m ) ) <= INT64_MAX)) (PreH7 : (blocked >= INT64_MIN)) (PreH8 : (m >= INT64_MIN)) (PreH9 : ((1 % ( m ) ) >= INT64_MIN)) (PreH10 : (j <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : ((i - j ) <= INT_MAX)) (PreH14 : (((((i - j ) + j ) + 2 ) ÷ 2 ) <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : ((i - j ) >= INT_MIN)) (PreH19 : (((((i - j ) + j ) + 2 ) ÷ 2 ) >= INT_MIN)) (PreH20 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= 1)) (PreH21 : (j < i)) (PreH22 : (1 <= n)) (PreH23 : (n <= 5000)) (PreH24 : (10 <= m)) (PreH25 : (m <= 1000000000)) (PreH26 : (1 <= i)) (PreH27 : (i <= n)) (PreH28 : (1 <= j)) (PreH29 : (j <= i)) (PreH30 : (0 <= blocked)) (PreH31 : (blocked < m)) (PreH32 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH33 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH34 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH35 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH36 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH37 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH38 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH39 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH40 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH41 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "D" ) )) # Int  |-> (((i - j ) - j ) - 1 ))
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  ((( &( "Lmax" ) )) # Int  |-> ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))
  **  ((( &( "z0" ) )) # Int  |-> ((((i - j ) + j ) + 2 ) ÷ 2 ))
  **  ((( &( "w" ) )) # Int64  |-> (((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ))
  **  ((( &( "d" ) )) # Int  |-> (i - j ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ (((Znth j lA 0) * (((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) ) <= INT64_MAX) ”
.

Definition solver_safety_wit_76_split_goal_2 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : ((((i - j ) - j ) - 1 ) < 0)) (PreH2 : (0 <= ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))) (PreH3 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < (n + 1 ))) (PreH4 : (blocked <= INT64_MAX)) (PreH5 : (m <= INT64_MAX)) (PreH6 : ((1 % ( m ) ) <= INT64_MAX)) (PreH7 : (blocked >= INT64_MIN)) (PreH8 : (m >= INT64_MIN)) (PreH9 : ((1 % ( m ) ) >= INT64_MIN)) (PreH10 : (j <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : ((i - j ) <= INT_MAX)) (PreH14 : (((((i - j ) + j ) + 2 ) ÷ 2 ) <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : ((i - j ) >= INT_MIN)) (PreH19 : (((((i - j ) + j ) + 2 ) ÷ 2 ) >= INT_MIN)) (PreH20 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= 1)) (PreH21 : (j < i)) (PreH22 : (1 <= n)) (PreH23 : (n <= 5000)) (PreH24 : (10 <= m)) (PreH25 : (m <= 1000000000)) (PreH26 : (1 <= i)) (PreH27 : (i <= n)) (PreH28 : (1 <= j)) (PreH29 : (j <= i)) (PreH30 : (0 <= blocked)) (PreH31 : (blocked < m)) (PreH32 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH33 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH34 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH35 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH36 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH37 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH38 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH39 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH40 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH41 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "D" ) )) # Int  |-> (((i - j ) - j ) - 1 ))
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  ((( &( "Lmax" ) )) # Int  |-> ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))
  **  ((( &( "z0" ) )) # Int  |-> ((((i - j ) + j ) + 2 ) ÷ 2 ))
  **  ((( &( "w" ) )) # Int64  |-> (((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ))
  **  ((( &( "d" ) )) # Int  |-> (i - j ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ ((INT64_MIN) <= ((Znth j lA 0) * (((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) )) ”
.

Definition solver_safety_wit_77 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : ((((i - j ) - j ) - 1 ) < 0)) (PreH2 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < 1)) (PreH3 : (j < i)) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (10 <= m)) (PreH7 : (m <= 1000000000)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (1 <= j)) (PreH11 : (j <= i)) (PreH12 : (0 <= blocked)) (PreH13 : (blocked < m)) (PreH14 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH15 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH16 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH17 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH18 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH20 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH21 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH22 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH23 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "D" ) )) # Int  |-> (((i - j ) - j ) - 1 ))
  **  ((( &( "Lmax" ) )) # Int  |-> ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))
  **  ((( &( "z0" ) )) # Int  |-> ((((i - j ) + j ) + 2 ) ÷ 2 ))
  **  ((( &( "w" ) )) # Int64  |-> (1 % ( m ) ))
  **  ((( &( "d" ) )) # Int  |-> (i - j ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ ((((Znth j lA 0) * (1 % ( m ) ) ) <> (INT64_MIN)) \/ (m <> (-1))) ”
  &&  “ (m <> 0) ”
.

Definition solver_safety_wit_78 :=
(
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : ((((i - j ) - j ) - 1 ) < 0)) (PreH2 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < 1)) (PreH3 : (j < i)) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (10 <= m)) (PreH7 : (m <= 1000000000)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (1 <= j)) (PreH11 : (j <= i)) (PreH12 : (0 <= blocked)) (PreH13 : (blocked < m)) (PreH14 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH15 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH16 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH17 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH18 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH20 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH21 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH22 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH23 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "D" ) )) # Int  |-> (((i - j ) - j ) - 1 ))
  **  ((( &( "Lmax" ) )) # Int  |-> ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))
  **  ((( &( "z0" ) )) # Int  |-> ((((i - j ) + j ) + 2 ) ÷ 2 ))
  **  ((( &( "w" ) )) # Int64  |-> (1 % ( m ) ))
  **  ((( &( "d" ) )) # Int  |-> (i - j ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ (((Znth j lA 0) * (1 % ( m ) ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth j lA 0) * (1 % ( m ) ) )) ”
) \/
(
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : ((((i - j ) - j ) - 1 ) < 0)) (PreH2 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < 1)) (PreH3 : (j < i)) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (10 <= m)) (PreH7 : (m <= 1000000000)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (1 <= j)) (PreH11 : (j <= i)) (PreH12 : (0 <= blocked)) (PreH13 : (blocked < m)) (PreH14 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH15 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH16 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH17 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH18 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH20 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH21 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH22 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH23 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "D" ) )) # Int  |-> (((i - j ) - j ) - 1 ))
  **  ((( &( "Lmax" ) )) # Int  |-> ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))
  **  ((( &( "z0" ) )) # Int  |-> ((((i - j ) + j ) + 2 ) ÷ 2 ))
  **  ((( &( "w" ) )) # Int64  |-> (1 % ( m ) ))
  **  ((( &( "d" ) )) # Int  |-> (i - j ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ (((Znth j lA 0) * (1 % ( m ) ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth j lA 0) * (1 % ( m ) ) )) ”
).

Definition solver_safety_wit_78_split_goal_1 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : ((((i - j ) - j ) - 1 ) < 0)) (PreH2 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < 1)) (PreH3 : (j < i)) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (10 <= m)) (PreH7 : (m <= 1000000000)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (1 <= j)) (PreH11 : (j <= i)) (PreH12 : (0 <= blocked)) (PreH13 : (blocked < m)) (PreH14 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH15 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH16 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH17 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH18 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH20 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH21 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH22 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH23 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "D" ) )) # Int  |-> (((i - j ) - j ) - 1 ))
  **  ((( &( "Lmax" ) )) # Int  |-> ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))
  **  ((( &( "z0" ) )) # Int  |-> ((((i - j ) + j ) + 2 ) ÷ 2 ))
  **  ((( &( "w" ) )) # Int64  |-> (1 % ( m ) ))
  **  ((( &( "d" ) )) # Int  |-> (i - j ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ (((Znth j lA 0) * (1 % ( m ) ) ) <= INT64_MAX) ”
.

Definition solver_safety_wit_78_split_goal_2 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : ((((i - j ) - j ) - 1 ) < 0)) (PreH2 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < 1)) (PreH3 : (j < i)) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (10 <= m)) (PreH7 : (m <= 1000000000)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (1 <= j)) (PreH11 : (j <= i)) (PreH12 : (0 <= blocked)) (PreH13 : (blocked < m)) (PreH14 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH15 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH16 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH17 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH18 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH20 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH21 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH22 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH23 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "D" ) )) # Int  |-> (((i - j ) - j ) - 1 ))
  **  ((( &( "Lmax" ) )) # Int  |-> ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))
  **  ((( &( "z0" ) )) # Int  |-> ((((i - j ) + j ) + 2 ) ÷ 2 ))
  **  ((( &( "w" ) )) # Int64  |-> (1 % ( m ) ))
  **  ((( &( "d" ) )) # Int  |-> (i - j ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ ((INT64_MIN) <= ((Znth j lA 0) * (1 % ( m ) ) )) ”
.

Definition solver_safety_wit_79 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (0 <= (((i - j ) - j ) - 1 ))) (PreH2 : ((((i - j ) - j ) - 1 ) < ((2 * n ) + 4 ))) (PreH3 : ((((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) <= INT64_MAX)) (PreH4 : ((((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) >= INT64_MIN)) (PreH5 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) <= INT_MAX)) (PreH6 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= INT_MIN)) (PreH7 : ((((i - j ) - j ) - 1 ) >= 0)) (PreH8 : (0 <= ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))) (PreH9 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < (n + 1 ))) (PreH10 : (blocked <= INT64_MAX)) (PreH11 : (m <= INT64_MAX)) (PreH12 : ((1 % ( m ) ) <= INT64_MAX)) (PreH13 : (blocked >= INT64_MIN)) (PreH14 : (m >= INT64_MIN)) (PreH15 : ((1 % ( m ) ) >= INT64_MIN)) (PreH16 : (j <= INT_MAX)) (PreH17 : (i <= INT_MAX)) (PreH18 : (n <= INT_MAX)) (PreH19 : ((i - j ) <= INT_MAX)) (PreH20 : (((((i - j ) + j ) + 2 ) ÷ 2 ) <= INT_MAX)) (PreH21 : (j >= INT_MIN)) (PreH22 : (i >= INT_MIN)) (PreH23 : (n >= INT_MIN)) (PreH24 : ((i - j ) >= INT_MIN)) (PreH25 : (((((i - j ) + j ) + 2 ) ÷ 2 ) >= INT_MIN)) (PreH26 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= 1)) (PreH27 : (j < i)) (PreH28 : (1 <= n)) (PreH29 : (n <= 5000)) (PreH30 : (10 <= m)) (PreH31 : (m <= 1000000000)) (PreH32 : (1 <= i)) (PreH33 : (i <= n)) (PreH34 : (1 <= j)) (PreH35 : (j <= i)) (PreH36 : (0 <= blocked)) (PreH37 : (blocked < m)) (PreH38 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH39 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH40 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH41 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH42 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH43 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH44 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH45 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH46 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH47 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (Int64Array.full Brow (n + 2 ) ((@replace_Znth Z) (j) ((((Znth j lA 0) * (((((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) + (Znth (((i - j ) - j ) - 1 ) lQ 0) ) % ( m ) ) ) % ( m ) )) (lBrow)) )
  **  (Int64Array.full A (n + 2 ) lA )
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "D" ) )) # Int  |-> (((i - j ) - j ) - 1 ))
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  ((( &( "Lmax" ) )) # Int  |-> ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))
  **  ((( &( "z0" ) )) # Int  |-> ((((i - j ) + j ) + 2 ) ÷ 2 ))
  **  ((( &( "w" ) )) # Int64  |-> (((((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) + (Znth (((i - j ) - j ) - 1 ) lQ 0) ) % ( m ) ))
  **  ((( &( "d" ) )) # Int  |-> (i - j ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ (((blocked + (Znth j ((@replace_Znth Z) (j) ((((Znth j lA 0) * (((((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) + (Znth (((i - j ) - j ) - 1 ) lQ 0) ) % ( m ) ) ) % ( m ) )) (lBrow)) 0) ) <> (INT64_MIN)) \/ (m <> (-1))) ”
  &&  “ (m <> 0) ”
.

Definition solver_safety_wit_80 :=
(
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (0 <= (((i - j ) - j ) - 1 ))) (PreH2 : ((((i - j ) - j ) - 1 ) < ((2 * n ) + 4 ))) (PreH3 : ((((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) <= INT64_MAX)) (PreH4 : ((((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) >= INT64_MIN)) (PreH5 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) <= INT_MAX)) (PreH6 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= INT_MIN)) (PreH7 : ((((i - j ) - j ) - 1 ) >= 0)) (PreH8 : (0 <= ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))) (PreH9 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < (n + 1 ))) (PreH10 : (blocked <= INT64_MAX)) (PreH11 : (m <= INT64_MAX)) (PreH12 : ((1 % ( m ) ) <= INT64_MAX)) (PreH13 : (blocked >= INT64_MIN)) (PreH14 : (m >= INT64_MIN)) (PreH15 : ((1 % ( m ) ) >= INT64_MIN)) (PreH16 : (j <= INT_MAX)) (PreH17 : (i <= INT_MAX)) (PreH18 : (n <= INT_MAX)) (PreH19 : ((i - j ) <= INT_MAX)) (PreH20 : (((((i - j ) + j ) + 2 ) ÷ 2 ) <= INT_MAX)) (PreH21 : (j >= INT_MIN)) (PreH22 : (i >= INT_MIN)) (PreH23 : (n >= INT_MIN)) (PreH24 : ((i - j ) >= INT_MIN)) (PreH25 : (((((i - j ) + j ) + 2 ) ÷ 2 ) >= INT_MIN)) (PreH26 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= 1)) (PreH27 : (j < i)) (PreH28 : (1 <= n)) (PreH29 : (n <= 5000)) (PreH30 : (10 <= m)) (PreH31 : (m <= 1000000000)) (PreH32 : (1 <= i)) (PreH33 : (i <= n)) (PreH34 : (1 <= j)) (PreH35 : (j <= i)) (PreH36 : (0 <= blocked)) (PreH37 : (blocked < m)) (PreH38 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH39 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH40 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH41 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH42 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH43 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH44 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH45 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH46 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH47 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (Int64Array.full Brow (n + 2 ) ((@replace_Znth Z) (j) ((((Znth j lA 0) * (((((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) + (Znth (((i - j ) - j ) - 1 ) lQ 0) ) % ( m ) ) ) % ( m ) )) (lBrow)) )
  **  (Int64Array.full A (n + 2 ) lA )
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "D" ) )) # Int  |-> (((i - j ) - j ) - 1 ))
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  ((( &( "Lmax" ) )) # Int  |-> ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))
  **  ((( &( "z0" ) )) # Int  |-> ((((i - j ) + j ) + 2 ) ÷ 2 ))
  **  ((( &( "w" ) )) # Int64  |-> (((((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) + (Znth (((i - j ) - j ) - 1 ) lQ 0) ) % ( m ) ))
  **  ((( &( "d" ) )) # Int  |-> (i - j ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ ((blocked + (Znth j ((@replace_Znth Z) (j) ((((Znth j lA 0) * (((((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) + (Znth (((i - j ) - j ) - 1 ) lQ 0) ) % ( m ) ) ) % ( m ) )) (lBrow)) 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (blocked + (Znth j ((@replace_Znth Z) (j) ((((Znth j lA 0) * (((((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) + (Znth (((i - j ) - j ) - 1 ) lQ 0) ) % ( m ) ) ) % ( m ) )) (lBrow)) 0) )) ”
) \/
(
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (0 <= (((i - j ) - j ) - 1 ))) (PreH2 : ((((i - j ) - j ) - 1 ) < ((2 * n ) + 4 ))) (PreH3 : ((((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) <= INT64_MAX)) (PreH4 : ((((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) >= INT64_MIN)) (PreH5 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) <= INT_MAX)) (PreH6 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= INT_MIN)) (PreH7 : ((((i - j ) - j ) - 1 ) >= 0)) (PreH8 : (0 <= ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))) (PreH9 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < (n + 1 ))) (PreH10 : (blocked <= INT64_MAX)) (PreH11 : (m <= INT64_MAX)) (PreH12 : ((1 % ( m ) ) <= INT64_MAX)) (PreH13 : (blocked >= INT64_MIN)) (PreH14 : (m >= INT64_MIN)) (PreH15 : ((1 % ( m ) ) >= INT64_MIN)) (PreH16 : (j <= INT_MAX)) (PreH17 : (i <= INT_MAX)) (PreH18 : (n <= INT_MAX)) (PreH19 : ((i - j ) <= INT_MAX)) (PreH20 : (((((i - j ) + j ) + 2 ) ÷ 2 ) <= INT_MAX)) (PreH21 : (j >= INT_MIN)) (PreH22 : (i >= INT_MIN)) (PreH23 : (n >= INT_MIN)) (PreH24 : ((i - j ) >= INT_MIN)) (PreH25 : (((((i - j ) + j ) + 2 ) ÷ 2 ) >= INT_MIN)) (PreH26 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= 1)) (PreH27 : (j < i)) (PreH28 : (1 <= n)) (PreH29 : (n <= 5000)) (PreH30 : (10 <= m)) (PreH31 : (m <= 1000000000)) (PreH32 : (1 <= i)) (PreH33 : (i <= n)) (PreH34 : (1 <= j)) (PreH35 : (j <= i)) (PreH36 : (0 <= blocked)) (PreH37 : (blocked < m)) (PreH38 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH39 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH40 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH41 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH42 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH43 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH44 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH45 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH46 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH47 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (Int64Array.full Brow (n + 2 ) ((@replace_Znth Z) (j) ((((Znth j lA 0) * (((((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) + (Znth (((i - j ) - j ) - 1 ) lQ 0) ) % ( m ) ) ) % ( m ) )) (lBrow)) )
  **  (Int64Array.full A (n + 2 ) lA )
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "D" ) )) # Int  |-> (((i - j ) - j ) - 1 ))
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  ((( &( "Lmax" ) )) # Int  |-> ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))
  **  ((( &( "z0" ) )) # Int  |-> ((((i - j ) + j ) + 2 ) ÷ 2 ))
  **  ((( &( "w" ) )) # Int64  |-> (((((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) + (Znth (((i - j ) - j ) - 1 ) lQ 0) ) % ( m ) ))
  **  ((( &( "d" ) )) # Int  |-> (i - j ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ ((blocked + (Znth j ((@replace_Znth Z) (j) ((((Znth j lA 0) * (((((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) + (Znth (((i - j ) - j ) - 1 ) lQ 0) ) % ( m ) ) ) % ( m ) )) (lBrow)) 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (blocked + (Znth j ((@replace_Znth Z) (j) ((((Znth j lA 0) * (((((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) + (Znth (((i - j ) - j ) - 1 ) lQ 0) ) % ( m ) ) ) % ( m ) )) (lBrow)) 0) )) ”
).

Definition solver_safety_wit_80_split_goal_1 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (0 <= (((i - j ) - j ) - 1 ))) (PreH2 : ((((i - j ) - j ) - 1 ) < ((2 * n ) + 4 ))) (PreH3 : ((((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) <= INT64_MAX)) (PreH4 : ((((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) >= INT64_MIN)) (PreH5 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) <= INT_MAX)) (PreH6 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= INT_MIN)) (PreH7 : ((((i - j ) - j ) - 1 ) >= 0)) (PreH8 : (0 <= ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))) (PreH9 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < (n + 1 ))) (PreH10 : (blocked <= INT64_MAX)) (PreH11 : (m <= INT64_MAX)) (PreH12 : ((1 % ( m ) ) <= INT64_MAX)) (PreH13 : (blocked >= INT64_MIN)) (PreH14 : (m >= INT64_MIN)) (PreH15 : ((1 % ( m ) ) >= INT64_MIN)) (PreH16 : (j <= INT_MAX)) (PreH17 : (i <= INT_MAX)) (PreH18 : (n <= INT_MAX)) (PreH19 : ((i - j ) <= INT_MAX)) (PreH20 : (((((i - j ) + j ) + 2 ) ÷ 2 ) <= INT_MAX)) (PreH21 : (j >= INT_MIN)) (PreH22 : (i >= INT_MIN)) (PreH23 : (n >= INT_MIN)) (PreH24 : ((i - j ) >= INT_MIN)) (PreH25 : (((((i - j ) + j ) + 2 ) ÷ 2 ) >= INT_MIN)) (PreH26 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= 1)) (PreH27 : (j < i)) (PreH28 : (1 <= n)) (PreH29 : (n <= 5000)) (PreH30 : (10 <= m)) (PreH31 : (m <= 1000000000)) (PreH32 : (1 <= i)) (PreH33 : (i <= n)) (PreH34 : (1 <= j)) (PreH35 : (j <= i)) (PreH36 : (0 <= blocked)) (PreH37 : (blocked < m)) (PreH38 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH39 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH40 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH41 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH42 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH43 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH44 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH45 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH46 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH47 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (Int64Array.full Brow (n + 2 ) ((@replace_Znth Z) (j) ((((Znth j lA 0) * (((((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) + (Znth (((i - j ) - j ) - 1 ) lQ 0) ) % ( m ) ) ) % ( m ) )) (lBrow)) )
  **  (Int64Array.full A (n + 2 ) lA )
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "D" ) )) # Int  |-> (((i - j ) - j ) - 1 ))
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  ((( &( "Lmax" ) )) # Int  |-> ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))
  **  ((( &( "z0" ) )) # Int  |-> ((((i - j ) + j ) + 2 ) ÷ 2 ))
  **  ((( &( "w" ) )) # Int64  |-> (((((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) + (Znth (((i - j ) - j ) - 1 ) lQ 0) ) % ( m ) ))
  **  ((( &( "d" ) )) # Int  |-> (i - j ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ ((blocked + (Znth j ((@replace_Znth Z) (j) ((((Znth j lA 0) * (((((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) + (Znth (((i - j ) - j ) - 1 ) lQ 0) ) % ( m ) ) ) % ( m ) )) (lBrow)) 0) ) <= INT64_MAX) ”
.

Definition solver_safety_wit_80_split_goal_2 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (0 <= (((i - j ) - j ) - 1 ))) (PreH2 : ((((i - j ) - j ) - 1 ) < ((2 * n ) + 4 ))) (PreH3 : ((((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) <= INT64_MAX)) (PreH4 : ((((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) >= INT64_MIN)) (PreH5 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) <= INT_MAX)) (PreH6 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= INT_MIN)) (PreH7 : ((((i - j ) - j ) - 1 ) >= 0)) (PreH8 : (0 <= ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))) (PreH9 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < (n + 1 ))) (PreH10 : (blocked <= INT64_MAX)) (PreH11 : (m <= INT64_MAX)) (PreH12 : ((1 % ( m ) ) <= INT64_MAX)) (PreH13 : (blocked >= INT64_MIN)) (PreH14 : (m >= INT64_MIN)) (PreH15 : ((1 % ( m ) ) >= INT64_MIN)) (PreH16 : (j <= INT_MAX)) (PreH17 : (i <= INT_MAX)) (PreH18 : (n <= INT_MAX)) (PreH19 : ((i - j ) <= INT_MAX)) (PreH20 : (((((i - j ) + j ) + 2 ) ÷ 2 ) <= INT_MAX)) (PreH21 : (j >= INT_MIN)) (PreH22 : (i >= INT_MIN)) (PreH23 : (n >= INT_MIN)) (PreH24 : ((i - j ) >= INT_MIN)) (PreH25 : (((((i - j ) + j ) + 2 ) ÷ 2 ) >= INT_MIN)) (PreH26 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= 1)) (PreH27 : (j < i)) (PreH28 : (1 <= n)) (PreH29 : (n <= 5000)) (PreH30 : (10 <= m)) (PreH31 : (m <= 1000000000)) (PreH32 : (1 <= i)) (PreH33 : (i <= n)) (PreH34 : (1 <= j)) (PreH35 : (j <= i)) (PreH36 : (0 <= blocked)) (PreH37 : (blocked < m)) (PreH38 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH39 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH40 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH41 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH42 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH43 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH44 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH45 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH46 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH47 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (Int64Array.full Brow (n + 2 ) ((@replace_Znth Z) (j) ((((Znth j lA 0) * (((((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) + (Znth (((i - j ) - j ) - 1 ) lQ 0) ) % ( m ) ) ) % ( m ) )) (lBrow)) )
  **  (Int64Array.full A (n + 2 ) lA )
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "D" ) )) # Int  |-> (((i - j ) - j ) - 1 ))
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  ((( &( "Lmax" ) )) # Int  |-> ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))
  **  ((( &( "z0" ) )) # Int  |-> ((((i - j ) + j ) + 2 ) ÷ 2 ))
  **  ((( &( "w" ) )) # Int64  |-> (((((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) + (Znth (((i - j ) - j ) - 1 ) lQ 0) ) % ( m ) ))
  **  ((( &( "d" ) )) # Int  |-> (i - j ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ ((INT64_MIN) <= (blocked + (Znth j ((@replace_Znth Z) (j) ((((Znth j lA 0) * (((((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) + (Znth (((i - j ) - j ) - 1 ) lQ 0) ) % ( m ) ) ) % ( m ) )) (lBrow)) 0) )) ”
.

Definition solver_safety_wit_81 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (0 <= (((i - j ) - j ) - 1 ))) (PreH2 : ((((i - j ) - j ) - 1 ) < ((2 * n ) + 4 ))) (PreH3 : (blocked <= INT64_MAX)) (PreH4 : (m <= INT64_MAX)) (PreH5 : ((1 % ( m ) ) <= INT64_MAX)) (PreH6 : (blocked >= INT64_MIN)) (PreH7 : (m >= INT64_MIN)) (PreH8 : ((1 % ( m ) ) >= INT64_MIN)) (PreH9 : (j <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : ((i - j ) <= INT_MAX)) (PreH13 : (((((i - j ) + j ) + 2 ) ÷ 2 ) <= INT_MAX)) (PreH14 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : ((i - j ) >= INT_MIN)) (PreH19 : (((((i - j ) + j ) + 2 ) ÷ 2 ) >= INT_MIN)) (PreH20 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= INT_MIN)) (PreH21 : ((((i - j ) - j ) - 1 ) >= 0)) (PreH22 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < 1)) (PreH23 : (j < i)) (PreH24 : (1 <= n)) (PreH25 : (n <= 5000)) (PreH26 : (10 <= m)) (PreH27 : (m <= 1000000000)) (PreH28 : (1 <= i)) (PreH29 : (i <= n)) (PreH30 : (1 <= j)) (PreH31 : (j <= i)) (PreH32 : (0 <= blocked)) (PreH33 : (blocked < m)) (PreH34 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH35 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH36 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH37 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH38 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH39 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH40 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH41 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH42 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH43 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (Int64Array.full Brow (n + 2 ) ((@replace_Znth Z) (j) ((((Znth j lA 0) * (((1 % ( m ) ) + (Znth (((i - j ) - j ) - 1 ) lQ 0) ) % ( m ) ) ) % ( m ) )) (lBrow)) )
  **  (Int64Array.full A (n + 2 ) lA )
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "D" ) )) # Int  |-> (((i - j ) - j ) - 1 ))
  **  ((( &( "Lmax" ) )) # Int  |-> ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))
  **  ((( &( "z0" ) )) # Int  |-> ((((i - j ) + j ) + 2 ) ÷ 2 ))
  **  ((( &( "w" ) )) # Int64  |-> (((1 % ( m ) ) + (Znth (((i - j ) - j ) - 1 ) lQ 0) ) % ( m ) ))
  **  ((( &( "d" ) )) # Int  |-> (i - j ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ (((blocked + (Znth j ((@replace_Znth Z) (j) ((((Znth j lA 0) * (((1 % ( m ) ) + (Znth (((i - j ) - j ) - 1 ) lQ 0) ) % ( m ) ) ) % ( m ) )) (lBrow)) 0) ) <> (INT64_MIN)) \/ (m <> (-1))) ”
  &&  “ (m <> 0) ”
.

Definition solver_safety_wit_82 :=
(
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (0 <= (((i - j ) - j ) - 1 ))) (PreH2 : ((((i - j ) - j ) - 1 ) < ((2 * n ) + 4 ))) (PreH3 : (blocked <= INT64_MAX)) (PreH4 : (m <= INT64_MAX)) (PreH5 : ((1 % ( m ) ) <= INT64_MAX)) (PreH6 : (blocked >= INT64_MIN)) (PreH7 : (m >= INT64_MIN)) (PreH8 : ((1 % ( m ) ) >= INT64_MIN)) (PreH9 : (j <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : ((i - j ) <= INT_MAX)) (PreH13 : (((((i - j ) + j ) + 2 ) ÷ 2 ) <= INT_MAX)) (PreH14 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : ((i - j ) >= INT_MIN)) (PreH19 : (((((i - j ) + j ) + 2 ) ÷ 2 ) >= INT_MIN)) (PreH20 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= INT_MIN)) (PreH21 : ((((i - j ) - j ) - 1 ) >= 0)) (PreH22 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < 1)) (PreH23 : (j < i)) (PreH24 : (1 <= n)) (PreH25 : (n <= 5000)) (PreH26 : (10 <= m)) (PreH27 : (m <= 1000000000)) (PreH28 : (1 <= i)) (PreH29 : (i <= n)) (PreH30 : (1 <= j)) (PreH31 : (j <= i)) (PreH32 : (0 <= blocked)) (PreH33 : (blocked < m)) (PreH34 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH35 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH36 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH37 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH38 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH39 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH40 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH41 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH42 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH43 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (Int64Array.full Brow (n + 2 ) ((@replace_Znth Z) (j) ((((Znth j lA 0) * (((1 % ( m ) ) + (Znth (((i - j ) - j ) - 1 ) lQ 0) ) % ( m ) ) ) % ( m ) )) (lBrow)) )
  **  (Int64Array.full A (n + 2 ) lA )
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "D" ) )) # Int  |-> (((i - j ) - j ) - 1 ))
  **  ((( &( "Lmax" ) )) # Int  |-> ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))
  **  ((( &( "z0" ) )) # Int  |-> ((((i - j ) + j ) + 2 ) ÷ 2 ))
  **  ((( &( "w" ) )) # Int64  |-> (((1 % ( m ) ) + (Znth (((i - j ) - j ) - 1 ) lQ 0) ) % ( m ) ))
  **  ((( &( "d" ) )) # Int  |-> (i - j ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ ((blocked + (Znth j ((@replace_Znth Z) (j) ((((Znth j lA 0) * (((1 % ( m ) ) + (Znth (((i - j ) - j ) - 1 ) lQ 0) ) % ( m ) ) ) % ( m ) )) (lBrow)) 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (blocked + (Znth j ((@replace_Znth Z) (j) ((((Znth j lA 0) * (((1 % ( m ) ) + (Znth (((i - j ) - j ) - 1 ) lQ 0) ) % ( m ) ) ) % ( m ) )) (lBrow)) 0) )) ”
) \/
(
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (0 <= (((i - j ) - j ) - 1 ))) (PreH2 : ((((i - j ) - j ) - 1 ) < ((2 * n ) + 4 ))) (PreH3 : (blocked <= INT64_MAX)) (PreH4 : (m <= INT64_MAX)) (PreH5 : ((1 % ( m ) ) <= INT64_MAX)) (PreH6 : (blocked >= INT64_MIN)) (PreH7 : (m >= INT64_MIN)) (PreH8 : ((1 % ( m ) ) >= INT64_MIN)) (PreH9 : (j <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : ((i - j ) <= INT_MAX)) (PreH13 : (((((i - j ) + j ) + 2 ) ÷ 2 ) <= INT_MAX)) (PreH14 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : ((i - j ) >= INT_MIN)) (PreH19 : (((((i - j ) + j ) + 2 ) ÷ 2 ) >= INT_MIN)) (PreH20 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= INT_MIN)) (PreH21 : ((((i - j ) - j ) - 1 ) >= 0)) (PreH22 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < 1)) (PreH23 : (j < i)) (PreH24 : (1 <= n)) (PreH25 : (n <= 5000)) (PreH26 : (10 <= m)) (PreH27 : (m <= 1000000000)) (PreH28 : (1 <= i)) (PreH29 : (i <= n)) (PreH30 : (1 <= j)) (PreH31 : (j <= i)) (PreH32 : (0 <= blocked)) (PreH33 : (blocked < m)) (PreH34 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH35 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH36 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH37 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH38 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH39 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH40 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH41 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH42 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH43 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (Int64Array.full Brow (n + 2 ) ((@replace_Znth Z) (j) ((((Znth j lA 0) * (((1 % ( m ) ) + (Znth (((i - j ) - j ) - 1 ) lQ 0) ) % ( m ) ) ) % ( m ) )) (lBrow)) )
  **  (Int64Array.full A (n + 2 ) lA )
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "D" ) )) # Int  |-> (((i - j ) - j ) - 1 ))
  **  ((( &( "Lmax" ) )) # Int  |-> ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))
  **  ((( &( "z0" ) )) # Int  |-> ((((i - j ) + j ) + 2 ) ÷ 2 ))
  **  ((( &( "w" ) )) # Int64  |-> (((1 % ( m ) ) + (Znth (((i - j ) - j ) - 1 ) lQ 0) ) % ( m ) ))
  **  ((( &( "d" ) )) # Int  |-> (i - j ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ ((blocked + (Znth j ((@replace_Znth Z) (j) ((((Znth j lA 0) * (((1 % ( m ) ) + (Znth (((i - j ) - j ) - 1 ) lQ 0) ) % ( m ) ) ) % ( m ) )) (lBrow)) 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (blocked + (Znth j ((@replace_Znth Z) (j) ((((Znth j lA 0) * (((1 % ( m ) ) + (Znth (((i - j ) - j ) - 1 ) lQ 0) ) % ( m ) ) ) % ( m ) )) (lBrow)) 0) )) ”
).

Definition solver_safety_wit_82_split_goal_1 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (0 <= (((i - j ) - j ) - 1 ))) (PreH2 : ((((i - j ) - j ) - 1 ) < ((2 * n ) + 4 ))) (PreH3 : (blocked <= INT64_MAX)) (PreH4 : (m <= INT64_MAX)) (PreH5 : ((1 % ( m ) ) <= INT64_MAX)) (PreH6 : (blocked >= INT64_MIN)) (PreH7 : (m >= INT64_MIN)) (PreH8 : ((1 % ( m ) ) >= INT64_MIN)) (PreH9 : (j <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : ((i - j ) <= INT_MAX)) (PreH13 : (((((i - j ) + j ) + 2 ) ÷ 2 ) <= INT_MAX)) (PreH14 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : ((i - j ) >= INT_MIN)) (PreH19 : (((((i - j ) + j ) + 2 ) ÷ 2 ) >= INT_MIN)) (PreH20 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= INT_MIN)) (PreH21 : ((((i - j ) - j ) - 1 ) >= 0)) (PreH22 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < 1)) (PreH23 : (j < i)) (PreH24 : (1 <= n)) (PreH25 : (n <= 5000)) (PreH26 : (10 <= m)) (PreH27 : (m <= 1000000000)) (PreH28 : (1 <= i)) (PreH29 : (i <= n)) (PreH30 : (1 <= j)) (PreH31 : (j <= i)) (PreH32 : (0 <= blocked)) (PreH33 : (blocked < m)) (PreH34 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH35 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH36 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH37 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH38 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH39 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH40 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH41 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH42 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH43 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (Int64Array.full Brow (n + 2 ) ((@replace_Znth Z) (j) ((((Znth j lA 0) * (((1 % ( m ) ) + (Znth (((i - j ) - j ) - 1 ) lQ 0) ) % ( m ) ) ) % ( m ) )) (lBrow)) )
  **  (Int64Array.full A (n + 2 ) lA )
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "D" ) )) # Int  |-> (((i - j ) - j ) - 1 ))
  **  ((( &( "Lmax" ) )) # Int  |-> ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))
  **  ((( &( "z0" ) )) # Int  |-> ((((i - j ) + j ) + 2 ) ÷ 2 ))
  **  ((( &( "w" ) )) # Int64  |-> (((1 % ( m ) ) + (Znth (((i - j ) - j ) - 1 ) lQ 0) ) % ( m ) ))
  **  ((( &( "d" ) )) # Int  |-> (i - j ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ ((blocked + (Znth j ((@replace_Znth Z) (j) ((((Znth j lA 0) * (((1 % ( m ) ) + (Znth (((i - j ) - j ) - 1 ) lQ 0) ) % ( m ) ) ) % ( m ) )) (lBrow)) 0) ) <= INT64_MAX) ”
.

Definition solver_safety_wit_82_split_goal_2 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (0 <= (((i - j ) - j ) - 1 ))) (PreH2 : ((((i - j ) - j ) - 1 ) < ((2 * n ) + 4 ))) (PreH3 : (blocked <= INT64_MAX)) (PreH4 : (m <= INT64_MAX)) (PreH5 : ((1 % ( m ) ) <= INT64_MAX)) (PreH6 : (blocked >= INT64_MIN)) (PreH7 : (m >= INT64_MIN)) (PreH8 : ((1 % ( m ) ) >= INT64_MIN)) (PreH9 : (j <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : ((i - j ) <= INT_MAX)) (PreH13 : (((((i - j ) + j ) + 2 ) ÷ 2 ) <= INT_MAX)) (PreH14 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : ((i - j ) >= INT_MIN)) (PreH19 : (((((i - j ) + j ) + 2 ) ÷ 2 ) >= INT_MIN)) (PreH20 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= INT_MIN)) (PreH21 : ((((i - j ) - j ) - 1 ) >= 0)) (PreH22 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < 1)) (PreH23 : (j < i)) (PreH24 : (1 <= n)) (PreH25 : (n <= 5000)) (PreH26 : (10 <= m)) (PreH27 : (m <= 1000000000)) (PreH28 : (1 <= i)) (PreH29 : (i <= n)) (PreH30 : (1 <= j)) (PreH31 : (j <= i)) (PreH32 : (0 <= blocked)) (PreH33 : (blocked < m)) (PreH34 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH35 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH36 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH37 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH38 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH39 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH40 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH41 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH42 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH43 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (Int64Array.full Brow (n + 2 ) ((@replace_Znth Z) (j) ((((Znth j lA 0) * (((1 % ( m ) ) + (Znth (((i - j ) - j ) - 1 ) lQ 0) ) % ( m ) ) ) % ( m ) )) (lBrow)) )
  **  (Int64Array.full A (n + 2 ) lA )
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "D" ) )) # Int  |-> (((i - j ) - j ) - 1 ))
  **  ((( &( "Lmax" ) )) # Int  |-> ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))
  **  ((( &( "z0" ) )) # Int  |-> ((((i - j ) + j ) + 2 ) ÷ 2 ))
  **  ((( &( "w" ) )) # Int64  |-> (((1 % ( m ) ) + (Znth (((i - j ) - j ) - 1 ) lQ 0) ) % ( m ) ))
  **  ((( &( "d" ) )) # Int  |-> (i - j ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ ((INT64_MIN) <= (blocked + (Znth j ((@replace_Znth Z) (j) ((((Znth j lA 0) * (((1 % ( m ) ) + (Znth (((i - j ) - j ) - 1 ) lQ 0) ) % ( m ) ) ) % ( m ) )) (lBrow)) 0) )) ”
.

Definition solver_safety_wit_83 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : ((((i - j ) - j ) - 1 ) < 0)) (PreH2 : (0 <= ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))) (PreH3 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < (n + 1 ))) (PreH4 : (blocked <= INT64_MAX)) (PreH5 : (m <= INT64_MAX)) (PreH6 : ((1 % ( m ) ) <= INT64_MAX)) (PreH7 : (blocked >= INT64_MIN)) (PreH8 : (m >= INT64_MIN)) (PreH9 : ((1 % ( m ) ) >= INT64_MIN)) (PreH10 : (j <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : ((i - j ) <= INT_MAX)) (PreH14 : (((((i - j ) + j ) + 2 ) ÷ 2 ) <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : ((i - j ) >= INT_MIN)) (PreH19 : (((((i - j ) + j ) + 2 ) ÷ 2 ) >= INT_MIN)) (PreH20 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= 1)) (PreH21 : (j < i)) (PreH22 : (1 <= n)) (PreH23 : (n <= 5000)) (PreH24 : (10 <= m)) (PreH25 : (m <= 1000000000)) (PreH26 : (1 <= i)) (PreH27 : (i <= n)) (PreH28 : (1 <= j)) (PreH29 : (j <= i)) (PreH30 : (0 <= blocked)) (PreH31 : (blocked < m)) (PreH32 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH33 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH34 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH35 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH36 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH37 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH38 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH39 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH40 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH41 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (Int64Array.full Brow (n + 2 ) ((@replace_Znth Z) (j) ((((Znth j lA 0) * (((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) ) % ( m ) )) (lBrow)) )
  **  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "D" ) )) # Int  |-> (((i - j ) - j ) - 1 ))
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  ((( &( "Lmax" ) )) # Int  |-> ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))
  **  ((( &( "z0" ) )) # Int  |-> ((((i - j ) + j ) + 2 ) ÷ 2 ))
  **  ((( &( "w" ) )) # Int64  |-> (((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ))
  **  ((( &( "d" ) )) # Int  |-> (i - j ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ (((blocked + (Znth j ((@replace_Znth Z) (j) ((((Znth j lA 0) * (((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) ) % ( m ) )) (lBrow)) 0) ) <> (INT64_MIN)) \/ (m <> (-1))) ”
  &&  “ (m <> 0) ”
.

Definition solver_safety_wit_84 :=
(
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : ((((i - j ) - j ) - 1 ) < 0)) (PreH2 : (0 <= ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))) (PreH3 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < (n + 1 ))) (PreH4 : (blocked <= INT64_MAX)) (PreH5 : (m <= INT64_MAX)) (PreH6 : ((1 % ( m ) ) <= INT64_MAX)) (PreH7 : (blocked >= INT64_MIN)) (PreH8 : (m >= INT64_MIN)) (PreH9 : ((1 % ( m ) ) >= INT64_MIN)) (PreH10 : (j <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : ((i - j ) <= INT_MAX)) (PreH14 : (((((i - j ) + j ) + 2 ) ÷ 2 ) <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : ((i - j ) >= INT_MIN)) (PreH19 : (((((i - j ) + j ) + 2 ) ÷ 2 ) >= INT_MIN)) (PreH20 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= 1)) (PreH21 : (j < i)) (PreH22 : (1 <= n)) (PreH23 : (n <= 5000)) (PreH24 : (10 <= m)) (PreH25 : (m <= 1000000000)) (PreH26 : (1 <= i)) (PreH27 : (i <= n)) (PreH28 : (1 <= j)) (PreH29 : (j <= i)) (PreH30 : (0 <= blocked)) (PreH31 : (blocked < m)) (PreH32 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH33 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH34 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH35 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH36 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH37 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH38 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH39 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH40 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH41 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (Int64Array.full Brow (n + 2 ) ((@replace_Znth Z) (j) ((((Znth j lA 0) * (((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) ) % ( m ) )) (lBrow)) )
  **  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "D" ) )) # Int  |-> (((i - j ) - j ) - 1 ))
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  ((( &( "Lmax" ) )) # Int  |-> ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))
  **  ((( &( "z0" ) )) # Int  |-> ((((i - j ) + j ) + 2 ) ÷ 2 ))
  **  ((( &( "w" ) )) # Int64  |-> (((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ))
  **  ((( &( "d" ) )) # Int  |-> (i - j ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ ((blocked + (Znth j ((@replace_Znth Z) (j) ((((Znth j lA 0) * (((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) ) % ( m ) )) (lBrow)) 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (blocked + (Znth j ((@replace_Znth Z) (j) ((((Znth j lA 0) * (((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) ) % ( m ) )) (lBrow)) 0) )) ”
) \/
(
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : ((((i - j ) - j ) - 1 ) < 0)) (PreH2 : (0 <= ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))) (PreH3 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < (n + 1 ))) (PreH4 : (blocked <= INT64_MAX)) (PreH5 : (m <= INT64_MAX)) (PreH6 : ((1 % ( m ) ) <= INT64_MAX)) (PreH7 : (blocked >= INT64_MIN)) (PreH8 : (m >= INT64_MIN)) (PreH9 : ((1 % ( m ) ) >= INT64_MIN)) (PreH10 : (j <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : ((i - j ) <= INT_MAX)) (PreH14 : (((((i - j ) + j ) + 2 ) ÷ 2 ) <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : ((i - j ) >= INT_MIN)) (PreH19 : (((((i - j ) + j ) + 2 ) ÷ 2 ) >= INT_MIN)) (PreH20 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= 1)) (PreH21 : (j < i)) (PreH22 : (1 <= n)) (PreH23 : (n <= 5000)) (PreH24 : (10 <= m)) (PreH25 : (m <= 1000000000)) (PreH26 : (1 <= i)) (PreH27 : (i <= n)) (PreH28 : (1 <= j)) (PreH29 : (j <= i)) (PreH30 : (0 <= blocked)) (PreH31 : (blocked < m)) (PreH32 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH33 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH34 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH35 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH36 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH37 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH38 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH39 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH40 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH41 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (Int64Array.full Brow (n + 2 ) ((@replace_Znth Z) (j) ((((Znth j lA 0) * (((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) ) % ( m ) )) (lBrow)) )
  **  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "D" ) )) # Int  |-> (((i - j ) - j ) - 1 ))
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  ((( &( "Lmax" ) )) # Int  |-> ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))
  **  ((( &( "z0" ) )) # Int  |-> ((((i - j ) + j ) + 2 ) ÷ 2 ))
  **  ((( &( "w" ) )) # Int64  |-> (((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ))
  **  ((( &( "d" ) )) # Int  |-> (i - j ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ ((blocked + (Znth j ((@replace_Znth Z) (j) ((((Znth j lA 0) * (((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) ) % ( m ) )) (lBrow)) 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (blocked + (Znth j ((@replace_Znth Z) (j) ((((Znth j lA 0) * (((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) ) % ( m ) )) (lBrow)) 0) )) ”
).

Definition solver_safety_wit_84_split_goal_1 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : ((((i - j ) - j ) - 1 ) < 0)) (PreH2 : (0 <= ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))) (PreH3 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < (n + 1 ))) (PreH4 : (blocked <= INT64_MAX)) (PreH5 : (m <= INT64_MAX)) (PreH6 : ((1 % ( m ) ) <= INT64_MAX)) (PreH7 : (blocked >= INT64_MIN)) (PreH8 : (m >= INT64_MIN)) (PreH9 : ((1 % ( m ) ) >= INT64_MIN)) (PreH10 : (j <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : ((i - j ) <= INT_MAX)) (PreH14 : (((((i - j ) + j ) + 2 ) ÷ 2 ) <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : ((i - j ) >= INT_MIN)) (PreH19 : (((((i - j ) + j ) + 2 ) ÷ 2 ) >= INT_MIN)) (PreH20 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= 1)) (PreH21 : (j < i)) (PreH22 : (1 <= n)) (PreH23 : (n <= 5000)) (PreH24 : (10 <= m)) (PreH25 : (m <= 1000000000)) (PreH26 : (1 <= i)) (PreH27 : (i <= n)) (PreH28 : (1 <= j)) (PreH29 : (j <= i)) (PreH30 : (0 <= blocked)) (PreH31 : (blocked < m)) (PreH32 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH33 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH34 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH35 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH36 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH37 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH38 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH39 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH40 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH41 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (Int64Array.full Brow (n + 2 ) ((@replace_Znth Z) (j) ((((Znth j lA 0) * (((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) ) % ( m ) )) (lBrow)) )
  **  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "D" ) )) # Int  |-> (((i - j ) - j ) - 1 ))
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  ((( &( "Lmax" ) )) # Int  |-> ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))
  **  ((( &( "z0" ) )) # Int  |-> ((((i - j ) + j ) + 2 ) ÷ 2 ))
  **  ((( &( "w" ) )) # Int64  |-> (((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ))
  **  ((( &( "d" ) )) # Int  |-> (i - j ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ ((blocked + (Znth j ((@replace_Znth Z) (j) ((((Znth j lA 0) * (((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) ) % ( m ) )) (lBrow)) 0) ) <= INT64_MAX) ”
.

Definition solver_safety_wit_84_split_goal_2 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : ((((i - j ) - j ) - 1 ) < 0)) (PreH2 : (0 <= ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))) (PreH3 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < (n + 1 ))) (PreH4 : (blocked <= INT64_MAX)) (PreH5 : (m <= INT64_MAX)) (PreH6 : ((1 % ( m ) ) <= INT64_MAX)) (PreH7 : (blocked >= INT64_MIN)) (PreH8 : (m >= INT64_MIN)) (PreH9 : ((1 % ( m ) ) >= INT64_MIN)) (PreH10 : (j <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : ((i - j ) <= INT_MAX)) (PreH14 : (((((i - j ) + j ) + 2 ) ÷ 2 ) <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : ((i - j ) >= INT_MIN)) (PreH19 : (((((i - j ) + j ) + 2 ) ÷ 2 ) >= INT_MIN)) (PreH20 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= 1)) (PreH21 : (j < i)) (PreH22 : (1 <= n)) (PreH23 : (n <= 5000)) (PreH24 : (10 <= m)) (PreH25 : (m <= 1000000000)) (PreH26 : (1 <= i)) (PreH27 : (i <= n)) (PreH28 : (1 <= j)) (PreH29 : (j <= i)) (PreH30 : (0 <= blocked)) (PreH31 : (blocked < m)) (PreH32 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH33 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH34 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH35 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH36 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH37 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH38 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH39 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH40 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH41 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (Int64Array.full Brow (n + 2 ) ((@replace_Znth Z) (j) ((((Znth j lA 0) * (((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) ) % ( m ) )) (lBrow)) )
  **  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "D" ) )) # Int  |-> (((i - j ) - j ) - 1 ))
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  ((( &( "Lmax" ) )) # Int  |-> ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))
  **  ((( &( "z0" ) )) # Int  |-> ((((i - j ) + j ) + 2 ) ÷ 2 ))
  **  ((( &( "w" ) )) # Int64  |-> (((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ))
  **  ((( &( "d" ) )) # Int  |-> (i - j ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ ((INT64_MIN) <= (blocked + (Znth j ((@replace_Znth Z) (j) ((((Znth j lA 0) * (((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) ) % ( m ) )) (lBrow)) 0) )) ”
.

Definition solver_safety_wit_85 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : ((((i - j ) - j ) - 1 ) < 0)) (PreH2 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < 1)) (PreH3 : (j < i)) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (10 <= m)) (PreH7 : (m <= 1000000000)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (1 <= j)) (PreH11 : (j <= i)) (PreH12 : (0 <= blocked)) (PreH13 : (blocked < m)) (PreH14 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH15 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH16 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH17 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH18 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH20 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH21 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH22 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH23 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (Int64Array.full Brow (n + 2 ) ((@replace_Znth Z) (j) ((((Znth j lA 0) * (1 % ( m ) ) ) % ( m ) )) (lBrow)) )
  **  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "D" ) )) # Int  |-> (((i - j ) - j ) - 1 ))
  **  ((( &( "Lmax" ) )) # Int  |-> ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))
  **  ((( &( "z0" ) )) # Int  |-> ((((i - j ) + j ) + 2 ) ÷ 2 ))
  **  ((( &( "w" ) )) # Int64  |-> (1 % ( m ) ))
  **  ((( &( "d" ) )) # Int  |-> (i - j ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ (((blocked + (Znth j ((@replace_Znth Z) (j) ((((Znth j lA 0) * (1 % ( m ) ) ) % ( m ) )) (lBrow)) 0) ) <> (INT64_MIN)) \/ (m <> (-1))) ”
  &&  “ (m <> 0) ”
.

Definition solver_safety_wit_86 :=
(
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : ((((i - j ) - j ) - 1 ) < 0)) (PreH2 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < 1)) (PreH3 : (j < i)) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (10 <= m)) (PreH7 : (m <= 1000000000)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (1 <= j)) (PreH11 : (j <= i)) (PreH12 : (0 <= blocked)) (PreH13 : (blocked < m)) (PreH14 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH15 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH16 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH17 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH18 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH20 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH21 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH22 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH23 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (Int64Array.full Brow (n + 2 ) ((@replace_Znth Z) (j) ((((Znth j lA 0) * (1 % ( m ) ) ) % ( m ) )) (lBrow)) )
  **  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "D" ) )) # Int  |-> (((i - j ) - j ) - 1 ))
  **  ((( &( "Lmax" ) )) # Int  |-> ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))
  **  ((( &( "z0" ) )) # Int  |-> ((((i - j ) + j ) + 2 ) ÷ 2 ))
  **  ((( &( "w" ) )) # Int64  |-> (1 % ( m ) ))
  **  ((( &( "d" ) )) # Int  |-> (i - j ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ ((blocked + (Znth j ((@replace_Znth Z) (j) ((((Znth j lA 0) * (1 % ( m ) ) ) % ( m ) )) (lBrow)) 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (blocked + (Znth j ((@replace_Znth Z) (j) ((((Znth j lA 0) * (1 % ( m ) ) ) % ( m ) )) (lBrow)) 0) )) ”
) \/
(
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : ((((i - j ) - j ) - 1 ) < 0)) (PreH2 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < 1)) (PreH3 : (j < i)) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (10 <= m)) (PreH7 : (m <= 1000000000)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (1 <= j)) (PreH11 : (j <= i)) (PreH12 : (0 <= blocked)) (PreH13 : (blocked < m)) (PreH14 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH15 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH16 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH17 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH18 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH20 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH21 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH22 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH23 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (Int64Array.full Brow (n + 2 ) ((@replace_Znth Z) (j) ((((Znth j lA 0) * (1 % ( m ) ) ) % ( m ) )) (lBrow)) )
  **  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "D" ) )) # Int  |-> (((i - j ) - j ) - 1 ))
  **  ((( &( "Lmax" ) )) # Int  |-> ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))
  **  ((( &( "z0" ) )) # Int  |-> ((((i - j ) + j ) + 2 ) ÷ 2 ))
  **  ((( &( "w" ) )) # Int64  |-> (1 % ( m ) ))
  **  ((( &( "d" ) )) # Int  |-> (i - j ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ ((blocked + (Znth j ((@replace_Znth Z) (j) ((((Znth j lA 0) * (1 % ( m ) ) ) % ( m ) )) (lBrow)) 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (blocked + (Znth j ((@replace_Znth Z) (j) ((((Znth j lA 0) * (1 % ( m ) ) ) % ( m ) )) (lBrow)) 0) )) ”
).

Definition solver_safety_wit_86_split_goal_1 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : ((((i - j ) - j ) - 1 ) < 0)) (PreH2 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < 1)) (PreH3 : (j < i)) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (10 <= m)) (PreH7 : (m <= 1000000000)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (1 <= j)) (PreH11 : (j <= i)) (PreH12 : (0 <= blocked)) (PreH13 : (blocked < m)) (PreH14 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH15 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH16 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH17 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH18 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH20 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH21 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH22 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH23 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (Int64Array.full Brow (n + 2 ) ((@replace_Znth Z) (j) ((((Znth j lA 0) * (1 % ( m ) ) ) % ( m ) )) (lBrow)) )
  **  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "D" ) )) # Int  |-> (((i - j ) - j ) - 1 ))
  **  ((( &( "Lmax" ) )) # Int  |-> ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))
  **  ((( &( "z0" ) )) # Int  |-> ((((i - j ) + j ) + 2 ) ÷ 2 ))
  **  ((( &( "w" ) )) # Int64  |-> (1 % ( m ) ))
  **  ((( &( "d" ) )) # Int  |-> (i - j ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ ((blocked + (Znth j ((@replace_Znth Z) (j) ((((Znth j lA 0) * (1 % ( m ) ) ) % ( m ) )) (lBrow)) 0) ) <= INT64_MAX) ”
.

Definition solver_safety_wit_86_split_goal_2 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : ((((i - j ) - j ) - 1 ) < 0)) (PreH2 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < 1)) (PreH3 : (j < i)) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (10 <= m)) (PreH7 : (m <= 1000000000)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (1 <= j)) (PreH11 : (j <= i)) (PreH12 : (0 <= blocked)) (PreH13 : (blocked < m)) (PreH14 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH15 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH16 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH17 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH18 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH20 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH21 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH22 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH23 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (Int64Array.full Brow (n + 2 ) ((@replace_Znth Z) (j) ((((Znth j lA 0) * (1 % ( m ) ) ) % ( m ) )) (lBrow)) )
  **  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "D" ) )) # Int  |-> (((i - j ) - j ) - 1 ))
  **  ((( &( "Lmax" ) )) # Int  |-> ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))
  **  ((( &( "z0" ) )) # Int  |-> ((((i - j ) + j ) + 2 ) ÷ 2 ))
  **  ((( &( "w" ) )) # Int64  |-> (1 % ( m ) ))
  **  ((( &( "d" ) )) # Int  |-> (i - j ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ ((INT64_MIN) <= (blocked + (Znth j ((@replace_Znth Z) (j) ((((Znth j lA 0) * (1 % ( m ) ) ) % ( m ) )) (lBrow)) 0) )) ”
.

Definition solver_safety_wit_87 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (0 <= (((i - j ) - j ) - 1 ))) (PreH2 : ((((i - j ) - j ) - 1 ) < ((2 * n ) + 4 ))) (PreH3 : ((((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) <= INT64_MAX)) (PreH4 : ((((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) >= INT64_MIN)) (PreH5 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) <= INT_MAX)) (PreH6 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= INT_MIN)) (PreH7 : ((((i - j ) - j ) - 1 ) >= 0)) (PreH8 : (0 <= ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))) (PreH9 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < (n + 1 ))) (PreH10 : (blocked <= INT64_MAX)) (PreH11 : (m <= INT64_MAX)) (PreH12 : ((1 % ( m ) ) <= INT64_MAX)) (PreH13 : (blocked >= INT64_MIN)) (PreH14 : (m >= INT64_MIN)) (PreH15 : ((1 % ( m ) ) >= INT64_MIN)) (PreH16 : (j <= INT_MAX)) (PreH17 : (i <= INT_MAX)) (PreH18 : (n <= INT_MAX)) (PreH19 : ((i - j ) <= INT_MAX)) (PreH20 : (((((i - j ) + j ) + 2 ) ÷ 2 ) <= INT_MAX)) (PreH21 : (j >= INT_MIN)) (PreH22 : (i >= INT_MIN)) (PreH23 : (n >= INT_MIN)) (PreH24 : ((i - j ) >= INT_MIN)) (PreH25 : (((((i - j ) + j ) + 2 ) ÷ 2 ) >= INT_MIN)) (PreH26 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= 1)) (PreH27 : (j < i)) (PreH28 : (1 <= n)) (PreH29 : (n <= 5000)) (PreH30 : (10 <= m)) (PreH31 : (m <= 1000000000)) (PreH32 : (1 <= i)) (PreH33 : (i <= n)) (PreH34 : (1 <= j)) (PreH35 : (j <= i)) (PreH36 : (0 <= blocked)) (PreH37 : (blocked < m)) (PreH38 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH39 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH40 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH41 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH42 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH43 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH44 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH45 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH46 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH47 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (Int64Array.full Brow (n + 2 ) ((@replace_Znth Z) (j) ((((Znth j lA 0) * (((((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) + (Znth (((i - j ) - j ) - 1 ) lQ 0) ) % ( m ) ) ) % ( m ) )) (lBrow)) )
  **  (Int64Array.full A (n + 2 ) lA )
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "blocked" ) )) # Int64  |-> ((blocked + (Znth j ((@replace_Znth Z) (j) ((((Znth j lA 0) * (((((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) + (Znth (((i - j ) - j ) - 1 ) lQ 0) ) % ( m ) ) ) % ( m ) )) (lBrow)) 0) ) % ( m ) ))
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition solver_safety_wit_88 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (0 <= (((i - j ) - j ) - 1 ))) (PreH2 : ((((i - j ) - j ) - 1 ) < ((2 * n ) + 4 ))) (PreH3 : ((((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) <= INT64_MAX)) (PreH4 : ((((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) >= INT64_MIN)) (PreH5 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) <= INT_MAX)) (PreH6 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= INT_MIN)) (PreH7 : ((((i - j ) - j ) - 1 ) >= 0)) (PreH8 : (0 <= ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))) (PreH9 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < (n + 1 ))) (PreH10 : (blocked <= INT64_MAX)) (PreH11 : (m <= INT64_MAX)) (PreH12 : ((1 % ( m ) ) <= INT64_MAX)) (PreH13 : (blocked >= INT64_MIN)) (PreH14 : (m >= INT64_MIN)) (PreH15 : ((1 % ( m ) ) >= INT64_MIN)) (PreH16 : (j <= INT_MAX)) (PreH17 : (i <= INT_MAX)) (PreH18 : (n <= INT_MAX)) (PreH19 : ((i - j ) <= INT_MAX)) (PreH20 : (((((i - j ) + j ) + 2 ) ÷ 2 ) <= INT_MAX)) (PreH21 : (j >= INT_MIN)) (PreH22 : (i >= INT_MIN)) (PreH23 : (n >= INT_MIN)) (PreH24 : ((i - j ) >= INT_MIN)) (PreH25 : (((((i - j ) + j ) + 2 ) ÷ 2 ) >= INT_MIN)) (PreH26 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= 1)) (PreH27 : (j < i)) (PreH28 : (1 <= n)) (PreH29 : (n <= 5000)) (PreH30 : (10 <= m)) (PreH31 : (m <= 1000000000)) (PreH32 : (1 <= i)) (PreH33 : (i <= n)) (PreH34 : (1 <= j)) (PreH35 : (j <= i)) (PreH36 : (0 <= blocked)) (PreH37 : (blocked < m)) (PreH38 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH39 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH40 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH41 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH42 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH43 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH44 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH45 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH46 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH47 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (Int64Array.full Brow (n + 2 ) ((@replace_Znth Z) (j) ((((Znth j lA 0) * (((((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) + (Znth (((i - j ) - j ) - 1 ) lQ 0) ) % ( m ) ) ) % ( m ) )) (lBrow)) )
  **  (Int64Array.full A (n + 2 ) lA )
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "blocked" ) )) # Int64  |-> ((blocked + (Znth j ((@replace_Znth Z) (j) ((((Znth j lA 0) * (((((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) + (Znth (((i - j ) - j ) - 1 ) lQ 0) ) % ( m ) ) ) % ( m ) )) (lBrow)) 0) ) % ( m ) ))
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_89 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (0 <= (((i - j ) - j ) - 1 ))) (PreH2 : ((((i - j ) - j ) - 1 ) < ((2 * n ) + 4 ))) (PreH3 : (blocked <= INT64_MAX)) (PreH4 : (m <= INT64_MAX)) (PreH5 : ((1 % ( m ) ) <= INT64_MAX)) (PreH6 : (blocked >= INT64_MIN)) (PreH7 : (m >= INT64_MIN)) (PreH8 : ((1 % ( m ) ) >= INT64_MIN)) (PreH9 : (j <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : ((i - j ) <= INT_MAX)) (PreH13 : (((((i - j ) + j ) + 2 ) ÷ 2 ) <= INT_MAX)) (PreH14 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : ((i - j ) >= INT_MIN)) (PreH19 : (((((i - j ) + j ) + 2 ) ÷ 2 ) >= INT_MIN)) (PreH20 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= INT_MIN)) (PreH21 : ((((i - j ) - j ) - 1 ) >= 0)) (PreH22 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < 1)) (PreH23 : (j < i)) (PreH24 : (1 <= n)) (PreH25 : (n <= 5000)) (PreH26 : (10 <= m)) (PreH27 : (m <= 1000000000)) (PreH28 : (1 <= i)) (PreH29 : (i <= n)) (PreH30 : (1 <= j)) (PreH31 : (j <= i)) (PreH32 : (0 <= blocked)) (PreH33 : (blocked < m)) (PreH34 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH35 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH36 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH37 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH38 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH39 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH40 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH41 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH42 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH43 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (Int64Array.full Brow (n + 2 ) ((@replace_Znth Z) (j) ((((Znth j lA 0) * (((1 % ( m ) ) + (Znth (((i - j ) - j ) - 1 ) lQ 0) ) % ( m ) ) ) % ( m ) )) (lBrow)) )
  **  (Int64Array.full A (n + 2 ) lA )
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "blocked" ) )) # Int64  |-> ((blocked + (Znth j ((@replace_Znth Z) (j) ((((Znth j lA 0) * (((1 % ( m ) ) + (Znth (((i - j ) - j ) - 1 ) lQ 0) ) % ( m ) ) ) % ( m ) )) (lBrow)) 0) ) % ( m ) ))
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition solver_safety_wit_90 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (0 <= (((i - j ) - j ) - 1 ))) (PreH2 : ((((i - j ) - j ) - 1 ) < ((2 * n ) + 4 ))) (PreH3 : (blocked <= INT64_MAX)) (PreH4 : (m <= INT64_MAX)) (PreH5 : ((1 % ( m ) ) <= INT64_MAX)) (PreH6 : (blocked >= INT64_MIN)) (PreH7 : (m >= INT64_MIN)) (PreH8 : ((1 % ( m ) ) >= INT64_MIN)) (PreH9 : (j <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : ((i - j ) <= INT_MAX)) (PreH13 : (((((i - j ) + j ) + 2 ) ÷ 2 ) <= INT_MAX)) (PreH14 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : ((i - j ) >= INT_MIN)) (PreH19 : (((((i - j ) + j ) + 2 ) ÷ 2 ) >= INT_MIN)) (PreH20 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= INT_MIN)) (PreH21 : ((((i - j ) - j ) - 1 ) >= 0)) (PreH22 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < 1)) (PreH23 : (j < i)) (PreH24 : (1 <= n)) (PreH25 : (n <= 5000)) (PreH26 : (10 <= m)) (PreH27 : (m <= 1000000000)) (PreH28 : (1 <= i)) (PreH29 : (i <= n)) (PreH30 : (1 <= j)) (PreH31 : (j <= i)) (PreH32 : (0 <= blocked)) (PreH33 : (blocked < m)) (PreH34 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH35 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH36 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH37 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH38 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH39 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH40 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH41 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH42 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH43 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (Int64Array.full Brow (n + 2 ) ((@replace_Znth Z) (j) ((((Znth j lA 0) * (((1 % ( m ) ) + (Znth (((i - j ) - j ) - 1 ) lQ 0) ) % ( m ) ) ) % ( m ) )) (lBrow)) )
  **  (Int64Array.full A (n + 2 ) lA )
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "blocked" ) )) # Int64  |-> ((blocked + (Znth j ((@replace_Znth Z) (j) ((((Znth j lA 0) * (((1 % ( m ) ) + (Znth (((i - j ) - j ) - 1 ) lQ 0) ) % ( m ) ) ) % ( m ) )) (lBrow)) 0) ) % ( m ) ))
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_91 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : ((((i - j ) - j ) - 1 ) < 0)) (PreH2 : (0 <= ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))) (PreH3 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < (n + 1 ))) (PreH4 : (blocked <= INT64_MAX)) (PreH5 : (m <= INT64_MAX)) (PreH6 : ((1 % ( m ) ) <= INT64_MAX)) (PreH7 : (blocked >= INT64_MIN)) (PreH8 : (m >= INT64_MIN)) (PreH9 : ((1 % ( m ) ) >= INT64_MIN)) (PreH10 : (j <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : ((i - j ) <= INT_MAX)) (PreH14 : (((((i - j ) + j ) + 2 ) ÷ 2 ) <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : ((i - j ) >= INT_MIN)) (PreH19 : (((((i - j ) + j ) + 2 ) ÷ 2 ) >= INT_MIN)) (PreH20 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= 1)) (PreH21 : (j < i)) (PreH22 : (1 <= n)) (PreH23 : (n <= 5000)) (PreH24 : (10 <= m)) (PreH25 : (m <= 1000000000)) (PreH26 : (1 <= i)) (PreH27 : (i <= n)) (PreH28 : (1 <= j)) (PreH29 : (j <= i)) (PreH30 : (0 <= blocked)) (PreH31 : (blocked < m)) (PreH32 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH33 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH34 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH35 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH36 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH37 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH38 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH39 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH40 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH41 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (Int64Array.full Brow (n + 2 ) ((@replace_Znth Z) (j) ((((Znth j lA 0) * (((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) ) % ( m ) )) (lBrow)) )
  **  (Int64Array.full A (n + 2 ) lA )
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "blocked" ) )) # Int64  |-> ((blocked + (Znth j ((@replace_Znth Z) (j) ((((Znth j lA 0) * (((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) ) % ( m ) )) (lBrow)) 0) ) % ( m ) ))
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition solver_safety_wit_92 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : ((((i - j ) - j ) - 1 ) < 0)) (PreH2 : (0 <= ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))) (PreH3 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < (n + 1 ))) (PreH4 : (blocked <= INT64_MAX)) (PreH5 : (m <= INT64_MAX)) (PreH6 : ((1 % ( m ) ) <= INT64_MAX)) (PreH7 : (blocked >= INT64_MIN)) (PreH8 : (m >= INT64_MIN)) (PreH9 : ((1 % ( m ) ) >= INT64_MIN)) (PreH10 : (j <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : ((i - j ) <= INT_MAX)) (PreH14 : (((((i - j ) + j ) + 2 ) ÷ 2 ) <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : ((i - j ) >= INT_MIN)) (PreH19 : (((((i - j ) + j ) + 2 ) ÷ 2 ) >= INT_MIN)) (PreH20 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= 1)) (PreH21 : (j < i)) (PreH22 : (1 <= n)) (PreH23 : (n <= 5000)) (PreH24 : (10 <= m)) (PreH25 : (m <= 1000000000)) (PreH26 : (1 <= i)) (PreH27 : (i <= n)) (PreH28 : (1 <= j)) (PreH29 : (j <= i)) (PreH30 : (0 <= blocked)) (PreH31 : (blocked < m)) (PreH32 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH33 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH34 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH35 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH36 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH37 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH38 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH39 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH40 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH41 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (Int64Array.full Brow (n + 2 ) ((@replace_Znth Z) (j) ((((Znth j lA 0) * (((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) ) % ( m ) )) (lBrow)) )
  **  (Int64Array.full A (n + 2 ) lA )
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "blocked" ) )) # Int64  |-> ((blocked + (Znth j ((@replace_Znth Z) (j) ((((Znth j lA 0) * (((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) ) % ( m ) )) (lBrow)) 0) ) % ( m ) ))
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_93 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : ((((i - j ) - j ) - 1 ) < 0)) (PreH2 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < 1)) (PreH3 : (j < i)) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (10 <= m)) (PreH7 : (m <= 1000000000)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (1 <= j)) (PreH11 : (j <= i)) (PreH12 : (0 <= blocked)) (PreH13 : (blocked < m)) (PreH14 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH15 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH16 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH17 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH18 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH20 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH21 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH22 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH23 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (Int64Array.full Brow (n + 2 ) ((@replace_Znth Z) (j) ((((Znth j lA 0) * (1 % ( m ) ) ) % ( m ) )) (lBrow)) )
  **  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "blocked" ) )) # Int64  |-> ((blocked + (Znth j ((@replace_Znth Z) (j) ((((Znth j lA 0) * (1 % ( m ) ) ) % ( m ) )) (lBrow)) 0) ) % ( m ) ))
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition solver_safety_wit_94 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : ((((i - j ) - j ) - 1 ) < 0)) (PreH2 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < 1)) (PreH3 : (j < i)) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (10 <= m)) (PreH7 : (m <= 1000000000)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (1 <= j)) (PreH11 : (j <= i)) (PreH12 : (0 <= blocked)) (PreH13 : (blocked < m)) (PreH14 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH15 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH16 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH17 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH18 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH20 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH21 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH22 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH23 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (Int64Array.full Brow (n + 2 ) ((@replace_Znth Z) (j) ((((Znth j lA 0) * (1 % ( m ) ) ) % ( m ) )) (lBrow)) )
  **  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "blocked" ) )) # Int64  |-> ((blocked + (Znth j ((@replace_Znth Z) (j) ((((Znth j lA 0) * (1 % ( m ) ) ) % ( m ) )) (lBrow)) 0) ) % ( m ) ))
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_95 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (j >= i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (1 <= j)) (PreH9 : (j <= i)) (PreH10 : (0 <= blocked)) (PreH11 : (blocked < m)) (PreH12 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH13 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH14 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH15 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH16 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH18 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH19 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH20 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH21 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ ((((((Znth (i - 1 ) lpow2 0) - blocked ) % ( m ) ) + m ) <> (INT64_MIN)) \/ (m <> (-1))) ”
  &&  “ (m <> 0) ”
.

Definition solver_safety_wit_96 :=
(
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (j >= i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (1 <= j)) (PreH9 : (j <= i)) (PreH10 : (0 <= blocked)) (PreH11 : (blocked < m)) (PreH12 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH13 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH14 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH15 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH16 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH18 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH19 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH20 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH21 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ (((((Znth (i - 1 ) lpow2 0) - blocked ) % ( m ) ) + m ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((((Znth (i - 1 ) lpow2 0) - blocked ) % ( m ) ) + m )) ”
) \/
(
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (j >= i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (1 <= j)) (PreH9 : (j <= i)) (PreH10 : (0 <= blocked)) (PreH11 : (blocked < m)) (PreH12 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH13 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH14 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH15 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH16 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH18 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH19 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH20 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH21 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ (((((Znth (i - 1 ) lpow2 0) - blocked ) % ( m ) ) + m ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((((Znth (i - 1 ) lpow2 0) - blocked ) % ( m ) ) + m )) ”
).

Definition solver_safety_wit_96_split_goal_1 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (j >= i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (1 <= j)) (PreH9 : (j <= i)) (PreH10 : (0 <= blocked)) (PreH11 : (blocked < m)) (PreH12 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH13 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH14 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH15 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH16 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH18 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH19 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH20 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH21 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ (((((Znth (i - 1 ) lpow2 0) - blocked ) % ( m ) ) + m ) <= INT64_MAX) ”
.

Definition solver_safety_wit_96_split_goal_2 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (j >= i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (1 <= j)) (PreH9 : (j <= i)) (PreH10 : (0 <= blocked)) (PreH11 : (blocked < m)) (PreH12 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH13 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH14 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH15 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH16 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH18 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH19 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH20 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH21 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ ((INT64_MIN) <= ((((Znth (i - 1 ) lpow2 0) - blocked ) % ( m ) ) + m )) ”
.

Definition solver_safety_wit_97 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (j >= i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (1 <= j)) (PreH9 : (j <= i)) (PreH10 : (0 <= blocked)) (PreH11 : (blocked < m)) (PreH12 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH13 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH14 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH15 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH16 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH18 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH19 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH20 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH21 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ ((((Znth (i - 1 ) lpow2 0) - blocked ) <> (INT64_MIN)) \/ (m <> (-1))) ”
  &&  “ (m <> 0) ”
.

Definition solver_safety_wit_98 :=
(
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (j >= i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (1 <= j)) (PreH9 : (j <= i)) (PreH10 : (0 <= blocked)) (PreH11 : (blocked < m)) (PreH12 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH13 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH14 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH15 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH16 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH18 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH19 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH20 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH21 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ (((Znth (i - 1 ) lpow2 0) - blocked ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth (i - 1 ) lpow2 0) - blocked )) ”
) \/
(
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (j >= i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (1 <= j)) (PreH9 : (j <= i)) (PreH10 : (0 <= blocked)) (PreH11 : (blocked < m)) (PreH12 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH13 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH14 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH15 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH16 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH18 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH19 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH20 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH21 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ (((Znth (i - 1 ) lpow2 0) - blocked ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth (i - 1 ) lpow2 0) - blocked )) ”
).

Definition solver_safety_wit_98_split_goal_1 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (j >= i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (1 <= j)) (PreH9 : (j <= i)) (PreH10 : (0 <= blocked)) (PreH11 : (blocked < m)) (PreH12 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH13 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH14 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH15 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH16 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH18 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH19 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH20 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH21 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ (((Znth (i - 1 ) lpow2 0) - blocked ) <= INT64_MAX) ”
.

Definition solver_safety_wit_98_split_goal_2 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (j >= i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (1 <= j)) (PreH9 : (j <= i)) (PreH10 : (0 <= blocked)) (PreH11 : (blocked < m)) (PreH12 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH13 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH14 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH15 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH16 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH18 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH19 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH20 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH21 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ ((INT64_MIN) <= ((Znth (i - 1 ) lpow2 0) - blocked )) ”
.

Definition solver_safety_wit_99 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (j >= i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (1 <= j)) (PreH9 : (j <= i)) (PreH10 : (0 <= blocked)) (PreH11 : (blocked < m)) (PreH12 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH13 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH14 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH15 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH16 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH18 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH19 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH20 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH21 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ ((i - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i - 1 )) ”
.

Definition solver_safety_wit_100 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (j >= i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (1 <= j)) (PreH9 : (j <= i)) (PreH10 : (0 <= blocked)) (PreH11 : (blocked < m)) (PreH12 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH13 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH14 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH15 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH16 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH18 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH19 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH20 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH21 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_101 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 5000)) (PreH3 : (10 <= m)) (PreH4 : (m <= 1000000000)) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (0 <= blocked)) (PreH8 : (blocked < m)) (PreH9 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH10 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH11 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH12 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH13 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH15 : (lA = (DPA (m) (n) (i)))) (PreH16 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH17 : (blocked = (RowBlocked (m) (n) (i) ((i - 1 ))))) (PreH18 : forall (jj : Z), (((1 <= jj) /\ (jj < i)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  ((( &( "run" ) )) # Int64  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_102 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 5000)) (PreH3 : (10 <= m)) (PreH4 : (m <= 1000000000)) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (0 <= blocked)) (PreH8 : (blocked < m)) (PreH9 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH10 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH11 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH12 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH13 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH15 : (lA = (DPA (m) (n) (i)))) (PreH16 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH17 : (blocked = (RowBlocked (m) (n) (i) ((i - 1 ))))) (PreH18 : forall (jj : Z), (((1 <= jj) /\ (jj < i)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  ((( &( "q" ) )) # Int  |->_)
  **  ((( &( "run" ) )) # Int64  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_103 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (q: Z) (blocked: Z) (run: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (q <= i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= q)) (PreH9 : (q <= (i + 1 ))) (PreH10 : (0 <= blocked)) (PreH11 : (blocked < m)) (PreH12 : (0 <= run)) (PreH13 : (run < m)) (PreH14 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH15 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH16 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH17 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH18 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH20 : (lA = (DPA (m) (n) (i)))) (PreH21 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH22 : (blocked = (RowBlocked (m) (n) (i) ((i - 1 ))))) (PreH23 : (run = (RowRun (m) (n) (i) (q)))) (PreH24 : forall (jj : Z), (((1 <= jj) /\ (jj < i)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))) (PreH25 : forall (qq : Z), (((0 <= qq) /\ (qq < q)) -> (((@Znth Z) (qq) (lP) (0)) = (RowP (m) (n) (i) (qq))))),
  ((( &( "c" ) )) # Int64  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "run" ) )) # Int64  |-> run)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_104 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (q: Z) (blocked: Z) (run: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (q = 0)) (PreH2 : (q <= i)) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (10 <= m)) (PreH6 : (m <= 1000000000)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= q)) (PreH10 : (q <= (i + 1 ))) (PreH11 : (0 <= blocked)) (PreH12 : (blocked < m)) (PreH13 : (0 <= run)) (PreH14 : (run < m)) (PreH15 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH16 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH17 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH18 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH19 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH21 : (lA = (DPA (m) (n) (i)))) (PreH22 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH23 : (blocked = (RowBlocked (m) (n) (i) ((i - 1 ))))) (PreH24 : (run = (RowRun (m) (n) (i) (q)))) (PreH25 : forall (jj : Z), (((1 <= jj) /\ (jj < i)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))) (PreH26 : forall (qq : Z), (((0 <= qq) /\ (qq < q)) -> (((@Znth Z) (qq) (lP) (0)) = (RowP (m) (n) (i) (qq))))),
  ((( &( "c" ) )) # Int64  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "run" ) )) # Int64  |-> run)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_105 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (q: Z) (blocked: Z) (run: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (q = 0)) (PreH2 : (q <= i)) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (10 <= m)) (PreH6 : (m <= 1000000000)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= q)) (PreH10 : (q <= (i + 1 ))) (PreH11 : (0 <= blocked)) (PreH12 : (blocked < m)) (PreH13 : (0 <= run)) (PreH14 : (run < m)) (PreH15 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH16 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH17 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH18 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH19 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH21 : (lA = (DPA (m) (n) (i)))) (PreH22 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH23 : (blocked = (RowBlocked (m) (n) (i) ((i - 1 ))))) (PreH24 : (run = (RowRun (m) (n) (i) (q)))) (PreH25 : forall (jj : Z), (((1 <= jj) /\ (jj < i)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))) (PreH26 : forall (qq : Z), (((0 <= qq) /\ (qq < q)) -> (((@Znth Z) (qq) (lP) (0)) = (RowP (m) (n) (i) (qq))))),
  ((( &( "c" ) )) # Int64  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "run" ) )) # Int64  |-> run)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ (((run + 0 ) <> (INT64_MIN)) \/ (m <> (-1))) ”
  &&  “ (m <> 0) ”
.

Definition solver_safety_wit_106 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (q: Z) (blocked: Z) (run: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (q = 0)) (PreH2 : (q <= i)) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (10 <= m)) (PreH6 : (m <= 1000000000)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= q)) (PreH10 : (q <= (i + 1 ))) (PreH11 : (0 <= blocked)) (PreH12 : (blocked < m)) (PreH13 : (0 <= run)) (PreH14 : (run < m)) (PreH15 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH16 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH17 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH18 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH19 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH21 : (lA = (DPA (m) (n) (i)))) (PreH22 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH23 : (blocked = (RowBlocked (m) (n) (i) ((i - 1 ))))) (PreH24 : (run = (RowRun (m) (n) (i) (q)))) (PreH25 : forall (jj : Z), (((1 <= jj) /\ (jj < i)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))) (PreH26 : forall (qq : Z), (((0 <= qq) /\ (qq < q)) -> (((@Znth Z) (qq) (lP) (0)) = (RowP (m) (n) (i) (qq))))),
  ((( &( "c" ) )) # Int64  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "run" ) )) # Int64  |-> run)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ ((run + 0 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (run + 0 )) ”
.

Definition solver_safety_wit_107 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (q: Z) (blocked: Z) (run: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (q < i)) (PreH2 : (q <> 0)) (PreH3 : (q <= i)) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (10 <= m)) (PreH7 : (m <= 1000000000)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= q)) (PreH11 : (q <= (i + 1 ))) (PreH12 : (0 <= blocked)) (PreH13 : (blocked < m)) (PreH14 : (0 <= run)) (PreH15 : (run < m)) (PreH16 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH17 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH18 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH19 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH20 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH22 : (lA = (DPA (m) (n) (i)))) (PreH23 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH24 : (blocked = (RowBlocked (m) (n) (i) ((i - 1 ))))) (PreH25 : (run = (RowRun (m) (n) (i) (q)))) (PreH26 : forall (jj : Z), (((1 <= jj) /\ (jj < i)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))) (PreH27 : forall (qq : Z), (((0 <= qq) /\ (qq < q)) -> (((@Znth Z) (qq) (lP) (0)) = (RowP (m) (n) (i) (qq))))),
  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "c" ) )) # Int64  |-> (Znth q lBrow 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "run" ) )) # Int64  |-> run)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ (((run + (Znth q lBrow 0) ) <> (INT64_MIN)) \/ (m <> (-1))) ”
  &&  “ (m <> 0) ”
.

Definition solver_safety_wit_108 :=
(
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (q: Z) (blocked: Z) (run: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (q < i)) (PreH2 : (q <> 0)) (PreH3 : (q <= i)) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (10 <= m)) (PreH7 : (m <= 1000000000)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= q)) (PreH11 : (q <= (i + 1 ))) (PreH12 : (0 <= blocked)) (PreH13 : (blocked < m)) (PreH14 : (0 <= run)) (PreH15 : (run < m)) (PreH16 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH17 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH18 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH19 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH20 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH22 : (lA = (DPA (m) (n) (i)))) (PreH23 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH24 : (blocked = (RowBlocked (m) (n) (i) ((i - 1 ))))) (PreH25 : (run = (RowRun (m) (n) (i) (q)))) (PreH26 : forall (jj : Z), (((1 <= jj) /\ (jj < i)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))) (PreH27 : forall (qq : Z), (((0 <= qq) /\ (qq < q)) -> (((@Znth Z) (qq) (lP) (0)) = (RowP (m) (n) (i) (qq))))),
  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "c" ) )) # Int64  |-> (Znth q lBrow 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "run" ) )) # Int64  |-> run)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ ((run + (Znth q lBrow 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (run + (Znth q lBrow 0) )) ”
) \/
(
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (q: Z) (blocked: Z) (run: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (q < i)) (PreH2 : (q <> 0)) (PreH3 : (q <= i)) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (10 <= m)) (PreH7 : (m <= 1000000000)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= q)) (PreH11 : (q <= (i + 1 ))) (PreH12 : (0 <= blocked)) (PreH13 : (blocked < m)) (PreH14 : (0 <= run)) (PreH15 : (run < m)) (PreH16 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH17 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH18 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH19 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH20 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH22 : (lA = (DPA (m) (n) (i)))) (PreH23 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH24 : (blocked = (RowBlocked (m) (n) (i) ((i - 1 ))))) (PreH25 : (run = (RowRun (m) (n) (i) (q)))) (PreH26 : forall (jj : Z), (((1 <= jj) /\ (jj < i)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))) (PreH27 : forall (qq : Z), (((0 <= qq) /\ (qq < q)) -> (((@Znth Z) (qq) (lP) (0)) = (RowP (m) (n) (i) (qq))))),
  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "c" ) )) # Int64  |-> (Znth q lBrow 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "run" ) )) # Int64  |-> run)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ ((run + (Znth q lBrow 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (run + (Znth q lBrow 0) )) ”
).

Definition solver_safety_wit_108_split_goal_1 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (q: Z) (blocked: Z) (run: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (q < i)) (PreH2 : (q <> 0)) (PreH3 : (q <= i)) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (10 <= m)) (PreH7 : (m <= 1000000000)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= q)) (PreH11 : (q <= (i + 1 ))) (PreH12 : (0 <= blocked)) (PreH13 : (blocked < m)) (PreH14 : (0 <= run)) (PreH15 : (run < m)) (PreH16 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH17 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH18 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH19 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH20 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH22 : (lA = (DPA (m) (n) (i)))) (PreH23 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH24 : (blocked = (RowBlocked (m) (n) (i) ((i - 1 ))))) (PreH25 : (run = (RowRun (m) (n) (i) (q)))) (PreH26 : forall (jj : Z), (((1 <= jj) /\ (jj < i)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))) (PreH27 : forall (qq : Z), (((0 <= qq) /\ (qq < q)) -> (((@Znth Z) (qq) (lP) (0)) = (RowP (m) (n) (i) (qq))))),
  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "c" ) )) # Int64  |-> (Znth q lBrow 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "run" ) )) # Int64  |-> run)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ ((run + (Znth q lBrow 0) ) <= INT64_MAX) ”
.

Definition solver_safety_wit_108_split_goal_2 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (q: Z) (blocked: Z) (run: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (q < i)) (PreH2 : (q <> 0)) (PreH3 : (q <= i)) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (10 <= m)) (PreH7 : (m <= 1000000000)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= q)) (PreH11 : (q <= (i + 1 ))) (PreH12 : (0 <= blocked)) (PreH13 : (blocked < m)) (PreH14 : (0 <= run)) (PreH15 : (run < m)) (PreH16 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH17 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH18 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH19 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH20 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH22 : (lA = (DPA (m) (n) (i)))) (PreH23 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH24 : (blocked = (RowBlocked (m) (n) (i) ((i - 1 ))))) (PreH25 : (run = (RowRun (m) (n) (i) (q)))) (PreH26 : forall (jj : Z), (((1 <= jj) /\ (jj < i)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))) (PreH27 : forall (qq : Z), (((0 <= qq) /\ (qq < q)) -> (((@Znth Z) (qq) (lP) (0)) = (RowP (m) (n) (i) (qq))))),
  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "c" ) )) # Int64  |-> (Znth q lBrow 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "run" ) )) # Int64  |-> run)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ ((INT64_MIN) <= (run + (Znth q lBrow 0) )) ”
.

Definition solver_safety_wit_109 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (q: Z) (blocked: Z) (run: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (q >= i)) (PreH2 : (q <> 0)) (PreH3 : (q <= i)) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (10 <= m)) (PreH7 : (m <= 1000000000)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= q)) (PreH11 : (q <= (i + 1 ))) (PreH12 : (0 <= blocked)) (PreH13 : (blocked < m)) (PreH14 : (0 <= run)) (PreH15 : (run < m)) (PreH16 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH17 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH18 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH19 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH20 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH22 : (lA = (DPA (m) (n) (i)))) (PreH23 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH24 : (blocked = (RowBlocked (m) (n) (i) ((i - 1 ))))) (PreH25 : (run = (RowRun (m) (n) (i) (q)))) (PreH26 : forall (jj : Z), (((1 <= jj) /\ (jj < i)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))) (PreH27 : forall (qq : Z), (((0 <= qq) /\ (qq < q)) -> (((@Znth Z) (qq) (lP) (0)) = (RowP (m) (n) (i) (qq))))),
  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "c" ) )) # Int64  |-> (Znth i lA 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "run" ) )) # Int64  |-> run)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ (((run + (Znth i lA 0) ) <> (INT64_MIN)) \/ (m <> (-1))) ”
  &&  “ (m <> 0) ”
.

Definition solver_safety_wit_110 :=
(
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (q: Z) (blocked: Z) (run: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (q >= i)) (PreH2 : (q <> 0)) (PreH3 : (q <= i)) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (10 <= m)) (PreH7 : (m <= 1000000000)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= q)) (PreH11 : (q <= (i + 1 ))) (PreH12 : (0 <= blocked)) (PreH13 : (blocked < m)) (PreH14 : (0 <= run)) (PreH15 : (run < m)) (PreH16 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH17 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH18 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH19 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH20 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH22 : (lA = (DPA (m) (n) (i)))) (PreH23 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH24 : (blocked = (RowBlocked (m) (n) (i) ((i - 1 ))))) (PreH25 : (run = (RowRun (m) (n) (i) (q)))) (PreH26 : forall (jj : Z), (((1 <= jj) /\ (jj < i)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))) (PreH27 : forall (qq : Z), (((0 <= qq) /\ (qq < q)) -> (((@Znth Z) (qq) (lP) (0)) = (RowP (m) (n) (i) (qq))))),
  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "c" ) )) # Int64  |-> (Znth i lA 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "run" ) )) # Int64  |-> run)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ ((run + (Znth i lA 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (run + (Znth i lA 0) )) ”
) \/
(
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (q: Z) (blocked: Z) (run: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (q >= i)) (PreH2 : (q <> 0)) (PreH3 : (q <= i)) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (10 <= m)) (PreH7 : (m <= 1000000000)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= q)) (PreH11 : (q <= (i + 1 ))) (PreH12 : (0 <= blocked)) (PreH13 : (blocked < m)) (PreH14 : (0 <= run)) (PreH15 : (run < m)) (PreH16 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH17 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH18 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH19 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH20 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH22 : (lA = (DPA (m) (n) (i)))) (PreH23 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH24 : (blocked = (RowBlocked (m) (n) (i) ((i - 1 ))))) (PreH25 : (run = (RowRun (m) (n) (i) (q)))) (PreH26 : forall (jj : Z), (((1 <= jj) /\ (jj < i)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))) (PreH27 : forall (qq : Z), (((0 <= qq) /\ (qq < q)) -> (((@Znth Z) (qq) (lP) (0)) = (RowP (m) (n) (i) (qq))))),
  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "c" ) )) # Int64  |-> (Znth i lA 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "run" ) )) # Int64  |-> run)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ ((run + (Znth i lA 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (run + (Znth i lA 0) )) ”
).

Definition solver_safety_wit_110_split_goal_1 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (q: Z) (blocked: Z) (run: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (q >= i)) (PreH2 : (q <> 0)) (PreH3 : (q <= i)) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (10 <= m)) (PreH7 : (m <= 1000000000)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= q)) (PreH11 : (q <= (i + 1 ))) (PreH12 : (0 <= blocked)) (PreH13 : (blocked < m)) (PreH14 : (0 <= run)) (PreH15 : (run < m)) (PreH16 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH17 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH18 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH19 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH20 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH22 : (lA = (DPA (m) (n) (i)))) (PreH23 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH24 : (blocked = (RowBlocked (m) (n) (i) ((i - 1 ))))) (PreH25 : (run = (RowRun (m) (n) (i) (q)))) (PreH26 : forall (jj : Z), (((1 <= jj) /\ (jj < i)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))) (PreH27 : forall (qq : Z), (((0 <= qq) /\ (qq < q)) -> (((@Znth Z) (qq) (lP) (0)) = (RowP (m) (n) (i) (qq))))),
  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "c" ) )) # Int64  |-> (Znth i lA 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "run" ) )) # Int64  |-> run)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ ((run + (Znth i lA 0) ) <= INT64_MAX) ”
.

Definition solver_safety_wit_110_split_goal_2 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (q: Z) (blocked: Z) (run: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (q >= i)) (PreH2 : (q <> 0)) (PreH3 : (q <= i)) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (10 <= m)) (PreH7 : (m <= 1000000000)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= q)) (PreH11 : (q <= (i + 1 ))) (PreH12 : (0 <= blocked)) (PreH13 : (blocked < m)) (PreH14 : (0 <= run)) (PreH15 : (run < m)) (PreH16 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH17 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH18 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH19 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH20 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH22 : (lA = (DPA (m) (n) (i)))) (PreH23 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH24 : (blocked = (RowBlocked (m) (n) (i) ((i - 1 ))))) (PreH25 : (run = (RowRun (m) (n) (i) (q)))) (PreH26 : forall (jj : Z), (((1 <= jj) /\ (jj < i)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))) (PreH27 : forall (qq : Z), (((0 <= qq) /\ (qq < q)) -> (((@Znth Z) (qq) (lP) (0)) = (RowP (m) (n) (i) (qq))))),
  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "c" ) )) # Int64  |-> (Znth i lA 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "run" ) )) # Int64  |-> run)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ ((INT64_MIN) <= (run + (Znth i lA 0) )) ”
.

Definition solver_safety_wit_111 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (q: Z) (blocked: Z) (run: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (q = 0)) (PreH2 : (q <= i)) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (10 <= m)) (PreH6 : (m <= 1000000000)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= q)) (PreH10 : (q <= (i + 1 ))) (PreH11 : (0 <= blocked)) (PreH12 : (blocked < m)) (PreH13 : (0 <= run)) (PreH14 : (run < m)) (PreH15 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH16 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH17 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH18 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH19 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH21 : (lA = (DPA (m) (n) (i)))) (PreH22 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH23 : (blocked = (RowBlocked (m) (n) (i) ((i - 1 ))))) (PreH24 : (run = (RowRun (m) (n) (i) (q)))) (PreH25 : forall (jj : Z), (((1 <= jj) /\ (jj < i)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))) (PreH26 : forall (qq : Z), (((0 <= qq) /\ (qq < q)) -> (((@Znth Z) (qq) (lP) (0)) = (RowP (m) (n) (i) (qq))))),
  (Int64Array.full P (n + 2 ) ((@replace_Znth Z) (q) (((run + 0 ) % ( m ) )) (lP)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "run" ) )) # Int64  |-> ((run + 0 ) % ( m ) ))
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
|--
  “ ((q + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (q + 1 )) ”
.

Definition solver_safety_wit_112 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (q: Z) (blocked: Z) (run: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (q = 0)) (PreH2 : (q <= i)) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (10 <= m)) (PreH6 : (m <= 1000000000)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= q)) (PreH10 : (q <= (i + 1 ))) (PreH11 : (0 <= blocked)) (PreH12 : (blocked < m)) (PreH13 : (0 <= run)) (PreH14 : (run < m)) (PreH15 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH16 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH17 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH18 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH19 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH21 : (lA = (DPA (m) (n) (i)))) (PreH22 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH23 : (blocked = (RowBlocked (m) (n) (i) ((i - 1 ))))) (PreH24 : (run = (RowRun (m) (n) (i) (q)))) (PreH25 : forall (jj : Z), (((1 <= jj) /\ (jj < i)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))) (PreH26 : forall (qq : Z), (((0 <= qq) /\ (qq < q)) -> (((@Znth Z) (qq) (lP) (0)) = (RowP (m) (n) (i) (qq))))),
  (Int64Array.full P (n + 2 ) ((@replace_Znth Z) (q) (((run + 0 ) % ( m ) )) (lP)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "run" ) )) # Int64  |-> ((run + 0 ) % ( m ) ))
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_113 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (q: Z) (blocked: Z) (run: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (q < i)) (PreH2 : (q <> 0)) (PreH3 : (q <= i)) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (10 <= m)) (PreH7 : (m <= 1000000000)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= q)) (PreH11 : (q <= (i + 1 ))) (PreH12 : (0 <= blocked)) (PreH13 : (blocked < m)) (PreH14 : (0 <= run)) (PreH15 : (run < m)) (PreH16 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH17 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH18 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH19 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH20 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH22 : (lA = (DPA (m) (n) (i)))) (PreH23 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH24 : (blocked = (RowBlocked (m) (n) (i) ((i - 1 ))))) (PreH25 : (run = (RowRun (m) (n) (i) (q)))) (PreH26 : forall (jj : Z), (((1 <= jj) /\ (jj < i)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))) (PreH27 : forall (qq : Z), (((0 <= qq) /\ (qq < q)) -> (((@Znth Z) (qq) (lP) (0)) = (RowP (m) (n) (i) (qq))))),
  (Int64Array.full P (n + 2 ) ((@replace_Znth Z) (q) (((run + (Znth q lBrow 0) ) % ( m ) )) (lP)) )
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "run" ) )) # Int64  |-> ((run + (Znth q lBrow 0) ) % ( m ) ))
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  ((( &( "P" ) )) # Ptr  |-> P)
|--
  “ ((q + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (q + 1 )) ”
.

Definition solver_safety_wit_114 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (q: Z) (blocked: Z) (run: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (q < i)) (PreH2 : (q <> 0)) (PreH3 : (q <= i)) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (10 <= m)) (PreH7 : (m <= 1000000000)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= q)) (PreH11 : (q <= (i + 1 ))) (PreH12 : (0 <= blocked)) (PreH13 : (blocked < m)) (PreH14 : (0 <= run)) (PreH15 : (run < m)) (PreH16 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH17 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH18 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH19 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH20 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH22 : (lA = (DPA (m) (n) (i)))) (PreH23 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH24 : (blocked = (RowBlocked (m) (n) (i) ((i - 1 ))))) (PreH25 : (run = (RowRun (m) (n) (i) (q)))) (PreH26 : forall (jj : Z), (((1 <= jj) /\ (jj < i)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))) (PreH27 : forall (qq : Z), (((0 <= qq) /\ (qq < q)) -> (((@Znth Z) (qq) (lP) (0)) = (RowP (m) (n) (i) (qq))))),
  (Int64Array.full P (n + 2 ) ((@replace_Znth Z) (q) (((run + (Znth q lBrow 0) ) % ( m ) )) (lP)) )
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "run" ) )) # Int64  |-> ((run + (Znth q lBrow 0) ) % ( m ) ))
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  ((( &( "P" ) )) # Ptr  |-> P)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_115 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (q: Z) (blocked: Z) (run: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (q >= i)) (PreH2 : (q <> 0)) (PreH3 : (q <= i)) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (10 <= m)) (PreH7 : (m <= 1000000000)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= q)) (PreH11 : (q <= (i + 1 ))) (PreH12 : (0 <= blocked)) (PreH13 : (blocked < m)) (PreH14 : (0 <= run)) (PreH15 : (run < m)) (PreH16 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH17 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH18 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH19 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH20 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH22 : (lA = (DPA (m) (n) (i)))) (PreH23 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH24 : (blocked = (RowBlocked (m) (n) (i) ((i - 1 ))))) (PreH25 : (run = (RowRun (m) (n) (i) (q)))) (PreH26 : forall (jj : Z), (((1 <= jj) /\ (jj < i)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))) (PreH27 : forall (qq : Z), (((0 <= qq) /\ (qq < q)) -> (((@Znth Z) (qq) (lP) (0)) = (RowP (m) (n) (i) (qq))))),
  (Int64Array.full P (n + 2 ) ((@replace_Znth Z) (q) (((run + (Znth i lA 0) ) % ( m ) )) (lP)) )
  **  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "run" ) )) # Int64  |-> ((run + (Znth i lA 0) ) % ( m ) ))
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
|--
  “ ((q + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (q + 1 )) ”
.

Definition solver_safety_wit_116 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (q: Z) (blocked: Z) (run: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (q >= i)) (PreH2 : (q <> 0)) (PreH3 : (q <= i)) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (10 <= m)) (PreH7 : (m <= 1000000000)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= q)) (PreH11 : (q <= (i + 1 ))) (PreH12 : (0 <= blocked)) (PreH13 : (blocked < m)) (PreH14 : (0 <= run)) (PreH15 : (run < m)) (PreH16 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH17 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH18 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH19 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH20 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH22 : (lA = (DPA (m) (n) (i)))) (PreH23 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH24 : (blocked = (RowBlocked (m) (n) (i) ((i - 1 ))))) (PreH25 : (run = (RowRun (m) (n) (i) (q)))) (PreH26 : forall (jj : Z), (((1 <= jj) /\ (jj < i)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))) (PreH27 : forall (qq : Z), (((0 <= qq) /\ (qq < q)) -> (((@Znth Z) (qq) (lP) (0)) = (RowP (m) (n) (i) (qq))))),
  (Int64Array.full P (n + 2 ) ((@replace_Znth Z) (q) (((run + (Znth i lA 0) ) % ( m ) )) (lP)) )
  **  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "run" ) )) # Int64  |-> ((run + (Znth i lA 0) ) % ( m ) ))
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_117 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (q: Z) (blocked: Z) (run: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (q > i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= q)) (PreH9 : (q <= (i + 1 ))) (PreH10 : (0 <= blocked)) (PreH11 : (blocked < m)) (PreH12 : (0 <= run)) (PreH13 : (run < m)) (PreH14 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH15 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH16 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH17 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH18 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH20 : (lA = (DPA (m) (n) (i)))) (PreH21 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH22 : (blocked = (RowBlocked (m) (n) (i) ((i - 1 ))))) (PreH23 : (run = (RowRun (m) (n) (i) (q)))) (PreH24 : forall (jj : Z), (((1 <= jj) /\ (jj < i)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))) (PreH25 : forall (qq : Z), (((0 <= qq) /\ (qq < q)) -> (((@Znth Z) (qq) (lP) (0)) = (RowP (m) (n) (i) (qq))))),
  ((( &( "t" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "run" ) )) # Int64  |-> run)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_118 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (t: Z) (blocked: Z) (run: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (t < i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= t)) (PreH9 : (t <= i)) (PreH10 : (0 <= blocked)) (PreH11 : (blocked < m)) (PreH12 : (0 <= run)) (PreH13 : (run < m)) (PreH14 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH15 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH16 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH17 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH18 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH20 : (lA = (DPA (m) (n) (i)))) (PreH21 : (lQ = (QPartial (m) (n) (i) (t)))) (PreH22 : (blocked = (RowBlocked (m) (n) (i) ((i - 1 ))))) (PreH23 : (run = (RowRun (m) (n) (i) ((i + 1 ))))) (PreH24 : forall (qq : Z), (((0 <= qq) /\ (qq <= i)) -> (((@Znth Z) (qq) (lP) (0)) = (RowP (m) (n) (i) (qq))))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "run" ) )) # Int64  |-> run)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ ((2 * n ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (2 * n )) ”
.

Definition solver_safety_wit_119 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (t: Z) (blocked: Z) (run: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (t < i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= t)) (PreH9 : (t <= i)) (PreH10 : (0 <= blocked)) (PreH11 : (blocked < m)) (PreH12 : (0 <= run)) (PreH13 : (run < m)) (PreH14 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH15 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH16 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH17 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH18 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH20 : (lA = (DPA (m) (n) (i)))) (PreH21 : (lQ = (QPartial (m) (n) (i) (t)))) (PreH22 : (blocked = (RowBlocked (m) (n) (i) ((i - 1 ))))) (PreH23 : (run = (RowRun (m) (n) (i) ((i + 1 ))))) (PreH24 : forall (qq : Z), (((0 <= qq) /\ (qq <= i)) -> (((@Znth Z) (qq) (lP) (0)) = (RowP (m) (n) (i) (qq))))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "run" ) )) # Int64  |-> run)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ ((i + t ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + t )) ”
.

Definition solver_safety_wit_120 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (t: Z) (blocked: Z) (run: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (t < i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= t)) (PreH9 : (t <= i)) (PreH10 : (0 <= blocked)) (PreH11 : (blocked < m)) (PreH12 : (0 <= run)) (PreH13 : (run < m)) (PreH14 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH15 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH16 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH17 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH18 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH20 : (lA = (DPA (m) (n) (i)))) (PreH21 : (lQ = (QPartial (m) (n) (i) (t)))) (PreH22 : (blocked = (RowBlocked (m) (n) (i) ((i - 1 ))))) (PreH23 : (run = (RowRun (m) (n) (i) ((i + 1 ))))) (PreH24 : forall (qq : Z), (((0 <= qq) /\ (qq <= i)) -> (((@Znth Z) (qq) (lP) (0)) = (RowP (m) (n) (i) (qq))))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "run" ) )) # Int64  |-> run)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_121 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (t: Z) (blocked: Z) (run: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : ((i + t ) > (2 * n ))) (PreH2 : (t < i)) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (10 <= m)) (PreH6 : (m <= 1000000000)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= t)) (PreH10 : (t <= i)) (PreH11 : (0 <= blocked)) (PreH12 : (blocked < m)) (PreH13 : (0 <= run)) (PreH14 : (run < m)) (PreH15 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH16 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH17 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH18 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH19 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH21 : (lA = (DPA (m) (n) (i)))) (PreH22 : (lQ = (QPartial (m) (n) (i) (t)))) (PreH23 : (blocked = (RowBlocked (m) (n) (i) ((i - 1 ))))) (PreH24 : (run = (RowRun (m) (n) (i) ((i + 1 ))))) (PreH25 : forall (qq : Z), (((0 <= qq) /\ (qq <= i)) -> (((@Znth Z) (qq) (lP) (0)) = (RowP (m) (n) (i) (qq))))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "run" ) )) # Int64  |-> run)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ False ”
.

Definition solver_safety_wit_122 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (t: Z) (blocked: Z) (run: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : ((i + t ) <= (2 * n ))) (PreH2 : (t < i)) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (10 <= m)) (PreH6 : (m <= 1000000000)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= t)) (PreH10 : (t <= i)) (PreH11 : (0 <= blocked)) (PreH12 : (blocked < m)) (PreH13 : (0 <= run)) (PreH14 : (run < m)) (PreH15 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH16 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH17 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH18 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH19 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH21 : (lA = (DPA (m) (n) (i)))) (PreH22 : (lQ = (QPartial (m) (n) (i) (t)))) (PreH23 : (blocked = (RowBlocked (m) (n) (i) ((i - 1 ))))) (PreH24 : (run = (RowRun (m) (n) (i) ((i + 1 ))))) (PreH25 : forall (qq : Z), (((0 <= qq) /\ (qq <= i)) -> (((@Znth Z) (qq) (lP) (0)) = (RowP (m) (n) (i) (qq))))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "run" ) )) # Int64  |-> run)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ ((i + t ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + t )) ”
.

Definition solver_safety_wit_123 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (t: Z) (blocked: Z) (run: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : ((i + t ) <= (2 * n ))) (PreH2 : (t < i)) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (10 <= m)) (PreH6 : (m <= 1000000000)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= t)) (PreH10 : (t <= i)) (PreH11 : (0 <= blocked)) (PreH12 : (blocked < m)) (PreH13 : (0 <= run)) (PreH14 : (run < m)) (PreH15 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH16 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH17 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH18 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH19 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH21 : (lA = (DPA (m) (n) (i)))) (PreH22 : (lQ = (QPartial (m) (n) (i) (t)))) (PreH23 : (blocked = (RowBlocked (m) (n) (i) ((i - 1 ))))) (PreH24 : (run = (RowRun (m) (n) (i) ((i + 1 ))))) (PreH25 : forall (qq : Z), (((0 <= qq) /\ (qq <= i)) -> (((@Znth Z) (qq) (lP) (0)) = (RowP (m) (n) (i) (qq))))),
  (Int64Array.full P (n + 2 ) lP )
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "run" ) )) # Int64  |-> run)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
|--
  “ ((((Znth (i + t ) lQ 0) + (Znth t lP 0) ) <> (INT64_MIN)) \/ (m <> (-1))) ”
  &&  “ (m <> 0) ”
.

Definition solver_safety_wit_124 :=
(
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (t: Z) (blocked: Z) (run: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : ((i + t ) <= (2 * n ))) (PreH2 : (t < i)) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (10 <= m)) (PreH6 : (m <= 1000000000)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= t)) (PreH10 : (t <= i)) (PreH11 : (0 <= blocked)) (PreH12 : (blocked < m)) (PreH13 : (0 <= run)) (PreH14 : (run < m)) (PreH15 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH16 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH17 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH18 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH19 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH21 : (lA = (DPA (m) (n) (i)))) (PreH22 : (lQ = (QPartial (m) (n) (i) (t)))) (PreH23 : (blocked = (RowBlocked (m) (n) (i) ((i - 1 ))))) (PreH24 : (run = (RowRun (m) (n) (i) ((i + 1 ))))) (PreH25 : forall (qq : Z), (((0 <= qq) /\ (qq <= i)) -> (((@Znth Z) (qq) (lP) (0)) = (RowP (m) (n) (i) (qq))))),
  (Int64Array.full P (n + 2 ) lP )
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "run" ) )) # Int64  |-> run)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
|--
  “ (((Znth (i + t ) lQ 0) + (Znth t lP 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth (i + t ) lQ 0) + (Znth t lP 0) )) ”
) \/
(
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (t: Z) (blocked: Z) (run: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : ((i + t ) <= (2 * n ))) (PreH2 : (t < i)) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (10 <= m)) (PreH6 : (m <= 1000000000)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= t)) (PreH10 : (t <= i)) (PreH11 : (0 <= blocked)) (PreH12 : (blocked < m)) (PreH13 : (0 <= run)) (PreH14 : (run < m)) (PreH15 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH16 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH17 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH18 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH19 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH21 : (lA = (DPA (m) (n) (i)))) (PreH22 : (lQ = (QPartial (m) (n) (i) (t)))) (PreH23 : (blocked = (RowBlocked (m) (n) (i) ((i - 1 ))))) (PreH24 : (run = (RowRun (m) (n) (i) ((i + 1 ))))) (PreH25 : forall (qq : Z), (((0 <= qq) /\ (qq <= i)) -> (((@Znth Z) (qq) (lP) (0)) = (RowP (m) (n) (i) (qq))))),
  (Int64Array.full P (n + 2 ) lP )
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "run" ) )) # Int64  |-> run)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
|--
  “ (((Znth (i + t ) lQ 0) + (Znth t lP 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth (i + t ) lQ 0) + (Znth t lP 0) )) ”
).

Definition solver_safety_wit_124_split_goal_1 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (t: Z) (blocked: Z) (run: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : ((i + t ) <= (2 * n ))) (PreH2 : (t < i)) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (10 <= m)) (PreH6 : (m <= 1000000000)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= t)) (PreH10 : (t <= i)) (PreH11 : (0 <= blocked)) (PreH12 : (blocked < m)) (PreH13 : (0 <= run)) (PreH14 : (run < m)) (PreH15 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH16 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH17 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH18 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH19 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH21 : (lA = (DPA (m) (n) (i)))) (PreH22 : (lQ = (QPartial (m) (n) (i) (t)))) (PreH23 : (blocked = (RowBlocked (m) (n) (i) ((i - 1 ))))) (PreH24 : (run = (RowRun (m) (n) (i) ((i + 1 ))))) (PreH25 : forall (qq : Z), (((0 <= qq) /\ (qq <= i)) -> (((@Znth Z) (qq) (lP) (0)) = (RowP (m) (n) (i) (qq))))),
  (Int64Array.full P (n + 2 ) lP )
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "run" ) )) # Int64  |-> run)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
|--
  “ (((Znth (i + t ) lQ 0) + (Znth t lP 0) ) <= INT64_MAX) ”
.

Definition solver_safety_wit_124_split_goal_2 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (t: Z) (blocked: Z) (run: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : ((i + t ) <= (2 * n ))) (PreH2 : (t < i)) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (10 <= m)) (PreH6 : (m <= 1000000000)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= t)) (PreH10 : (t <= i)) (PreH11 : (0 <= blocked)) (PreH12 : (blocked < m)) (PreH13 : (0 <= run)) (PreH14 : (run < m)) (PreH15 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH16 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH17 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH18 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH19 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH21 : (lA = (DPA (m) (n) (i)))) (PreH22 : (lQ = (QPartial (m) (n) (i) (t)))) (PreH23 : (blocked = (RowBlocked (m) (n) (i) ((i - 1 ))))) (PreH24 : (run = (RowRun (m) (n) (i) ((i + 1 ))))) (PreH25 : forall (qq : Z), (((0 <= qq) /\ (qq <= i)) -> (((@Znth Z) (qq) (lP) (0)) = (RowP (m) (n) (i) (qq))))),
  (Int64Array.full P (n + 2 ) lP )
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "run" ) )) # Int64  |-> run)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
|--
  “ ((INT64_MIN) <= ((Znth (i + t ) lQ 0) + (Znth t lP 0) )) ”
.

Definition solver_safety_wit_125 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (t: Z) (blocked: Z) (run: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : ((i + t ) <= (2 * n ))) (PreH2 : (t < i)) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (10 <= m)) (PreH6 : (m <= 1000000000)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= t)) (PreH10 : (t <= i)) (PreH11 : (0 <= blocked)) (PreH12 : (blocked < m)) (PreH13 : (0 <= run)) (PreH14 : (run < m)) (PreH15 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH16 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH17 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH18 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH19 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH21 : (lA = (DPA (m) (n) (i)))) (PreH22 : (lQ = (QPartial (m) (n) (i) (t)))) (PreH23 : (blocked = (RowBlocked (m) (n) (i) ((i - 1 ))))) (PreH24 : (run = (RowRun (m) (n) (i) ((i + 1 ))))) (PreH25 : forall (qq : Z), (((0 <= qq) /\ (qq <= i)) -> (((@Znth Z) (qq) (lP) (0)) = (RowP (m) (n) (i) (qq))))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "run" ) )) # Int64  |-> run)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ ((i + t ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + t )) ”
.

Definition solver_safety_wit_126 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (t: Z) (blocked: Z) (run: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : ((i + t ) <= (2 * n ))) (PreH2 : (t < i)) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (10 <= m)) (PreH6 : (m <= 1000000000)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= t)) (PreH10 : (t <= i)) (PreH11 : (0 <= blocked)) (PreH12 : (blocked < m)) (PreH13 : (0 <= run)) (PreH14 : (run < m)) (PreH15 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH16 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH17 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH18 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH19 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH21 : (lA = (DPA (m) (n) (i)))) (PreH22 : (lQ = (QPartial (m) (n) (i) (t)))) (PreH23 : (blocked = (RowBlocked (m) (n) (i) ((i - 1 ))))) (PreH24 : (run = (RowRun (m) (n) (i) ((i + 1 ))))) (PreH25 : forall (qq : Z), (((0 <= qq) /\ (qq <= i)) -> (((@Znth Z) (qq) (lP) (0)) = (RowP (m) (n) (i) (qq))))),
  (Int64Array.full Q ((2 * n ) + 4 ) ((@replace_Znth Z) ((i + t )) ((((Znth (i + t ) lQ 0) + (Znth t lP 0) ) % ( m ) )) (lQ)) )
  **  (Int64Array.full P (n + 2 ) lP )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "run" ) )) # Int64  |-> run)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
|--
  “ ((t + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (t + 1 )) ”
.

Definition solver_safety_wit_127 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (t: Z) (blocked: Z) (run: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : ((i + t ) <= (2 * n ))) (PreH2 : (t < i)) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (10 <= m)) (PreH6 : (m <= 1000000000)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= t)) (PreH10 : (t <= i)) (PreH11 : (0 <= blocked)) (PreH12 : (blocked < m)) (PreH13 : (0 <= run)) (PreH14 : (run < m)) (PreH15 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH16 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH17 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH18 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH19 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH21 : (lA = (DPA (m) (n) (i)))) (PreH22 : (lQ = (QPartial (m) (n) (i) (t)))) (PreH23 : (blocked = (RowBlocked (m) (n) (i) ((i - 1 ))))) (PreH24 : (run = (RowRun (m) (n) (i) ((i + 1 ))))) (PreH25 : forall (qq : Z), (((0 <= qq) /\ (qq <= i)) -> (((@Znth Z) (qq) (lP) (0)) = (RowP (m) (n) (i) (qq))))),
  (Int64Array.full Q ((2 * n ) + 4 ) ((@replace_Znth Z) ((i + t )) ((((Znth (i + t ) lQ 0) + (Znth t lP 0) ) % ( m ) )) (lQ)) )
  **  (Int64Array.full P (n + 2 ) lP )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "run" ) )) # Int64  |-> run)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_128 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (blocked: Z) (run: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 5000)) (PreH3 : (10 <= m)) (PreH4 : (m <= 1000000000)) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (0 <= blocked)) (PreH8 : (blocked < m)) (PreH9 : (0 <= run)) (PreH10 : (run < m)) (PreH11 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH12 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH13 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH14 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH15 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH17 : (lA = (DPA (m) (n) (i)))) (PreH18 : (lQ = (DPQ (m) (n) (i)))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_129 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (blocked: Z) (run: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 5000)) (PreH3 : (10 <= m)) (PreH4 : (m <= 1000000000)) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (0 <= blocked)) (PreH8 : (blocked < m)) (PreH9 : (0 <= run)) (PreH10 : (run < m)) (PreH11 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH12 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH13 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH14 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH15 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH17 : (lA = (DPA (m) (n) (i)))) (PreH18 : (lQ = (DPQ (m) (n) (i)))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_entail_wit_1 :=
(
forall (n: Z) (m: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 5000)) (PreH3 : (10 <= m)) (PreH4 : (m <= 1000000000)),
  (Int64Array.undef_full retval_5 (n + 2 ) )
  **  (Int64Array.undef_full retval_4 (n + 2 ) )
  **  (Int64Array.undef_full retval_3 (n + 2 ) )
  **  (Int64Array.undef_full retval_2 ((2 * n ) + 4 ) )
  **  (Int64Array.undef_full retval (n + 2 ) )
|--
  EX (lA: (@list Z))  (lBrow: (@list Z))  (lP: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 5000) ”
  &&  “ (10 <= m) ”
  &&  “ (m <= 1000000000) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (n + 2 )) ”
  &&  “ (((@Zlength Z) (lA)) = 0) ”
  &&  “ (((@Zlength Z) (lBrow)) = 0) ”
  &&  “ (((@Zlength Z) (lP)) = 0) ”
  &&  “ (lA = (Zeros (0))) ”
  &&  “ (lBrow = (Zeros (0))) ”
  &&  “ (lP = (Zeros (0))) ”
  &&  (Int64Array.full retval 0 lA )
  **  (Int64Array.undef_seg retval 0 (n + 2 ) )
  **  (Int64Array.full retval_4 0 lBrow )
  **  (Int64Array.undef_seg retval_4 0 (n + 2 ) )
  **  (Int64Array.full retval_5 0 lP )
  **  (Int64Array.undef_seg retval_5 0 (n + 2 ) )
  **  (Int64Array.undef_full retval_2 ((2 * n ) + 4 ) )
  **  (Int64Array.undef_full retval_3 (n + 2 ) )
) \/
(
forall (n: Z) (m: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 5000)) (PreH3 : (10 <= m)) (PreH4 : (m <= 1000000000)),
  TT && emp 
|--
  “ (((@Zlength Z) ((Zeros (0)))) = 0) ”
  &&  “ (((@Zlength Z) ((Zeros (0)))) = 0) ”
  &&  “ (((@Zlength Z) ((Zeros (0)))) = 0) ”
  &&  “ ((Zeros (0)) = (@nil Z)) ”
  &&  “ ((Zeros (0)) = (@nil Z)) ”
  &&  “ ((Zeros (0)) = (@nil Z)) ”
  &&  emp
).

Definition solver_entail_wit_1_split_goal_1 :=
forall (n: Z) (m: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 5000)) (PreH3 : (10 <= m)) (PreH4 : (m <= 1000000000)),
  (((@Zlength Z) ((Zeros (0)))) = 0)
.

Definition solver_entail_wit_1_split_goal_2 :=
forall (n: Z) (m: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 5000)) (PreH3 : (10 <= m)) (PreH4 : (m <= 1000000000)),
  (((@Zlength Z) ((Zeros (0)))) = 0)
.

Definition solver_entail_wit_1_split_goal_3 :=
forall (n: Z) (m: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 5000)) (PreH3 : (10 <= m)) (PreH4 : (m <= 1000000000)),
  (((@Zlength Z) ((Zeros (0)))) = 0)
.

Definition solver_entail_wit_1_split_goal_4 :=
forall (n: Z) (m: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 5000)) (PreH3 : (10 <= m)) (PreH4 : (m <= 1000000000)),
  ((Zeros (0)) = (@nil Z))
.

Definition solver_entail_wit_1_split_goal_5 :=
forall (n: Z) (m: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 5000)) (PreH3 : (10 <= m)) (PreH4 : (m <= 1000000000)),
  ((Zeros (0)) = (@nil Z))
.

Definition solver_entail_wit_1_split_goal_6 :=
forall (n: Z) (m: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 5000)) (PreH3 : (10 <= m)) (PreH4 : (m <= 1000000000)),
  ((Zeros (0)) = (@nil Z))
.

Definition solver_entail_wit_2 :=
(
forall (n: Z) (m: Z) (lA: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (A: Z) (Brow: Z) (P: Z) (Q: Z) (pow2: Z)  (PreH1 : (i < (n + 2 ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (0 <= i)) (PreH7 : (i <= (n + 2 ))) (PreH8 : (((@Zlength Z) (lA)) = i)) (PreH9 : (((@Zlength Z) (lBrow)) = i)) (PreH10 : (((@Zlength Z) (lP)) = i)) (PreH11 : (lA = (Zeros (i)))) (PreH12 : (lBrow = (Zeros (i)))) (PreH13 : (lP = (Zeros (i)))),
  (Int64Array.full P (i + 1 ) ((@app Z) (lP) (((@cons Z) (0) ((@nil Z))))) )
  **  (Int64Array.undef_seg P (i + 1 ) (n + 2 ) )
  **  (Int64Array.full Brow (i + 1 ) ((@app Z) (lBrow) (((@cons Z) (0) ((@nil Z))))) )
  **  (Int64Array.undef_seg Brow (i + 1 ) (n + 2 ) )
  **  (Int64Array.full A (i + 1 ) ((@app Z) (lA) (((@cons Z) (0) ((@nil Z))))) )
  **  (Int64Array.undef_seg A (i + 1 ) (n + 2 ) )
  **  (Int64Array.undef_full Q ((2 * n ) + 4 ) )
  **  (Int64Array.undef_full pow2 (n + 2 ) )
|--
  EX (lA_2: (@list Z))  (lBrow_2: (@list Z))  (lP_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 5000) ”
  &&  “ (10 <= m) ”
  &&  “ (m <= 1000000000) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= (n + 2 )) ”
  &&  “ (((@Zlength Z) (lA_2)) = (i + 1 )) ”
  &&  “ (((@Zlength Z) (lBrow_2)) = (i + 1 )) ”
  &&  “ (((@Zlength Z) (lP_2)) = (i + 1 )) ”
  &&  “ (lA_2 = (Zeros ((i + 1 )))) ”
  &&  “ (lBrow_2 = (Zeros ((i + 1 )))) ”
  &&  “ (lP_2 = (Zeros ((i + 1 )))) ”
  &&  (Int64Array.full A (i + 1 ) lA_2 )
  **  (Int64Array.undef_seg A (i + 1 ) (n + 2 ) )
  **  (Int64Array.full Brow (i + 1 ) lBrow_2 )
  **  (Int64Array.undef_seg Brow (i + 1 ) (n + 2 ) )
  **  (Int64Array.full P (i + 1 ) lP_2 )
  **  (Int64Array.undef_seg P (i + 1 ) (n + 2 ) )
  **  (Int64Array.undef_full Q ((2 * n ) + 4 ) )
  **  (Int64Array.undef_full pow2 (n + 2 ) )
) \/
(
forall (n: Z) (m: Z) (lA: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z)  (PreH1 : (i < (n + 2 ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (0 <= i)) (PreH7 : (i <= (n + 2 ))) (PreH8 : (((@Zlength Z) (lA)) = i)) (PreH9 : (((@Zlength Z) (lBrow)) = i)) (PreH10 : (((@Zlength Z) (lP)) = i)) (PreH11 : (lA = (Zeros (i)))) (PreH12 : (lBrow = (Zeros (i)))) (PreH13 : (lP = (Zeros (i)))),
  TT && emp 
|--
  “ (((@Zlength Z) ((Zeros ((i + 1 ))))) = (i + 1 )) ”
  &&  “ (((@Zlength Z) ((Zeros ((i + 1 ))))) = (i + 1 )) ”
  &&  “ (((@Zlength Z) ((Zeros ((i + 1 ))))) = (i + 1 )) ”
  &&  “ (((@app Z) (lP) (((@cons Z) (0) ((@nil Z))))) = (Zeros ((i + 1 )))) ”
  &&  “ (((@app Z) (lBrow) (((@cons Z) (0) ((@nil Z))))) = (Zeros ((i + 1 )))) ”
  &&  “ (((@app Z) (lA) (((@cons Z) (0) ((@nil Z))))) = (Zeros ((i + 1 )))) ”
  &&  emp
).

Definition solver_entail_wit_2_split_goal_1 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z)  (PreH1 : (i < (n + 2 ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (0 <= i)) (PreH7 : (i <= (n + 2 ))) (PreH8 : (((@Zlength Z) (lA)) = i)) (PreH9 : (((@Zlength Z) (lBrow)) = i)) (PreH10 : (((@Zlength Z) (lP)) = i)) (PreH11 : (lA = (Zeros (i)))) (PreH12 : (lBrow = (Zeros (i)))) (PreH13 : (lP = (Zeros (i)))),
  (((@Zlength Z) ((Zeros ((i + 1 ))))) = (i + 1 ))
.

Definition solver_entail_wit_2_split_goal_2 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z)  (PreH1 : (i < (n + 2 ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (0 <= i)) (PreH7 : (i <= (n + 2 ))) (PreH8 : (((@Zlength Z) (lA)) = i)) (PreH9 : (((@Zlength Z) (lBrow)) = i)) (PreH10 : (((@Zlength Z) (lP)) = i)) (PreH11 : (lA = (Zeros (i)))) (PreH12 : (lBrow = (Zeros (i)))) (PreH13 : (lP = (Zeros (i)))),
  (((@Zlength Z) ((Zeros ((i + 1 ))))) = (i + 1 ))
.

Definition solver_entail_wit_2_split_goal_3 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z)  (PreH1 : (i < (n + 2 ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (0 <= i)) (PreH7 : (i <= (n + 2 ))) (PreH8 : (((@Zlength Z) (lA)) = i)) (PreH9 : (((@Zlength Z) (lBrow)) = i)) (PreH10 : (((@Zlength Z) (lP)) = i)) (PreH11 : (lA = (Zeros (i)))) (PreH12 : (lBrow = (Zeros (i)))) (PreH13 : (lP = (Zeros (i)))),
  (((@Zlength Z) ((Zeros ((i + 1 ))))) = (i + 1 ))
.

Definition solver_entail_wit_2_split_goal_4 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z)  (PreH1 : (i < (n + 2 ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (0 <= i)) (PreH7 : (i <= (n + 2 ))) (PreH8 : (((@Zlength Z) (lA)) = i)) (PreH9 : (((@Zlength Z) (lBrow)) = i)) (PreH10 : (((@Zlength Z) (lP)) = i)) (PreH11 : (lA = (Zeros (i)))) (PreH12 : (lBrow = (Zeros (i)))) (PreH13 : (lP = (Zeros (i)))),
  (((@app Z) (lP) (((@cons Z) (0) ((@nil Z))))) = (Zeros ((i + 1 ))))
.

Definition solver_entail_wit_2_split_goal_5 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z)  (PreH1 : (i < (n + 2 ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (0 <= i)) (PreH7 : (i <= (n + 2 ))) (PreH8 : (((@Zlength Z) (lA)) = i)) (PreH9 : (((@Zlength Z) (lBrow)) = i)) (PreH10 : (((@Zlength Z) (lP)) = i)) (PreH11 : (lA = (Zeros (i)))) (PreH12 : (lBrow = (Zeros (i)))) (PreH13 : (lP = (Zeros (i)))),
  (((@app Z) (lBrow) (((@cons Z) (0) ((@nil Z))))) = (Zeros ((i + 1 ))))
.

Definition solver_entail_wit_2_split_goal_6 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z)  (PreH1 : (i < (n + 2 ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (0 <= i)) (PreH7 : (i <= (n + 2 ))) (PreH8 : (((@Zlength Z) (lA)) = i)) (PreH9 : (((@Zlength Z) (lBrow)) = i)) (PreH10 : (((@Zlength Z) (lP)) = i)) (PreH11 : (lA = (Zeros (i)))) (PreH12 : (lBrow = (Zeros (i)))) (PreH13 : (lP = (Zeros (i)))),
  (((@app Z) (lA) (((@cons Z) (0) ((@nil Z))))) = (Zeros ((i + 1 ))))
.

Definition solver_entail_wit_3 :=
(
forall (n: Z) (m: Z) (lA: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (A: Z) (Brow: Z) (P: Z) (Q: Z) (pow2: Z)  (PreH1 : (i >= (n + 2 ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (0 <= i)) (PreH7 : (i <= (n + 2 ))) (PreH8 : (((@Zlength Z) (lA)) = i)) (PreH9 : (((@Zlength Z) (lBrow)) = i)) (PreH10 : (((@Zlength Z) (lP)) = i)) (PreH11 : (lA = (Zeros (i)))) (PreH12 : (lBrow = (Zeros (i)))) (PreH13 : (lP = (Zeros (i)))),
  (Int64Array.full A i lA )
  **  (Int64Array.undef_seg A i (n + 2 ) )
  **  (Int64Array.full Brow i lBrow )
  **  (Int64Array.undef_seg Brow i (n + 2 ) )
  **  (Int64Array.full P i lP )
  **  (Int64Array.undef_seg P i (n + 2 ) )
  **  (Int64Array.undef_full Q ((2 * n ) + 4 ) )
  **  (Int64Array.undef_full pow2 (n + 2 ) )
|--
  EX (lA_2: (@list Z))  (lBrow_2: (@list Z))  (lP_2: (@list Z))  (lQ: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 5000) ”
  &&  “ (10 <= m) ”
  &&  “ (m <= 1000000000) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= ((2 * n ) + 4 )) ”
  &&  “ (((@Zlength Z) (lA_2)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (lBrow_2)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (lP_2)) = (n + 2 )) ”
  &&  “ (lA_2 = (Zeros ((n + 2 )))) ”
  &&  “ (lBrow_2 = (Zeros ((n + 2 )))) ”
  &&  “ (lP_2 = (Zeros ((n + 2 )))) ”
  &&  “ (((@Zlength Z) (lQ)) = 0) ”
  &&  “ (lQ = (Zeros (0))) ”
  &&  (Int64Array.full A (n + 2 ) lA_2 )
  **  (Int64Array.full Brow (n + 2 ) lBrow_2 )
  **  (Int64Array.full P (n + 2 ) lP_2 )
  **  (Int64Array.full Q 0 lQ )
  **  (Int64Array.undef_seg Q 0 ((2 * n ) + 4 ) )
  **  (Int64Array.undef_full pow2 (n + 2 ) )
) \/
(
forall (n: Z) (m: Z) (lA: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (A: Z) (Brow: Z) (P: Z)  (PreH1 : (i >= (n + 2 ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (0 <= i)) (PreH7 : (i <= (n + 2 ))) (PreH8 : (((@Zlength Z) (lA)) = i)) (PreH9 : (((@Zlength Z) (lBrow)) = i)) (PreH10 : (((@Zlength Z) (lP)) = i)) (PreH11 : (lA = (Zeros (i)))) (PreH12 : (lBrow = (Zeros (i)))) (PreH13 : (lP = (Zeros (i)))),
  (Int64Array.full A i lA )
  **  (Int64Array.full Brow i lBrow )
  **  (Int64Array.full P i lP )
|--
  “ (((@Zlength Z) ((Zeros (0)))) = 0) ”
  &&  “ (((@Zlength Z) ((Zeros ((n + 2 ))))) = (n + 2 )) ”
  &&  “ (((@Zlength Z) ((Zeros ((n + 2 ))))) = (n + 2 )) ”
  &&  “ (((@Zlength Z) ((Zeros ((n + 2 ))))) = (n + 2 )) ”
  &&  “ ((Zeros (0)) = (@nil Z)) ”
  &&  (Int64Array.full A (n + 2 ) (Zeros ((n + 2 ))) )
  **  (Int64Array.full Brow (n + 2 ) (Zeros ((n + 2 ))) )
  **  (Int64Array.full P (n + 2 ) (Zeros ((n + 2 ))) )
).

Definition solver_entail_wit_3_split_goal_1 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (A: Z) (Brow: Z) (P: Z)  (PreH1 : (i >= (n + 2 ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (0 <= i)) (PreH7 : (i <= (n + 2 ))) (PreH8 : (((@Zlength Z) (lA)) = i)) (PreH9 : (((@Zlength Z) (lBrow)) = i)) (PreH10 : (((@Zlength Z) (lP)) = i)) (PreH11 : (lA = (Zeros (i)))) (PreH12 : (lBrow = (Zeros (i)))) (PreH13 : (lP = (Zeros (i)))),
  (Int64Array.full A i lA )
  **  (Int64Array.full Brow i lBrow )
  **  (Int64Array.full P i lP )
|--
  “ (((@Zlength Z) ((Zeros (0)))) = 0) ”
.

Definition solver_entail_wit_3_split_goal_2 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (A: Z) (Brow: Z) (P: Z)  (PreH1 : (i >= (n + 2 ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (0 <= i)) (PreH7 : (i <= (n + 2 ))) (PreH8 : (((@Zlength Z) (lA)) = i)) (PreH9 : (((@Zlength Z) (lBrow)) = i)) (PreH10 : (((@Zlength Z) (lP)) = i)) (PreH11 : (lA = (Zeros (i)))) (PreH12 : (lBrow = (Zeros (i)))) (PreH13 : (lP = (Zeros (i)))),
  (Int64Array.full A i lA )
  **  (Int64Array.full Brow i lBrow )
  **  (Int64Array.full P i lP )
|--
  “ (((@Zlength Z) ((Zeros ((n + 2 ))))) = (n + 2 )) ”
.

Definition solver_entail_wit_3_split_goal_3 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (A: Z) (Brow: Z) (P: Z)  (PreH1 : (i >= (n + 2 ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (0 <= i)) (PreH7 : (i <= (n + 2 ))) (PreH8 : (((@Zlength Z) (lA)) = i)) (PreH9 : (((@Zlength Z) (lBrow)) = i)) (PreH10 : (((@Zlength Z) (lP)) = i)) (PreH11 : (lA = (Zeros (i)))) (PreH12 : (lBrow = (Zeros (i)))) (PreH13 : (lP = (Zeros (i)))),
  (Int64Array.full A i lA )
  **  (Int64Array.full Brow i lBrow )
  **  (Int64Array.full P i lP )
|--
  “ (((@Zlength Z) ((Zeros ((n + 2 ))))) = (n + 2 )) ”
.

Definition solver_entail_wit_3_split_goal_4 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (A: Z) (Brow: Z) (P: Z)  (PreH1 : (i >= (n + 2 ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (0 <= i)) (PreH7 : (i <= (n + 2 ))) (PreH8 : (((@Zlength Z) (lA)) = i)) (PreH9 : (((@Zlength Z) (lBrow)) = i)) (PreH10 : (((@Zlength Z) (lP)) = i)) (PreH11 : (lA = (Zeros (i)))) (PreH12 : (lBrow = (Zeros (i)))) (PreH13 : (lP = (Zeros (i)))),
  (Int64Array.full A i lA )
  **  (Int64Array.full Brow i lBrow )
  **  (Int64Array.full P i lP )
|--
  “ (((@Zlength Z) ((Zeros ((n + 2 ))))) = (n + 2 )) ”
.

Definition solver_entail_wit_3_split_goal_5 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (A: Z) (Brow: Z) (P: Z)  (PreH1 : (i >= (n + 2 ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (0 <= i)) (PreH7 : (i <= (n + 2 ))) (PreH8 : (((@Zlength Z) (lA)) = i)) (PreH9 : (((@Zlength Z) (lBrow)) = i)) (PreH10 : (((@Zlength Z) (lP)) = i)) (PreH11 : (lA = (Zeros (i)))) (PreH12 : (lBrow = (Zeros (i)))) (PreH13 : (lP = (Zeros (i)))),
  (Int64Array.full A i lA )
  **  (Int64Array.full Brow i lBrow )
  **  (Int64Array.full P i lP )
|--
  “ ((Zeros (0)) = (@nil Z)) ”
.

Definition solver_entail_wit_3_split_goal_spatial :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (A: Z) (Brow: Z) (P: Z)  (PreH1 : (i >= (n + 2 ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (0 <= i)) (PreH7 : (i <= (n + 2 ))) (PreH8 : (((@Zlength Z) (lA)) = i)) (PreH9 : (((@Zlength Z) (lBrow)) = i)) (PreH10 : (((@Zlength Z) (lP)) = i)) (PreH11 : (lA = (Zeros (i)))) (PreH12 : (lBrow = (Zeros (i)))) (PreH13 : (lP = (Zeros (i)))),
  (Int64Array.full A i lA )
  **  (Int64Array.full Brow i lBrow )
  **  (Int64Array.full P i lP )
|--
  (Int64Array.full A (n + 2 ) (Zeros ((n + 2 ))) )
  **  (Int64Array.full Brow (n + 2 ) (Zeros ((n + 2 ))) )
  **  (Int64Array.full P (n + 2 ) (Zeros ((n + 2 ))) )
.

Definition solver_entail_wit_4 :=
(
forall (n: Z) (m: Z) (lA: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (lQ: (@list Z)) (i: Z) (A: Z) (Brow: Z) (P: Z) (Q: Z) (pow2: Z)  (PreH1 : (i < ((2 * n ) + 4 ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (0 <= i)) (PreH7 : (i <= ((2 * n ) + 4 ))) (PreH8 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH9 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH10 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH11 : (lA = (Zeros ((n + 2 ))))) (PreH12 : (lBrow = (Zeros ((n + 2 ))))) (PreH13 : (lP = (Zeros ((n + 2 ))))) (PreH14 : (((@Zlength Z) (lQ)) = i)) (PreH15 : (lQ = (Zeros (i)))),
  (Int64Array.full Q (i + 1 ) ((@app Z) (lQ) (((@cons Z) (0) ((@nil Z))))) )
  **  (Int64Array.undef_seg Q (i + 1 ) ((2 * n ) + 4 ) )
  **  (Int64Array.full A (n + 2 ) lA )
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  (Int64Array.full P (n + 2 ) lP )
  **  (Int64Array.undef_full pow2 (n + 2 ) )
|--
  EX (lA_2: (@list Z))  (lBrow_2: (@list Z))  (lP_2: (@list Z))  (lQ_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 5000) ”
  &&  “ (10 <= m) ”
  &&  “ (m <= 1000000000) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= ((2 * n ) + 4 )) ”
  &&  “ (((@Zlength Z) (lA_2)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (lBrow_2)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (lP_2)) = (n + 2 )) ”
  &&  “ (lA_2 = (Zeros ((n + 2 )))) ”
  &&  “ (lBrow_2 = (Zeros ((n + 2 )))) ”
  &&  “ (lP_2 = (Zeros ((n + 2 )))) ”
  &&  “ (((@Zlength Z) (lQ_2)) = (i + 1 )) ”
  &&  “ (lQ_2 = (Zeros ((i + 1 )))) ”
  &&  (Int64Array.full A (n + 2 ) lA_2 )
  **  (Int64Array.full Brow (n + 2 ) lBrow_2 )
  **  (Int64Array.full P (n + 2 ) lP_2 )
  **  (Int64Array.full Q (i + 1 ) lQ_2 )
  **  (Int64Array.undef_seg Q (i + 1 ) ((2 * n ) + 4 ) )
  **  (Int64Array.undef_full pow2 (n + 2 ) )
) \/
(
forall (n: Z) (m: Z) (lA: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (lQ: (@list Z)) (i: Z)  (PreH1 : (i < ((2 * n ) + 4 ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (0 <= i)) (PreH7 : (i <= ((2 * n ) + 4 ))) (PreH8 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH9 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH10 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH11 : (lA = (Zeros ((n + 2 ))))) (PreH12 : (lBrow = (Zeros ((n + 2 ))))) (PreH13 : (lP = (Zeros ((n + 2 ))))) (PreH14 : (((@Zlength Z) (lQ)) = i)) (PreH15 : (lQ = (Zeros (i)))),
  TT && emp 
|--
  “ (((@Zlength Z) ((Zeros ((i + 1 ))))) = (i + 1 )) ”
  &&  “ (((@Zlength Z) (lA)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (lA)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (lA)) = (n + 2 )) ”
  &&  “ (((@app Z) (lQ) (((@cons Z) (0) ((@nil Z))))) = (Zeros ((i + 1 )))) ”
  &&  emp
).

Definition solver_entail_wit_4_split_goal_1 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (lQ: (@list Z)) (i: Z)  (PreH1 : (i < ((2 * n ) + 4 ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (0 <= i)) (PreH7 : (i <= ((2 * n ) + 4 ))) (PreH8 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH9 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH10 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH11 : (lA = (Zeros ((n + 2 ))))) (PreH12 : (lBrow = (Zeros ((n + 2 ))))) (PreH13 : (lP = (Zeros ((n + 2 ))))) (PreH14 : (((@Zlength Z) (lQ)) = i)) (PreH15 : (lQ = (Zeros (i)))),
  (((@Zlength Z) ((Zeros ((i + 1 ))))) = (i + 1 ))
.

Definition solver_entail_wit_4_split_goal_2 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (lQ: (@list Z)) (i: Z)  (PreH1 : (i < ((2 * n ) + 4 ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (0 <= i)) (PreH7 : (i <= ((2 * n ) + 4 ))) (PreH8 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH9 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH10 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH11 : (lA = (Zeros ((n + 2 ))))) (PreH12 : (lBrow = (Zeros ((n + 2 ))))) (PreH13 : (lP = (Zeros ((n + 2 ))))) (PreH14 : (((@Zlength Z) (lQ)) = i)) (PreH15 : (lQ = (Zeros (i)))),
  (((@Zlength Z) (lA)) = (n + 2 ))
.

Definition solver_entail_wit_4_split_goal_3 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (lQ: (@list Z)) (i: Z)  (PreH1 : (i < ((2 * n ) + 4 ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (0 <= i)) (PreH7 : (i <= ((2 * n ) + 4 ))) (PreH8 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH9 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH10 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH11 : (lA = (Zeros ((n + 2 ))))) (PreH12 : (lBrow = (Zeros ((n + 2 ))))) (PreH13 : (lP = (Zeros ((n + 2 ))))) (PreH14 : (((@Zlength Z) (lQ)) = i)) (PreH15 : (lQ = (Zeros (i)))),
  (((@Zlength Z) (lA)) = (n + 2 ))
.

Definition solver_entail_wit_4_split_goal_4 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (lQ: (@list Z)) (i: Z)  (PreH1 : (i < ((2 * n ) + 4 ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (0 <= i)) (PreH7 : (i <= ((2 * n ) + 4 ))) (PreH8 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH9 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH10 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH11 : (lA = (Zeros ((n + 2 ))))) (PreH12 : (lBrow = (Zeros ((n + 2 ))))) (PreH13 : (lP = (Zeros ((n + 2 ))))) (PreH14 : (((@Zlength Z) (lQ)) = i)) (PreH15 : (lQ = (Zeros (i)))),
  (((@Zlength Z) (lA)) = (n + 2 ))
.

Definition solver_entail_wit_4_split_goal_5 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (lQ: (@list Z)) (i: Z)  (PreH1 : (i < ((2 * n ) + 4 ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (0 <= i)) (PreH7 : (i <= ((2 * n ) + 4 ))) (PreH8 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH9 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH10 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH11 : (lA = (Zeros ((n + 2 ))))) (PreH12 : (lBrow = (Zeros ((n + 2 ))))) (PreH13 : (lP = (Zeros ((n + 2 ))))) (PreH14 : (((@Zlength Z) (lQ)) = i)) (PreH15 : (lQ = (Zeros (i)))),
  (((@app Z) (lQ) (((@cons Z) (0) ((@nil Z))))) = (Zeros ((i + 1 ))))
.

Definition solver_entail_wit_5 :=
(
forall (n: Z) (m: Z) (lA: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (lQ: (@list Z)) (i: Z) (A: Z) (Brow: Z) (P: Z) (Q: Z) (pow2: Z)  (PreH1 : (i >= ((2 * n ) + 4 ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (0 <= i)) (PreH7 : (i <= ((2 * n ) + 4 ))) (PreH8 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH9 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH10 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH11 : (lA = (Zeros ((n + 2 ))))) (PreH12 : (lBrow = (Zeros ((n + 2 ))))) (PreH13 : (lP = (Zeros ((n + 2 ))))) (PreH14 : (((@Zlength Z) (lQ)) = i)) (PreH15 : (lQ = (Zeros (i)))),
  (((pow2 + (0 * sizeof(INT64)))) # Int64  |-> (1 % ( m ) ))
  **  (Int64Array.undef_seg pow2 1 (n + 2 ) )
  **  (Int64Array.full A (n + 2 ) lA )
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  (Int64Array.full P (n + 2 ) lP )
  **  (Int64Array.full Q i lQ )
|--
  EX (lA_2: (@list Z))  (lBrow_2: (@list Z))  (lP_2: (@list Z))  (lQ_2: (@list Z))  (lpow2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 5000) ”
  &&  “ (10 <= m) ”
  &&  “ (m <= 1000000000) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= (n + 1 )) ”
  &&  “ (((@Zlength Z) (lA_2)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (lBrow_2)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (lP_2)) = (n + 2 )) ”
  &&  “ (lA_2 = (Zeros ((n + 2 )))) ”
  &&  “ (lBrow_2 = (Zeros ((n + 2 )))) ”
  &&  “ (lP_2 = (Zeros ((n + 2 )))) ”
  &&  “ (((@Zlength Z) (lQ_2)) = ((2 * n ) + 4 )) ”
  &&  “ (lQ_2 = (Zeros (((2 * n ) + 4 )))) ”
  &&  “ (((@Zlength Z) (lpow2)) = 1) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 1)) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m)))) ”
  &&  (Int64Array.full A (n + 2 ) lA_2 )
  **  (Int64Array.full Brow (n + 2 ) lBrow_2 )
  **  (Int64Array.full P (n + 2 ) lP_2 )
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ_2 )
  **  (Int64Array.full pow2 1 lpow2 )
  **  (Int64Array.undef_seg pow2 1 (n + 2 ) )
) \/
(
forall (n: Z) (m: Z) (lA: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (lQ: (@list Z)) (i: Z) (Q: Z) (pow2: Z)  (PreH1 : ((1 % ( m ) ) <= INT64_MAX)) (PreH2 : ((1 % ( m ) ) >= INT64_MIN)) (PreH3 : (i >= ((2 * n ) + 4 ))) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (10 <= m)) (PreH7 : (m <= 1000000000)) (PreH8 : (0 <= i)) (PreH9 : (i <= ((2 * n ) + 4 ))) (PreH10 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH11 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH12 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH13 : (lA = (Zeros ((n + 2 ))))) (PreH14 : (lBrow = (Zeros ((n + 2 ))))) (PreH15 : (lP = (Zeros ((n + 2 ))))) (PreH16 : (((@Zlength Z) (lQ)) = i)) (PreH17 : (lQ = (Zeros (i)))),
  (((pow2 + (0 * sizeof(INT64)))) # Int64  |-> (1 % ( m ) ))
  **  (Int64Array.full Q i lQ )
|--
  EX (lpow2: (@list Z)) ,
  “ (lP = (Zeros ((n + 2 )))) ”
  &&  “ (lBrow = (Zeros ((n + 2 )))) ”
  &&  “ (lA = (Zeros ((n + 2 )))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 5000) ”
  &&  “ (10 <= m) ”
  &&  “ (m <= 1000000000) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= (n + 1 )) ”
  &&  “ (((@Zlength Z) ((Zeros ((n + 2 ))))) = (n + 2 )) ”
  &&  “ (((@Zlength Z) ((Zeros ((n + 2 ))))) = (n + 2 )) ”
  &&  “ (((@Zlength Z) ((Zeros ((n + 2 ))))) = (n + 2 )) ”
  &&  “ (((@Zlength Z) ((Zeros (((2 * n ) + 4 ))))) = ((2 * n ) + 4 )) ”
  &&  “ (((@Zlength Z) (lpow2)) = 1) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 1)) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m)))) ”
  &&  (Int64Array.full Q ((2 * n ) + 4 ) (Zeros (((2 * n ) + 4 ))) )
  **  (Int64Array.full pow2 1 lpow2 )
).

Definition solver_entail_wit_6 :=
(
forall (n: Z) (m: Z) (lA: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (lQ: (@list Z)) (lpow2: (@list Z)) (i: Z) (A: Z) (Brow: Z) (P: Z) (Q: Z) (pow2: Z)  (PreH1 : (i <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= (n + 1 ))) (PreH8 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH9 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH10 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH11 : (lA = (Zeros ((n + 2 ))))) (PreH12 : (lBrow = (Zeros ((n + 2 ))))) (PreH13 : (lP = (Zeros ((n + 2 ))))) (PreH14 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH15 : (lQ = (Zeros (((2 * n ) + 4 ))))) (PreH16 : (((@Zlength Z) (lpow2)) = i)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))),
  (Int64Array.full pow2 (i + 1 ) ((@app Z) (lpow2) (((@cons Z) ((((Znth (i - 1 ) lpow2 0) * 2 ) % ( m ) )) ((@nil Z))))) )
  **  (Int64Array.undef_seg pow2 (i + 1 ) (n + 2 ) )
  **  (Int64Array.full A (n + 2 ) lA )
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  (Int64Array.full P (n + 2 ) lP )
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
|--
  EX (lA_2: (@list Z))  (lBrow_2: (@list Z))  (lP_2: (@list Z))  (lQ_2: (@list Z))  (lpow2_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 5000) ”
  &&  “ (10 <= m) ”
  &&  “ (m <= 1000000000) ”
  &&  “ (1 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= (n + 1 )) ”
  &&  “ (((@Zlength Z) (lA_2)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (lBrow_2)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (lP_2)) = (n + 2 )) ”
  &&  “ (lA_2 = (Zeros ((n + 2 )))) ”
  &&  “ (lBrow_2 = (Zeros ((n + 2 )))) ”
  &&  “ (lP_2 = (Zeros ((n + 2 )))) ”
  &&  “ (((@Zlength Z) (lQ_2)) = ((2 * n ) + 4 )) ”
  &&  “ (lQ_2 = (Zeros (((2 * n ) + 4 )))) ”
  &&  “ (((@Zlength Z) (lpow2_2)) = (i + 1 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> (((@Znth Z) (k) (lpow2_2) (0)) = (Pow2Mod (k) (m)))) ”
  &&  (Int64Array.full A (n + 2 ) lA_2 )
  **  (Int64Array.full Brow (n + 2 ) lBrow_2 )
  **  (Int64Array.full P (n + 2 ) lP_2 )
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ_2 )
  **  (Int64Array.full pow2 (i + 1 ) lpow2_2 )
  **  (Int64Array.undef_seg pow2 (i + 1 ) (n + 2 ) )
) \/
(
forall (n: Z) (m: Z) (lA: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (lQ: (@list Z)) (lpow2: (@list Z)) (i: Z)  (PreH1 : (i <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= (n + 1 ))) (PreH8 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH9 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH10 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH11 : (lA = (Zeros ((n + 2 ))))) (PreH12 : (lBrow = (Zeros ((n + 2 ))))) (PreH13 : (lP = (Zeros ((n + 2 ))))) (PreH14 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH15 : (lQ = (Zeros (((2 * n ) + 4 ))))) (PreH16 : (((@Zlength Z) (lpow2)) = i)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))),
  TT && emp 
|--
  “ forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> (((@Znth Z) (k) (((@app Z) (lpow2) (((@cons Z) ((((Znth (i - 1 ) lpow2 0) * 2 ) % ( m ) )) ((@nil Z)))))) (0)) = (Pow2Mod (k) (m)))) ”
  &&  “ (((@Zlength Z) (((@app Z) (lpow2) (((@cons Z) ((((Znth (i - 1 ) lpow2 0) * 2 ) % ( m ) )) ((@nil Z))))))) = (i + 1 )) ”
  &&  “ (((@Zlength Z) (lQ)) = ((2 * n ) + 4 )) ”
  &&  “ (((@Zlength Z) (lA)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (lA)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (lA)) = (n + 2 )) ”
  &&  emp
).

Definition solver_entail_wit_6_split_goal_1 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (lQ: (@list Z)) (lpow2: (@list Z)) (i: Z)  (PreH1 : (i <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= (n + 1 ))) (PreH8 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH9 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH10 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH11 : (lA = (Zeros ((n + 2 ))))) (PreH12 : (lBrow = (Zeros ((n + 2 ))))) (PreH13 : (lP = (Zeros ((n + 2 ))))) (PreH14 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH15 : (lQ = (Zeros (((2 * n ) + 4 ))))) (PreH16 : (((@Zlength Z) (lpow2)) = i)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))),
  forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> (((@Znth Z) (k) (((@app Z) (lpow2) (((@cons Z) ((((Znth (i - 1 ) lpow2 0) * 2 ) % ( m ) )) ((@nil Z)))))) (0)) = (Pow2Mod (k) (m))))
.

Definition solver_entail_wit_6_split_goal_2 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (lQ: (@list Z)) (lpow2: (@list Z)) (i: Z)  (PreH1 : (i <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= (n + 1 ))) (PreH8 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH9 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH10 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH11 : (lA = (Zeros ((n + 2 ))))) (PreH12 : (lBrow = (Zeros ((n + 2 ))))) (PreH13 : (lP = (Zeros ((n + 2 ))))) (PreH14 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH15 : (lQ = (Zeros (((2 * n ) + 4 ))))) (PreH16 : (((@Zlength Z) (lpow2)) = i)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))),
  (((@Zlength Z) (((@app Z) (lpow2) (((@cons Z) ((((Znth (i - 1 ) lpow2 0) * 2 ) % ( m ) )) ((@nil Z))))))) = (i + 1 ))
.

Definition solver_entail_wit_6_split_goal_3 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (lQ: (@list Z)) (lpow2: (@list Z)) (i: Z)  (PreH1 : (i <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= (n + 1 ))) (PreH8 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH9 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH10 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH11 : (lA = (Zeros ((n + 2 ))))) (PreH12 : (lBrow = (Zeros ((n + 2 ))))) (PreH13 : (lP = (Zeros ((n + 2 ))))) (PreH14 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH15 : (lQ = (Zeros (((2 * n ) + 4 ))))) (PreH16 : (((@Zlength Z) (lpow2)) = i)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))),
  (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))
.

Definition solver_entail_wit_6_split_goal_4 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (lQ: (@list Z)) (lpow2: (@list Z)) (i: Z)  (PreH1 : (i <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= (n + 1 ))) (PreH8 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH9 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH10 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH11 : (lA = (Zeros ((n + 2 ))))) (PreH12 : (lBrow = (Zeros ((n + 2 ))))) (PreH13 : (lP = (Zeros ((n + 2 ))))) (PreH14 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH15 : (lQ = (Zeros (((2 * n ) + 4 ))))) (PreH16 : (((@Zlength Z) (lpow2)) = i)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))),
  (((@Zlength Z) (lA)) = (n + 2 ))
.

Definition solver_entail_wit_6_split_goal_5 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (lQ: (@list Z)) (lpow2: (@list Z)) (i: Z)  (PreH1 : (i <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= (n + 1 ))) (PreH8 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH9 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH10 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH11 : (lA = (Zeros ((n + 2 ))))) (PreH12 : (lBrow = (Zeros ((n + 2 ))))) (PreH13 : (lP = (Zeros ((n + 2 ))))) (PreH14 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH15 : (lQ = (Zeros (((2 * n ) + 4 ))))) (PreH16 : (((@Zlength Z) (lpow2)) = i)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))),
  (((@Zlength Z) (lA)) = (n + 2 ))
.

Definition solver_entail_wit_6_split_goal_6 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (lQ: (@list Z)) (lpow2: (@list Z)) (i: Z)  (PreH1 : (i <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= (n + 1 ))) (PreH8 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH9 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH10 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH11 : (lA = (Zeros ((n + 2 ))))) (PreH12 : (lBrow = (Zeros ((n + 2 ))))) (PreH13 : (lP = (Zeros ((n + 2 ))))) (PreH14 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH15 : (lQ = (Zeros (((2 * n ) + 4 ))))) (PreH16 : (((@Zlength Z) (lpow2)) = i)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))),
  (((@Zlength Z) (lA)) = (n + 2 ))
.

Definition solver_entail_wit_7 :=
(
forall (n: Z) (m: Z) (lA: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (lQ: (@list Z)) (lpow2: (@list Z)) (i: Z) (A: Z) (Brow: Z) (P: Z) (Q: Z) (pow2: Z)  (PreH1 : (i > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= (n + 1 ))) (PreH8 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH9 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH10 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH11 : (lA = (Zeros ((n + 2 ))))) (PreH12 : (lBrow = (Zeros ((n + 2 ))))) (PreH13 : (lP = (Zeros ((n + 2 ))))) (PreH14 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH15 : (lQ = (Zeros (((2 * n ) + 4 ))))) (PreH16 : (((@Zlength Z) (lpow2)) = i)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))),
  (Int64Array.full A (n + 2 ) lA )
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  (Int64Array.full P (n + 2 ) lP )
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  (Int64Array.full pow2 i lpow2 )
  **  (Int64Array.undef_seg pow2 i (n + 2 ) )
|--
  EX (lA_2: (@list Z))  (lpow2_2: (@list Z))  (lQ_2: (@list Z))  (lBrow_2: (@list Z))  (lP_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 5000) ”
  &&  “ (10 <= m) ”
  &&  “ (m <= 1000000000) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= (n + 1 )) ”
  &&  “ (((@Zlength Z) (lA_2)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (lpow2_2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (lQ_2)) = ((2 * n ) + 4 )) ”
  &&  “ (((@Zlength Z) (lBrow_2)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (lP_2)) = (n + 2 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2_2) (0)) = (Pow2Mod (k) (m)))) ”
  &&  “ (lA_2 = (DPA (m) (n) ((1 - 1 )))) ”
  &&  “ (lQ_2 = (DPQ (m) (n) ((1 - 1 )))) ”
  &&  (Int64Array.full A (n + 2 ) lA_2 )
  **  (Int64Array.full pow2 (n + 1 ) lpow2_2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ_2 )
  **  (Int64Array.full Brow (n + 2 ) lBrow_2 )
  **  (Int64Array.full P (n + 2 ) lP_2 )
) \/
(
forall (n: Z) (m: Z) (lA: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (lQ: (@list Z)) (lpow2: (@list Z)) (i: Z) (pow2: Z)  (PreH1 : (i > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= (n + 1 ))) (PreH8 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH9 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH10 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH11 : (lA = (Zeros ((n + 2 ))))) (PreH12 : (lBrow = (Zeros ((n + 2 ))))) (PreH13 : (lP = (Zeros ((n + 2 ))))) (PreH14 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH15 : (lQ = (Zeros (((2 * n ) + 4 ))))) (PreH16 : (((@Zlength Z) (lpow2)) = i)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))),
  (Int64Array.full pow2 i lpow2 )
|--
  EX (lpow2_2: (@list Z)) ,
  “ (lQ = (DPQ (m) (n) ((1 - 1 )))) ”
  &&  “ (lA = (DPA (m) (n) ((1 - 1 )))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 5000) ”
  &&  “ (10 <= m) ”
  &&  “ (m <= 1000000000) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= (n + 1 )) ”
  &&  “ (((@Zlength Z) ((DPA (m) (n) ((1 - 1 ))))) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (lpow2_2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) ((DPQ (m) (n) ((1 - 1 ))))) = ((2 * n ) + 4 )) ”
  &&  “ (((@Zlength Z) (lBrow)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (lP)) = (n + 2 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2_2) (0)) = (Pow2Mod (k) (m)))) ”
  &&  (Int64Array.full pow2 (n + 1 ) lpow2_2 )
).

Definition solver_entail_wit_8 :=
(
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (i <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= (n + 1 ))) (PreH8 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH9 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH10 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH11 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH12 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH14 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH15 : (lQ = (DPQ (m) (n) ((i - 1 ))))),
  (Int64Array.full A (n + 2 ) lA )
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  (Int64Array.full P (n + 2 ) lP )
|--
  EX (lA_2: (@list Z))  (lpow2_2: (@list Z))  (lQ_2: (@list Z))  (lBrow_2: (@list Z))  (lP_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 5000) ”
  &&  “ (10 <= m) ”
  &&  “ (m <= 1000000000) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= i) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 < m) ”
  &&  “ (((@Zlength Z) (lA_2)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (lpow2_2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (lQ_2)) = ((2 * n ) + 4 )) ”
  &&  “ (((@Zlength Z) (lBrow_2)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (lP_2)) = (n + 2 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2_2) (0)) = (Pow2Mod (k) (m)))) ”
  &&  “ (lA_2 = (DPA (m) (n) ((i - 1 )))) ”
  &&  “ (lQ_2 = (DPQ (m) (n) ((i - 1 )))) ”
  &&  “ (0 = (RowBlocked (m) (n) (i) ((1 - 1 )))) ”
  &&  “ forall (jj : Z), (((1 <= jj) /\ (jj < 1)) -> (((@Znth Z) (jj) (lBrow_2) (0)) = (RowBrow (m) (n) (i) (jj)))) ”
  &&  (Int64Array.full A (n + 2 ) lA_2 )
  **  (Int64Array.full pow2 (n + 1 ) lpow2_2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ_2 )
  **  (Int64Array.full Brow (n + 2 ) lBrow_2 )
  **  (Int64Array.full P (n + 2 ) lP_2 )
) \/
(
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z)  (PreH1 : (i <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= (n + 1 ))) (PreH8 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH9 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH10 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH11 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH12 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH14 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH15 : (lQ = (DPQ (m) (n) ((i - 1 ))))),
  TT && emp 
|--
  “ forall (jj : Z), (((1 <= jj) /\ (jj < 1)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj)))) ”
  &&  “ (0 = (RowBlocked (m) (n) (i) ((1 - 1 )))) ”
  &&  “ (((@Zlength Z) (lQ)) = ((2 * n ) + 4 )) ”
  &&  “ (((@Zlength Z) (lA)) = (n + 2 )) ”
  &&  emp
).

Definition solver_entail_wit_8_split_goal_1 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z)  (PreH1 : (i <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= (n + 1 ))) (PreH8 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH9 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH10 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH11 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH12 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH14 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH15 : (lQ = (DPQ (m) (n) ((i - 1 ))))),
  forall (jj : Z), (((1 <= jj) /\ (jj < 1)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))
.

Definition solver_entail_wit_8_split_goal_2 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z)  (PreH1 : (i <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= (n + 1 ))) (PreH8 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH9 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH10 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH11 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH12 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH14 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH15 : (lQ = (DPQ (m) (n) ((i - 1 ))))),
  (0 = (RowBlocked (m) (n) (i) ((1 - 1 ))))
.

Definition solver_entail_wit_8_split_goal_3 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z)  (PreH1 : (i <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= (n + 1 ))) (PreH8 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH9 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH10 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH11 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH12 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH14 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH15 : (lQ = (DPQ (m) (n) ((i - 1 ))))),
  (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))
.

Definition solver_entail_wit_8_split_goal_4 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z)  (PreH1 : (i <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= (n + 1 ))) (PreH8 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH9 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH10 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH11 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH12 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH14 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH15 : (lQ = (DPQ (m) (n) ((i - 1 ))))),
  (((@Zlength Z) (lA)) = (n + 2 ))
.

Definition solver_entail_wit_9 :=
(
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= 1)) (PreH2 : (j < i)) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (10 <= m)) (PreH6 : (m <= 1000000000)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (1 <= j)) (PreH10 : (j <= i)) (PreH11 : (0 <= blocked)) (PreH12 : (blocked < m)) (PreH13 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH14 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH15 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH16 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH17 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH19 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH20 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH21 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH22 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  ((( &( "Lmax" ) )) # Int  |-> ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))
  **  ((( &( "z0" ) )) # Int  |-> ((((i - j ) + j ) + 2 ) ÷ 2 ))
  **  ((( &( "w" ) )) # Int64  |-> (1 % ( m ) ))
  **  ((( &( "d" ) )) # Int  |-> (i - j ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ (0 <= ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) )) ”
  &&  “ (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < (n + 1 )) ”
  &&  “ (blocked <= INT64_MAX) ”
  &&  “ (m <= INT64_MAX) ”
  &&  “ ((1 % ( m ) ) <= INT64_MAX) ”
  &&  “ (blocked >= INT64_MIN) ”
  &&  “ (m >= INT64_MIN) ”
  &&  “ ((1 % ( m ) ) >= INT64_MIN) ”
  &&  “ (j <= INT_MAX) ”
  &&  “ (i <= INT_MAX) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ ((i - j ) <= INT_MAX) ”
  &&  “ (((((i - j ) + j ) + 2 ) ÷ 2 ) <= INT_MAX) ”
  &&  “ (j >= INT_MIN) ”
  &&  “ (i >= INT_MIN) ”
  &&  “ (n >= INT_MIN) ”
  &&  “ ((i - j ) >= INT_MIN) ”
  &&  “ (((((i - j ) + j ) + 2 ) ÷ 2 ) >= INT_MIN) ”
  &&  “ (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= 1) ”
  &&  “ (j < i) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 5000) ”
  &&  “ (10 <= m) ”
  &&  “ (m <= 1000000000) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (1 <= j) ”
  &&  “ (j <= i) ”
  &&  “ (0 <= blocked) ”
  &&  “ (blocked < m) ”
  &&  “ (((@Zlength Z) (lA)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (lpow2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (lQ)) = ((2 * n ) + 4 )) ”
  &&  “ (((@Zlength Z) (lBrow)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (lP)) = (n + 2 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m)))) ”
  &&  “ (lA = (DPA (m) (n) ((i - 1 )))) ”
  &&  “ (lQ = (DPQ (m) (n) ((i - 1 )))) ”
  &&  “ (blocked = (RowBlocked (m) (n) (i) ((j - 1 )))) ”
  &&  “ forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj)))) ”
  &&  ((( &( "Lmax" ) )) # Int  |-> ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))
  **  ((( &( "z0" ) )) # Int  |-> ((((i - j ) + j ) + 2 ) ÷ 2 ))
  **  ((( &( "w" ) )) # Int64  |-> (1 % ( m ) ))
  **  ((( &( "d" ) )) # Int  |-> (i - j ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
) \/
(
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z)  (PreH1 : (blocked <= INT64_MAX)) (PreH2 : (m <= INT64_MAX)) (PreH3 : ((1 % ( m ) ) <= INT64_MAX)) (PreH4 : (blocked >= INT64_MIN)) (PreH5 : (m >= INT64_MIN)) (PreH6 : ((1 % ( m ) ) >= INT64_MIN)) (PreH7 : (j <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : ((i - j ) <= INT_MAX)) (PreH11 : (((((i - j ) + j ) + 2 ) ÷ 2 ) <= INT_MAX)) (PreH12 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) <= INT_MAX)) (PreH13 : (j >= INT_MIN)) (PreH14 : (i >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : ((i - j ) >= INT_MIN)) (PreH17 : (((((i - j ) + j ) + 2 ) ÷ 2 ) >= INT_MIN)) (PreH18 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= INT_MIN)) (PreH19 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= 1)) (PreH20 : (j < i)) (PreH21 : (1 <= n)) (PreH22 : (n <= 5000)) (PreH23 : (10 <= m)) (PreH24 : (m <= 1000000000)) (PreH25 : (1 <= i)) (PreH26 : (i <= n)) (PreH27 : (1 <= j)) (PreH28 : (j <= i)) (PreH29 : (0 <= blocked)) (PreH30 : (blocked < m)) (PreH31 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH32 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH33 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH34 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH35 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH36 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH37 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH38 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH39 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH40 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  TT && emp 
|--
  “ (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < (n + 1 )) ”
  &&  emp
).

Definition solver_entail_wit_9_split_goal_1 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z)  (PreH1 : (blocked <= INT64_MAX)) (PreH2 : (m <= INT64_MAX)) (PreH3 : ((1 % ( m ) ) <= INT64_MAX)) (PreH4 : (blocked >= INT64_MIN)) (PreH5 : (m >= INT64_MIN)) (PreH6 : ((1 % ( m ) ) >= INT64_MIN)) (PreH7 : (j <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : ((i - j ) <= INT_MAX)) (PreH11 : (((((i - j ) + j ) + 2 ) ÷ 2 ) <= INT_MAX)) (PreH12 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) <= INT_MAX)) (PreH13 : (j >= INT_MIN)) (PreH14 : (i >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : ((i - j ) >= INT_MIN)) (PreH17 : (((((i - j ) + j ) + 2 ) ÷ 2 ) >= INT_MIN)) (PreH18 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= INT_MIN)) (PreH19 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= 1)) (PreH20 : (j < i)) (PreH21 : (1 <= n)) (PreH22 : (n <= 5000)) (PreH23 : (10 <= m)) (PreH24 : (m <= 1000000000)) (PreH25 : (1 <= i)) (PreH26 : (i <= n)) (PreH27 : (1 <= j)) (PreH28 : (j <= i)) (PreH29 : (0 <= blocked)) (PreH30 : (blocked < m)) (PreH31 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH32 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH33 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH34 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH35 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH36 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH37 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH38 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH39 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH40 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < (n + 1 ))
.

Definition solver_entail_wit_10_1 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : ((((i - j ) - j ) - 1 ) >= 0)) (PreH2 : (0 <= ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))) (PreH3 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < (n + 1 ))) (PreH4 : (blocked <= INT64_MAX)) (PreH5 : (m <= INT64_MAX)) (PreH6 : ((1 % ( m ) ) <= INT64_MAX)) (PreH7 : (blocked >= INT64_MIN)) (PreH8 : (m >= INT64_MIN)) (PreH9 : ((1 % ( m ) ) >= INT64_MIN)) (PreH10 : (j <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : ((i - j ) <= INT_MAX)) (PreH14 : (((((i - j ) + j ) + 2 ) ÷ 2 ) <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : ((i - j ) >= INT_MIN)) (PreH19 : (((((i - j ) + j ) + 2 ) ÷ 2 ) >= INT_MIN)) (PreH20 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= 1)) (PreH21 : (j < i)) (PreH22 : (1 <= n)) (PreH23 : (n <= 5000)) (PreH24 : (10 <= m)) (PreH25 : (m <= 1000000000)) (PreH26 : (1 <= i)) (PreH27 : (i <= n)) (PreH28 : (1 <= j)) (PreH29 : (j <= i)) (PreH30 : (0 <= blocked)) (PreH31 : (blocked < m)) (PreH32 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH33 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH34 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH35 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH36 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH37 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH38 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH39 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH40 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH41 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  ((( &( "D" ) )) # Int  |-> (((i - j ) - j ) - 1 ))
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  ((( &( "Lmax" ) )) # Int  |-> ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))
  **  ((( &( "z0" ) )) # Int  |-> ((((i - j ) + j ) + 2 ) ÷ 2 ))
  **  ((( &( "w" ) )) # Int64  |-> (((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ))
  **  ((( &( "d" ) )) # Int  |-> (i - j ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ (0 <= (((i - j ) - j ) - 1 )) ”
  &&  “ ((((i - j ) - j ) - 1 ) < ((2 * n ) + 4 )) ”
  &&  “ ((((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) <= INT64_MAX) ”
  &&  “ ((((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) >= INT64_MIN) ”
  &&  “ (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) <= INT_MAX) ”
  &&  “ (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= INT_MIN) ”
  &&  “ ((((i - j ) - j ) - 1 ) >= 0) ”
  &&  “ (0 <= ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) )) ”
  &&  “ (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < (n + 1 )) ”
  &&  “ (blocked <= INT64_MAX) ”
  &&  “ (m <= INT64_MAX) ”
  &&  “ ((1 % ( m ) ) <= INT64_MAX) ”
  &&  “ (blocked >= INT64_MIN) ”
  &&  “ (m >= INT64_MIN) ”
  &&  “ ((1 % ( m ) ) >= INT64_MIN) ”
  &&  “ (j <= INT_MAX) ”
  &&  “ (i <= INT_MAX) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ ((i - j ) <= INT_MAX) ”
  &&  “ (((((i - j ) + j ) + 2 ) ÷ 2 ) <= INT_MAX) ”
  &&  “ (j >= INT_MIN) ”
  &&  “ (i >= INT_MIN) ”
  &&  “ (n >= INT_MIN) ”
  &&  “ ((i - j ) >= INT_MIN) ”
  &&  “ (((((i - j ) + j ) + 2 ) ÷ 2 ) >= INT_MIN) ”
  &&  “ (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= 1) ”
  &&  “ (j < i) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 5000) ”
  &&  “ (10 <= m) ”
  &&  “ (m <= 1000000000) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (1 <= j) ”
  &&  “ (j <= i) ”
  &&  “ (0 <= blocked) ”
  &&  “ (blocked < m) ”
  &&  “ (((@Zlength Z) (lA)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (lpow2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (lQ)) = ((2 * n ) + 4 )) ”
  &&  “ (((@Zlength Z) (lBrow)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (lP)) = (n + 2 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m)))) ”
  &&  “ (lA = (DPA (m) (n) ((i - 1 )))) ”
  &&  “ (lQ = (DPQ (m) (n) ((i - 1 )))) ”
  &&  “ (blocked = (RowBlocked (m) (n) (i) ((j - 1 )))) ”
  &&  “ forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj)))) ”
  &&  ((( &( "D" ) )) # Int  |-> (((i - j ) - j ) - 1 ))
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  ((( &( "Lmax" ) )) # Int  |-> ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))
  **  ((( &( "z0" ) )) # Int  |-> ((((i - j ) + j ) + 2 ) ÷ 2 ))
  **  ((( &( "w" ) )) # Int64  |-> (((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ))
  **  ((( &( "d" ) )) # Int  |-> (i - j ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
.

Definition solver_entail_wit_10_2 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : ((((i - j ) - j ) - 1 ) >= 0)) (PreH2 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < 1)) (PreH3 : (j < i)) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (10 <= m)) (PreH7 : (m <= 1000000000)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (1 <= j)) (PreH11 : (j <= i)) (PreH12 : (0 <= blocked)) (PreH13 : (blocked < m)) (PreH14 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH15 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH16 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH17 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH18 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH20 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH21 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH22 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH23 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  ((( &( "D" ) )) # Int  |-> (((i - j ) - j ) - 1 ))
  **  ((( &( "Lmax" ) )) # Int  |-> ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))
  **  ((( &( "z0" ) )) # Int  |-> ((((i - j ) + j ) + 2 ) ÷ 2 ))
  **  ((( &( "w" ) )) # Int64  |-> (1 % ( m ) ))
  **  ((( &( "d" ) )) # Int  |-> (i - j ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ (0 <= (((i - j ) - j ) - 1 )) ”
  &&  “ ((((i - j ) - j ) - 1 ) < ((2 * n ) + 4 )) ”
  &&  “ (blocked <= INT64_MAX) ”
  &&  “ (m <= INT64_MAX) ”
  &&  “ ((1 % ( m ) ) <= INT64_MAX) ”
  &&  “ (blocked >= INT64_MIN) ”
  &&  “ (m >= INT64_MIN) ”
  &&  “ ((1 % ( m ) ) >= INT64_MIN) ”
  &&  “ (j <= INT_MAX) ”
  &&  “ (i <= INT_MAX) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ ((i - j ) <= INT_MAX) ”
  &&  “ (((((i - j ) + j ) + 2 ) ÷ 2 ) <= INT_MAX) ”
  &&  “ (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) <= INT_MAX) ”
  &&  “ (j >= INT_MIN) ”
  &&  “ (i >= INT_MIN) ”
  &&  “ (n >= INT_MIN) ”
  &&  “ ((i - j ) >= INT_MIN) ”
  &&  “ (((((i - j ) + j ) + 2 ) ÷ 2 ) >= INT_MIN) ”
  &&  “ (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= INT_MIN) ”
  &&  “ ((((i - j ) - j ) - 1 ) >= 0) ”
  &&  “ (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < 1) ”
  &&  “ (j < i) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 5000) ”
  &&  “ (10 <= m) ”
  &&  “ (m <= 1000000000) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (1 <= j) ”
  &&  “ (j <= i) ”
  &&  “ (0 <= blocked) ”
  &&  “ (blocked < m) ”
  &&  “ (((@Zlength Z) (lA)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (lpow2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (lQ)) = ((2 * n ) + 4 )) ”
  &&  “ (((@Zlength Z) (lBrow)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (lP)) = (n + 2 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m)))) ”
  &&  “ (lA = (DPA (m) (n) ((i - 1 )))) ”
  &&  “ (lQ = (DPQ (m) (n) ((i - 1 )))) ”
  &&  “ (blocked = (RowBlocked (m) (n) (i) ((j - 1 )))) ”
  &&  “ forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj)))) ”
  &&  ((( &( "D" ) )) # Int  |-> (((i - j ) - j ) - 1 ))
  **  ((( &( "Lmax" ) )) # Int  |-> ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))
  **  ((( &( "z0" ) )) # Int  |-> ((((i - j ) + j ) + 2 ) ÷ 2 ))
  **  ((( &( "w" ) )) # Int64  |-> (1 % ( m ) ))
  **  ((( &( "d" ) )) # Int  |-> (i - j ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "blocked" ) )) # Int64  |-> blocked)
  **  ((( &( "A" ) )) # Ptr  |-> A)
  **  (Int64Array.full A (n + 2 ) lA )
  **  ((( &( "pow2" ) )) # Ptr  |-> pow2)
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  ((( &( "Q" ) )) # Ptr  |-> Q)
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  ((( &( "Brow" ) )) # Ptr  |-> Brow)
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  ((( &( "P" ) )) # Ptr  |-> P)
  **  (Int64Array.full P (n + 2 ) lP )
.

Definition solver_entail_wit_11_1 :=
(
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (0 <= (((i - j ) - j ) - 1 ))) (PreH2 : ((((i - j ) - j ) - 1 ) < ((2 * n ) + 4 ))) (PreH3 : ((((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) <= INT64_MAX)) (PreH4 : ((((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) >= INT64_MIN)) (PreH5 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) <= INT_MAX)) (PreH6 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= INT_MIN)) (PreH7 : ((((i - j ) - j ) - 1 ) >= 0)) (PreH8 : (0 <= ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))) (PreH9 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < (n + 1 ))) (PreH10 : (blocked <= INT64_MAX)) (PreH11 : (m <= INT64_MAX)) (PreH12 : ((1 % ( m ) ) <= INT64_MAX)) (PreH13 : (blocked >= INT64_MIN)) (PreH14 : (m >= INT64_MIN)) (PreH15 : ((1 % ( m ) ) >= INT64_MIN)) (PreH16 : (j <= INT_MAX)) (PreH17 : (i <= INT_MAX)) (PreH18 : (n <= INT_MAX)) (PreH19 : ((i - j ) <= INT_MAX)) (PreH20 : (((((i - j ) + j ) + 2 ) ÷ 2 ) <= INT_MAX)) (PreH21 : (j >= INT_MIN)) (PreH22 : (i >= INT_MIN)) (PreH23 : (n >= INT_MIN)) (PreH24 : ((i - j ) >= INT_MIN)) (PreH25 : (((((i - j ) + j ) + 2 ) ÷ 2 ) >= INT_MIN)) (PreH26 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= 1)) (PreH27 : (j < i)) (PreH28 : (1 <= n)) (PreH29 : (n <= 5000)) (PreH30 : (10 <= m)) (PreH31 : (m <= 1000000000)) (PreH32 : (1 <= i)) (PreH33 : (i <= n)) (PreH34 : (1 <= j)) (PreH35 : (j <= i)) (PreH36 : (0 <= blocked)) (PreH37 : (blocked < m)) (PreH38 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH39 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH40 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH41 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH42 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH43 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH44 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH45 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH46 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH47 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (Int64Array.full Brow (n + 2 ) ((@replace_Znth Z) (j) ((((Znth j lA 0) * (((((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) + (Znth (((i - j ) - j ) - 1 ) lQ 0) ) % ( m ) ) ) % ( m ) )) (lBrow)) )
  **  (Int64Array.full A (n + 2 ) lA )
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  (Int64Array.full P (n + 2 ) lP )
|--
  EX (lA_2: (@list Z))  (lpow2_2: (@list Z))  (lQ_2: (@list Z))  (lBrow_2: (@list Z))  (lP_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 5000) ”
  &&  “ (10 <= m) ”
  &&  “ (m <= 1000000000) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (1 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= i) ”
  &&  “ (0 <= ((blocked + (Znth j ((@replace_Znth Z) (j) ((((Znth j lA 0) * (((((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) + (Znth (((i - j ) - j ) - 1 ) lQ 0) ) % ( m ) ) ) % ( m ) )) (lBrow)) 0) ) % ( m ) )) ”
  &&  “ (((blocked + (Znth j ((@replace_Znth Z) (j) ((((Znth j lA 0) * (((((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) + (Znth (((i - j ) - j ) - 1 ) lQ 0) ) % ( m ) ) ) % ( m ) )) (lBrow)) 0) ) % ( m ) ) < m) ”
  &&  “ (((@Zlength Z) (lA_2)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (lpow2_2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (lQ_2)) = ((2 * n ) + 4 )) ”
  &&  “ (((@Zlength Z) (lBrow_2)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (lP_2)) = (n + 2 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2_2) (0)) = (Pow2Mod (k) (m)))) ”
  &&  “ (lA_2 = (DPA (m) (n) ((i - 1 )))) ”
  &&  “ (lQ_2 = (DPQ (m) (n) ((i - 1 )))) ”
  &&  “ (((blocked + (Znth j ((@replace_Znth Z) (j) ((((Znth j lA 0) * (((((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) + (Znth (((i - j ) - j ) - 1 ) lQ 0) ) % ( m ) ) ) % ( m ) )) (lBrow)) 0) ) % ( m ) ) = (RowBlocked (m) (n) (i) (((j + 1 ) - 1 )))) ”
  &&  “ forall (jj : Z), (((1 <= jj) /\ (jj < (j + 1 ))) -> (((@Znth Z) (jj) (lBrow_2) (0)) = (RowBrow (m) (n) (i) (jj)))) ”
  &&  (Int64Array.full A (n + 2 ) lA_2 )
  **  (Int64Array.full pow2 (n + 1 ) lpow2_2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ_2 )
  **  (Int64Array.full Brow (n + 2 ) lBrow_2 )
  **  (Int64Array.full P (n + 2 ) lP_2 )
) \/
(
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z)  (PreH1 : (0 <= (((i - j ) - j ) - 1 ))) (PreH2 : ((((i - j ) - j ) - 1 ) < ((2 * n ) + 4 ))) (PreH3 : ((((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) <= INT64_MAX)) (PreH4 : ((((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) >= INT64_MIN)) (PreH5 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) <= INT_MAX)) (PreH6 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= INT_MIN)) (PreH7 : ((((i - j ) - j ) - 1 ) >= 0)) (PreH8 : (0 <= ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))) (PreH9 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < (n + 1 ))) (PreH10 : (blocked <= INT64_MAX)) (PreH11 : (m <= INT64_MAX)) (PreH12 : ((1 % ( m ) ) <= INT64_MAX)) (PreH13 : (blocked >= INT64_MIN)) (PreH14 : (m >= INT64_MIN)) (PreH15 : ((1 % ( m ) ) >= INT64_MIN)) (PreH16 : (j <= INT_MAX)) (PreH17 : (i <= INT_MAX)) (PreH18 : (n <= INT_MAX)) (PreH19 : ((i - j ) <= INT_MAX)) (PreH20 : (((((i - j ) + j ) + 2 ) ÷ 2 ) <= INT_MAX)) (PreH21 : (j >= INT_MIN)) (PreH22 : (i >= INT_MIN)) (PreH23 : (n >= INT_MIN)) (PreH24 : ((i - j ) >= INT_MIN)) (PreH25 : (((((i - j ) + j ) + 2 ) ÷ 2 ) >= INT_MIN)) (PreH26 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= 1)) (PreH27 : (j < i)) (PreH28 : (1 <= n)) (PreH29 : (n <= 5000)) (PreH30 : (10 <= m)) (PreH31 : (m <= 1000000000)) (PreH32 : (1 <= i)) (PreH33 : (i <= n)) (PreH34 : (1 <= j)) (PreH35 : (j <= i)) (PreH36 : (0 <= blocked)) (PreH37 : (blocked < m)) (PreH38 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH39 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH40 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH41 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH42 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH43 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH44 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH45 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH46 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH47 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  TT && emp 
|--
  “ forall (jj : Z), (((1 <= jj) /\ (jj < (j + 1 ))) -> (((@Znth Z) (jj) (((@replace_Znth Z) (j) ((((Znth j lA 0) * (((((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) + (Znth (((i - j ) - j ) - 1 ) lQ 0) ) % ( m ) ) ) % ( m ) )) (lBrow))) (0)) = (RowBrow (m) (n) (i) (jj)))) ”
  &&  “ (((blocked + (Znth j ((@replace_Znth Z) (j) ((((Znth j lA 0) * (((((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) + (Znth (((i - j ) - j ) - 1 ) lQ 0) ) % ( m ) ) ) % ( m ) )) (lBrow)) 0) ) % ( m ) ) = (RowBlocked (m) (n) (i) (((j + 1 ) - 1 )))) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (j) ((((Znth j lA 0) * (((((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) + (Znth (((i - j ) - j ) - 1 ) lQ 0) ) % ( m ) ) ) % ( m ) )) (lBrow)))) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (lQ)) = ((2 * n ) + 4 )) ”
  &&  “ (((@Zlength Z) (lA)) = (n + 2 )) ”
  &&  “ (((blocked + (Znth j ((@replace_Znth Z) (j) ((((Znth j lA 0) * (((((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) + (Znth (((i - j ) - j ) - 1 ) lQ 0) ) % ( m ) ) ) % ( m ) )) (lBrow)) 0) ) % ( m ) ) < m) ”
  &&  “ (0 <= ((blocked + (Znth j ((@replace_Znth Z) (j) ((((Znth j lA 0) * (((((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) + (Znth (((i - j ) - j ) - 1 ) lQ 0) ) % ( m ) ) ) % ( m ) )) (lBrow)) 0) ) % ( m ) )) ”
  &&  emp
).

Definition solver_entail_wit_11_1_split_goal_1 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z)  (PreH1 : (0 <= (((i - j ) - j ) - 1 ))) (PreH2 : ((((i - j ) - j ) - 1 ) < ((2 * n ) + 4 ))) (PreH3 : ((((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) <= INT64_MAX)) (PreH4 : ((((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) >= INT64_MIN)) (PreH5 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) <= INT_MAX)) (PreH6 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= INT_MIN)) (PreH7 : ((((i - j ) - j ) - 1 ) >= 0)) (PreH8 : (0 <= ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))) (PreH9 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < (n + 1 ))) (PreH10 : (blocked <= INT64_MAX)) (PreH11 : (m <= INT64_MAX)) (PreH12 : ((1 % ( m ) ) <= INT64_MAX)) (PreH13 : (blocked >= INT64_MIN)) (PreH14 : (m >= INT64_MIN)) (PreH15 : ((1 % ( m ) ) >= INT64_MIN)) (PreH16 : (j <= INT_MAX)) (PreH17 : (i <= INT_MAX)) (PreH18 : (n <= INT_MAX)) (PreH19 : ((i - j ) <= INT_MAX)) (PreH20 : (((((i - j ) + j ) + 2 ) ÷ 2 ) <= INT_MAX)) (PreH21 : (j >= INT_MIN)) (PreH22 : (i >= INT_MIN)) (PreH23 : (n >= INT_MIN)) (PreH24 : ((i - j ) >= INT_MIN)) (PreH25 : (((((i - j ) + j ) + 2 ) ÷ 2 ) >= INT_MIN)) (PreH26 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= 1)) (PreH27 : (j < i)) (PreH28 : (1 <= n)) (PreH29 : (n <= 5000)) (PreH30 : (10 <= m)) (PreH31 : (m <= 1000000000)) (PreH32 : (1 <= i)) (PreH33 : (i <= n)) (PreH34 : (1 <= j)) (PreH35 : (j <= i)) (PreH36 : (0 <= blocked)) (PreH37 : (blocked < m)) (PreH38 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH39 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH40 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH41 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH42 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH43 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH44 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH45 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH46 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH47 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  forall (jj : Z), (((1 <= jj) /\ (jj < (j + 1 ))) -> (((@Znth Z) (jj) (((@replace_Znth Z) (j) ((((Znth j lA 0) * (((((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) + (Znth (((i - j ) - j ) - 1 ) lQ 0) ) % ( m ) ) ) % ( m ) )) (lBrow))) (0)) = (RowBrow (m) (n) (i) (jj))))
.

Definition solver_entail_wit_11_1_split_goal_2 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z)  (PreH1 : (0 <= (((i - j ) - j ) - 1 ))) (PreH2 : ((((i - j ) - j ) - 1 ) < ((2 * n ) + 4 ))) (PreH3 : ((((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) <= INT64_MAX)) (PreH4 : ((((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) >= INT64_MIN)) (PreH5 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) <= INT_MAX)) (PreH6 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= INT_MIN)) (PreH7 : ((((i - j ) - j ) - 1 ) >= 0)) (PreH8 : (0 <= ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))) (PreH9 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < (n + 1 ))) (PreH10 : (blocked <= INT64_MAX)) (PreH11 : (m <= INT64_MAX)) (PreH12 : ((1 % ( m ) ) <= INT64_MAX)) (PreH13 : (blocked >= INT64_MIN)) (PreH14 : (m >= INT64_MIN)) (PreH15 : ((1 % ( m ) ) >= INT64_MIN)) (PreH16 : (j <= INT_MAX)) (PreH17 : (i <= INT_MAX)) (PreH18 : (n <= INT_MAX)) (PreH19 : ((i - j ) <= INT_MAX)) (PreH20 : (((((i - j ) + j ) + 2 ) ÷ 2 ) <= INT_MAX)) (PreH21 : (j >= INT_MIN)) (PreH22 : (i >= INT_MIN)) (PreH23 : (n >= INT_MIN)) (PreH24 : ((i - j ) >= INT_MIN)) (PreH25 : (((((i - j ) + j ) + 2 ) ÷ 2 ) >= INT_MIN)) (PreH26 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= 1)) (PreH27 : (j < i)) (PreH28 : (1 <= n)) (PreH29 : (n <= 5000)) (PreH30 : (10 <= m)) (PreH31 : (m <= 1000000000)) (PreH32 : (1 <= i)) (PreH33 : (i <= n)) (PreH34 : (1 <= j)) (PreH35 : (j <= i)) (PreH36 : (0 <= blocked)) (PreH37 : (blocked < m)) (PreH38 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH39 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH40 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH41 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH42 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH43 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH44 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH45 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH46 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH47 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (((blocked + (Znth j ((@replace_Znth Z) (j) ((((Znth j lA 0) * (((((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) + (Znth (((i - j ) - j ) - 1 ) lQ 0) ) % ( m ) ) ) % ( m ) )) (lBrow)) 0) ) % ( m ) ) = (RowBlocked (m) (n) (i) (((j + 1 ) - 1 ))))
.

Definition solver_entail_wit_11_1_split_goal_3 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z)  (PreH1 : (0 <= (((i - j ) - j ) - 1 ))) (PreH2 : ((((i - j ) - j ) - 1 ) < ((2 * n ) + 4 ))) (PreH3 : ((((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) <= INT64_MAX)) (PreH4 : ((((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) >= INT64_MIN)) (PreH5 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) <= INT_MAX)) (PreH6 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= INT_MIN)) (PreH7 : ((((i - j ) - j ) - 1 ) >= 0)) (PreH8 : (0 <= ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))) (PreH9 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < (n + 1 ))) (PreH10 : (blocked <= INT64_MAX)) (PreH11 : (m <= INT64_MAX)) (PreH12 : ((1 % ( m ) ) <= INT64_MAX)) (PreH13 : (blocked >= INT64_MIN)) (PreH14 : (m >= INT64_MIN)) (PreH15 : ((1 % ( m ) ) >= INT64_MIN)) (PreH16 : (j <= INT_MAX)) (PreH17 : (i <= INT_MAX)) (PreH18 : (n <= INT_MAX)) (PreH19 : ((i - j ) <= INT_MAX)) (PreH20 : (((((i - j ) + j ) + 2 ) ÷ 2 ) <= INT_MAX)) (PreH21 : (j >= INT_MIN)) (PreH22 : (i >= INT_MIN)) (PreH23 : (n >= INT_MIN)) (PreH24 : ((i - j ) >= INT_MIN)) (PreH25 : (((((i - j ) + j ) + 2 ) ÷ 2 ) >= INT_MIN)) (PreH26 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= 1)) (PreH27 : (j < i)) (PreH28 : (1 <= n)) (PreH29 : (n <= 5000)) (PreH30 : (10 <= m)) (PreH31 : (m <= 1000000000)) (PreH32 : (1 <= i)) (PreH33 : (i <= n)) (PreH34 : (1 <= j)) (PreH35 : (j <= i)) (PreH36 : (0 <= blocked)) (PreH37 : (blocked < m)) (PreH38 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH39 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH40 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH41 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH42 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH43 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH44 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH45 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH46 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH47 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (((@Zlength Z) (((@replace_Znth Z) (j) ((((Znth j lA 0) * (((((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) + (Znth (((i - j ) - j ) - 1 ) lQ 0) ) % ( m ) ) ) % ( m ) )) (lBrow)))) = (n + 2 ))
.

Definition solver_entail_wit_11_1_split_goal_4 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z)  (PreH1 : (0 <= (((i - j ) - j ) - 1 ))) (PreH2 : ((((i - j ) - j ) - 1 ) < ((2 * n ) + 4 ))) (PreH3 : ((((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) <= INT64_MAX)) (PreH4 : ((((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) >= INT64_MIN)) (PreH5 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) <= INT_MAX)) (PreH6 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= INT_MIN)) (PreH7 : ((((i - j ) - j ) - 1 ) >= 0)) (PreH8 : (0 <= ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))) (PreH9 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < (n + 1 ))) (PreH10 : (blocked <= INT64_MAX)) (PreH11 : (m <= INT64_MAX)) (PreH12 : ((1 % ( m ) ) <= INT64_MAX)) (PreH13 : (blocked >= INT64_MIN)) (PreH14 : (m >= INT64_MIN)) (PreH15 : ((1 % ( m ) ) >= INT64_MIN)) (PreH16 : (j <= INT_MAX)) (PreH17 : (i <= INT_MAX)) (PreH18 : (n <= INT_MAX)) (PreH19 : ((i - j ) <= INT_MAX)) (PreH20 : (((((i - j ) + j ) + 2 ) ÷ 2 ) <= INT_MAX)) (PreH21 : (j >= INT_MIN)) (PreH22 : (i >= INT_MIN)) (PreH23 : (n >= INT_MIN)) (PreH24 : ((i - j ) >= INT_MIN)) (PreH25 : (((((i - j ) + j ) + 2 ) ÷ 2 ) >= INT_MIN)) (PreH26 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= 1)) (PreH27 : (j < i)) (PreH28 : (1 <= n)) (PreH29 : (n <= 5000)) (PreH30 : (10 <= m)) (PreH31 : (m <= 1000000000)) (PreH32 : (1 <= i)) (PreH33 : (i <= n)) (PreH34 : (1 <= j)) (PreH35 : (j <= i)) (PreH36 : (0 <= blocked)) (PreH37 : (blocked < m)) (PreH38 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH39 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH40 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH41 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH42 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH43 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH44 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH45 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH46 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH47 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))
.

Definition solver_entail_wit_11_1_split_goal_5 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z)  (PreH1 : (0 <= (((i - j ) - j ) - 1 ))) (PreH2 : ((((i - j ) - j ) - 1 ) < ((2 * n ) + 4 ))) (PreH3 : ((((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) <= INT64_MAX)) (PreH4 : ((((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) >= INT64_MIN)) (PreH5 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) <= INT_MAX)) (PreH6 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= INT_MIN)) (PreH7 : ((((i - j ) - j ) - 1 ) >= 0)) (PreH8 : (0 <= ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))) (PreH9 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < (n + 1 ))) (PreH10 : (blocked <= INT64_MAX)) (PreH11 : (m <= INT64_MAX)) (PreH12 : ((1 % ( m ) ) <= INT64_MAX)) (PreH13 : (blocked >= INT64_MIN)) (PreH14 : (m >= INT64_MIN)) (PreH15 : ((1 % ( m ) ) >= INT64_MIN)) (PreH16 : (j <= INT_MAX)) (PreH17 : (i <= INT_MAX)) (PreH18 : (n <= INT_MAX)) (PreH19 : ((i - j ) <= INT_MAX)) (PreH20 : (((((i - j ) + j ) + 2 ) ÷ 2 ) <= INT_MAX)) (PreH21 : (j >= INT_MIN)) (PreH22 : (i >= INT_MIN)) (PreH23 : (n >= INT_MIN)) (PreH24 : ((i - j ) >= INT_MIN)) (PreH25 : (((((i - j ) + j ) + 2 ) ÷ 2 ) >= INT_MIN)) (PreH26 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= 1)) (PreH27 : (j < i)) (PreH28 : (1 <= n)) (PreH29 : (n <= 5000)) (PreH30 : (10 <= m)) (PreH31 : (m <= 1000000000)) (PreH32 : (1 <= i)) (PreH33 : (i <= n)) (PreH34 : (1 <= j)) (PreH35 : (j <= i)) (PreH36 : (0 <= blocked)) (PreH37 : (blocked < m)) (PreH38 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH39 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH40 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH41 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH42 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH43 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH44 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH45 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH46 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH47 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (((@Zlength Z) (lA)) = (n + 2 ))
.

Definition solver_entail_wit_11_1_split_goal_6 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z)  (PreH1 : (0 <= (((i - j ) - j ) - 1 ))) (PreH2 : ((((i - j ) - j ) - 1 ) < ((2 * n ) + 4 ))) (PreH3 : ((((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) <= INT64_MAX)) (PreH4 : ((((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) >= INT64_MIN)) (PreH5 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) <= INT_MAX)) (PreH6 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= INT_MIN)) (PreH7 : ((((i - j ) - j ) - 1 ) >= 0)) (PreH8 : (0 <= ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))) (PreH9 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < (n + 1 ))) (PreH10 : (blocked <= INT64_MAX)) (PreH11 : (m <= INT64_MAX)) (PreH12 : ((1 % ( m ) ) <= INT64_MAX)) (PreH13 : (blocked >= INT64_MIN)) (PreH14 : (m >= INT64_MIN)) (PreH15 : ((1 % ( m ) ) >= INT64_MIN)) (PreH16 : (j <= INT_MAX)) (PreH17 : (i <= INT_MAX)) (PreH18 : (n <= INT_MAX)) (PreH19 : ((i - j ) <= INT_MAX)) (PreH20 : (((((i - j ) + j ) + 2 ) ÷ 2 ) <= INT_MAX)) (PreH21 : (j >= INT_MIN)) (PreH22 : (i >= INT_MIN)) (PreH23 : (n >= INT_MIN)) (PreH24 : ((i - j ) >= INT_MIN)) (PreH25 : (((((i - j ) + j ) + 2 ) ÷ 2 ) >= INT_MIN)) (PreH26 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= 1)) (PreH27 : (j < i)) (PreH28 : (1 <= n)) (PreH29 : (n <= 5000)) (PreH30 : (10 <= m)) (PreH31 : (m <= 1000000000)) (PreH32 : (1 <= i)) (PreH33 : (i <= n)) (PreH34 : (1 <= j)) (PreH35 : (j <= i)) (PreH36 : (0 <= blocked)) (PreH37 : (blocked < m)) (PreH38 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH39 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH40 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH41 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH42 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH43 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH44 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH45 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH46 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH47 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (((blocked + (Znth j ((@replace_Znth Z) (j) ((((Znth j lA 0) * (((((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) + (Znth (((i - j ) - j ) - 1 ) lQ 0) ) % ( m ) ) ) % ( m ) )) (lBrow)) 0) ) % ( m ) ) < m)
.

Definition solver_entail_wit_11_1_split_goal_7 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z)  (PreH1 : (0 <= (((i - j ) - j ) - 1 ))) (PreH2 : ((((i - j ) - j ) - 1 ) < ((2 * n ) + 4 ))) (PreH3 : ((((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) <= INT64_MAX)) (PreH4 : ((((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) >= INT64_MIN)) (PreH5 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) <= INT_MAX)) (PreH6 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= INT_MIN)) (PreH7 : ((((i - j ) - j ) - 1 ) >= 0)) (PreH8 : (0 <= ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))) (PreH9 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < (n + 1 ))) (PreH10 : (blocked <= INT64_MAX)) (PreH11 : (m <= INT64_MAX)) (PreH12 : ((1 % ( m ) ) <= INT64_MAX)) (PreH13 : (blocked >= INT64_MIN)) (PreH14 : (m >= INT64_MIN)) (PreH15 : ((1 % ( m ) ) >= INT64_MIN)) (PreH16 : (j <= INT_MAX)) (PreH17 : (i <= INT_MAX)) (PreH18 : (n <= INT_MAX)) (PreH19 : ((i - j ) <= INT_MAX)) (PreH20 : (((((i - j ) + j ) + 2 ) ÷ 2 ) <= INT_MAX)) (PreH21 : (j >= INT_MIN)) (PreH22 : (i >= INT_MIN)) (PreH23 : (n >= INT_MIN)) (PreH24 : ((i - j ) >= INT_MIN)) (PreH25 : (((((i - j ) + j ) + 2 ) ÷ 2 ) >= INT_MIN)) (PreH26 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= 1)) (PreH27 : (j < i)) (PreH28 : (1 <= n)) (PreH29 : (n <= 5000)) (PreH30 : (10 <= m)) (PreH31 : (m <= 1000000000)) (PreH32 : (1 <= i)) (PreH33 : (i <= n)) (PreH34 : (1 <= j)) (PreH35 : (j <= i)) (PreH36 : (0 <= blocked)) (PreH37 : (blocked < m)) (PreH38 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH39 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH40 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH41 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH42 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH43 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH44 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH45 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH46 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH47 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (0 <= ((blocked + (Znth j ((@replace_Znth Z) (j) ((((Znth j lA 0) * (((((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) + (Znth (((i - j ) - j ) - 1 ) lQ 0) ) % ( m ) ) ) % ( m ) )) (lBrow)) 0) ) % ( m ) ))
.

Definition solver_entail_wit_11_2 :=
(
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (0 <= (((i - j ) - j ) - 1 ))) (PreH2 : ((((i - j ) - j ) - 1 ) < ((2 * n ) + 4 ))) (PreH3 : (blocked <= INT64_MAX)) (PreH4 : (m <= INT64_MAX)) (PreH5 : ((1 % ( m ) ) <= INT64_MAX)) (PreH6 : (blocked >= INT64_MIN)) (PreH7 : (m >= INT64_MIN)) (PreH8 : ((1 % ( m ) ) >= INT64_MIN)) (PreH9 : (j <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : ((i - j ) <= INT_MAX)) (PreH13 : (((((i - j ) + j ) + 2 ) ÷ 2 ) <= INT_MAX)) (PreH14 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : ((i - j ) >= INT_MIN)) (PreH19 : (((((i - j ) + j ) + 2 ) ÷ 2 ) >= INT_MIN)) (PreH20 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= INT_MIN)) (PreH21 : ((((i - j ) - j ) - 1 ) >= 0)) (PreH22 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < 1)) (PreH23 : (j < i)) (PreH24 : (1 <= n)) (PreH25 : (n <= 5000)) (PreH26 : (10 <= m)) (PreH27 : (m <= 1000000000)) (PreH28 : (1 <= i)) (PreH29 : (i <= n)) (PreH30 : (1 <= j)) (PreH31 : (j <= i)) (PreH32 : (0 <= blocked)) (PreH33 : (blocked < m)) (PreH34 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH35 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH36 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH37 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH38 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH39 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH40 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH41 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH42 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH43 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (Int64Array.full Brow (n + 2 ) ((@replace_Znth Z) (j) ((((Znth j lA 0) * (((1 % ( m ) ) + (Znth (((i - j ) - j ) - 1 ) lQ 0) ) % ( m ) ) ) % ( m ) )) (lBrow)) )
  **  (Int64Array.full A (n + 2 ) lA )
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  (Int64Array.full P (n + 2 ) lP )
|--
  EX (lA_2: (@list Z))  (lpow2_2: (@list Z))  (lQ_2: (@list Z))  (lBrow_2: (@list Z))  (lP_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 5000) ”
  &&  “ (10 <= m) ”
  &&  “ (m <= 1000000000) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (1 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= i) ”
  &&  “ (0 <= ((blocked + (Znth j ((@replace_Znth Z) (j) ((((Znth j lA 0) * (((1 % ( m ) ) + (Znth (((i - j ) - j ) - 1 ) lQ 0) ) % ( m ) ) ) % ( m ) )) (lBrow)) 0) ) % ( m ) )) ”
  &&  “ (((blocked + (Znth j ((@replace_Znth Z) (j) ((((Znth j lA 0) * (((1 % ( m ) ) + (Znth (((i - j ) - j ) - 1 ) lQ 0) ) % ( m ) ) ) % ( m ) )) (lBrow)) 0) ) % ( m ) ) < m) ”
  &&  “ (((@Zlength Z) (lA_2)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (lpow2_2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (lQ_2)) = ((2 * n ) + 4 )) ”
  &&  “ (((@Zlength Z) (lBrow_2)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (lP_2)) = (n + 2 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2_2) (0)) = (Pow2Mod (k) (m)))) ”
  &&  “ (lA_2 = (DPA (m) (n) ((i - 1 )))) ”
  &&  “ (lQ_2 = (DPQ (m) (n) ((i - 1 )))) ”
  &&  “ (((blocked + (Znth j ((@replace_Znth Z) (j) ((((Znth j lA 0) * (((1 % ( m ) ) + (Znth (((i - j ) - j ) - 1 ) lQ 0) ) % ( m ) ) ) % ( m ) )) (lBrow)) 0) ) % ( m ) ) = (RowBlocked (m) (n) (i) (((j + 1 ) - 1 )))) ”
  &&  “ forall (jj : Z), (((1 <= jj) /\ (jj < (j + 1 ))) -> (((@Znth Z) (jj) (lBrow_2) (0)) = (RowBrow (m) (n) (i) (jj)))) ”
  &&  (Int64Array.full A (n + 2 ) lA_2 )
  **  (Int64Array.full pow2 (n + 1 ) lpow2_2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ_2 )
  **  (Int64Array.full Brow (n + 2 ) lBrow_2 )
  **  (Int64Array.full P (n + 2 ) lP_2 )
) \/
(
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z)  (PreH1 : (0 <= (((i - j ) - j ) - 1 ))) (PreH2 : ((((i - j ) - j ) - 1 ) < ((2 * n ) + 4 ))) (PreH3 : (blocked <= INT64_MAX)) (PreH4 : (m <= INT64_MAX)) (PreH5 : ((1 % ( m ) ) <= INT64_MAX)) (PreH6 : (blocked >= INT64_MIN)) (PreH7 : (m >= INT64_MIN)) (PreH8 : ((1 % ( m ) ) >= INT64_MIN)) (PreH9 : (j <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : ((i - j ) <= INT_MAX)) (PreH13 : (((((i - j ) + j ) + 2 ) ÷ 2 ) <= INT_MAX)) (PreH14 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : ((i - j ) >= INT_MIN)) (PreH19 : (((((i - j ) + j ) + 2 ) ÷ 2 ) >= INT_MIN)) (PreH20 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= INT_MIN)) (PreH21 : ((((i - j ) - j ) - 1 ) >= 0)) (PreH22 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < 1)) (PreH23 : (j < i)) (PreH24 : (1 <= n)) (PreH25 : (n <= 5000)) (PreH26 : (10 <= m)) (PreH27 : (m <= 1000000000)) (PreH28 : (1 <= i)) (PreH29 : (i <= n)) (PreH30 : (1 <= j)) (PreH31 : (j <= i)) (PreH32 : (0 <= blocked)) (PreH33 : (blocked < m)) (PreH34 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH35 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH36 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH37 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH38 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH39 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH40 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH41 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH42 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH43 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  TT && emp 
|--
  “ forall (jj : Z), (((1 <= jj) /\ (jj < (j + 1 ))) -> (((@Znth Z) (jj) (((@replace_Znth Z) (j) ((((Znth j lA 0) * (((1 % ( m ) ) + (Znth (((i - j ) - j ) - 1 ) lQ 0) ) % ( m ) ) ) % ( m ) )) (lBrow))) (0)) = (RowBrow (m) (n) (i) (jj)))) ”
  &&  “ (((blocked + (Znth j ((@replace_Znth Z) (j) ((((Znth j lA 0) * (((1 % ( m ) ) + (Znth (((i - j ) - j ) - 1 ) lQ 0) ) % ( m ) ) ) % ( m ) )) (lBrow)) 0) ) % ( m ) ) = (RowBlocked (m) (n) (i) (((j + 1 ) - 1 )))) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (j) ((((Znth j lA 0) * (((1 % ( m ) ) + (Znth (((i - j ) - j ) - 1 ) lQ 0) ) % ( m ) ) ) % ( m ) )) (lBrow)))) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (lQ)) = ((2 * n ) + 4 )) ”
  &&  “ (((@Zlength Z) (lA)) = (n + 2 )) ”
  &&  “ (((blocked + (Znth j ((@replace_Znth Z) (j) ((((Znth j lA 0) * (((1 % ( m ) ) + (Znth (((i - j ) - j ) - 1 ) lQ 0) ) % ( m ) ) ) % ( m ) )) (lBrow)) 0) ) % ( m ) ) < m) ”
  &&  “ (0 <= ((blocked + (Znth j ((@replace_Znth Z) (j) ((((Znth j lA 0) * (((1 % ( m ) ) + (Znth (((i - j ) - j ) - 1 ) lQ 0) ) % ( m ) ) ) % ( m ) )) (lBrow)) 0) ) % ( m ) )) ”
  &&  emp
).

Definition solver_entail_wit_11_2_split_goal_1 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z)  (PreH1 : (0 <= (((i - j ) - j ) - 1 ))) (PreH2 : ((((i - j ) - j ) - 1 ) < ((2 * n ) + 4 ))) (PreH3 : (blocked <= INT64_MAX)) (PreH4 : (m <= INT64_MAX)) (PreH5 : ((1 % ( m ) ) <= INT64_MAX)) (PreH6 : (blocked >= INT64_MIN)) (PreH7 : (m >= INT64_MIN)) (PreH8 : ((1 % ( m ) ) >= INT64_MIN)) (PreH9 : (j <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : ((i - j ) <= INT_MAX)) (PreH13 : (((((i - j ) + j ) + 2 ) ÷ 2 ) <= INT_MAX)) (PreH14 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : ((i - j ) >= INT_MIN)) (PreH19 : (((((i - j ) + j ) + 2 ) ÷ 2 ) >= INT_MIN)) (PreH20 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= INT_MIN)) (PreH21 : ((((i - j ) - j ) - 1 ) >= 0)) (PreH22 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < 1)) (PreH23 : (j < i)) (PreH24 : (1 <= n)) (PreH25 : (n <= 5000)) (PreH26 : (10 <= m)) (PreH27 : (m <= 1000000000)) (PreH28 : (1 <= i)) (PreH29 : (i <= n)) (PreH30 : (1 <= j)) (PreH31 : (j <= i)) (PreH32 : (0 <= blocked)) (PreH33 : (blocked < m)) (PreH34 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH35 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH36 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH37 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH38 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH39 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH40 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH41 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH42 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH43 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  forall (jj : Z), (((1 <= jj) /\ (jj < (j + 1 ))) -> (((@Znth Z) (jj) (((@replace_Znth Z) (j) ((((Znth j lA 0) * (((1 % ( m ) ) + (Znth (((i - j ) - j ) - 1 ) lQ 0) ) % ( m ) ) ) % ( m ) )) (lBrow))) (0)) = (RowBrow (m) (n) (i) (jj))))
.

Definition solver_entail_wit_11_2_split_goal_2 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z)  (PreH1 : (0 <= (((i - j ) - j ) - 1 ))) (PreH2 : ((((i - j ) - j ) - 1 ) < ((2 * n ) + 4 ))) (PreH3 : (blocked <= INT64_MAX)) (PreH4 : (m <= INT64_MAX)) (PreH5 : ((1 % ( m ) ) <= INT64_MAX)) (PreH6 : (blocked >= INT64_MIN)) (PreH7 : (m >= INT64_MIN)) (PreH8 : ((1 % ( m ) ) >= INT64_MIN)) (PreH9 : (j <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : ((i - j ) <= INT_MAX)) (PreH13 : (((((i - j ) + j ) + 2 ) ÷ 2 ) <= INT_MAX)) (PreH14 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : ((i - j ) >= INT_MIN)) (PreH19 : (((((i - j ) + j ) + 2 ) ÷ 2 ) >= INT_MIN)) (PreH20 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= INT_MIN)) (PreH21 : ((((i - j ) - j ) - 1 ) >= 0)) (PreH22 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < 1)) (PreH23 : (j < i)) (PreH24 : (1 <= n)) (PreH25 : (n <= 5000)) (PreH26 : (10 <= m)) (PreH27 : (m <= 1000000000)) (PreH28 : (1 <= i)) (PreH29 : (i <= n)) (PreH30 : (1 <= j)) (PreH31 : (j <= i)) (PreH32 : (0 <= blocked)) (PreH33 : (blocked < m)) (PreH34 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH35 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH36 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH37 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH38 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH39 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH40 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH41 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH42 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH43 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (((blocked + (Znth j ((@replace_Znth Z) (j) ((((Znth j lA 0) * (((1 % ( m ) ) + (Znth (((i - j ) - j ) - 1 ) lQ 0) ) % ( m ) ) ) % ( m ) )) (lBrow)) 0) ) % ( m ) ) = (RowBlocked (m) (n) (i) (((j + 1 ) - 1 ))))
.

Definition solver_entail_wit_11_2_split_goal_3 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z)  (PreH1 : (0 <= (((i - j ) - j ) - 1 ))) (PreH2 : ((((i - j ) - j ) - 1 ) < ((2 * n ) + 4 ))) (PreH3 : (blocked <= INT64_MAX)) (PreH4 : (m <= INT64_MAX)) (PreH5 : ((1 % ( m ) ) <= INT64_MAX)) (PreH6 : (blocked >= INT64_MIN)) (PreH7 : (m >= INT64_MIN)) (PreH8 : ((1 % ( m ) ) >= INT64_MIN)) (PreH9 : (j <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : ((i - j ) <= INT_MAX)) (PreH13 : (((((i - j ) + j ) + 2 ) ÷ 2 ) <= INT_MAX)) (PreH14 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : ((i - j ) >= INT_MIN)) (PreH19 : (((((i - j ) + j ) + 2 ) ÷ 2 ) >= INT_MIN)) (PreH20 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= INT_MIN)) (PreH21 : ((((i - j ) - j ) - 1 ) >= 0)) (PreH22 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < 1)) (PreH23 : (j < i)) (PreH24 : (1 <= n)) (PreH25 : (n <= 5000)) (PreH26 : (10 <= m)) (PreH27 : (m <= 1000000000)) (PreH28 : (1 <= i)) (PreH29 : (i <= n)) (PreH30 : (1 <= j)) (PreH31 : (j <= i)) (PreH32 : (0 <= blocked)) (PreH33 : (blocked < m)) (PreH34 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH35 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH36 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH37 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH38 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH39 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH40 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH41 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH42 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH43 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (((@Zlength Z) (((@replace_Znth Z) (j) ((((Znth j lA 0) * (((1 % ( m ) ) + (Znth (((i - j ) - j ) - 1 ) lQ 0) ) % ( m ) ) ) % ( m ) )) (lBrow)))) = (n + 2 ))
.

Definition solver_entail_wit_11_2_split_goal_4 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z)  (PreH1 : (0 <= (((i - j ) - j ) - 1 ))) (PreH2 : ((((i - j ) - j ) - 1 ) < ((2 * n ) + 4 ))) (PreH3 : (blocked <= INT64_MAX)) (PreH4 : (m <= INT64_MAX)) (PreH5 : ((1 % ( m ) ) <= INT64_MAX)) (PreH6 : (blocked >= INT64_MIN)) (PreH7 : (m >= INT64_MIN)) (PreH8 : ((1 % ( m ) ) >= INT64_MIN)) (PreH9 : (j <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : ((i - j ) <= INT_MAX)) (PreH13 : (((((i - j ) + j ) + 2 ) ÷ 2 ) <= INT_MAX)) (PreH14 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : ((i - j ) >= INT_MIN)) (PreH19 : (((((i - j ) + j ) + 2 ) ÷ 2 ) >= INT_MIN)) (PreH20 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= INT_MIN)) (PreH21 : ((((i - j ) - j ) - 1 ) >= 0)) (PreH22 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < 1)) (PreH23 : (j < i)) (PreH24 : (1 <= n)) (PreH25 : (n <= 5000)) (PreH26 : (10 <= m)) (PreH27 : (m <= 1000000000)) (PreH28 : (1 <= i)) (PreH29 : (i <= n)) (PreH30 : (1 <= j)) (PreH31 : (j <= i)) (PreH32 : (0 <= blocked)) (PreH33 : (blocked < m)) (PreH34 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH35 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH36 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH37 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH38 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH39 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH40 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH41 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH42 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH43 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))
.

Definition solver_entail_wit_11_2_split_goal_5 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z)  (PreH1 : (0 <= (((i - j ) - j ) - 1 ))) (PreH2 : ((((i - j ) - j ) - 1 ) < ((2 * n ) + 4 ))) (PreH3 : (blocked <= INT64_MAX)) (PreH4 : (m <= INT64_MAX)) (PreH5 : ((1 % ( m ) ) <= INT64_MAX)) (PreH6 : (blocked >= INT64_MIN)) (PreH7 : (m >= INT64_MIN)) (PreH8 : ((1 % ( m ) ) >= INT64_MIN)) (PreH9 : (j <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : ((i - j ) <= INT_MAX)) (PreH13 : (((((i - j ) + j ) + 2 ) ÷ 2 ) <= INT_MAX)) (PreH14 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : ((i - j ) >= INT_MIN)) (PreH19 : (((((i - j ) + j ) + 2 ) ÷ 2 ) >= INT_MIN)) (PreH20 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= INT_MIN)) (PreH21 : ((((i - j ) - j ) - 1 ) >= 0)) (PreH22 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < 1)) (PreH23 : (j < i)) (PreH24 : (1 <= n)) (PreH25 : (n <= 5000)) (PreH26 : (10 <= m)) (PreH27 : (m <= 1000000000)) (PreH28 : (1 <= i)) (PreH29 : (i <= n)) (PreH30 : (1 <= j)) (PreH31 : (j <= i)) (PreH32 : (0 <= blocked)) (PreH33 : (blocked < m)) (PreH34 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH35 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH36 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH37 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH38 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH39 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH40 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH41 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH42 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH43 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (((@Zlength Z) (lA)) = (n + 2 ))
.

Definition solver_entail_wit_11_2_split_goal_6 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z)  (PreH1 : (0 <= (((i - j ) - j ) - 1 ))) (PreH2 : ((((i - j ) - j ) - 1 ) < ((2 * n ) + 4 ))) (PreH3 : (blocked <= INT64_MAX)) (PreH4 : (m <= INT64_MAX)) (PreH5 : ((1 % ( m ) ) <= INT64_MAX)) (PreH6 : (blocked >= INT64_MIN)) (PreH7 : (m >= INT64_MIN)) (PreH8 : ((1 % ( m ) ) >= INT64_MIN)) (PreH9 : (j <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : ((i - j ) <= INT_MAX)) (PreH13 : (((((i - j ) + j ) + 2 ) ÷ 2 ) <= INT_MAX)) (PreH14 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : ((i - j ) >= INT_MIN)) (PreH19 : (((((i - j ) + j ) + 2 ) ÷ 2 ) >= INT_MIN)) (PreH20 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= INT_MIN)) (PreH21 : ((((i - j ) - j ) - 1 ) >= 0)) (PreH22 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < 1)) (PreH23 : (j < i)) (PreH24 : (1 <= n)) (PreH25 : (n <= 5000)) (PreH26 : (10 <= m)) (PreH27 : (m <= 1000000000)) (PreH28 : (1 <= i)) (PreH29 : (i <= n)) (PreH30 : (1 <= j)) (PreH31 : (j <= i)) (PreH32 : (0 <= blocked)) (PreH33 : (blocked < m)) (PreH34 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH35 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH36 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH37 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH38 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH39 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH40 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH41 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH42 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH43 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (((blocked + (Znth j ((@replace_Znth Z) (j) ((((Znth j lA 0) * (((1 % ( m ) ) + (Znth (((i - j ) - j ) - 1 ) lQ 0) ) % ( m ) ) ) % ( m ) )) (lBrow)) 0) ) % ( m ) ) < m)
.

Definition solver_entail_wit_11_2_split_goal_7 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z)  (PreH1 : (0 <= (((i - j ) - j ) - 1 ))) (PreH2 : ((((i - j ) - j ) - 1 ) < ((2 * n ) + 4 ))) (PreH3 : (blocked <= INT64_MAX)) (PreH4 : (m <= INT64_MAX)) (PreH5 : ((1 % ( m ) ) <= INT64_MAX)) (PreH6 : (blocked >= INT64_MIN)) (PreH7 : (m >= INT64_MIN)) (PreH8 : ((1 % ( m ) ) >= INT64_MIN)) (PreH9 : (j <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : ((i - j ) <= INT_MAX)) (PreH13 : (((((i - j ) + j ) + 2 ) ÷ 2 ) <= INT_MAX)) (PreH14 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : ((i - j ) >= INT_MIN)) (PreH19 : (((((i - j ) + j ) + 2 ) ÷ 2 ) >= INT_MIN)) (PreH20 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= INT_MIN)) (PreH21 : ((((i - j ) - j ) - 1 ) >= 0)) (PreH22 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < 1)) (PreH23 : (j < i)) (PreH24 : (1 <= n)) (PreH25 : (n <= 5000)) (PreH26 : (10 <= m)) (PreH27 : (m <= 1000000000)) (PreH28 : (1 <= i)) (PreH29 : (i <= n)) (PreH30 : (1 <= j)) (PreH31 : (j <= i)) (PreH32 : (0 <= blocked)) (PreH33 : (blocked < m)) (PreH34 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH35 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH36 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH37 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH38 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH39 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH40 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH41 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH42 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH43 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (0 <= ((blocked + (Znth j ((@replace_Znth Z) (j) ((((Znth j lA 0) * (((1 % ( m ) ) + (Znth (((i - j ) - j ) - 1 ) lQ 0) ) % ( m ) ) ) % ( m ) )) (lBrow)) 0) ) % ( m ) ))
.

Definition solver_entail_wit_11_3 :=
(
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : ((((i - j ) - j ) - 1 ) < 0)) (PreH2 : (0 <= ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))) (PreH3 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < (n + 1 ))) (PreH4 : (blocked <= INT64_MAX)) (PreH5 : (m <= INT64_MAX)) (PreH6 : ((1 % ( m ) ) <= INT64_MAX)) (PreH7 : (blocked >= INT64_MIN)) (PreH8 : (m >= INT64_MIN)) (PreH9 : ((1 % ( m ) ) >= INT64_MIN)) (PreH10 : (j <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : ((i - j ) <= INT_MAX)) (PreH14 : (((((i - j ) + j ) + 2 ) ÷ 2 ) <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : ((i - j ) >= INT_MIN)) (PreH19 : (((((i - j ) + j ) + 2 ) ÷ 2 ) >= INT_MIN)) (PreH20 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= 1)) (PreH21 : (j < i)) (PreH22 : (1 <= n)) (PreH23 : (n <= 5000)) (PreH24 : (10 <= m)) (PreH25 : (m <= 1000000000)) (PreH26 : (1 <= i)) (PreH27 : (i <= n)) (PreH28 : (1 <= j)) (PreH29 : (j <= i)) (PreH30 : (0 <= blocked)) (PreH31 : (blocked < m)) (PreH32 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH33 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH34 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH35 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH36 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH37 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH38 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH39 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH40 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH41 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (Int64Array.full Brow (n + 2 ) ((@replace_Znth Z) (j) ((((Znth j lA 0) * (((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) ) % ( m ) )) (lBrow)) )
  **  (Int64Array.full A (n + 2 ) lA )
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  (Int64Array.full P (n + 2 ) lP )
|--
  EX (lA_2: (@list Z))  (lpow2_2: (@list Z))  (lQ_2: (@list Z))  (lBrow_2: (@list Z))  (lP_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 5000) ”
  &&  “ (10 <= m) ”
  &&  “ (m <= 1000000000) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (1 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= i) ”
  &&  “ (0 <= ((blocked + (Znth j ((@replace_Znth Z) (j) ((((Znth j lA 0) * (((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) ) % ( m ) )) (lBrow)) 0) ) % ( m ) )) ”
  &&  “ (((blocked + (Znth j ((@replace_Znth Z) (j) ((((Znth j lA 0) * (((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) ) % ( m ) )) (lBrow)) 0) ) % ( m ) ) < m) ”
  &&  “ (((@Zlength Z) (lA_2)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (lpow2_2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (lQ_2)) = ((2 * n ) + 4 )) ”
  &&  “ (((@Zlength Z) (lBrow_2)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (lP_2)) = (n + 2 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2_2) (0)) = (Pow2Mod (k) (m)))) ”
  &&  “ (lA_2 = (DPA (m) (n) ((i - 1 )))) ”
  &&  “ (lQ_2 = (DPQ (m) (n) ((i - 1 )))) ”
  &&  “ (((blocked + (Znth j ((@replace_Znth Z) (j) ((((Znth j lA 0) * (((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) ) % ( m ) )) (lBrow)) 0) ) % ( m ) ) = (RowBlocked (m) (n) (i) (((j + 1 ) - 1 )))) ”
  &&  “ forall (jj : Z), (((1 <= jj) /\ (jj < (j + 1 ))) -> (((@Znth Z) (jj) (lBrow_2) (0)) = (RowBrow (m) (n) (i) (jj)))) ”
  &&  (Int64Array.full A (n + 2 ) lA_2 )
  **  (Int64Array.full pow2 (n + 1 ) lpow2_2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ_2 )
  **  (Int64Array.full Brow (n + 2 ) lBrow_2 )
  **  (Int64Array.full P (n + 2 ) lP_2 )
) \/
(
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z)  (PreH1 : ((((i - j ) - j ) - 1 ) < 0)) (PreH2 : (0 <= ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))) (PreH3 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < (n + 1 ))) (PreH4 : (blocked <= INT64_MAX)) (PreH5 : (m <= INT64_MAX)) (PreH6 : ((1 % ( m ) ) <= INT64_MAX)) (PreH7 : (blocked >= INT64_MIN)) (PreH8 : (m >= INT64_MIN)) (PreH9 : ((1 % ( m ) ) >= INT64_MIN)) (PreH10 : (j <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : ((i - j ) <= INT_MAX)) (PreH14 : (((((i - j ) + j ) + 2 ) ÷ 2 ) <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : ((i - j ) >= INT_MIN)) (PreH19 : (((((i - j ) + j ) + 2 ) ÷ 2 ) >= INT_MIN)) (PreH20 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= 1)) (PreH21 : (j < i)) (PreH22 : (1 <= n)) (PreH23 : (n <= 5000)) (PreH24 : (10 <= m)) (PreH25 : (m <= 1000000000)) (PreH26 : (1 <= i)) (PreH27 : (i <= n)) (PreH28 : (1 <= j)) (PreH29 : (j <= i)) (PreH30 : (0 <= blocked)) (PreH31 : (blocked < m)) (PreH32 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH33 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH34 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH35 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH36 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH37 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH38 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH39 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH40 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH41 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  TT && emp 
|--
  “ forall (jj : Z), (((1 <= jj) /\ (jj < (j + 1 ))) -> (((@Znth Z) (jj) (((@replace_Znth Z) (j) ((((Znth j lA 0) * (((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) ) % ( m ) )) (lBrow))) (0)) = (RowBrow (m) (n) (i) (jj)))) ”
  &&  “ (((blocked + (Znth j ((@replace_Znth Z) (j) ((((Znth j lA 0) * (((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) ) % ( m ) )) (lBrow)) 0) ) % ( m ) ) = (RowBlocked (m) (n) (i) (((j + 1 ) - 1 )))) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (j) ((((Znth j lA 0) * (((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) ) % ( m ) )) (lBrow)))) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (lQ)) = ((2 * n ) + 4 )) ”
  &&  “ (((@Zlength Z) (lA)) = (n + 2 )) ”
  &&  “ (((blocked + (Znth j ((@replace_Znth Z) (j) ((((Znth j lA 0) * (((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) ) % ( m ) )) (lBrow)) 0) ) % ( m ) ) < m) ”
  &&  “ (0 <= ((blocked + (Znth j ((@replace_Znth Z) (j) ((((Znth j lA 0) * (((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) ) % ( m ) )) (lBrow)) 0) ) % ( m ) )) ”
  &&  emp
).

Definition solver_entail_wit_11_3_split_goal_1 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z)  (PreH1 : ((((i - j ) - j ) - 1 ) < 0)) (PreH2 : (0 <= ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))) (PreH3 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < (n + 1 ))) (PreH4 : (blocked <= INT64_MAX)) (PreH5 : (m <= INT64_MAX)) (PreH6 : ((1 % ( m ) ) <= INT64_MAX)) (PreH7 : (blocked >= INT64_MIN)) (PreH8 : (m >= INT64_MIN)) (PreH9 : ((1 % ( m ) ) >= INT64_MIN)) (PreH10 : (j <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : ((i - j ) <= INT_MAX)) (PreH14 : (((((i - j ) + j ) + 2 ) ÷ 2 ) <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : ((i - j ) >= INT_MIN)) (PreH19 : (((((i - j ) + j ) + 2 ) ÷ 2 ) >= INT_MIN)) (PreH20 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= 1)) (PreH21 : (j < i)) (PreH22 : (1 <= n)) (PreH23 : (n <= 5000)) (PreH24 : (10 <= m)) (PreH25 : (m <= 1000000000)) (PreH26 : (1 <= i)) (PreH27 : (i <= n)) (PreH28 : (1 <= j)) (PreH29 : (j <= i)) (PreH30 : (0 <= blocked)) (PreH31 : (blocked < m)) (PreH32 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH33 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH34 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH35 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH36 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH37 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH38 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH39 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH40 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH41 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  forall (jj : Z), (((1 <= jj) /\ (jj < (j + 1 ))) -> (((@Znth Z) (jj) (((@replace_Znth Z) (j) ((((Znth j lA 0) * (((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) ) % ( m ) )) (lBrow))) (0)) = (RowBrow (m) (n) (i) (jj))))
.

Definition solver_entail_wit_11_3_split_goal_2 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z)  (PreH1 : ((((i - j ) - j ) - 1 ) < 0)) (PreH2 : (0 <= ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))) (PreH3 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < (n + 1 ))) (PreH4 : (blocked <= INT64_MAX)) (PreH5 : (m <= INT64_MAX)) (PreH6 : ((1 % ( m ) ) <= INT64_MAX)) (PreH7 : (blocked >= INT64_MIN)) (PreH8 : (m >= INT64_MIN)) (PreH9 : ((1 % ( m ) ) >= INT64_MIN)) (PreH10 : (j <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : ((i - j ) <= INT_MAX)) (PreH14 : (((((i - j ) + j ) + 2 ) ÷ 2 ) <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : ((i - j ) >= INT_MIN)) (PreH19 : (((((i - j ) + j ) + 2 ) ÷ 2 ) >= INT_MIN)) (PreH20 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= 1)) (PreH21 : (j < i)) (PreH22 : (1 <= n)) (PreH23 : (n <= 5000)) (PreH24 : (10 <= m)) (PreH25 : (m <= 1000000000)) (PreH26 : (1 <= i)) (PreH27 : (i <= n)) (PreH28 : (1 <= j)) (PreH29 : (j <= i)) (PreH30 : (0 <= blocked)) (PreH31 : (blocked < m)) (PreH32 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH33 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH34 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH35 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH36 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH37 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH38 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH39 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH40 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH41 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (((blocked + (Znth j ((@replace_Znth Z) (j) ((((Znth j lA 0) * (((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) ) % ( m ) )) (lBrow)) 0) ) % ( m ) ) = (RowBlocked (m) (n) (i) (((j + 1 ) - 1 ))))
.

Definition solver_entail_wit_11_3_split_goal_3 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z)  (PreH1 : ((((i - j ) - j ) - 1 ) < 0)) (PreH2 : (0 <= ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))) (PreH3 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < (n + 1 ))) (PreH4 : (blocked <= INT64_MAX)) (PreH5 : (m <= INT64_MAX)) (PreH6 : ((1 % ( m ) ) <= INT64_MAX)) (PreH7 : (blocked >= INT64_MIN)) (PreH8 : (m >= INT64_MIN)) (PreH9 : ((1 % ( m ) ) >= INT64_MIN)) (PreH10 : (j <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : ((i - j ) <= INT_MAX)) (PreH14 : (((((i - j ) + j ) + 2 ) ÷ 2 ) <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : ((i - j ) >= INT_MIN)) (PreH19 : (((((i - j ) + j ) + 2 ) ÷ 2 ) >= INT_MIN)) (PreH20 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= 1)) (PreH21 : (j < i)) (PreH22 : (1 <= n)) (PreH23 : (n <= 5000)) (PreH24 : (10 <= m)) (PreH25 : (m <= 1000000000)) (PreH26 : (1 <= i)) (PreH27 : (i <= n)) (PreH28 : (1 <= j)) (PreH29 : (j <= i)) (PreH30 : (0 <= blocked)) (PreH31 : (blocked < m)) (PreH32 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH33 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH34 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH35 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH36 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH37 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH38 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH39 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH40 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH41 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (((@Zlength Z) (((@replace_Znth Z) (j) ((((Znth j lA 0) * (((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) ) % ( m ) )) (lBrow)))) = (n + 2 ))
.

Definition solver_entail_wit_11_3_split_goal_4 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z)  (PreH1 : ((((i - j ) - j ) - 1 ) < 0)) (PreH2 : (0 <= ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))) (PreH3 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < (n + 1 ))) (PreH4 : (blocked <= INT64_MAX)) (PreH5 : (m <= INT64_MAX)) (PreH6 : ((1 % ( m ) ) <= INT64_MAX)) (PreH7 : (blocked >= INT64_MIN)) (PreH8 : (m >= INT64_MIN)) (PreH9 : ((1 % ( m ) ) >= INT64_MIN)) (PreH10 : (j <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : ((i - j ) <= INT_MAX)) (PreH14 : (((((i - j ) + j ) + 2 ) ÷ 2 ) <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : ((i - j ) >= INT_MIN)) (PreH19 : (((((i - j ) + j ) + 2 ) ÷ 2 ) >= INT_MIN)) (PreH20 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= 1)) (PreH21 : (j < i)) (PreH22 : (1 <= n)) (PreH23 : (n <= 5000)) (PreH24 : (10 <= m)) (PreH25 : (m <= 1000000000)) (PreH26 : (1 <= i)) (PreH27 : (i <= n)) (PreH28 : (1 <= j)) (PreH29 : (j <= i)) (PreH30 : (0 <= blocked)) (PreH31 : (blocked < m)) (PreH32 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH33 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH34 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH35 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH36 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH37 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH38 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH39 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH40 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH41 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))
.

Definition solver_entail_wit_11_3_split_goal_5 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z)  (PreH1 : ((((i - j ) - j ) - 1 ) < 0)) (PreH2 : (0 <= ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))) (PreH3 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < (n + 1 ))) (PreH4 : (blocked <= INT64_MAX)) (PreH5 : (m <= INT64_MAX)) (PreH6 : ((1 % ( m ) ) <= INT64_MAX)) (PreH7 : (blocked >= INT64_MIN)) (PreH8 : (m >= INT64_MIN)) (PreH9 : ((1 % ( m ) ) >= INT64_MIN)) (PreH10 : (j <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : ((i - j ) <= INT_MAX)) (PreH14 : (((((i - j ) + j ) + 2 ) ÷ 2 ) <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : ((i - j ) >= INT_MIN)) (PreH19 : (((((i - j ) + j ) + 2 ) ÷ 2 ) >= INT_MIN)) (PreH20 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= 1)) (PreH21 : (j < i)) (PreH22 : (1 <= n)) (PreH23 : (n <= 5000)) (PreH24 : (10 <= m)) (PreH25 : (m <= 1000000000)) (PreH26 : (1 <= i)) (PreH27 : (i <= n)) (PreH28 : (1 <= j)) (PreH29 : (j <= i)) (PreH30 : (0 <= blocked)) (PreH31 : (blocked < m)) (PreH32 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH33 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH34 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH35 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH36 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH37 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH38 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH39 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH40 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH41 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (((@Zlength Z) (lA)) = (n + 2 ))
.

Definition solver_entail_wit_11_3_split_goal_6 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z)  (PreH1 : ((((i - j ) - j ) - 1 ) < 0)) (PreH2 : (0 <= ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))) (PreH3 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < (n + 1 ))) (PreH4 : (blocked <= INT64_MAX)) (PreH5 : (m <= INT64_MAX)) (PreH6 : ((1 % ( m ) ) <= INT64_MAX)) (PreH7 : (blocked >= INT64_MIN)) (PreH8 : (m >= INT64_MIN)) (PreH9 : ((1 % ( m ) ) >= INT64_MIN)) (PreH10 : (j <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : ((i - j ) <= INT_MAX)) (PreH14 : (((((i - j ) + j ) + 2 ) ÷ 2 ) <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : ((i - j ) >= INT_MIN)) (PreH19 : (((((i - j ) + j ) + 2 ) ÷ 2 ) >= INT_MIN)) (PreH20 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= 1)) (PreH21 : (j < i)) (PreH22 : (1 <= n)) (PreH23 : (n <= 5000)) (PreH24 : (10 <= m)) (PreH25 : (m <= 1000000000)) (PreH26 : (1 <= i)) (PreH27 : (i <= n)) (PreH28 : (1 <= j)) (PreH29 : (j <= i)) (PreH30 : (0 <= blocked)) (PreH31 : (blocked < m)) (PreH32 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH33 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH34 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH35 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH36 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH37 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH38 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH39 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH40 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH41 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (((blocked + (Znth j ((@replace_Znth Z) (j) ((((Znth j lA 0) * (((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) ) % ( m ) )) (lBrow)) 0) ) % ( m ) ) < m)
.

Definition solver_entail_wit_11_3_split_goal_7 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z)  (PreH1 : ((((i - j ) - j ) - 1 ) < 0)) (PreH2 : (0 <= ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))) (PreH3 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < (n + 1 ))) (PreH4 : (blocked <= INT64_MAX)) (PreH5 : (m <= INT64_MAX)) (PreH6 : ((1 % ( m ) ) <= INT64_MAX)) (PreH7 : (blocked >= INT64_MIN)) (PreH8 : (m >= INT64_MIN)) (PreH9 : ((1 % ( m ) ) >= INT64_MIN)) (PreH10 : (j <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : ((i - j ) <= INT_MAX)) (PreH14 : (((((i - j ) + j ) + 2 ) ÷ 2 ) <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : ((i - j ) >= INT_MIN)) (PreH19 : (((((i - j ) + j ) + 2 ) ÷ 2 ) >= INT_MIN)) (PreH20 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= 1)) (PreH21 : (j < i)) (PreH22 : (1 <= n)) (PreH23 : (n <= 5000)) (PreH24 : (10 <= m)) (PreH25 : (m <= 1000000000)) (PreH26 : (1 <= i)) (PreH27 : (i <= n)) (PreH28 : (1 <= j)) (PreH29 : (j <= i)) (PreH30 : (0 <= blocked)) (PreH31 : (blocked < m)) (PreH32 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH33 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH34 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH35 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH36 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH37 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH38 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH39 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH40 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH41 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (0 <= ((blocked + (Znth j ((@replace_Znth Z) (j) ((((Znth j lA 0) * (((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) ) % ( m ) )) (lBrow)) 0) ) % ( m ) ))
.

Definition solver_entail_wit_11_4 :=
(
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : ((((i - j ) - j ) - 1 ) < 0)) (PreH2 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < 1)) (PreH3 : (j < i)) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (10 <= m)) (PreH7 : (m <= 1000000000)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (1 <= j)) (PreH11 : (j <= i)) (PreH12 : (0 <= blocked)) (PreH13 : (blocked < m)) (PreH14 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH15 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH16 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH17 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH18 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH20 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH21 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH22 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH23 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (Int64Array.full Brow (n + 2 ) ((@replace_Znth Z) (j) ((((Znth j lA 0) * (1 % ( m ) ) ) % ( m ) )) (lBrow)) )
  **  (Int64Array.full A (n + 2 ) lA )
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  (Int64Array.full P (n + 2 ) lP )
|--
  EX (lA_2: (@list Z))  (lpow2_2: (@list Z))  (lQ_2: (@list Z))  (lBrow_2: (@list Z))  (lP_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 5000) ”
  &&  “ (10 <= m) ”
  &&  “ (m <= 1000000000) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (1 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= i) ”
  &&  “ (0 <= ((blocked + (Znth j ((@replace_Znth Z) (j) ((((Znth j lA 0) * (1 % ( m ) ) ) % ( m ) )) (lBrow)) 0) ) % ( m ) )) ”
  &&  “ (((blocked + (Znth j ((@replace_Znth Z) (j) ((((Znth j lA 0) * (1 % ( m ) ) ) % ( m ) )) (lBrow)) 0) ) % ( m ) ) < m) ”
  &&  “ (((@Zlength Z) (lA_2)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (lpow2_2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (lQ_2)) = ((2 * n ) + 4 )) ”
  &&  “ (((@Zlength Z) (lBrow_2)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (lP_2)) = (n + 2 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2_2) (0)) = (Pow2Mod (k) (m)))) ”
  &&  “ (lA_2 = (DPA (m) (n) ((i - 1 )))) ”
  &&  “ (lQ_2 = (DPQ (m) (n) ((i - 1 )))) ”
  &&  “ (((blocked + (Znth j ((@replace_Znth Z) (j) ((((Znth j lA 0) * (1 % ( m ) ) ) % ( m ) )) (lBrow)) 0) ) % ( m ) ) = (RowBlocked (m) (n) (i) (((j + 1 ) - 1 )))) ”
  &&  “ forall (jj : Z), (((1 <= jj) /\ (jj < (j + 1 ))) -> (((@Znth Z) (jj) (lBrow_2) (0)) = (RowBrow (m) (n) (i) (jj)))) ”
  &&  (Int64Array.full A (n + 2 ) lA_2 )
  **  (Int64Array.full pow2 (n + 1 ) lpow2_2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ_2 )
  **  (Int64Array.full Brow (n + 2 ) lBrow_2 )
  **  (Int64Array.full P (n + 2 ) lP_2 )
) \/
(
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z)  (PreH1 : ((((i - j ) - j ) - 1 ) < 0)) (PreH2 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < 1)) (PreH3 : (j < i)) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (10 <= m)) (PreH7 : (m <= 1000000000)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (1 <= j)) (PreH11 : (j <= i)) (PreH12 : (0 <= blocked)) (PreH13 : (blocked < m)) (PreH14 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH15 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH16 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH17 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH18 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH20 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH21 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH22 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH23 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  TT && emp 
|--
  “ forall (jj : Z), (((1 <= jj) /\ (jj < (j + 1 ))) -> (((@Znth Z) (jj) (((@replace_Znth Z) (j) ((((Znth j lA 0) * (1 % ( m ) ) ) % ( m ) )) (lBrow))) (0)) = (RowBrow (m) (n) (i) (jj)))) ”
  &&  “ (((blocked + (Znth j ((@replace_Znth Z) (j) ((((Znth j lA 0) * (1 % ( m ) ) ) % ( m ) )) (lBrow)) 0) ) % ( m ) ) = (RowBlocked (m) (n) (i) (((j + 1 ) - 1 )))) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (j) ((((Znth j lA 0) * (1 % ( m ) ) ) % ( m ) )) (lBrow)))) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (lQ)) = ((2 * n ) + 4 )) ”
  &&  “ (((@Zlength Z) (lA)) = (n + 2 )) ”
  &&  “ (((blocked + (Znth j ((@replace_Znth Z) (j) ((((Znth j lA 0) * (1 % ( m ) ) ) % ( m ) )) (lBrow)) 0) ) % ( m ) ) < m) ”
  &&  “ (0 <= ((blocked + (Znth j ((@replace_Znth Z) (j) ((((Znth j lA 0) * (1 % ( m ) ) ) % ( m ) )) (lBrow)) 0) ) % ( m ) )) ”
  &&  emp
).

Definition solver_entail_wit_11_4_split_goal_1 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z)  (PreH1 : ((((i - j ) - j ) - 1 ) < 0)) (PreH2 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < 1)) (PreH3 : (j < i)) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (10 <= m)) (PreH7 : (m <= 1000000000)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (1 <= j)) (PreH11 : (j <= i)) (PreH12 : (0 <= blocked)) (PreH13 : (blocked < m)) (PreH14 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH15 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH16 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH17 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH18 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH20 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH21 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH22 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH23 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  forall (jj : Z), (((1 <= jj) /\ (jj < (j + 1 ))) -> (((@Znth Z) (jj) (((@replace_Znth Z) (j) ((((Znth j lA 0) * (1 % ( m ) ) ) % ( m ) )) (lBrow))) (0)) = (RowBrow (m) (n) (i) (jj))))
.

Definition solver_entail_wit_11_4_split_goal_2 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z)  (PreH1 : ((((i - j ) - j ) - 1 ) < 0)) (PreH2 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < 1)) (PreH3 : (j < i)) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (10 <= m)) (PreH7 : (m <= 1000000000)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (1 <= j)) (PreH11 : (j <= i)) (PreH12 : (0 <= blocked)) (PreH13 : (blocked < m)) (PreH14 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH15 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH16 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH17 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH18 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH20 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH21 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH22 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH23 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (((blocked + (Znth j ((@replace_Znth Z) (j) ((((Znth j lA 0) * (1 % ( m ) ) ) % ( m ) )) (lBrow)) 0) ) % ( m ) ) = (RowBlocked (m) (n) (i) (((j + 1 ) - 1 ))))
.

Definition solver_entail_wit_11_4_split_goal_3 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z)  (PreH1 : ((((i - j ) - j ) - 1 ) < 0)) (PreH2 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < 1)) (PreH3 : (j < i)) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (10 <= m)) (PreH7 : (m <= 1000000000)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (1 <= j)) (PreH11 : (j <= i)) (PreH12 : (0 <= blocked)) (PreH13 : (blocked < m)) (PreH14 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH15 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH16 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH17 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH18 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH20 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH21 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH22 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH23 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (((@Zlength Z) (((@replace_Znth Z) (j) ((((Znth j lA 0) * (1 % ( m ) ) ) % ( m ) )) (lBrow)))) = (n + 2 ))
.

Definition solver_entail_wit_11_4_split_goal_4 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z)  (PreH1 : ((((i - j ) - j ) - 1 ) < 0)) (PreH2 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < 1)) (PreH3 : (j < i)) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (10 <= m)) (PreH7 : (m <= 1000000000)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (1 <= j)) (PreH11 : (j <= i)) (PreH12 : (0 <= blocked)) (PreH13 : (blocked < m)) (PreH14 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH15 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH16 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH17 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH18 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH20 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH21 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH22 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH23 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))
.

Definition solver_entail_wit_11_4_split_goal_5 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z)  (PreH1 : ((((i - j ) - j ) - 1 ) < 0)) (PreH2 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < 1)) (PreH3 : (j < i)) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (10 <= m)) (PreH7 : (m <= 1000000000)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (1 <= j)) (PreH11 : (j <= i)) (PreH12 : (0 <= blocked)) (PreH13 : (blocked < m)) (PreH14 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH15 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH16 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH17 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH18 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH20 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH21 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH22 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH23 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (((@Zlength Z) (lA)) = (n + 2 ))
.

Definition solver_entail_wit_11_4_split_goal_6 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z)  (PreH1 : ((((i - j ) - j ) - 1 ) < 0)) (PreH2 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < 1)) (PreH3 : (j < i)) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (10 <= m)) (PreH7 : (m <= 1000000000)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (1 <= j)) (PreH11 : (j <= i)) (PreH12 : (0 <= blocked)) (PreH13 : (blocked < m)) (PreH14 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH15 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH16 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH17 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH18 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH20 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH21 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH22 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH23 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (((blocked + (Znth j ((@replace_Znth Z) (j) ((((Znth j lA 0) * (1 % ( m ) ) ) % ( m ) )) (lBrow)) 0) ) % ( m ) ) < m)
.

Definition solver_entail_wit_11_4_split_goal_7 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z)  (PreH1 : ((((i - j ) - j ) - 1 ) < 0)) (PreH2 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < 1)) (PreH3 : (j < i)) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (10 <= m)) (PreH7 : (m <= 1000000000)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (1 <= j)) (PreH11 : (j <= i)) (PreH12 : (0 <= blocked)) (PreH13 : (blocked < m)) (PreH14 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH15 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH16 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH17 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH18 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH20 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH21 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH22 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH23 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (0 <= ((blocked + (Znth j ((@replace_Znth Z) (j) ((((Znth j lA 0) * (1 % ( m ) ) ) % ( m ) )) (lBrow)) 0) ) % ( m ) ))
.

Definition solver_entail_wit_12 :=
(
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (j >= i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (1 <= j)) (PreH9 : (j <= i)) (PreH10 : (0 <= blocked)) (PreH11 : (blocked < m)) (PreH12 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH13 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH14 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH15 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH16 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH18 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH19 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH20 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH21 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (Int64Array.full A (n + 2 ) ((@replace_Znth Z) (i) ((((((Znth (i - 1 ) lpow2 0) - blocked ) % ( m ) ) + m ) % ( m ) )) (lA)) )
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  (Int64Array.full P (n + 2 ) lP )
|--
  EX (lA_2: (@list Z))  (lpow2_2: (@list Z))  (lQ_2: (@list Z))  (lBrow_2: (@list Z))  (lP_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 5000) ”
  &&  “ (10 <= m) ”
  &&  “ (m <= 1000000000) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= blocked) ”
  &&  “ (blocked < m) ”
  &&  “ (((@Zlength Z) (lA_2)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (lpow2_2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (lQ_2)) = ((2 * n ) + 4 )) ”
  &&  “ (((@Zlength Z) (lBrow_2)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (lP_2)) = (n + 2 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2_2) (0)) = (Pow2Mod (k) (m)))) ”
  &&  “ (lA_2 = (DPA (m) (n) (i))) ”
  &&  “ (lQ_2 = (DPQ (m) (n) ((i - 1 )))) ”
  &&  “ (blocked = (RowBlocked (m) (n) (i) ((i - 1 )))) ”
  &&  “ forall (jj : Z), (((1 <= jj) /\ (jj < i)) -> (((@Znth Z) (jj) (lBrow_2) (0)) = (RowBrow (m) (n) (i) (jj)))) ”
  &&  (Int64Array.full A (n + 2 ) lA_2 )
  **  (Int64Array.full pow2 (n + 1 ) lpow2_2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ_2 )
  **  (Int64Array.full Brow (n + 2 ) lBrow_2 )
  **  (Int64Array.full P (n + 2 ) lP_2 )
) \/
(
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z)  (PreH1 : (j >= i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (1 <= j)) (PreH9 : (j <= i)) (PreH10 : (0 <= blocked)) (PreH11 : (blocked < m)) (PreH12 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH13 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH14 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH15 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH16 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH18 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH19 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH20 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH21 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  TT && emp 
|--
  “ forall (jj : Z), (((1 <= jj) /\ (jj < i)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj)))) ”
  &&  “ (blocked = (RowBlocked (m) (n) (i) ((i - 1 )))) ”
  &&  “ (((@Zlength Z) (lQ)) = ((2 * n ) + 4 )) ”
  &&  “ (((@Zlength Z) ((DPA (m) (n) (i)))) = (n + 2 )) ”
  &&  “ (((@replace_Znth Z) (i) ((((((Znth (i - 1 ) lpow2 0) - blocked ) % ( m ) ) + m ) % ( m ) )) (lA)) = (DPA (m) (n) (i))) ”
  &&  emp
).

Definition solver_entail_wit_12_split_goal_1 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z)  (PreH1 : (j >= i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (1 <= j)) (PreH9 : (j <= i)) (PreH10 : (0 <= blocked)) (PreH11 : (blocked < m)) (PreH12 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH13 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH14 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH15 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH16 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH18 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH19 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH20 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH21 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  forall (jj : Z), (((1 <= jj) /\ (jj < i)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))
.

Definition solver_entail_wit_12_split_goal_2 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z)  (PreH1 : (j >= i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (1 <= j)) (PreH9 : (j <= i)) (PreH10 : (0 <= blocked)) (PreH11 : (blocked < m)) (PreH12 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH13 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH14 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH15 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH16 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH18 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH19 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH20 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH21 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (blocked = (RowBlocked (m) (n) (i) ((i - 1 ))))
.

Definition solver_entail_wit_12_split_goal_3 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z)  (PreH1 : (j >= i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (1 <= j)) (PreH9 : (j <= i)) (PreH10 : (0 <= blocked)) (PreH11 : (blocked < m)) (PreH12 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH13 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH14 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH15 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH16 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH18 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH19 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH20 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH21 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))
.

Definition solver_entail_wit_12_split_goal_4 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z)  (PreH1 : (j >= i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (1 <= j)) (PreH9 : (j <= i)) (PreH10 : (0 <= blocked)) (PreH11 : (blocked < m)) (PreH12 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH13 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH14 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH15 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH16 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH18 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH19 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH20 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH21 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (((@Zlength Z) ((DPA (m) (n) (i)))) = (n + 2 ))
.

Definition solver_entail_wit_12_split_goal_5 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z)  (PreH1 : (j >= i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (1 <= j)) (PreH9 : (j <= i)) (PreH10 : (0 <= blocked)) (PreH11 : (blocked < m)) (PreH12 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH13 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH14 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH15 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH16 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH18 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH19 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH20 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH21 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (((@replace_Znth Z) (i) ((((((Znth (i - 1 ) lpow2 0) - blocked ) % ( m ) ) + m ) % ( m ) )) (lA)) = (DPA (m) (n) (i)))
.

Definition solver_entail_wit_13 :=
(
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 5000)) (PreH3 : (10 <= m)) (PreH4 : (m <= 1000000000)) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (0 <= blocked)) (PreH8 : (blocked < m)) (PreH9 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH10 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH11 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH12 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH13 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH15 : (lA = (DPA (m) (n) (i)))) (PreH16 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH17 : (blocked = (RowBlocked (m) (n) (i) ((i - 1 ))))) (PreH18 : forall (jj : Z), (((1 <= jj) /\ (jj < i)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (Int64Array.full A (n + 2 ) lA )
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  (Int64Array.full P (n + 2 ) lP )
|--
  EX (lA_2: (@list Z))  (lpow2_2: (@list Z))  (lQ_2: (@list Z))  (lBrow_2: (@list Z))  (lP_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 5000) ”
  &&  “ (10 <= m) ”
  &&  “ (m <= 1000000000) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ (0 <= blocked) ”
  &&  “ (blocked < m) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 < m) ”
  &&  “ (((@Zlength Z) (lA_2)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (lpow2_2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (lQ_2)) = ((2 * n ) + 4 )) ”
  &&  “ (((@Zlength Z) (lBrow_2)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (lP_2)) = (n + 2 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2_2) (0)) = (Pow2Mod (k) (m)))) ”
  &&  “ (lA_2 = (DPA (m) (n) (i))) ”
  &&  “ (lQ_2 = (DPQ (m) (n) ((i - 1 )))) ”
  &&  “ (blocked = (RowBlocked (m) (n) (i) ((i - 1 )))) ”
  &&  “ (0 = (RowRun (m) (n) (i) (0))) ”
  &&  “ forall (jj : Z), (((1 <= jj) /\ (jj < i)) -> (((@Znth Z) (jj) (lBrow_2) (0)) = (RowBrow (m) (n) (i) (jj)))) ”
  &&  “ forall (qq : Z), (((0 <= qq) /\ (qq < 0)) -> (((@Znth Z) (qq) (lP_2) (0)) = (RowP (m) (n) (i) (qq)))) ”
  &&  (Int64Array.full A (n + 2 ) lA_2 )
  **  (Int64Array.full pow2 (n + 1 ) lpow2_2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ_2 )
  **  (Int64Array.full Brow (n + 2 ) lBrow_2 )
  **  (Int64Array.full P (n + 2 ) lP_2 )
) \/
(
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (blocked: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 5000)) (PreH3 : (10 <= m)) (PreH4 : (m <= 1000000000)) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (0 <= blocked)) (PreH8 : (blocked < m)) (PreH9 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH10 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH11 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH12 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH13 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH15 : (lA = (DPA (m) (n) (i)))) (PreH16 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH17 : (blocked = (RowBlocked (m) (n) (i) ((i - 1 ))))) (PreH18 : forall (jj : Z), (((1 <= jj) /\ (jj < i)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  TT && emp 
|--
  “ forall (qq : Z), (((0 <= qq) /\ (qq < 0)) -> (((@Znth Z) (qq) (lP) (0)) = (RowP (m) (n) (i) (qq)))) ”
  &&  “ (0 = (RowRun (m) (n) (i) (0))) ”
  &&  “ (((@Zlength Z) (lQ)) = ((2 * n ) + 4 )) ”
  &&  “ (((@Zlength Z) (lA)) = (n + 2 )) ”
  &&  emp
).

Definition solver_entail_wit_13_split_goal_1 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (blocked: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 5000)) (PreH3 : (10 <= m)) (PreH4 : (m <= 1000000000)) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (0 <= blocked)) (PreH8 : (blocked < m)) (PreH9 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH10 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH11 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH12 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH13 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH15 : (lA = (DPA (m) (n) (i)))) (PreH16 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH17 : (blocked = (RowBlocked (m) (n) (i) ((i - 1 ))))) (PreH18 : forall (jj : Z), (((1 <= jj) /\ (jj < i)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  forall (qq : Z), (((0 <= qq) /\ (qq < 0)) -> (((@Znth Z) (qq) (lP) (0)) = (RowP (m) (n) (i) (qq))))
.

Definition solver_entail_wit_13_split_goal_2 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (blocked: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 5000)) (PreH3 : (10 <= m)) (PreH4 : (m <= 1000000000)) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (0 <= blocked)) (PreH8 : (blocked < m)) (PreH9 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH10 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH11 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH12 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH13 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH15 : (lA = (DPA (m) (n) (i)))) (PreH16 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH17 : (blocked = (RowBlocked (m) (n) (i) ((i - 1 ))))) (PreH18 : forall (jj : Z), (((1 <= jj) /\ (jj < i)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (0 = (RowRun (m) (n) (i) (0)))
.

Definition solver_entail_wit_13_split_goal_3 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (blocked: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 5000)) (PreH3 : (10 <= m)) (PreH4 : (m <= 1000000000)) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (0 <= blocked)) (PreH8 : (blocked < m)) (PreH9 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH10 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH11 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH12 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH13 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH15 : (lA = (DPA (m) (n) (i)))) (PreH16 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH17 : (blocked = (RowBlocked (m) (n) (i) ((i - 1 ))))) (PreH18 : forall (jj : Z), (((1 <= jj) /\ (jj < i)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))
.

Definition solver_entail_wit_13_split_goal_4 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (blocked: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 5000)) (PreH3 : (10 <= m)) (PreH4 : (m <= 1000000000)) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (0 <= blocked)) (PreH8 : (blocked < m)) (PreH9 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH10 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH11 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH12 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH13 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH15 : (lA = (DPA (m) (n) (i)))) (PreH16 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH17 : (blocked = (RowBlocked (m) (n) (i) ((i - 1 ))))) (PreH18 : forall (jj : Z), (((1 <= jj) /\ (jj < i)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (((@Zlength Z) (lA)) = (n + 2 ))
.

Definition solver_entail_wit_14_1 :=
(
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (q: Z) (blocked: Z) (run: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (q = 0)) (PreH2 : (q <= i)) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (10 <= m)) (PreH6 : (m <= 1000000000)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= q)) (PreH10 : (q <= (i + 1 ))) (PreH11 : (0 <= blocked)) (PreH12 : (blocked < m)) (PreH13 : (0 <= run)) (PreH14 : (run < m)) (PreH15 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH16 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH17 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH18 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH19 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH21 : (lA = (DPA (m) (n) (i)))) (PreH22 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH23 : (blocked = (RowBlocked (m) (n) (i) ((i - 1 ))))) (PreH24 : (run = (RowRun (m) (n) (i) (q)))) (PreH25 : forall (jj : Z), (((1 <= jj) /\ (jj < i)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))) (PreH26 : forall (qq : Z), (((0 <= qq) /\ (qq < q)) -> (((@Znth Z) (qq) (lP) (0)) = (RowP (m) (n) (i) (qq))))),
  (Int64Array.full P (n + 2 ) ((@replace_Znth Z) (q) (((run + 0 ) % ( m ) )) (lP)) )
  **  (Int64Array.full A (n + 2 ) lA )
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  (Int64Array.full Brow (n + 2 ) lBrow )
|--
  EX (lA_2: (@list Z))  (lpow2_2: (@list Z))  (lQ_2: (@list Z))  (lBrow_2: (@list Z))  (lP_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 5000) ”
  &&  “ (10 <= m) ”
  &&  “ (m <= 1000000000) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= (q + 1 )) ”
  &&  “ ((q + 1 ) <= (i + 1 )) ”
  &&  “ (0 <= blocked) ”
  &&  “ (blocked < m) ”
  &&  “ (0 <= ((run + 0 ) % ( m ) )) ”
  &&  “ (((run + 0 ) % ( m ) ) < m) ”
  &&  “ (((@Zlength Z) (lA_2)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (lpow2_2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (lQ_2)) = ((2 * n ) + 4 )) ”
  &&  “ (((@Zlength Z) (lBrow_2)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (lP_2)) = (n + 2 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2_2) (0)) = (Pow2Mod (k) (m)))) ”
  &&  “ (lA_2 = (DPA (m) (n) (i))) ”
  &&  “ (lQ_2 = (DPQ (m) (n) ((i - 1 )))) ”
  &&  “ (blocked = (RowBlocked (m) (n) (i) ((i - 1 )))) ”
  &&  “ (((run + 0 ) % ( m ) ) = (RowRun (m) (n) (i) ((q + 1 )))) ”
  &&  “ forall (jj : Z), (((1 <= jj) /\ (jj < i)) -> (((@Znth Z) (jj) (lBrow_2) (0)) = (RowBrow (m) (n) (i) (jj)))) ”
  &&  “ forall (qq : Z), (((0 <= qq) /\ (qq < (q + 1 ))) -> (((@Znth Z) (qq) (lP_2) (0)) = (RowP (m) (n) (i) (qq)))) ”
  &&  (Int64Array.full A (n + 2 ) lA_2 )
  **  (Int64Array.full pow2 (n + 1 ) lpow2_2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ_2 )
  **  (Int64Array.full Brow (n + 2 ) lBrow_2 )
  **  (Int64Array.full P (n + 2 ) lP_2 )
) \/
(
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (q: Z) (blocked: Z) (run: Z)  (PreH1 : (q = 0)) (PreH2 : (q <= i)) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (10 <= m)) (PreH6 : (m <= 1000000000)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= q)) (PreH10 : (q <= (i + 1 ))) (PreH11 : (0 <= blocked)) (PreH12 : (blocked < m)) (PreH13 : (0 <= run)) (PreH14 : (run < m)) (PreH15 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH16 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH17 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH18 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH19 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH21 : (lA = (DPA (m) (n) (i)))) (PreH22 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH23 : (blocked = (RowBlocked (m) (n) (i) ((i - 1 ))))) (PreH24 : (run = (RowRun (m) (n) (i) (q)))) (PreH25 : forall (jj : Z), (((1 <= jj) /\ (jj < i)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))) (PreH26 : forall (qq : Z), (((0 <= qq) /\ (qq < q)) -> (((@Znth Z) (qq) (lP) (0)) = (RowP (m) (n) (i) (qq))))),
  TT && emp 
|--
  “ forall (qq : Z), (((0 <= qq) /\ (qq < (q + 1 ))) -> (((@Znth Z) (qq) (((@replace_Znth Z) (q) (((run + 0 ) % ( m ) )) (lP))) (0)) = (RowP (m) (n) (i) (qq)))) ”
  &&  “ (((run + 0 ) % ( m ) ) = (RowRun (m) (n) (i) ((0 + 1 )))) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (0) (((run + 0 ) % ( m ) )) (lP)))) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (lQ)) = ((2 * n ) + 4 )) ”
  &&  “ (((@Zlength Z) (lA)) = (n + 2 )) ”
  &&  “ (((run + 0 ) % ( m ) ) < m) ”
  &&  “ (0 <= ((run + 0 ) % ( m ) )) ”
  &&  emp
).

Definition solver_entail_wit_14_1_split_goal_1 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (q: Z) (blocked: Z) (run: Z)  (PreH1 : (q = 0)) (PreH2 : (q <= i)) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (10 <= m)) (PreH6 : (m <= 1000000000)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= q)) (PreH10 : (q <= (i + 1 ))) (PreH11 : (0 <= blocked)) (PreH12 : (blocked < m)) (PreH13 : (0 <= run)) (PreH14 : (run < m)) (PreH15 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH16 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH17 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH18 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH19 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH21 : (lA = (DPA (m) (n) (i)))) (PreH22 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH23 : (blocked = (RowBlocked (m) (n) (i) ((i - 1 ))))) (PreH24 : (run = (RowRun (m) (n) (i) (q)))) (PreH25 : forall (jj : Z), (((1 <= jj) /\ (jj < i)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))) (PreH26 : forall (qq : Z), (((0 <= qq) /\ (qq < q)) -> (((@Znth Z) (qq) (lP) (0)) = (RowP (m) (n) (i) (qq))))),
  forall (qq : Z), (((0 <= qq) /\ (qq < (q + 1 ))) -> (((@Znth Z) (qq) (((@replace_Znth Z) (q) (((run + 0 ) % ( m ) )) (lP))) (0)) = (RowP (m) (n) (i) (qq))))
.

Definition solver_entail_wit_14_1_split_goal_2 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (q: Z) (blocked: Z) (run: Z)  (PreH1 : (q = 0)) (PreH2 : (q <= i)) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (10 <= m)) (PreH6 : (m <= 1000000000)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= q)) (PreH10 : (q <= (i + 1 ))) (PreH11 : (0 <= blocked)) (PreH12 : (blocked < m)) (PreH13 : (0 <= run)) (PreH14 : (run < m)) (PreH15 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH16 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH17 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH18 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH19 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH21 : (lA = (DPA (m) (n) (i)))) (PreH22 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH23 : (blocked = (RowBlocked (m) (n) (i) ((i - 1 ))))) (PreH24 : (run = (RowRun (m) (n) (i) (q)))) (PreH25 : forall (jj : Z), (((1 <= jj) /\ (jj < i)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))) (PreH26 : forall (qq : Z), (((0 <= qq) /\ (qq < q)) -> (((@Znth Z) (qq) (lP) (0)) = (RowP (m) (n) (i) (qq))))),
  (((run + 0 ) % ( m ) ) = (RowRun (m) (n) (i) ((0 + 1 ))))
.

Definition solver_entail_wit_14_1_split_goal_3 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (q: Z) (blocked: Z) (run: Z)  (PreH1 : (q = 0)) (PreH2 : (q <= i)) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (10 <= m)) (PreH6 : (m <= 1000000000)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= q)) (PreH10 : (q <= (i + 1 ))) (PreH11 : (0 <= blocked)) (PreH12 : (blocked < m)) (PreH13 : (0 <= run)) (PreH14 : (run < m)) (PreH15 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH16 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH17 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH18 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH19 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH21 : (lA = (DPA (m) (n) (i)))) (PreH22 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH23 : (blocked = (RowBlocked (m) (n) (i) ((i - 1 ))))) (PreH24 : (run = (RowRun (m) (n) (i) (q)))) (PreH25 : forall (jj : Z), (((1 <= jj) /\ (jj < i)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))) (PreH26 : forall (qq : Z), (((0 <= qq) /\ (qq < q)) -> (((@Znth Z) (qq) (lP) (0)) = (RowP (m) (n) (i) (qq))))),
  (((@Zlength Z) (((@replace_Znth Z) (0) (((run + 0 ) % ( m ) )) (lP)))) = (n + 2 ))
.

Definition solver_entail_wit_14_1_split_goal_4 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (q: Z) (blocked: Z) (run: Z)  (PreH1 : (q = 0)) (PreH2 : (q <= i)) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (10 <= m)) (PreH6 : (m <= 1000000000)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= q)) (PreH10 : (q <= (i + 1 ))) (PreH11 : (0 <= blocked)) (PreH12 : (blocked < m)) (PreH13 : (0 <= run)) (PreH14 : (run < m)) (PreH15 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH16 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH17 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH18 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH19 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH21 : (lA = (DPA (m) (n) (i)))) (PreH22 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH23 : (blocked = (RowBlocked (m) (n) (i) ((i - 1 ))))) (PreH24 : (run = (RowRun (m) (n) (i) (q)))) (PreH25 : forall (jj : Z), (((1 <= jj) /\ (jj < i)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))) (PreH26 : forall (qq : Z), (((0 <= qq) /\ (qq < q)) -> (((@Znth Z) (qq) (lP) (0)) = (RowP (m) (n) (i) (qq))))),
  (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))
.

Definition solver_entail_wit_14_1_split_goal_5 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (q: Z) (blocked: Z) (run: Z)  (PreH1 : (q = 0)) (PreH2 : (q <= i)) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (10 <= m)) (PreH6 : (m <= 1000000000)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= q)) (PreH10 : (q <= (i + 1 ))) (PreH11 : (0 <= blocked)) (PreH12 : (blocked < m)) (PreH13 : (0 <= run)) (PreH14 : (run < m)) (PreH15 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH16 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH17 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH18 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH19 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH21 : (lA = (DPA (m) (n) (i)))) (PreH22 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH23 : (blocked = (RowBlocked (m) (n) (i) ((i - 1 ))))) (PreH24 : (run = (RowRun (m) (n) (i) (q)))) (PreH25 : forall (jj : Z), (((1 <= jj) /\ (jj < i)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))) (PreH26 : forall (qq : Z), (((0 <= qq) /\ (qq < q)) -> (((@Znth Z) (qq) (lP) (0)) = (RowP (m) (n) (i) (qq))))),
  (((@Zlength Z) (lA)) = (n + 2 ))
.

Definition solver_entail_wit_14_1_split_goal_6 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (q: Z) (blocked: Z) (run: Z)  (PreH1 : (q = 0)) (PreH2 : (q <= i)) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (10 <= m)) (PreH6 : (m <= 1000000000)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= q)) (PreH10 : (q <= (i + 1 ))) (PreH11 : (0 <= blocked)) (PreH12 : (blocked < m)) (PreH13 : (0 <= run)) (PreH14 : (run < m)) (PreH15 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH16 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH17 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH18 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH19 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH21 : (lA = (DPA (m) (n) (i)))) (PreH22 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH23 : (blocked = (RowBlocked (m) (n) (i) ((i - 1 ))))) (PreH24 : (run = (RowRun (m) (n) (i) (q)))) (PreH25 : forall (jj : Z), (((1 <= jj) /\ (jj < i)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))) (PreH26 : forall (qq : Z), (((0 <= qq) /\ (qq < q)) -> (((@Znth Z) (qq) (lP) (0)) = (RowP (m) (n) (i) (qq))))),
  (((run + 0 ) % ( m ) ) < m)
.

Definition solver_entail_wit_14_1_split_goal_7 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (q: Z) (blocked: Z) (run: Z)  (PreH1 : (q = 0)) (PreH2 : (q <= i)) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (10 <= m)) (PreH6 : (m <= 1000000000)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= q)) (PreH10 : (q <= (i + 1 ))) (PreH11 : (0 <= blocked)) (PreH12 : (blocked < m)) (PreH13 : (0 <= run)) (PreH14 : (run < m)) (PreH15 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH16 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH17 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH18 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH19 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH21 : (lA = (DPA (m) (n) (i)))) (PreH22 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH23 : (blocked = (RowBlocked (m) (n) (i) ((i - 1 ))))) (PreH24 : (run = (RowRun (m) (n) (i) (q)))) (PreH25 : forall (jj : Z), (((1 <= jj) /\ (jj < i)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))) (PreH26 : forall (qq : Z), (((0 <= qq) /\ (qq < q)) -> (((@Znth Z) (qq) (lP) (0)) = (RowP (m) (n) (i) (qq))))),
  (0 <= ((run + 0 ) % ( m ) ))
.

Definition solver_entail_wit_14_2 :=
(
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (q: Z) (blocked: Z) (run: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (q < i)) (PreH2 : (q <> 0)) (PreH3 : (q <= i)) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (10 <= m)) (PreH7 : (m <= 1000000000)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= q)) (PreH11 : (q <= (i + 1 ))) (PreH12 : (0 <= blocked)) (PreH13 : (blocked < m)) (PreH14 : (0 <= run)) (PreH15 : (run < m)) (PreH16 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH17 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH18 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH19 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH20 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH22 : (lA = (DPA (m) (n) (i)))) (PreH23 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH24 : (blocked = (RowBlocked (m) (n) (i) ((i - 1 ))))) (PreH25 : (run = (RowRun (m) (n) (i) (q)))) (PreH26 : forall (jj : Z), (((1 <= jj) /\ (jj < i)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))) (PreH27 : forall (qq : Z), (((0 <= qq) /\ (qq < q)) -> (((@Znth Z) (qq) (lP) (0)) = (RowP (m) (n) (i) (qq))))),
  (Int64Array.full P (n + 2 ) ((@replace_Znth Z) (q) (((run + (Znth q lBrow 0) ) % ( m ) )) (lP)) )
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  (Int64Array.full A (n + 2 ) lA )
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
|--
  EX (lA_2: (@list Z))  (lpow2_2: (@list Z))  (lQ_2: (@list Z))  (lBrow_2: (@list Z))  (lP_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 5000) ”
  &&  “ (10 <= m) ”
  &&  “ (m <= 1000000000) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= (q + 1 )) ”
  &&  “ ((q + 1 ) <= (i + 1 )) ”
  &&  “ (0 <= blocked) ”
  &&  “ (blocked < m) ”
  &&  “ (0 <= ((run + (Znth q lBrow 0) ) % ( m ) )) ”
  &&  “ (((run + (Znth q lBrow 0) ) % ( m ) ) < m) ”
  &&  “ (((@Zlength Z) (lA_2)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (lpow2_2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (lQ_2)) = ((2 * n ) + 4 )) ”
  &&  “ (((@Zlength Z) (lBrow_2)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (lP_2)) = (n + 2 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2_2) (0)) = (Pow2Mod (k) (m)))) ”
  &&  “ (lA_2 = (DPA (m) (n) (i))) ”
  &&  “ (lQ_2 = (DPQ (m) (n) ((i - 1 )))) ”
  &&  “ (blocked = (RowBlocked (m) (n) (i) ((i - 1 )))) ”
  &&  “ (((run + (Znth q lBrow 0) ) % ( m ) ) = (RowRun (m) (n) (i) ((q + 1 )))) ”
  &&  “ forall (jj : Z), (((1 <= jj) /\ (jj < i)) -> (((@Znth Z) (jj) (lBrow_2) (0)) = (RowBrow (m) (n) (i) (jj)))) ”
  &&  “ forall (qq : Z), (((0 <= qq) /\ (qq < (q + 1 ))) -> (((@Znth Z) (qq) (lP_2) (0)) = (RowP (m) (n) (i) (qq)))) ”
  &&  (Int64Array.full A (n + 2 ) lA_2 )
  **  (Int64Array.full pow2 (n + 1 ) lpow2_2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ_2 )
  **  (Int64Array.full Brow (n + 2 ) lBrow_2 )
  **  (Int64Array.full P (n + 2 ) lP_2 )
) \/
(
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (q: Z) (blocked: Z) (run: Z)  (PreH1 : (q < i)) (PreH2 : (q <> 0)) (PreH3 : (q <= i)) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (10 <= m)) (PreH7 : (m <= 1000000000)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= q)) (PreH11 : (q <= (i + 1 ))) (PreH12 : (0 <= blocked)) (PreH13 : (blocked < m)) (PreH14 : (0 <= run)) (PreH15 : (run < m)) (PreH16 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH17 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH18 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH19 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH20 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH22 : (lA = (DPA (m) (n) (i)))) (PreH23 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH24 : (blocked = (RowBlocked (m) (n) (i) ((i - 1 ))))) (PreH25 : (run = (RowRun (m) (n) (i) (q)))) (PreH26 : forall (jj : Z), (((1 <= jj) /\ (jj < i)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))) (PreH27 : forall (qq : Z), (((0 <= qq) /\ (qq < q)) -> (((@Znth Z) (qq) (lP) (0)) = (RowP (m) (n) (i) (qq))))),
  TT && emp 
|--
  “ forall (qq : Z), (((0 <= qq) /\ (qq < (q + 1 ))) -> (((@Znth Z) (qq) (((@replace_Znth Z) (q) (((run + (Znth q lBrow 0) ) % ( m ) )) (lP))) (0)) = (RowP (m) (n) (i) (qq)))) ”
  &&  “ (((run + (Znth q lBrow 0) ) % ( m ) ) = (RowRun (m) (n) (i) ((q + 1 )))) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (q) (((run + (Znth q lBrow 0) ) % ( m ) )) (lP)))) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (lQ)) = ((2 * n ) + 4 )) ”
  &&  “ (((@Zlength Z) (lA)) = (n + 2 )) ”
  &&  “ (((run + (Znth q lBrow 0) ) % ( m ) ) < m) ”
  &&  “ (0 <= ((run + (Znth q lBrow 0) ) % ( m ) )) ”
  &&  emp
).

Definition solver_entail_wit_14_2_split_goal_1 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (q: Z) (blocked: Z) (run: Z)  (PreH1 : (q < i)) (PreH2 : (q <> 0)) (PreH3 : (q <= i)) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (10 <= m)) (PreH7 : (m <= 1000000000)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= q)) (PreH11 : (q <= (i + 1 ))) (PreH12 : (0 <= blocked)) (PreH13 : (blocked < m)) (PreH14 : (0 <= run)) (PreH15 : (run < m)) (PreH16 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH17 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH18 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH19 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH20 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH22 : (lA = (DPA (m) (n) (i)))) (PreH23 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH24 : (blocked = (RowBlocked (m) (n) (i) ((i - 1 ))))) (PreH25 : (run = (RowRun (m) (n) (i) (q)))) (PreH26 : forall (jj : Z), (((1 <= jj) /\ (jj < i)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))) (PreH27 : forall (qq : Z), (((0 <= qq) /\ (qq < q)) -> (((@Znth Z) (qq) (lP) (0)) = (RowP (m) (n) (i) (qq))))),
  forall (qq : Z), (((0 <= qq) /\ (qq < (q + 1 ))) -> (((@Znth Z) (qq) (((@replace_Znth Z) (q) (((run + (Znth q lBrow 0) ) % ( m ) )) (lP))) (0)) = (RowP (m) (n) (i) (qq))))
.

Definition solver_entail_wit_14_2_split_goal_2 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (q: Z) (blocked: Z) (run: Z)  (PreH1 : (q < i)) (PreH2 : (q <> 0)) (PreH3 : (q <= i)) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (10 <= m)) (PreH7 : (m <= 1000000000)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= q)) (PreH11 : (q <= (i + 1 ))) (PreH12 : (0 <= blocked)) (PreH13 : (blocked < m)) (PreH14 : (0 <= run)) (PreH15 : (run < m)) (PreH16 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH17 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH18 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH19 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH20 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH22 : (lA = (DPA (m) (n) (i)))) (PreH23 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH24 : (blocked = (RowBlocked (m) (n) (i) ((i - 1 ))))) (PreH25 : (run = (RowRun (m) (n) (i) (q)))) (PreH26 : forall (jj : Z), (((1 <= jj) /\ (jj < i)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))) (PreH27 : forall (qq : Z), (((0 <= qq) /\ (qq < q)) -> (((@Znth Z) (qq) (lP) (0)) = (RowP (m) (n) (i) (qq))))),
  (((run + (Znth q lBrow 0) ) % ( m ) ) = (RowRun (m) (n) (i) ((q + 1 ))))
.

Definition solver_entail_wit_14_2_split_goal_3 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (q: Z) (blocked: Z) (run: Z)  (PreH1 : (q < i)) (PreH2 : (q <> 0)) (PreH3 : (q <= i)) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (10 <= m)) (PreH7 : (m <= 1000000000)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= q)) (PreH11 : (q <= (i + 1 ))) (PreH12 : (0 <= blocked)) (PreH13 : (blocked < m)) (PreH14 : (0 <= run)) (PreH15 : (run < m)) (PreH16 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH17 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH18 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH19 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH20 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH22 : (lA = (DPA (m) (n) (i)))) (PreH23 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH24 : (blocked = (RowBlocked (m) (n) (i) ((i - 1 ))))) (PreH25 : (run = (RowRun (m) (n) (i) (q)))) (PreH26 : forall (jj : Z), (((1 <= jj) /\ (jj < i)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))) (PreH27 : forall (qq : Z), (((0 <= qq) /\ (qq < q)) -> (((@Znth Z) (qq) (lP) (0)) = (RowP (m) (n) (i) (qq))))),
  (((@Zlength Z) (((@replace_Znth Z) (q) (((run + (Znth q lBrow 0) ) % ( m ) )) (lP)))) = (n + 2 ))
.

Definition solver_entail_wit_14_2_split_goal_4 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (q: Z) (blocked: Z) (run: Z)  (PreH1 : (q < i)) (PreH2 : (q <> 0)) (PreH3 : (q <= i)) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (10 <= m)) (PreH7 : (m <= 1000000000)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= q)) (PreH11 : (q <= (i + 1 ))) (PreH12 : (0 <= blocked)) (PreH13 : (blocked < m)) (PreH14 : (0 <= run)) (PreH15 : (run < m)) (PreH16 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH17 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH18 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH19 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH20 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH22 : (lA = (DPA (m) (n) (i)))) (PreH23 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH24 : (blocked = (RowBlocked (m) (n) (i) ((i - 1 ))))) (PreH25 : (run = (RowRun (m) (n) (i) (q)))) (PreH26 : forall (jj : Z), (((1 <= jj) /\ (jj < i)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))) (PreH27 : forall (qq : Z), (((0 <= qq) /\ (qq < q)) -> (((@Znth Z) (qq) (lP) (0)) = (RowP (m) (n) (i) (qq))))),
  (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))
.

Definition solver_entail_wit_14_2_split_goal_5 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (q: Z) (blocked: Z) (run: Z)  (PreH1 : (q < i)) (PreH2 : (q <> 0)) (PreH3 : (q <= i)) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (10 <= m)) (PreH7 : (m <= 1000000000)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= q)) (PreH11 : (q <= (i + 1 ))) (PreH12 : (0 <= blocked)) (PreH13 : (blocked < m)) (PreH14 : (0 <= run)) (PreH15 : (run < m)) (PreH16 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH17 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH18 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH19 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH20 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH22 : (lA = (DPA (m) (n) (i)))) (PreH23 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH24 : (blocked = (RowBlocked (m) (n) (i) ((i - 1 ))))) (PreH25 : (run = (RowRun (m) (n) (i) (q)))) (PreH26 : forall (jj : Z), (((1 <= jj) /\ (jj < i)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))) (PreH27 : forall (qq : Z), (((0 <= qq) /\ (qq < q)) -> (((@Znth Z) (qq) (lP) (0)) = (RowP (m) (n) (i) (qq))))),
  (((@Zlength Z) (lA)) = (n + 2 ))
.

Definition solver_entail_wit_14_2_split_goal_6 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (q: Z) (blocked: Z) (run: Z)  (PreH1 : (q < i)) (PreH2 : (q <> 0)) (PreH3 : (q <= i)) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (10 <= m)) (PreH7 : (m <= 1000000000)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= q)) (PreH11 : (q <= (i + 1 ))) (PreH12 : (0 <= blocked)) (PreH13 : (blocked < m)) (PreH14 : (0 <= run)) (PreH15 : (run < m)) (PreH16 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH17 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH18 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH19 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH20 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH22 : (lA = (DPA (m) (n) (i)))) (PreH23 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH24 : (blocked = (RowBlocked (m) (n) (i) ((i - 1 ))))) (PreH25 : (run = (RowRun (m) (n) (i) (q)))) (PreH26 : forall (jj : Z), (((1 <= jj) /\ (jj < i)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))) (PreH27 : forall (qq : Z), (((0 <= qq) /\ (qq < q)) -> (((@Znth Z) (qq) (lP) (0)) = (RowP (m) (n) (i) (qq))))),
  (((run + (Znth q lBrow 0) ) % ( m ) ) < m)
.

Definition solver_entail_wit_14_2_split_goal_7 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (q: Z) (blocked: Z) (run: Z)  (PreH1 : (q < i)) (PreH2 : (q <> 0)) (PreH3 : (q <= i)) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (10 <= m)) (PreH7 : (m <= 1000000000)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= q)) (PreH11 : (q <= (i + 1 ))) (PreH12 : (0 <= blocked)) (PreH13 : (blocked < m)) (PreH14 : (0 <= run)) (PreH15 : (run < m)) (PreH16 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH17 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH18 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH19 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH20 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH22 : (lA = (DPA (m) (n) (i)))) (PreH23 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH24 : (blocked = (RowBlocked (m) (n) (i) ((i - 1 ))))) (PreH25 : (run = (RowRun (m) (n) (i) (q)))) (PreH26 : forall (jj : Z), (((1 <= jj) /\ (jj < i)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))) (PreH27 : forall (qq : Z), (((0 <= qq) /\ (qq < q)) -> (((@Znth Z) (qq) (lP) (0)) = (RowP (m) (n) (i) (qq))))),
  (0 <= ((run + (Znth q lBrow 0) ) % ( m ) ))
.

Definition solver_entail_wit_14_3 :=
(
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (q: Z) (blocked: Z) (run: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (q >= i)) (PreH2 : (q <> 0)) (PreH3 : (q <= i)) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (10 <= m)) (PreH7 : (m <= 1000000000)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= q)) (PreH11 : (q <= (i + 1 ))) (PreH12 : (0 <= blocked)) (PreH13 : (blocked < m)) (PreH14 : (0 <= run)) (PreH15 : (run < m)) (PreH16 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH17 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH18 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH19 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH20 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH22 : (lA = (DPA (m) (n) (i)))) (PreH23 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH24 : (blocked = (RowBlocked (m) (n) (i) ((i - 1 ))))) (PreH25 : (run = (RowRun (m) (n) (i) (q)))) (PreH26 : forall (jj : Z), (((1 <= jj) /\ (jj < i)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))) (PreH27 : forall (qq : Z), (((0 <= qq) /\ (qq < q)) -> (((@Znth Z) (qq) (lP) (0)) = (RowP (m) (n) (i) (qq))))),
  (Int64Array.full P (n + 2 ) ((@replace_Znth Z) (q) (((run + (Znth i lA 0) ) % ( m ) )) (lP)) )
  **  (Int64Array.full A (n + 2 ) lA )
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  (Int64Array.full Brow (n + 2 ) lBrow )
|--
  EX (lA_2: (@list Z))  (lpow2_2: (@list Z))  (lQ_2: (@list Z))  (lBrow_2: (@list Z))  (lP_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 5000) ”
  &&  “ (10 <= m) ”
  &&  “ (m <= 1000000000) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= (q + 1 )) ”
  &&  “ ((q + 1 ) <= (i + 1 )) ”
  &&  “ (0 <= blocked) ”
  &&  “ (blocked < m) ”
  &&  “ (0 <= ((run + (Znth i lA 0) ) % ( m ) )) ”
  &&  “ (((run + (Znth i lA 0) ) % ( m ) ) < m) ”
  &&  “ (((@Zlength Z) (lA_2)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (lpow2_2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (lQ_2)) = ((2 * n ) + 4 )) ”
  &&  “ (((@Zlength Z) (lBrow_2)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (lP_2)) = (n + 2 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2_2) (0)) = (Pow2Mod (k) (m)))) ”
  &&  “ (lA_2 = (DPA (m) (n) (i))) ”
  &&  “ (lQ_2 = (DPQ (m) (n) ((i - 1 )))) ”
  &&  “ (blocked = (RowBlocked (m) (n) (i) ((i - 1 )))) ”
  &&  “ (((run + (Znth i lA 0) ) % ( m ) ) = (RowRun (m) (n) (i) ((q + 1 )))) ”
  &&  “ forall (jj : Z), (((1 <= jj) /\ (jj < i)) -> (((@Znth Z) (jj) (lBrow_2) (0)) = (RowBrow (m) (n) (i) (jj)))) ”
  &&  “ forall (qq : Z), (((0 <= qq) /\ (qq < (q + 1 ))) -> (((@Znth Z) (qq) (lP_2) (0)) = (RowP (m) (n) (i) (qq)))) ”
  &&  (Int64Array.full A (n + 2 ) lA_2 )
  **  (Int64Array.full pow2 (n + 1 ) lpow2_2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ_2 )
  **  (Int64Array.full Brow (n + 2 ) lBrow_2 )
  **  (Int64Array.full P (n + 2 ) lP_2 )
) \/
(
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (q: Z) (blocked: Z) (run: Z)  (PreH1 : (q >= i)) (PreH2 : (q <> 0)) (PreH3 : (q <= i)) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (10 <= m)) (PreH7 : (m <= 1000000000)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= q)) (PreH11 : (q <= (i + 1 ))) (PreH12 : (0 <= blocked)) (PreH13 : (blocked < m)) (PreH14 : (0 <= run)) (PreH15 : (run < m)) (PreH16 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH17 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH18 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH19 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH20 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH22 : (lA = (DPA (m) (n) (i)))) (PreH23 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH24 : (blocked = (RowBlocked (m) (n) (i) ((i - 1 ))))) (PreH25 : (run = (RowRun (m) (n) (i) (q)))) (PreH26 : forall (jj : Z), (((1 <= jj) /\ (jj < i)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))) (PreH27 : forall (qq : Z), (((0 <= qq) /\ (qq < q)) -> (((@Znth Z) (qq) (lP) (0)) = (RowP (m) (n) (i) (qq))))),
  TT && emp 
|--
  “ forall (qq : Z), (((0 <= qq) /\ (qq < (q + 1 ))) -> (((@Znth Z) (qq) (((@replace_Znth Z) (q) (((run + (Znth i lA 0) ) % ( m ) )) (lP))) (0)) = (RowP (m) (n) (i) (qq)))) ”
  &&  “ (((run + (Znth i lA 0) ) % ( m ) ) = (RowRun (m) (n) (i) ((q + 1 )))) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (q) (((run + (Znth i lA 0) ) % ( m ) )) (lP)))) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (lQ)) = ((2 * n ) + 4 )) ”
  &&  “ (((@Zlength Z) (lA)) = (n + 2 )) ”
  &&  “ (((run + (Znth i lA 0) ) % ( m ) ) < m) ”
  &&  “ (0 <= ((run + (Znth i lA 0) ) % ( m ) )) ”
  &&  emp
).

Definition solver_entail_wit_14_3_split_goal_1 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (q: Z) (blocked: Z) (run: Z)  (PreH1 : (q >= i)) (PreH2 : (q <> 0)) (PreH3 : (q <= i)) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (10 <= m)) (PreH7 : (m <= 1000000000)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= q)) (PreH11 : (q <= (i + 1 ))) (PreH12 : (0 <= blocked)) (PreH13 : (blocked < m)) (PreH14 : (0 <= run)) (PreH15 : (run < m)) (PreH16 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH17 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH18 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH19 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH20 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH22 : (lA = (DPA (m) (n) (i)))) (PreH23 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH24 : (blocked = (RowBlocked (m) (n) (i) ((i - 1 ))))) (PreH25 : (run = (RowRun (m) (n) (i) (q)))) (PreH26 : forall (jj : Z), (((1 <= jj) /\ (jj < i)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))) (PreH27 : forall (qq : Z), (((0 <= qq) /\ (qq < q)) -> (((@Znth Z) (qq) (lP) (0)) = (RowP (m) (n) (i) (qq))))),
  forall (qq : Z), (((0 <= qq) /\ (qq < (q + 1 ))) -> (((@Znth Z) (qq) (((@replace_Znth Z) (q) (((run + (Znth i lA 0) ) % ( m ) )) (lP))) (0)) = (RowP (m) (n) (i) (qq))))
.

Definition solver_entail_wit_14_3_split_goal_2 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (q: Z) (blocked: Z) (run: Z)  (PreH1 : (q >= i)) (PreH2 : (q <> 0)) (PreH3 : (q <= i)) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (10 <= m)) (PreH7 : (m <= 1000000000)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= q)) (PreH11 : (q <= (i + 1 ))) (PreH12 : (0 <= blocked)) (PreH13 : (blocked < m)) (PreH14 : (0 <= run)) (PreH15 : (run < m)) (PreH16 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH17 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH18 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH19 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH20 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH22 : (lA = (DPA (m) (n) (i)))) (PreH23 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH24 : (blocked = (RowBlocked (m) (n) (i) ((i - 1 ))))) (PreH25 : (run = (RowRun (m) (n) (i) (q)))) (PreH26 : forall (jj : Z), (((1 <= jj) /\ (jj < i)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))) (PreH27 : forall (qq : Z), (((0 <= qq) /\ (qq < q)) -> (((@Znth Z) (qq) (lP) (0)) = (RowP (m) (n) (i) (qq))))),
  (((run + (Znth i lA 0) ) % ( m ) ) = (RowRun (m) (n) (i) ((q + 1 ))))
.

Definition solver_entail_wit_14_3_split_goal_3 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (q: Z) (blocked: Z) (run: Z)  (PreH1 : (q >= i)) (PreH2 : (q <> 0)) (PreH3 : (q <= i)) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (10 <= m)) (PreH7 : (m <= 1000000000)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= q)) (PreH11 : (q <= (i + 1 ))) (PreH12 : (0 <= blocked)) (PreH13 : (blocked < m)) (PreH14 : (0 <= run)) (PreH15 : (run < m)) (PreH16 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH17 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH18 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH19 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH20 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH22 : (lA = (DPA (m) (n) (i)))) (PreH23 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH24 : (blocked = (RowBlocked (m) (n) (i) ((i - 1 ))))) (PreH25 : (run = (RowRun (m) (n) (i) (q)))) (PreH26 : forall (jj : Z), (((1 <= jj) /\ (jj < i)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))) (PreH27 : forall (qq : Z), (((0 <= qq) /\ (qq < q)) -> (((@Znth Z) (qq) (lP) (0)) = (RowP (m) (n) (i) (qq))))),
  (((@Zlength Z) (((@replace_Znth Z) (q) (((run + (Znth i lA 0) ) % ( m ) )) (lP)))) = (n + 2 ))
.

Definition solver_entail_wit_14_3_split_goal_4 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (q: Z) (blocked: Z) (run: Z)  (PreH1 : (q >= i)) (PreH2 : (q <> 0)) (PreH3 : (q <= i)) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (10 <= m)) (PreH7 : (m <= 1000000000)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= q)) (PreH11 : (q <= (i + 1 ))) (PreH12 : (0 <= blocked)) (PreH13 : (blocked < m)) (PreH14 : (0 <= run)) (PreH15 : (run < m)) (PreH16 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH17 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH18 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH19 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH20 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH22 : (lA = (DPA (m) (n) (i)))) (PreH23 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH24 : (blocked = (RowBlocked (m) (n) (i) ((i - 1 ))))) (PreH25 : (run = (RowRun (m) (n) (i) (q)))) (PreH26 : forall (jj : Z), (((1 <= jj) /\ (jj < i)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))) (PreH27 : forall (qq : Z), (((0 <= qq) /\ (qq < q)) -> (((@Znth Z) (qq) (lP) (0)) = (RowP (m) (n) (i) (qq))))),
  (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))
.

Definition solver_entail_wit_14_3_split_goal_5 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (q: Z) (blocked: Z) (run: Z)  (PreH1 : (q >= i)) (PreH2 : (q <> 0)) (PreH3 : (q <= i)) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (10 <= m)) (PreH7 : (m <= 1000000000)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= q)) (PreH11 : (q <= (i + 1 ))) (PreH12 : (0 <= blocked)) (PreH13 : (blocked < m)) (PreH14 : (0 <= run)) (PreH15 : (run < m)) (PreH16 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH17 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH18 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH19 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH20 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH22 : (lA = (DPA (m) (n) (i)))) (PreH23 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH24 : (blocked = (RowBlocked (m) (n) (i) ((i - 1 ))))) (PreH25 : (run = (RowRun (m) (n) (i) (q)))) (PreH26 : forall (jj : Z), (((1 <= jj) /\ (jj < i)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))) (PreH27 : forall (qq : Z), (((0 <= qq) /\ (qq < q)) -> (((@Znth Z) (qq) (lP) (0)) = (RowP (m) (n) (i) (qq))))),
  (((@Zlength Z) (lA)) = (n + 2 ))
.

Definition solver_entail_wit_14_3_split_goal_6 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (q: Z) (blocked: Z) (run: Z)  (PreH1 : (q >= i)) (PreH2 : (q <> 0)) (PreH3 : (q <= i)) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (10 <= m)) (PreH7 : (m <= 1000000000)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= q)) (PreH11 : (q <= (i + 1 ))) (PreH12 : (0 <= blocked)) (PreH13 : (blocked < m)) (PreH14 : (0 <= run)) (PreH15 : (run < m)) (PreH16 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH17 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH18 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH19 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH20 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH22 : (lA = (DPA (m) (n) (i)))) (PreH23 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH24 : (blocked = (RowBlocked (m) (n) (i) ((i - 1 ))))) (PreH25 : (run = (RowRun (m) (n) (i) (q)))) (PreH26 : forall (jj : Z), (((1 <= jj) /\ (jj < i)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))) (PreH27 : forall (qq : Z), (((0 <= qq) /\ (qq < q)) -> (((@Znth Z) (qq) (lP) (0)) = (RowP (m) (n) (i) (qq))))),
  (((run + (Znth i lA 0) ) % ( m ) ) < m)
.

Definition solver_entail_wit_14_3_split_goal_7 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (q: Z) (blocked: Z) (run: Z)  (PreH1 : (q >= i)) (PreH2 : (q <> 0)) (PreH3 : (q <= i)) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (10 <= m)) (PreH7 : (m <= 1000000000)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= q)) (PreH11 : (q <= (i + 1 ))) (PreH12 : (0 <= blocked)) (PreH13 : (blocked < m)) (PreH14 : (0 <= run)) (PreH15 : (run < m)) (PreH16 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH17 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH18 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH19 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH20 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH22 : (lA = (DPA (m) (n) (i)))) (PreH23 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH24 : (blocked = (RowBlocked (m) (n) (i) ((i - 1 ))))) (PreH25 : (run = (RowRun (m) (n) (i) (q)))) (PreH26 : forall (jj : Z), (((1 <= jj) /\ (jj < i)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))) (PreH27 : forall (qq : Z), (((0 <= qq) /\ (qq < q)) -> (((@Znth Z) (qq) (lP) (0)) = (RowP (m) (n) (i) (qq))))),
  (0 <= ((run + (Znth i lA 0) ) % ( m ) ))
.

Definition solver_entail_wit_15 :=
(
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (q: Z) (blocked: Z) (run: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (q > i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= q)) (PreH9 : (q <= (i + 1 ))) (PreH10 : (0 <= blocked)) (PreH11 : (blocked < m)) (PreH12 : (0 <= run)) (PreH13 : (run < m)) (PreH14 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH15 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH16 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH17 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH18 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH20 : (lA = (DPA (m) (n) (i)))) (PreH21 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH22 : (blocked = (RowBlocked (m) (n) (i) ((i - 1 ))))) (PreH23 : (run = (RowRun (m) (n) (i) (q)))) (PreH24 : forall (jj : Z), (((1 <= jj) /\ (jj < i)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))) (PreH25 : forall (qq : Z), (((0 <= qq) /\ (qq < q)) -> (((@Znth Z) (qq) (lP) (0)) = (RowP (m) (n) (i) (qq))))),
  (Int64Array.full A (n + 2 ) lA )
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  (Int64Array.full P (n + 2 ) lP )
|--
  EX (lA_2: (@list Z))  (lpow2_2: (@list Z))  (lQ_2: (@list Z))  (lBrow_2: (@list Z))  (lP_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 5000) ”
  &&  “ (10 <= m) ”
  &&  “ (m <= 1000000000) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= i) ”
  &&  “ (0 <= blocked) ”
  &&  “ (blocked < m) ”
  &&  “ (0 <= run) ”
  &&  “ (run < m) ”
  &&  “ (((@Zlength Z) (lA_2)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (lpow2_2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (lQ_2)) = ((2 * n ) + 4 )) ”
  &&  “ (((@Zlength Z) (lBrow_2)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (lP_2)) = (n + 2 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2_2) (0)) = (Pow2Mod (k) (m)))) ”
  &&  “ (lA_2 = (DPA (m) (n) (i))) ”
  &&  “ (lQ_2 = (QPartial (m) (n) (i) (0))) ”
  &&  “ (blocked = (RowBlocked (m) (n) (i) ((i - 1 )))) ”
  &&  “ (run = (RowRun (m) (n) (i) ((i + 1 )))) ”
  &&  “ forall (qq : Z), (((0 <= qq) /\ (qq <= i)) -> (((@Znth Z) (qq) (lP_2) (0)) = (RowP (m) (n) (i) (qq)))) ”
  &&  (Int64Array.full A (n + 2 ) lA_2 )
  **  (Int64Array.full pow2 (n + 1 ) lpow2_2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ_2 )
  **  (Int64Array.full Brow (n + 2 ) lBrow_2 )
  **  (Int64Array.full P (n + 2 ) lP_2 )
) \/
(
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (q: Z) (blocked: Z) (run: Z)  (PreH1 : (q > i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= q)) (PreH9 : (q <= (i + 1 ))) (PreH10 : (0 <= blocked)) (PreH11 : (blocked < m)) (PreH12 : (0 <= run)) (PreH13 : (run < m)) (PreH14 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH15 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH16 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH17 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH18 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH20 : (lA = (DPA (m) (n) (i)))) (PreH21 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH22 : (blocked = (RowBlocked (m) (n) (i) ((i - 1 ))))) (PreH23 : (run = (RowRun (m) (n) (i) (q)))) (PreH24 : forall (jj : Z), (((1 <= jj) /\ (jj < i)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))) (PreH25 : forall (qq : Z), (((0 <= qq) /\ (qq < q)) -> (((@Znth Z) (qq) (lP) (0)) = (RowP (m) (n) (i) (qq))))),
  TT && emp 
|--
  “ forall (qq : Z), (((0 <= qq) /\ (qq <= i)) -> (((@Znth Z) (qq) (lP) (0)) = (RowP (m) (n) (i) (qq)))) ”
  &&  “ (run = (RowRun (m) (n) (i) ((i + 1 )))) ”
  &&  “ (((@Zlength Z) ((QPartial (m) (n) (i) (0)))) = ((2 * n ) + 4 )) ”
  &&  “ (((@Zlength Z) (lA)) = (n + 2 )) ”
  &&  “ (lQ = (QPartial (m) (n) (i) (0))) ”
  &&  emp
).

Definition solver_entail_wit_15_split_goal_1 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (q: Z) (blocked: Z) (run: Z)  (PreH1 : (q > i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= q)) (PreH9 : (q <= (i + 1 ))) (PreH10 : (0 <= blocked)) (PreH11 : (blocked < m)) (PreH12 : (0 <= run)) (PreH13 : (run < m)) (PreH14 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH15 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH16 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH17 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH18 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH20 : (lA = (DPA (m) (n) (i)))) (PreH21 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH22 : (blocked = (RowBlocked (m) (n) (i) ((i - 1 ))))) (PreH23 : (run = (RowRun (m) (n) (i) (q)))) (PreH24 : forall (jj : Z), (((1 <= jj) /\ (jj < i)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))) (PreH25 : forall (qq : Z), (((0 <= qq) /\ (qq < q)) -> (((@Znth Z) (qq) (lP) (0)) = (RowP (m) (n) (i) (qq))))),
  forall (qq : Z), (((0 <= qq) /\ (qq <= i)) -> (((@Znth Z) (qq) (lP) (0)) = (RowP (m) (n) (i) (qq))))
.

Definition solver_entail_wit_15_split_goal_2 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (q: Z) (blocked: Z) (run: Z)  (PreH1 : (q > i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= q)) (PreH9 : (q <= (i + 1 ))) (PreH10 : (0 <= blocked)) (PreH11 : (blocked < m)) (PreH12 : (0 <= run)) (PreH13 : (run < m)) (PreH14 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH15 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH16 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH17 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH18 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH20 : (lA = (DPA (m) (n) (i)))) (PreH21 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH22 : (blocked = (RowBlocked (m) (n) (i) ((i - 1 ))))) (PreH23 : (run = (RowRun (m) (n) (i) (q)))) (PreH24 : forall (jj : Z), (((1 <= jj) /\ (jj < i)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))) (PreH25 : forall (qq : Z), (((0 <= qq) /\ (qq < q)) -> (((@Znth Z) (qq) (lP) (0)) = (RowP (m) (n) (i) (qq))))),
  (run = (RowRun (m) (n) (i) ((i + 1 ))))
.

Definition solver_entail_wit_15_split_goal_3 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (q: Z) (blocked: Z) (run: Z)  (PreH1 : (q > i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= q)) (PreH9 : (q <= (i + 1 ))) (PreH10 : (0 <= blocked)) (PreH11 : (blocked < m)) (PreH12 : (0 <= run)) (PreH13 : (run < m)) (PreH14 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH15 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH16 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH17 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH18 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH20 : (lA = (DPA (m) (n) (i)))) (PreH21 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH22 : (blocked = (RowBlocked (m) (n) (i) ((i - 1 ))))) (PreH23 : (run = (RowRun (m) (n) (i) (q)))) (PreH24 : forall (jj : Z), (((1 <= jj) /\ (jj < i)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))) (PreH25 : forall (qq : Z), (((0 <= qq) /\ (qq < q)) -> (((@Znth Z) (qq) (lP) (0)) = (RowP (m) (n) (i) (qq))))),
  (((@Zlength Z) ((QPartial (m) (n) (i) (0)))) = ((2 * n ) + 4 ))
.

Definition solver_entail_wit_15_split_goal_4 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (q: Z) (blocked: Z) (run: Z)  (PreH1 : (q > i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= q)) (PreH9 : (q <= (i + 1 ))) (PreH10 : (0 <= blocked)) (PreH11 : (blocked < m)) (PreH12 : (0 <= run)) (PreH13 : (run < m)) (PreH14 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH15 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH16 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH17 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH18 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH20 : (lA = (DPA (m) (n) (i)))) (PreH21 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH22 : (blocked = (RowBlocked (m) (n) (i) ((i - 1 ))))) (PreH23 : (run = (RowRun (m) (n) (i) (q)))) (PreH24 : forall (jj : Z), (((1 <= jj) /\ (jj < i)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))) (PreH25 : forall (qq : Z), (((0 <= qq) /\ (qq < q)) -> (((@Znth Z) (qq) (lP) (0)) = (RowP (m) (n) (i) (qq))))),
  (((@Zlength Z) (lA)) = (n + 2 ))
.

Definition solver_entail_wit_15_split_goal_5 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (q: Z) (blocked: Z) (run: Z)  (PreH1 : (q > i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= q)) (PreH9 : (q <= (i + 1 ))) (PreH10 : (0 <= blocked)) (PreH11 : (blocked < m)) (PreH12 : (0 <= run)) (PreH13 : (run < m)) (PreH14 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH15 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH16 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH17 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH18 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH20 : (lA = (DPA (m) (n) (i)))) (PreH21 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH22 : (blocked = (RowBlocked (m) (n) (i) ((i - 1 ))))) (PreH23 : (run = (RowRun (m) (n) (i) (q)))) (PreH24 : forall (jj : Z), (((1 <= jj) /\ (jj < i)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))) (PreH25 : forall (qq : Z), (((0 <= qq) /\ (qq < q)) -> (((@Znth Z) (qq) (lP) (0)) = (RowP (m) (n) (i) (qq))))),
  (lQ = (QPartial (m) (n) (i) (0)))
.

Definition solver_entail_wit_16 :=
(
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (t: Z) (blocked: Z) (run: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (t >= i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= t)) (PreH9 : (t <= i)) (PreH10 : (0 <= blocked)) (PreH11 : (blocked < m)) (PreH12 : (0 <= run)) (PreH13 : (run < m)) (PreH14 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH15 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH16 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH17 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH18 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH20 : (lA = (DPA (m) (n) (i)))) (PreH21 : (lQ = (QPartial (m) (n) (i) (t)))) (PreH22 : (blocked = (RowBlocked (m) (n) (i) ((i - 1 ))))) (PreH23 : (run = (RowRun (m) (n) (i) ((i + 1 ))))) (PreH24 : forall (qq : Z), (((0 <= qq) /\ (qq <= i)) -> (((@Znth Z) (qq) (lP) (0)) = (RowP (m) (n) (i) (qq))))),
  (Int64Array.full A (n + 2 ) lA )
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  (Int64Array.full P (n + 2 ) lP )
|--
  EX (lA_2: (@list Z))  (lpow2_2: (@list Z))  (lQ_2: (@list Z))  (lBrow_2: (@list Z))  (lP_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 5000) ”
  &&  “ (10 <= m) ”
  &&  “ (m <= 1000000000) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= blocked) ”
  &&  “ (blocked < m) ”
  &&  “ (0 <= run) ”
  &&  “ (run < m) ”
  &&  “ (((@Zlength Z) (lA_2)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (lpow2_2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (lQ_2)) = ((2 * n ) + 4 )) ”
  &&  “ (((@Zlength Z) (lBrow_2)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (lP_2)) = (n + 2 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2_2) (0)) = (Pow2Mod (k) (m)))) ”
  &&  “ (lA_2 = (DPA (m) (n) (i))) ”
  &&  “ (lQ_2 = (DPQ (m) (n) (i))) ”
  &&  (Int64Array.full A (n + 2 ) lA_2 )
  **  (Int64Array.full pow2 (n + 1 ) lpow2_2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ_2 )
  **  (Int64Array.full Brow (n + 2 ) lBrow_2 )
  **  (Int64Array.full P (n + 2 ) lP_2 )
) \/
(
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (t: Z) (blocked: Z) (run: Z)  (PreH1 : (t >= i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= t)) (PreH9 : (t <= i)) (PreH10 : (0 <= blocked)) (PreH11 : (blocked < m)) (PreH12 : (0 <= run)) (PreH13 : (run < m)) (PreH14 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH15 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH16 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH17 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH18 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH20 : (lA = (DPA (m) (n) (i)))) (PreH21 : (lQ = (QPartial (m) (n) (i) (t)))) (PreH22 : (blocked = (RowBlocked (m) (n) (i) ((i - 1 ))))) (PreH23 : (run = (RowRun (m) (n) (i) ((i + 1 ))))) (PreH24 : forall (qq : Z), (((0 <= qq) /\ (qq <= i)) -> (((@Znth Z) (qq) (lP) (0)) = (RowP (m) (n) (i) (qq))))),
  TT && emp 
|--
  “ (((@Zlength Z) ((DPQ (m) (n) (i)))) = ((2 * n ) + 4 )) ”
  &&  “ (((@Zlength Z) (lA)) = (n + 2 )) ”
  &&  “ (lQ = (DPQ (m) (n) (i))) ”
  &&  emp
).

Definition solver_entail_wit_16_split_goal_1 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (t: Z) (blocked: Z) (run: Z)  (PreH1 : (t >= i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= t)) (PreH9 : (t <= i)) (PreH10 : (0 <= blocked)) (PreH11 : (blocked < m)) (PreH12 : (0 <= run)) (PreH13 : (run < m)) (PreH14 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH15 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH16 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH17 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH18 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH20 : (lA = (DPA (m) (n) (i)))) (PreH21 : (lQ = (QPartial (m) (n) (i) (t)))) (PreH22 : (blocked = (RowBlocked (m) (n) (i) ((i - 1 ))))) (PreH23 : (run = (RowRun (m) (n) (i) ((i + 1 ))))) (PreH24 : forall (qq : Z), (((0 <= qq) /\ (qq <= i)) -> (((@Znth Z) (qq) (lP) (0)) = (RowP (m) (n) (i) (qq))))),
  (((@Zlength Z) ((DPQ (m) (n) (i)))) = ((2 * n ) + 4 ))
.

Definition solver_entail_wit_16_split_goal_2 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (t: Z) (blocked: Z) (run: Z)  (PreH1 : (t >= i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= t)) (PreH9 : (t <= i)) (PreH10 : (0 <= blocked)) (PreH11 : (blocked < m)) (PreH12 : (0 <= run)) (PreH13 : (run < m)) (PreH14 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH15 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH16 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH17 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH18 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH20 : (lA = (DPA (m) (n) (i)))) (PreH21 : (lQ = (QPartial (m) (n) (i) (t)))) (PreH22 : (blocked = (RowBlocked (m) (n) (i) ((i - 1 ))))) (PreH23 : (run = (RowRun (m) (n) (i) ((i + 1 ))))) (PreH24 : forall (qq : Z), (((0 <= qq) /\ (qq <= i)) -> (((@Znth Z) (qq) (lP) (0)) = (RowP (m) (n) (i) (qq))))),
  (((@Zlength Z) (lA)) = (n + 2 ))
.

Definition solver_entail_wit_16_split_goal_3 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (t: Z) (blocked: Z) (run: Z)  (PreH1 : (t >= i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= t)) (PreH9 : (t <= i)) (PreH10 : (0 <= blocked)) (PreH11 : (blocked < m)) (PreH12 : (0 <= run)) (PreH13 : (run < m)) (PreH14 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH15 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH16 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH17 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH18 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH20 : (lA = (DPA (m) (n) (i)))) (PreH21 : (lQ = (QPartial (m) (n) (i) (t)))) (PreH22 : (blocked = (RowBlocked (m) (n) (i) ((i - 1 ))))) (PreH23 : (run = (RowRun (m) (n) (i) ((i + 1 ))))) (PreH24 : forall (qq : Z), (((0 <= qq) /\ (qq <= i)) -> (((@Znth Z) (qq) (lP) (0)) = (RowP (m) (n) (i) (qq))))),
  (lQ = (DPQ (m) (n) (i)))
.

Definition solver_entail_wit_17 :=
(
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (t: Z) (blocked: Z) (run: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : ((i + t ) <= (2 * n ))) (PreH2 : (t < i)) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (10 <= m)) (PreH6 : (m <= 1000000000)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= t)) (PreH10 : (t <= i)) (PreH11 : (0 <= blocked)) (PreH12 : (blocked < m)) (PreH13 : (0 <= run)) (PreH14 : (run < m)) (PreH15 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH16 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH17 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH18 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH19 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH21 : (lA = (DPA (m) (n) (i)))) (PreH22 : (lQ = (QPartial (m) (n) (i) (t)))) (PreH23 : (blocked = (RowBlocked (m) (n) (i) ((i - 1 ))))) (PreH24 : (run = (RowRun (m) (n) (i) ((i + 1 ))))) (PreH25 : forall (qq : Z), (((0 <= qq) /\ (qq <= i)) -> (((@Znth Z) (qq) (lP) (0)) = (RowP (m) (n) (i) (qq))))),
  (Int64Array.full Q ((2 * n ) + 4 ) ((@replace_Znth Z) ((i + t )) ((((Znth (i + t ) lQ 0) + (Znth t lP 0) ) % ( m ) )) (lQ)) )
  **  (Int64Array.full P (n + 2 ) lP )
  **  (Int64Array.full A (n + 2 ) lA )
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  (Int64Array.full Brow (n + 2 ) lBrow )
|--
  EX (lA_2: (@list Z))  (lpow2_2: (@list Z))  (lQ_2: (@list Z))  (lBrow_2: (@list Z))  (lP_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 5000) ”
  &&  “ (10 <= m) ”
  &&  “ (m <= 1000000000) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= (t + 1 )) ”
  &&  “ ((t + 1 ) <= i) ”
  &&  “ (0 <= blocked) ”
  &&  “ (blocked < m) ”
  &&  “ (0 <= run) ”
  &&  “ (run < m) ”
  &&  “ (((@Zlength Z) (lA_2)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (lpow2_2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (lQ_2)) = ((2 * n ) + 4 )) ”
  &&  “ (((@Zlength Z) (lBrow_2)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (lP_2)) = (n + 2 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2_2) (0)) = (Pow2Mod (k) (m)))) ”
  &&  “ (lA_2 = (DPA (m) (n) (i))) ”
  &&  “ (lQ_2 = (QPartial (m) (n) (i) ((t + 1 )))) ”
  &&  “ (blocked = (RowBlocked (m) (n) (i) ((i - 1 )))) ”
  &&  “ (run = (RowRun (m) (n) (i) ((i + 1 )))) ”
  &&  “ forall (qq : Z), (((0 <= qq) /\ (qq <= i)) -> (((@Znth Z) (qq) (lP_2) (0)) = (RowP (m) (n) (i) (qq)))) ”
  &&  (Int64Array.full A (n + 2 ) lA_2 )
  **  (Int64Array.full pow2 (n + 1 ) lpow2_2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ_2 )
  **  (Int64Array.full Brow (n + 2 ) lBrow_2 )
  **  (Int64Array.full P (n + 2 ) lP_2 )
) \/
(
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (t: Z) (blocked: Z) (run: Z)  (PreH1 : ((i + t ) <= (2 * n ))) (PreH2 : (t < i)) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (10 <= m)) (PreH6 : (m <= 1000000000)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= t)) (PreH10 : (t <= i)) (PreH11 : (0 <= blocked)) (PreH12 : (blocked < m)) (PreH13 : (0 <= run)) (PreH14 : (run < m)) (PreH15 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH16 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH17 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH18 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH19 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH21 : (lA = (DPA (m) (n) (i)))) (PreH22 : (lQ = (QPartial (m) (n) (i) (t)))) (PreH23 : (blocked = (RowBlocked (m) (n) (i) ((i - 1 ))))) (PreH24 : (run = (RowRun (m) (n) (i) ((i + 1 ))))) (PreH25 : forall (qq : Z), (((0 <= qq) /\ (qq <= i)) -> (((@Znth Z) (qq) (lP) (0)) = (RowP (m) (n) (i) (qq))))),
  TT && emp 
|--
  “ (((@Zlength Z) ((QPartial (m) (n) (i) ((t + 1 ))))) = ((2 * n ) + 4 )) ”
  &&  “ (((@Zlength Z) (lA)) = (n + 2 )) ”
  &&  “ (((@replace_Znth Z) ((i + t )) ((((Znth (i + t ) lQ 0) + (Znth t lP 0) ) % ( m ) )) (lQ)) = (QPartial (m) (n) (i) ((t + 1 )))) ”
  &&  emp
).

Definition solver_entail_wit_17_split_goal_1 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (t: Z) (blocked: Z) (run: Z)  (PreH1 : ((i + t ) <= (2 * n ))) (PreH2 : (t < i)) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (10 <= m)) (PreH6 : (m <= 1000000000)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= t)) (PreH10 : (t <= i)) (PreH11 : (0 <= blocked)) (PreH12 : (blocked < m)) (PreH13 : (0 <= run)) (PreH14 : (run < m)) (PreH15 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH16 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH17 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH18 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH19 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH21 : (lA = (DPA (m) (n) (i)))) (PreH22 : (lQ = (QPartial (m) (n) (i) (t)))) (PreH23 : (blocked = (RowBlocked (m) (n) (i) ((i - 1 ))))) (PreH24 : (run = (RowRun (m) (n) (i) ((i + 1 ))))) (PreH25 : forall (qq : Z), (((0 <= qq) /\ (qq <= i)) -> (((@Znth Z) (qq) (lP) (0)) = (RowP (m) (n) (i) (qq))))),
  (((@Zlength Z) ((QPartial (m) (n) (i) ((t + 1 ))))) = ((2 * n ) + 4 ))
.

Definition solver_entail_wit_17_split_goal_2 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (t: Z) (blocked: Z) (run: Z)  (PreH1 : ((i + t ) <= (2 * n ))) (PreH2 : (t < i)) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (10 <= m)) (PreH6 : (m <= 1000000000)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= t)) (PreH10 : (t <= i)) (PreH11 : (0 <= blocked)) (PreH12 : (blocked < m)) (PreH13 : (0 <= run)) (PreH14 : (run < m)) (PreH15 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH16 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH17 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH18 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH19 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH21 : (lA = (DPA (m) (n) (i)))) (PreH22 : (lQ = (QPartial (m) (n) (i) (t)))) (PreH23 : (blocked = (RowBlocked (m) (n) (i) ((i - 1 ))))) (PreH24 : (run = (RowRun (m) (n) (i) ((i + 1 ))))) (PreH25 : forall (qq : Z), (((0 <= qq) /\ (qq <= i)) -> (((@Znth Z) (qq) (lP) (0)) = (RowP (m) (n) (i) (qq))))),
  (((@Zlength Z) (lA)) = (n + 2 ))
.

Definition solver_entail_wit_17_split_goal_3 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (t: Z) (blocked: Z) (run: Z)  (PreH1 : ((i + t ) <= (2 * n ))) (PreH2 : (t < i)) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (10 <= m)) (PreH6 : (m <= 1000000000)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= t)) (PreH10 : (t <= i)) (PreH11 : (0 <= blocked)) (PreH12 : (blocked < m)) (PreH13 : (0 <= run)) (PreH14 : (run < m)) (PreH15 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH16 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH17 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH18 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH19 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH21 : (lA = (DPA (m) (n) (i)))) (PreH22 : (lQ = (QPartial (m) (n) (i) (t)))) (PreH23 : (blocked = (RowBlocked (m) (n) (i) ((i - 1 ))))) (PreH24 : (run = (RowRun (m) (n) (i) ((i + 1 ))))) (PreH25 : forall (qq : Z), (((0 <= qq) /\ (qq <= i)) -> (((@Znth Z) (qq) (lP) (0)) = (RowP (m) (n) (i) (qq))))),
  (((@replace_Znth Z) ((i + t )) ((((Znth (i + t ) lQ 0) + (Znth t lP 0) ) % ( m ) )) (lQ)) = (QPartial (m) (n) (i) ((t + 1 ))))
.

Definition solver_entail_wit_18 :=
(
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (blocked: Z) (run: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 5000)) (PreH3 : (10 <= m)) (PreH4 : (m <= 1000000000)) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (0 <= blocked)) (PreH8 : (blocked < m)) (PreH9 : (0 <= run)) (PreH10 : (run < m)) (PreH11 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH12 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH13 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH14 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH15 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH17 : (lA = (DPA (m) (n) (i)))) (PreH18 : (lQ = (DPQ (m) (n) (i)))),
  (Int64Array.full A (n + 2 ) lA )
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  (Int64Array.full P (n + 2 ) lP )
|--
  EX (lA_2: (@list Z))  (lpow2_2: (@list Z))  (lQ_2: (@list Z))  (lBrow_2: (@list Z))  (lP_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 5000) ”
  &&  “ (10 <= m) ”
  &&  “ (m <= 1000000000) ”
  &&  “ (1 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= (n + 1 )) ”
  &&  “ (((@Zlength Z) (lA_2)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (lpow2_2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (lQ_2)) = ((2 * n ) + 4 )) ”
  &&  “ (((@Zlength Z) (lBrow_2)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (lP_2)) = (n + 2 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2_2) (0)) = (Pow2Mod (k) (m)))) ”
  &&  “ (lA_2 = (DPA (m) (n) (((i + 1 ) - 1 )))) ”
  &&  “ (lQ_2 = (DPQ (m) (n) (((i + 1 ) - 1 )))) ”
  &&  (Int64Array.full A (n + 2 ) lA_2 )
  **  (Int64Array.full pow2 (n + 1 ) lpow2_2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ_2 )
  **  (Int64Array.full Brow (n + 2 ) lBrow_2 )
  **  (Int64Array.full P (n + 2 ) lP_2 )
) \/
(
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (blocked: Z) (run: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 5000)) (PreH3 : (10 <= m)) (PreH4 : (m <= 1000000000)) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (0 <= blocked)) (PreH8 : (blocked < m)) (PreH9 : (0 <= run)) (PreH10 : (run < m)) (PreH11 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH12 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH13 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH14 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH15 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH17 : (lA = (DPA (m) (n) (i)))) (PreH18 : (lQ = (DPQ (m) (n) (i)))),
  TT && emp 
|--
  “ (((@Zlength Z) ((DPQ (m) (n) (((i + 1 ) - 1 ))))) = ((2 * n ) + 4 )) ”
  &&  “ (((@Zlength Z) ((DPA (m) (n) (((i + 1 ) - 1 ))))) = (n + 2 )) ”
  &&  “ (lA = (DPA (m) (n) (((i + 1 ) - 1 )))) ”
  &&  “ (lQ = (DPQ (m) (n) (((i + 1 ) - 1 )))) ”
  &&  emp
).

Definition solver_entail_wit_18_split_goal_1 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (blocked: Z) (run: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 5000)) (PreH3 : (10 <= m)) (PreH4 : (m <= 1000000000)) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (0 <= blocked)) (PreH8 : (blocked < m)) (PreH9 : (0 <= run)) (PreH10 : (run < m)) (PreH11 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH12 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH13 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH14 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH15 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH17 : (lA = (DPA (m) (n) (i)))) (PreH18 : (lQ = (DPQ (m) (n) (i)))),
  (((@Zlength Z) ((DPQ (m) (n) (((i + 1 ) - 1 ))))) = ((2 * n ) + 4 ))
.

Definition solver_entail_wit_18_split_goal_2 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (blocked: Z) (run: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 5000)) (PreH3 : (10 <= m)) (PreH4 : (m <= 1000000000)) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (0 <= blocked)) (PreH8 : (blocked < m)) (PreH9 : (0 <= run)) (PreH10 : (run < m)) (PreH11 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH12 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH13 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH14 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH15 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH17 : (lA = (DPA (m) (n) (i)))) (PreH18 : (lQ = (DPQ (m) (n) (i)))),
  (((@Zlength Z) ((DPA (m) (n) (((i + 1 ) - 1 ))))) = (n + 2 ))
.

Definition solver_entail_wit_18_split_goal_3 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (blocked: Z) (run: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 5000)) (PreH3 : (10 <= m)) (PreH4 : (m <= 1000000000)) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (0 <= blocked)) (PreH8 : (blocked < m)) (PreH9 : (0 <= run)) (PreH10 : (run < m)) (PreH11 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH12 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH13 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH14 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH15 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH17 : (lA = (DPA (m) (n) (i)))) (PreH18 : (lQ = (DPQ (m) (n) (i)))),
  (lA = (DPA (m) (n) (((i + 1 ) - 1 ))))
.

Definition solver_entail_wit_18_split_goal_4 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (blocked: Z) (run: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 5000)) (PreH3 : (10 <= m)) (PreH4 : (m <= 1000000000)) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (0 <= blocked)) (PreH8 : (blocked < m)) (PreH9 : (0 <= run)) (PreH10 : (run < m)) (PreH11 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH12 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH13 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH14 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH15 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH17 : (lA = (DPA (m) (n) (i)))) (PreH18 : (lQ = (DPQ (m) (n) (i)))),
  (lQ = (DPQ (m) (n) (((i + 1 ) - 1 ))))
.

Definition solver_entail_wit_19 :=
(
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (i > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= (n + 1 ))) (PreH8 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH9 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH10 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH11 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH12 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH14 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH15 : (lQ = (DPQ (m) (n) ((i - 1 ))))),
  (Int64Array.full A (n + 2 ) lA )
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  (Int64Array.full P (n + 2 ) lP )
|--
  EX (lA_2: (@list Z))  (lQ_2: (@list Z))  (lpow2_2: (@list Z))  (lBrow_2: (@list Z))  (lP_2: (@list Z))  (cA: (@list (@option Z)))  (cQ: (@list (@option Z)))  (cpow2: (@list (@option Z)))  (cBrow: (@list (@option Z)))  (cP: (@list (@option Z))) ,
  “ (i = (n + 1 )) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 5000) ”
  &&  “ (10 <= m) ”
  &&  “ (m <= 1000000000) ”
  &&  “ (((@Zlength Z) (lA_2)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (lQ_2)) = ((2 * n ) + 4 )) ”
  &&  “ (((@Zlength Z) (lpow2_2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (lBrow_2)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (lP_2)) = (n + 2 )) ”
  &&  “ (lA_2 = (DPA (m) (n) (n))) ”
  &&  “ ((Znth n lA 0) = ((@Znth Z) (n) (lA_2) (0))) ”
  &&  “ (Spec n m (Znth n lA 0) ) ”
  &&  “ (cA = (SomeList (lA_2))) ”
  &&  “ (cQ = (SomeList (lQ_2))) ”
  &&  “ (cpow2 = (SomeListUndefTail (lpow2_2))) ”
  &&  “ (cBrow = (SomeList (lBrow_2))) ”
  &&  “ (cP = (SomeList (lP_2))) ”
  &&  “ (((@Zlength (@option Z)) (cA)) = (n + 2 )) ”
  &&  “ (((@Zlength (@option Z)) (cQ)) = ((2 * n ) + 4 )) ”
  &&  “ (((@Zlength (@option Z)) (cpow2)) = (n + 2 )) ”
  &&  “ (((@Zlength (@option Z)) (cBrow)) = (n + 2 )) ”
  &&  “ (((@Zlength (@option Z)) (cP)) = (n + 2 )) ”
  &&  (Int64Array.mixed_full A ((@Zlength (@option Z)) (cA)) cA )
  **  (Int64Array.mixed_full Q ((@Zlength (@option Z)) (cQ)) cQ )
  **  (Int64Array.mixed_full pow2 ((@Zlength (@option Z)) (cpow2)) cpow2 )
  **  (Int64Array.mixed_full Brow ((@Zlength (@option Z)) (cBrow)) cBrow )
  **  (Int64Array.mixed_full P ((@Zlength (@option Z)) (cP)) cP )
) \/
(
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (i > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= (n + 1 ))) (PreH8 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH9 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH10 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH11 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH12 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH14 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH15 : (lQ = (DPQ (m) (n) ((i - 1 ))))),
  (Int64Array.full A (n + 2 ) lA )
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  (Int64Array.full P (n + 2 ) lP )
|--
  EX (lQ_2: (@list Z))  (lpow2_2: (@list Z))  (lBrow_2: (@list Z))  (lP_2: (@list Z)) ,
  “ (i = (n + 1 )) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 5000) ”
  &&  “ (10 <= m) ”
  &&  “ (m <= 1000000000) ”
  &&  “ (((@Zlength Z) ((DPA (m) (n) (n)))) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (lQ_2)) = ((2 * n ) + 4 )) ”
  &&  “ (((@Zlength Z) (lpow2_2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (lBrow_2)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (lP_2)) = (n + 2 )) ”
  &&  “ ((Znth n lA 0) = ((@Znth Z) (n) ((DPA (m) (n) (n))) (0))) ”
  &&  “ (Spec n m (Znth n lA 0) ) ”
  &&  “ (((@Zlength (@option Z)) ((SomeList ((DPA (m) (n) (n)))))) = (n + 2 )) ”
  &&  “ (((@Zlength (@option Z)) ((SomeList (lQ_2)))) = ((2 * n ) + 4 )) ”
  &&  “ (((@Zlength (@option Z)) ((SomeListUndefTail (lpow2_2)))) = (n + 2 )) ”
  &&  “ (((@Zlength (@option Z)) ((SomeList (lBrow_2)))) = (n + 2 )) ”
  &&  “ (((@Zlength (@option Z)) ((SomeList (lP_2)))) = (n + 2 )) ”
  &&  (Int64Array.mixed_full A ((@Zlength (@option Z)) ((SomeList ((DPA (m) (n) (n)))))) (SomeList ((DPA (m) (n) (n)))) )
  **  (Int64Array.mixed_full Q ((@Zlength (@option Z)) ((SomeList (lQ_2)))) (SomeList (lQ_2)) )
  **  (Int64Array.mixed_full pow2 ((@Zlength (@option Z)) ((SomeListUndefTail (lpow2_2)))) (SomeListUndefTail (lpow2_2)) )
  **  (Int64Array.mixed_full Brow ((@Zlength (@option Z)) ((SomeList (lBrow_2)))) (SomeList (lBrow_2)) )
  **  (Int64Array.mixed_full P ((@Zlength (@option Z)) ((SomeList (lP_2)))) (SomeList (lP_2)) )
).

Definition solver_return_wit_1 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lQ: (@list Z)) (lpow2: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (cA: (@list (@option Z))) (cQ: (@list (@option Z))) (cpow2: (@list (@option Z))) (cBrow: (@list (@option Z))) (cP: (@list (@option Z))) (i: Z) (ans: Z)  (PreH1 : (i = (n + 1 ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH7 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH8 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH10 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH11 : (lA = (DPA (m) (n) (n)))) (PreH12 : (ans = ((@Znth Z) (n) (lA) (0)))) (PreH13 : (Spec n m ans )) (PreH14 : (cA = (SomeList (lA)))) (PreH15 : (cQ = (SomeList (lQ)))) (PreH16 : (cpow2 = (SomeListUndefTail (lpow2)))) (PreH17 : (cBrow = (SomeList (lBrow)))) (PreH18 : (cP = (SomeList (lP)))) (PreH19 : (((@Zlength (@option Z)) (cA)) = (n + 2 ))) (PreH20 : (((@Zlength (@option Z)) (cQ)) = ((2 * n ) + 4 ))) (PreH21 : (((@Zlength (@option Z)) (cpow2)) = (n + 2 ))) (PreH22 : (((@Zlength (@option Z)) (cBrow)) = (n + 2 ))) (PreH23 : (((@Zlength (@option Z)) (cP)) = (n + 2 ))),
  TT && emp 
|--
  “ (Spec n m ans ) ”
  &&  emp
.

Definition solver_partial_solve_wit_1 :=
forall (n: Z) (m: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 5000)) (PreH3 : (10 <= m)) (PreH4 : (m <= 1000000000)),
  TT && emp 
|--
  “ (0 <= (n + 2 )) ”
  &&  “ (((n + 2 ) * sizeof(INT64) ) = ((n + 2 ) * 8 )) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 5000) ”
  &&  “ (10 <= m) ”
  &&  “ (m <= 1000000000) ”
  &&  emp
.

Definition solver_partial_solve_wit_2 :=
forall (n: Z) (m: Z) (retval: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 5000)) (PreH3 : (10 <= m)) (PreH4 : (m <= 1000000000)),
  (Int64Array.undef_full retval (n + 2 ) )
|--
  “ (0 <= ((2 * n ) + 4 )) ”
  &&  “ ((((2 * n ) + 4 ) * sizeof(INT64) ) = (((2 * n ) + 4 ) * 8 )) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 5000) ”
  &&  “ (10 <= m) ”
  &&  “ (m <= 1000000000) ”
  &&  (Int64Array.undef_full retval (n + 2 ) )
.

Definition solver_partial_solve_wit_3 :=
forall (n: Z) (m: Z) (retval: Z) (retval_2: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 5000)) (PreH3 : (10 <= m)) (PreH4 : (m <= 1000000000)),
  (Int64Array.undef_full retval_2 ((2 * n ) + 4 ) )
  **  (Int64Array.undef_full retval (n + 2 ) )
|--
  “ (0 <= (n + 2 )) ”
  &&  “ (((n + 2 ) * sizeof(INT64) ) = ((n + 2 ) * 8 )) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 5000) ”
  &&  “ (10 <= m) ”
  &&  “ (m <= 1000000000) ”
  &&  (Int64Array.undef_full retval_2 ((2 * n ) + 4 ) )
  **  (Int64Array.undef_full retval (n + 2 ) )
.

Definition solver_partial_solve_wit_4 :=
forall (n: Z) (m: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 5000)) (PreH3 : (10 <= m)) (PreH4 : (m <= 1000000000)),
  (Int64Array.undef_full retval_3 (n + 2 ) )
  **  (Int64Array.undef_full retval_2 ((2 * n ) + 4 ) )
  **  (Int64Array.undef_full retval (n + 2 ) )
|--
  “ (0 <= (n + 2 )) ”
  &&  “ (((n + 2 ) * sizeof(INT64) ) = ((n + 2 ) * 8 )) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 5000) ”
  &&  “ (10 <= m) ”
  &&  “ (m <= 1000000000) ”
  &&  (Int64Array.undef_full retval_3 (n + 2 ) )
  **  (Int64Array.undef_full retval_2 ((2 * n ) + 4 ) )
  **  (Int64Array.undef_full retval (n + 2 ) )
.

Definition solver_partial_solve_wit_5 :=
forall (n: Z) (m: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 5000)) (PreH3 : (10 <= m)) (PreH4 : (m <= 1000000000)),
  (Int64Array.undef_full retval_4 (n + 2 ) )
  **  (Int64Array.undef_full retval_3 (n + 2 ) )
  **  (Int64Array.undef_full retval_2 ((2 * n ) + 4 ) )
  **  (Int64Array.undef_full retval (n + 2 ) )
|--
  “ (0 <= (n + 2 )) ”
  &&  “ (((n + 2 ) * sizeof(INT64) ) = ((n + 2 ) * 8 )) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 5000) ”
  &&  “ (10 <= m) ”
  &&  “ (m <= 1000000000) ”
  &&  (Int64Array.undef_full retval_4 (n + 2 ) )
  **  (Int64Array.undef_full retval_3 (n + 2 ) )
  **  (Int64Array.undef_full retval_2 ((2 * n ) + 4 ) )
  **  (Int64Array.undef_full retval (n + 2 ) )
.

Definition solver_partial_solve_wit_6 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (A: Z) (Brow: Z) (P: Z) (Q: Z) (pow2: Z)  (PreH1 : (i < (n + 2 ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (0 <= i)) (PreH7 : (i <= (n + 2 ))) (PreH8 : (((@Zlength Z) (lA)) = i)) (PreH9 : (((@Zlength Z) (lBrow)) = i)) (PreH10 : (((@Zlength Z) (lP)) = i)) (PreH11 : (lA = (Zeros (i)))) (PreH12 : (lBrow = (Zeros (i)))) (PreH13 : (lP = (Zeros (i)))),
  (Int64Array.full A i lA )
  **  (Int64Array.undef_seg A i (n + 2 ) )
  **  (Int64Array.full Brow i lBrow )
  **  (Int64Array.undef_seg Brow i (n + 2 ) )
  **  (Int64Array.full P i lP )
  **  (Int64Array.undef_seg P i (n + 2 ) )
  **  (Int64Array.undef_full Q ((2 * n ) + 4 ) )
  **  (Int64Array.undef_full pow2 (n + 2 ) )
|--
  “ (i < (n + 2 )) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 5000) ”
  &&  “ (10 <= m) ”
  &&  “ (m <= 1000000000) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= (n + 2 )) ”
  &&  “ (((@Zlength Z) (lA)) = i) ”
  &&  “ (((@Zlength Z) (lBrow)) = i) ”
  &&  “ (((@Zlength Z) (lP)) = i) ”
  &&  “ (lA = (Zeros (i))) ”
  &&  “ (lBrow = (Zeros (i))) ”
  &&  “ (lP = (Zeros (i))) ”
  &&  (((A + (i * sizeof(INT64)))) # Int64  |->_)
  **  (Int64Array.undef_seg A (i + 1 ) (n + 2 ) )
  **  (Int64Array.full A i lA )
  **  (Int64Array.full Brow i lBrow )
  **  (Int64Array.undef_seg Brow i (n + 2 ) )
  **  (Int64Array.full P i lP )
  **  (Int64Array.undef_seg P i (n + 2 ) )
  **  (Int64Array.undef_full Q ((2 * n ) + 4 ) )
  **  (Int64Array.undef_full pow2 (n + 2 ) )
.

Definition solver_partial_solve_wit_7 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (A: Z) (Brow: Z) (P: Z) (Q: Z) (pow2: Z)  (PreH1 : (i < (n + 2 ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (0 <= i)) (PreH7 : (i <= (n + 2 ))) (PreH8 : (((@Zlength Z) (lA)) = i)) (PreH9 : (((@Zlength Z) (lBrow)) = i)) (PreH10 : (((@Zlength Z) (lP)) = i)) (PreH11 : (lA = (Zeros (i)))) (PreH12 : (lBrow = (Zeros (i)))) (PreH13 : (lP = (Zeros (i)))),
  (Int64Array.full A (i + 1 ) ((@app Z) (lA) (((@cons Z) (0) ((@nil Z))))) )
  **  (Int64Array.undef_seg A (i + 1 ) (n + 2 ) )
  **  (Int64Array.full Brow i lBrow )
  **  (Int64Array.undef_seg Brow i (n + 2 ) )
  **  (Int64Array.full P i lP )
  **  (Int64Array.undef_seg P i (n + 2 ) )
  **  (Int64Array.undef_full Q ((2 * n ) + 4 ) )
  **  (Int64Array.undef_full pow2 (n + 2 ) )
|--
  “ (i < (n + 2 )) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 5000) ”
  &&  “ (10 <= m) ”
  &&  “ (m <= 1000000000) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= (n + 2 )) ”
  &&  “ (((@Zlength Z) (lA)) = i) ”
  &&  “ (((@Zlength Z) (lBrow)) = i) ”
  &&  “ (((@Zlength Z) (lP)) = i) ”
  &&  “ (lA = (Zeros (i))) ”
  &&  “ (lBrow = (Zeros (i))) ”
  &&  “ (lP = (Zeros (i))) ”
  &&  (((Brow + (i * sizeof(INT64)))) # Int64  |->_)
  **  (Int64Array.undef_seg Brow (i + 1 ) (n + 2 ) )
  **  (Int64Array.full A (i + 1 ) ((@app Z) (lA) (((@cons Z) (0) ((@nil Z))))) )
  **  (Int64Array.undef_seg A (i + 1 ) (n + 2 ) )
  **  (Int64Array.full Brow i lBrow )
  **  (Int64Array.full P i lP )
  **  (Int64Array.undef_seg P i (n + 2 ) )
  **  (Int64Array.undef_full Q ((2 * n ) + 4 ) )
  **  (Int64Array.undef_full pow2 (n + 2 ) )
.

Definition solver_partial_solve_wit_8 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (A: Z) (Brow: Z) (P: Z) (Q: Z) (pow2: Z)  (PreH1 : (i < (n + 2 ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (0 <= i)) (PreH7 : (i <= (n + 2 ))) (PreH8 : (((@Zlength Z) (lA)) = i)) (PreH9 : (((@Zlength Z) (lBrow)) = i)) (PreH10 : (((@Zlength Z) (lP)) = i)) (PreH11 : (lA = (Zeros (i)))) (PreH12 : (lBrow = (Zeros (i)))) (PreH13 : (lP = (Zeros (i)))),
  (Int64Array.full Brow (i + 1 ) ((@app Z) (lBrow) (((@cons Z) (0) ((@nil Z))))) )
  **  (Int64Array.undef_seg Brow (i + 1 ) (n + 2 ) )
  **  (Int64Array.full A (i + 1 ) ((@app Z) (lA) (((@cons Z) (0) ((@nil Z))))) )
  **  (Int64Array.undef_seg A (i + 1 ) (n + 2 ) )
  **  (Int64Array.full P i lP )
  **  (Int64Array.undef_seg P i (n + 2 ) )
  **  (Int64Array.undef_full Q ((2 * n ) + 4 ) )
  **  (Int64Array.undef_full pow2 (n + 2 ) )
|--
  “ (i < (n + 2 )) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 5000) ”
  &&  “ (10 <= m) ”
  &&  “ (m <= 1000000000) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= (n + 2 )) ”
  &&  “ (((@Zlength Z) (lA)) = i) ”
  &&  “ (((@Zlength Z) (lBrow)) = i) ”
  &&  “ (((@Zlength Z) (lP)) = i) ”
  &&  “ (lA = (Zeros (i))) ”
  &&  “ (lBrow = (Zeros (i))) ”
  &&  “ (lP = (Zeros (i))) ”
  &&  (((P + (i * sizeof(INT64)))) # Int64  |->_)
  **  (Int64Array.undef_seg P (i + 1 ) (n + 2 ) )
  **  (Int64Array.full Brow (i + 1 ) ((@app Z) (lBrow) (((@cons Z) (0) ((@nil Z))))) )
  **  (Int64Array.undef_seg Brow (i + 1 ) (n + 2 ) )
  **  (Int64Array.full A (i + 1 ) ((@app Z) (lA) (((@cons Z) (0) ((@nil Z))))) )
  **  (Int64Array.undef_seg A (i + 1 ) (n + 2 ) )
  **  (Int64Array.full P i lP )
  **  (Int64Array.undef_full Q ((2 * n ) + 4 ) )
  **  (Int64Array.undef_full pow2 (n + 2 ) )
.

Definition solver_partial_solve_wit_9 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (lQ: (@list Z)) (i: Z) (A: Z) (Brow: Z) (P: Z) (Q: Z) (pow2: Z)  (PreH1 : (i < ((2 * n ) + 4 ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (0 <= i)) (PreH7 : (i <= ((2 * n ) + 4 ))) (PreH8 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH9 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH10 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH11 : (lA = (Zeros ((n + 2 ))))) (PreH12 : (lBrow = (Zeros ((n + 2 ))))) (PreH13 : (lP = (Zeros ((n + 2 ))))) (PreH14 : (((@Zlength Z) (lQ)) = i)) (PreH15 : (lQ = (Zeros (i)))),
  (Int64Array.full A (n + 2 ) lA )
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  (Int64Array.full P (n + 2 ) lP )
  **  (Int64Array.full Q i lQ )
  **  (Int64Array.undef_seg Q i ((2 * n ) + 4 ) )
  **  (Int64Array.undef_full pow2 (n + 2 ) )
|--
  “ (i < ((2 * n ) + 4 )) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 5000) ”
  &&  “ (10 <= m) ”
  &&  “ (m <= 1000000000) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= ((2 * n ) + 4 )) ”
  &&  “ (((@Zlength Z) (lA)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (lBrow)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (lP)) = (n + 2 )) ”
  &&  “ (lA = (Zeros ((n + 2 )))) ”
  &&  “ (lBrow = (Zeros ((n + 2 )))) ”
  &&  “ (lP = (Zeros ((n + 2 )))) ”
  &&  “ (((@Zlength Z) (lQ)) = i) ”
  &&  “ (lQ = (Zeros (i))) ”
  &&  (((Q + (i * sizeof(INT64)))) # Int64  |->_)
  **  (Int64Array.undef_seg Q (i + 1 ) ((2 * n ) + 4 ) )
  **  (Int64Array.full A (n + 2 ) lA )
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  (Int64Array.full P (n + 2 ) lP )
  **  (Int64Array.full Q i lQ )
  **  (Int64Array.undef_full pow2 (n + 2 ) )
.

Definition solver_partial_solve_wit_10 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (lQ: (@list Z)) (i: Z) (A: Z) (Brow: Z) (P: Z) (Q: Z) (pow2: Z)  (PreH1 : (i >= ((2 * n ) + 4 ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (0 <= i)) (PreH7 : (i <= ((2 * n ) + 4 ))) (PreH8 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH9 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH10 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH11 : (lA = (Zeros ((n + 2 ))))) (PreH12 : (lBrow = (Zeros ((n + 2 ))))) (PreH13 : (lP = (Zeros ((n + 2 ))))) (PreH14 : (((@Zlength Z) (lQ)) = i)) (PreH15 : (lQ = (Zeros (i)))),
  (Int64Array.full A (n + 2 ) lA )
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  (Int64Array.full P (n + 2 ) lP )
  **  (Int64Array.full Q i lQ )
  **  (Int64Array.undef_seg Q i ((2 * n ) + 4 ) )
  **  (Int64Array.undef_full pow2 (n + 2 ) )
|--
  “ (i >= ((2 * n ) + 4 )) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 5000) ”
  &&  “ (10 <= m) ”
  &&  “ (m <= 1000000000) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= ((2 * n ) + 4 )) ”
  &&  “ (((@Zlength Z) (lA)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (lBrow)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (lP)) = (n + 2 )) ”
  &&  “ (lA = (Zeros ((n + 2 )))) ”
  &&  “ (lBrow = (Zeros ((n + 2 )))) ”
  &&  “ (lP = (Zeros ((n + 2 )))) ”
  &&  “ (((@Zlength Z) (lQ)) = i) ”
  &&  “ (lQ = (Zeros (i))) ”
  &&  (((pow2 + (0 * sizeof(INT64)))) # Int64  |->_)
  **  (Int64Array.undef_seg pow2 1 (n + 2 ) )
  **  (Int64Array.full A (n + 2 ) lA )
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  (Int64Array.full P (n + 2 ) lP )
  **  (Int64Array.full Q i lQ )
.

Definition solver_partial_solve_wit_11 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (lQ: (@list Z)) (lpow2: (@list Z)) (i: Z) (A: Z) (Brow: Z) (P: Z) (Q: Z) (pow2: Z)  (PreH1 : (i <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= (n + 1 ))) (PreH8 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH9 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH10 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH11 : (lA = (Zeros ((n + 2 ))))) (PreH12 : (lBrow = (Zeros ((n + 2 ))))) (PreH13 : (lP = (Zeros ((n + 2 ))))) (PreH14 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH15 : (lQ = (Zeros (((2 * n ) + 4 ))))) (PreH16 : (((@Zlength Z) (lpow2)) = i)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))),
  (Int64Array.full A (n + 2 ) lA )
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  (Int64Array.full P (n + 2 ) lP )
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  (Int64Array.full pow2 i lpow2 )
  **  (Int64Array.undef_seg pow2 i (n + 2 ) )
|--
  “ (i <= n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 5000) ”
  &&  “ (10 <= m) ”
  &&  “ (m <= 1000000000) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= (n + 1 )) ”
  &&  “ (((@Zlength Z) (lA)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (lBrow)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (lP)) = (n + 2 )) ”
  &&  “ (lA = (Zeros ((n + 2 )))) ”
  &&  “ (lBrow = (Zeros ((n + 2 )))) ”
  &&  “ (lP = (Zeros ((n + 2 )))) ”
  &&  “ (((@Zlength Z) (lQ)) = ((2 * n ) + 4 )) ”
  &&  “ (lQ = (Zeros (((2 * n ) + 4 )))) ”
  &&  “ (((@Zlength Z) (lpow2)) = i) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m)))) ”
  &&  (((pow2 + ((i - 1 ) * sizeof(INT64)))) # Int64  |-> (Znth (i - 1 ) lpow2 0))
  **  (Int64Array.missing_i pow2 (i - 1 ) 0 i lpow2 )
  **  (Int64Array.full A (n + 2 ) lA )
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  (Int64Array.full P (n + 2 ) lP )
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  (Int64Array.undef_seg pow2 i (n + 2 ) )
.

Definition solver_partial_solve_wit_12 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (lQ: (@list Z)) (lpow2: (@list Z)) (i: Z) (A: Z) (Brow: Z) (P: Z) (Q: Z) (pow2: Z)  (PreH1 : (i <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= (n + 1 ))) (PreH8 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH9 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH10 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH11 : (lA = (Zeros ((n + 2 ))))) (PreH12 : (lBrow = (Zeros ((n + 2 ))))) (PreH13 : (lP = (Zeros ((n + 2 ))))) (PreH14 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH15 : (lQ = (Zeros (((2 * n ) + 4 ))))) (PreH16 : (((@Zlength Z) (lpow2)) = i)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))),
  (Int64Array.full pow2 i lpow2 )
  **  (Int64Array.full A (n + 2 ) lA )
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  (Int64Array.full P (n + 2 ) lP )
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  (Int64Array.undef_seg pow2 i (n + 2 ) )
|--
  “ (i <= n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 5000) ”
  &&  “ (10 <= m) ”
  &&  “ (m <= 1000000000) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= (n + 1 )) ”
  &&  “ (((@Zlength Z) (lA)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (lBrow)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (lP)) = (n + 2 )) ”
  &&  “ (lA = (Zeros ((n + 2 )))) ”
  &&  “ (lBrow = (Zeros ((n + 2 )))) ”
  &&  “ (lP = (Zeros ((n + 2 )))) ”
  &&  “ (((@Zlength Z) (lQ)) = ((2 * n ) + 4 )) ”
  &&  “ (lQ = (Zeros (((2 * n ) + 4 )))) ”
  &&  “ (((@Zlength Z) (lpow2)) = i) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m)))) ”
  &&  (((pow2 + (i * sizeof(INT64)))) # Int64  |->_)
  **  (Int64Array.undef_seg pow2 (i + 1 ) (n + 2 ) )
  **  (Int64Array.full pow2 i lpow2 )
  **  (Int64Array.full A (n + 2 ) lA )
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  (Int64Array.full P (n + 2 ) lP )
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
.

Definition solver_partial_solve_wit_13 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (0 <= ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))) (PreH2 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < (n + 1 ))) (PreH3 : (blocked <= INT64_MAX)) (PreH4 : (m <= INT64_MAX)) (PreH5 : ((1 % ( m ) ) <= INT64_MAX)) (PreH6 : (blocked >= INT64_MIN)) (PreH7 : (m >= INT64_MIN)) (PreH8 : ((1 % ( m ) ) >= INT64_MIN)) (PreH9 : (j <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : ((i - j ) <= INT_MAX)) (PreH13 : (((((i - j ) + j ) + 2 ) ÷ 2 ) <= INT_MAX)) (PreH14 : (j >= INT_MIN)) (PreH15 : (i >= INT_MIN)) (PreH16 : (n >= INT_MIN)) (PreH17 : ((i - j ) >= INT_MIN)) (PreH18 : (((((i - j ) + j ) + 2 ) ÷ 2 ) >= INT_MIN)) (PreH19 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= 1)) (PreH20 : (j < i)) (PreH21 : (1 <= n)) (PreH22 : (n <= 5000)) (PreH23 : (10 <= m)) (PreH24 : (m <= 1000000000)) (PreH25 : (1 <= i)) (PreH26 : (i <= n)) (PreH27 : (1 <= j)) (PreH28 : (j <= i)) (PreH29 : (0 <= blocked)) (PreH30 : (blocked < m)) (PreH31 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH32 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH33 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH34 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH35 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH36 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH37 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH38 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH39 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH40 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (Int64Array.full A (n + 2 ) lA )
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ (0 <= ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) )) ”
  &&  “ (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < (n + 1 )) ”
  &&  “ (blocked <= INT64_MAX) ”
  &&  “ (m <= INT64_MAX) ”
  &&  “ ((1 % ( m ) ) <= INT64_MAX) ”
  &&  “ (blocked >= INT64_MIN) ”
  &&  “ (m >= INT64_MIN) ”
  &&  “ ((1 % ( m ) ) >= INT64_MIN) ”
  &&  “ (j <= INT_MAX) ”
  &&  “ (i <= INT_MAX) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ ((i - j ) <= INT_MAX) ”
  &&  “ (((((i - j ) + j ) + 2 ) ÷ 2 ) <= INT_MAX) ”
  &&  “ (j >= INT_MIN) ”
  &&  “ (i >= INT_MIN) ”
  &&  “ (n >= INT_MIN) ”
  &&  “ ((i - j ) >= INT_MIN) ”
  &&  “ (((((i - j ) + j ) + 2 ) ÷ 2 ) >= INT_MIN) ”
  &&  “ (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= 1) ”
  &&  “ (j < i) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 5000) ”
  &&  “ (10 <= m) ”
  &&  “ (m <= 1000000000) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (1 <= j) ”
  &&  “ (j <= i) ”
  &&  “ (0 <= blocked) ”
  &&  “ (blocked < m) ”
  &&  “ (((@Zlength Z) (lA)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (lpow2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (lQ)) = ((2 * n ) + 4 )) ”
  &&  “ (((@Zlength Z) (lBrow)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (lP)) = (n + 2 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m)))) ”
  &&  “ (lA = (DPA (m) (n) ((i - 1 )))) ”
  &&  “ (lQ = (DPQ (m) (n) ((i - 1 )))) ”
  &&  “ (blocked = (RowBlocked (m) (n) (i) ((j - 1 )))) ”
  &&  “ forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj)))) ”
  &&  (((pow2 + (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) * sizeof(INT64)))) # Int64  |-> (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0))
  **  (Int64Array.missing_i pow2 ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) 0 (n + 1 ) lpow2 )
  **  (Int64Array.full A (n + 2 ) lA )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  (Int64Array.full P (n + 2 ) lP )
.

Definition solver_partial_solve_wit_14 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (0 <= (((i - j ) - j ) - 1 ))) (PreH2 : ((((i - j ) - j ) - 1 ) < ((2 * n ) + 4 ))) (PreH3 : ((((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) <= INT64_MAX)) (PreH4 : ((((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) >= INT64_MIN)) (PreH5 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) <= INT_MAX)) (PreH6 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= INT_MIN)) (PreH7 : ((((i - j ) - j ) - 1 ) >= 0)) (PreH8 : (0 <= ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))) (PreH9 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < (n + 1 ))) (PreH10 : (blocked <= INT64_MAX)) (PreH11 : (m <= INT64_MAX)) (PreH12 : ((1 % ( m ) ) <= INT64_MAX)) (PreH13 : (blocked >= INT64_MIN)) (PreH14 : (m >= INT64_MIN)) (PreH15 : ((1 % ( m ) ) >= INT64_MIN)) (PreH16 : (j <= INT_MAX)) (PreH17 : (i <= INT_MAX)) (PreH18 : (n <= INT_MAX)) (PreH19 : ((i - j ) <= INT_MAX)) (PreH20 : (((((i - j ) + j ) + 2 ) ÷ 2 ) <= INT_MAX)) (PreH21 : (j >= INT_MIN)) (PreH22 : (i >= INT_MIN)) (PreH23 : (n >= INT_MIN)) (PreH24 : ((i - j ) >= INT_MIN)) (PreH25 : (((((i - j ) + j ) + 2 ) ÷ 2 ) >= INT_MIN)) (PreH26 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= 1)) (PreH27 : (j < i)) (PreH28 : (1 <= n)) (PreH29 : (n <= 5000)) (PreH30 : (10 <= m)) (PreH31 : (m <= 1000000000)) (PreH32 : (1 <= i)) (PreH33 : (i <= n)) (PreH34 : (1 <= j)) (PreH35 : (j <= i)) (PreH36 : (0 <= blocked)) (PreH37 : (blocked < m)) (PreH38 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH39 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH40 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH41 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH42 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH43 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH44 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH45 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH46 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH47 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.full A (n + 2 ) lA )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ (0 <= (((i - j ) - j ) - 1 )) ”
  &&  “ ((((i - j ) - j ) - 1 ) < ((2 * n ) + 4 )) ”
  &&  “ ((((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) <= INT64_MAX) ”
  &&  “ ((((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) >= INT64_MIN) ”
  &&  “ (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) <= INT_MAX) ”
  &&  “ (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= INT_MIN) ”
  &&  “ ((((i - j ) - j ) - 1 ) >= 0) ”
  &&  “ (0 <= ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) )) ”
  &&  “ (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < (n + 1 )) ”
  &&  “ (blocked <= INT64_MAX) ”
  &&  “ (m <= INT64_MAX) ”
  &&  “ ((1 % ( m ) ) <= INT64_MAX) ”
  &&  “ (blocked >= INT64_MIN) ”
  &&  “ (m >= INT64_MIN) ”
  &&  “ ((1 % ( m ) ) >= INT64_MIN) ”
  &&  “ (j <= INT_MAX) ”
  &&  “ (i <= INT_MAX) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ ((i - j ) <= INT_MAX) ”
  &&  “ (((((i - j ) + j ) + 2 ) ÷ 2 ) <= INT_MAX) ”
  &&  “ (j >= INT_MIN) ”
  &&  “ (i >= INT_MIN) ”
  &&  “ (n >= INT_MIN) ”
  &&  “ ((i - j ) >= INT_MIN) ”
  &&  “ (((((i - j ) + j ) + 2 ) ÷ 2 ) >= INT_MIN) ”
  &&  “ (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= 1) ”
  &&  “ (j < i) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 5000) ”
  &&  “ (10 <= m) ”
  &&  “ (m <= 1000000000) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (1 <= j) ”
  &&  “ (j <= i) ”
  &&  “ (0 <= blocked) ”
  &&  “ (blocked < m) ”
  &&  “ (((@Zlength Z) (lA)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (lpow2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (lQ)) = ((2 * n ) + 4 )) ”
  &&  “ (((@Zlength Z) (lBrow)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (lP)) = (n + 2 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m)))) ”
  &&  “ (lA = (DPA (m) (n) ((i - 1 )))) ”
  &&  “ (lQ = (DPQ (m) (n) ((i - 1 )))) ”
  &&  “ (blocked = (RowBlocked (m) (n) (i) ((j - 1 )))) ”
  &&  “ forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj)))) ”
  &&  (((Q + ((((i - j ) - j ) - 1 ) * sizeof(INT64)))) # Int64  |-> (Znth (((i - j ) - j ) - 1 ) lQ 0))
  **  (Int64Array.missing_i Q (((i - j ) - j ) - 1 ) 0 ((2 * n ) + 4 ) lQ )
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.full A (n + 2 ) lA )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  (Int64Array.full P (n + 2 ) lP )
.

Definition solver_partial_solve_wit_15 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (0 <= (((i - j ) - j ) - 1 ))) (PreH2 : ((((i - j ) - j ) - 1 ) < ((2 * n ) + 4 ))) (PreH3 : (blocked <= INT64_MAX)) (PreH4 : (m <= INT64_MAX)) (PreH5 : ((1 % ( m ) ) <= INT64_MAX)) (PreH6 : (blocked >= INT64_MIN)) (PreH7 : (m >= INT64_MIN)) (PreH8 : ((1 % ( m ) ) >= INT64_MIN)) (PreH9 : (j <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : ((i - j ) <= INT_MAX)) (PreH13 : (((((i - j ) + j ) + 2 ) ÷ 2 ) <= INT_MAX)) (PreH14 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : ((i - j ) >= INT_MIN)) (PreH19 : (((((i - j ) + j ) + 2 ) ÷ 2 ) >= INT_MIN)) (PreH20 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= INT_MIN)) (PreH21 : ((((i - j ) - j ) - 1 ) >= 0)) (PreH22 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < 1)) (PreH23 : (j < i)) (PreH24 : (1 <= n)) (PreH25 : (n <= 5000)) (PreH26 : (10 <= m)) (PreH27 : (m <= 1000000000)) (PreH28 : (1 <= i)) (PreH29 : (i <= n)) (PreH30 : (1 <= j)) (PreH31 : (j <= i)) (PreH32 : (0 <= blocked)) (PreH33 : (blocked < m)) (PreH34 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH35 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH36 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH37 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH38 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH39 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH40 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH41 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH42 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH43 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (Int64Array.full A (n + 2 ) lA )
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ (0 <= (((i - j ) - j ) - 1 )) ”
  &&  “ ((((i - j ) - j ) - 1 ) < ((2 * n ) + 4 )) ”
  &&  “ (blocked <= INT64_MAX) ”
  &&  “ (m <= INT64_MAX) ”
  &&  “ ((1 % ( m ) ) <= INT64_MAX) ”
  &&  “ (blocked >= INT64_MIN) ”
  &&  “ (m >= INT64_MIN) ”
  &&  “ ((1 % ( m ) ) >= INT64_MIN) ”
  &&  “ (j <= INT_MAX) ”
  &&  “ (i <= INT_MAX) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ ((i - j ) <= INT_MAX) ”
  &&  “ (((((i - j ) + j ) + 2 ) ÷ 2 ) <= INT_MAX) ”
  &&  “ (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) <= INT_MAX) ”
  &&  “ (j >= INT_MIN) ”
  &&  “ (i >= INT_MIN) ”
  &&  “ (n >= INT_MIN) ”
  &&  “ ((i - j ) >= INT_MIN) ”
  &&  “ (((((i - j ) + j ) + 2 ) ÷ 2 ) >= INT_MIN) ”
  &&  “ (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= INT_MIN) ”
  &&  “ ((((i - j ) - j ) - 1 ) >= 0) ”
  &&  “ (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < 1) ”
  &&  “ (j < i) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 5000) ”
  &&  “ (10 <= m) ”
  &&  “ (m <= 1000000000) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (1 <= j) ”
  &&  “ (j <= i) ”
  &&  “ (0 <= blocked) ”
  &&  “ (blocked < m) ”
  &&  “ (((@Zlength Z) (lA)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (lpow2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (lQ)) = ((2 * n ) + 4 )) ”
  &&  “ (((@Zlength Z) (lBrow)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (lP)) = (n + 2 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m)))) ”
  &&  “ (lA = (DPA (m) (n) ((i - 1 )))) ”
  &&  “ (lQ = (DPQ (m) (n) ((i - 1 )))) ”
  &&  “ (blocked = (RowBlocked (m) (n) (i) ((j - 1 )))) ”
  &&  “ forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj)))) ”
  &&  (((Q + ((((i - j ) - j ) - 1 ) * sizeof(INT64)))) # Int64  |-> (Znth (((i - j ) - j ) - 1 ) lQ 0))
  **  (Int64Array.missing_i Q (((i - j ) - j ) - 1 ) 0 ((2 * n ) + 4 ) lQ )
  **  (Int64Array.full A (n + 2 ) lA )
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  (Int64Array.full P (n + 2 ) lP )
.

Definition solver_partial_solve_wit_16 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (0 <= (((i - j ) - j ) - 1 ))) (PreH2 : ((((i - j ) - j ) - 1 ) < ((2 * n ) + 4 ))) (PreH3 : ((((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) <= INT64_MAX)) (PreH4 : ((((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) >= INT64_MIN)) (PreH5 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) <= INT_MAX)) (PreH6 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= INT_MIN)) (PreH7 : ((((i - j ) - j ) - 1 ) >= 0)) (PreH8 : (0 <= ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))) (PreH9 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < (n + 1 ))) (PreH10 : (blocked <= INT64_MAX)) (PreH11 : (m <= INT64_MAX)) (PreH12 : ((1 % ( m ) ) <= INT64_MAX)) (PreH13 : (blocked >= INT64_MIN)) (PreH14 : (m >= INT64_MIN)) (PreH15 : ((1 % ( m ) ) >= INT64_MIN)) (PreH16 : (j <= INT_MAX)) (PreH17 : (i <= INT_MAX)) (PreH18 : (n <= INT_MAX)) (PreH19 : ((i - j ) <= INT_MAX)) (PreH20 : (((((i - j ) + j ) + 2 ) ÷ 2 ) <= INT_MAX)) (PreH21 : (j >= INT_MIN)) (PreH22 : (i >= INT_MIN)) (PreH23 : (n >= INT_MIN)) (PreH24 : ((i - j ) >= INT_MIN)) (PreH25 : (((((i - j ) + j ) + 2 ) ÷ 2 ) >= INT_MIN)) (PreH26 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= 1)) (PreH27 : (j < i)) (PreH28 : (1 <= n)) (PreH29 : (n <= 5000)) (PreH30 : (10 <= m)) (PreH31 : (m <= 1000000000)) (PreH32 : (1 <= i)) (PreH33 : (i <= n)) (PreH34 : (1 <= j)) (PreH35 : (j <= i)) (PreH36 : (0 <= blocked)) (PreH37 : (blocked < m)) (PreH38 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH39 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH40 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH41 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH42 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH43 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH44 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH45 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH46 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH47 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.full A (n + 2 ) lA )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ (0 <= (((i - j ) - j ) - 1 )) ”
  &&  “ ((((i - j ) - j ) - 1 ) < ((2 * n ) + 4 )) ”
  &&  “ ((((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) <= INT64_MAX) ”
  &&  “ ((((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) >= INT64_MIN) ”
  &&  “ (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) <= INT_MAX) ”
  &&  “ (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= INT_MIN) ”
  &&  “ ((((i - j ) - j ) - 1 ) >= 0) ”
  &&  “ (0 <= ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) )) ”
  &&  “ (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < (n + 1 )) ”
  &&  “ (blocked <= INT64_MAX) ”
  &&  “ (m <= INT64_MAX) ”
  &&  “ ((1 % ( m ) ) <= INT64_MAX) ”
  &&  “ (blocked >= INT64_MIN) ”
  &&  “ (m >= INT64_MIN) ”
  &&  “ ((1 % ( m ) ) >= INT64_MIN) ”
  &&  “ (j <= INT_MAX) ”
  &&  “ (i <= INT_MAX) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ ((i - j ) <= INT_MAX) ”
  &&  “ (((((i - j ) + j ) + 2 ) ÷ 2 ) <= INT_MAX) ”
  &&  “ (j >= INT_MIN) ”
  &&  “ (i >= INT_MIN) ”
  &&  “ (n >= INT_MIN) ”
  &&  “ ((i - j ) >= INT_MIN) ”
  &&  “ (((((i - j ) + j ) + 2 ) ÷ 2 ) >= INT_MIN) ”
  &&  “ (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= 1) ”
  &&  “ (j < i) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 5000) ”
  &&  “ (10 <= m) ”
  &&  “ (m <= 1000000000) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (1 <= j) ”
  &&  “ (j <= i) ”
  &&  “ (0 <= blocked) ”
  &&  “ (blocked < m) ”
  &&  “ (((@Zlength Z) (lA)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (lpow2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (lQ)) = ((2 * n ) + 4 )) ”
  &&  “ (((@Zlength Z) (lBrow)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (lP)) = (n + 2 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m)))) ”
  &&  “ (lA = (DPA (m) (n) ((i - 1 )))) ”
  &&  “ (lQ = (DPQ (m) (n) ((i - 1 )))) ”
  &&  “ (blocked = (RowBlocked (m) (n) (i) ((j - 1 )))) ”
  &&  “ forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj)))) ”
  &&  (((A + (j * sizeof(INT64)))) # Int64  |-> (Znth j lA 0))
  **  (Int64Array.missing_i A j 0 (n + 2 ) lA )
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  (Int64Array.full P (n + 2 ) lP )
.

Definition solver_partial_solve_wit_17 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (0 <= (((i - j ) - j ) - 1 ))) (PreH2 : ((((i - j ) - j ) - 1 ) < ((2 * n ) + 4 ))) (PreH3 : ((((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) <= INT64_MAX)) (PreH4 : ((((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) >= INT64_MIN)) (PreH5 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) <= INT_MAX)) (PreH6 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= INT_MIN)) (PreH7 : ((((i - j ) - j ) - 1 ) >= 0)) (PreH8 : (0 <= ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))) (PreH9 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < (n + 1 ))) (PreH10 : (blocked <= INT64_MAX)) (PreH11 : (m <= INT64_MAX)) (PreH12 : ((1 % ( m ) ) <= INT64_MAX)) (PreH13 : (blocked >= INT64_MIN)) (PreH14 : (m >= INT64_MIN)) (PreH15 : ((1 % ( m ) ) >= INT64_MIN)) (PreH16 : (j <= INT_MAX)) (PreH17 : (i <= INT_MAX)) (PreH18 : (n <= INT_MAX)) (PreH19 : ((i - j ) <= INT_MAX)) (PreH20 : (((((i - j ) + j ) + 2 ) ÷ 2 ) <= INT_MAX)) (PreH21 : (j >= INT_MIN)) (PreH22 : (i >= INT_MIN)) (PreH23 : (n >= INT_MIN)) (PreH24 : ((i - j ) >= INT_MIN)) (PreH25 : (((((i - j ) + j ) + 2 ) ÷ 2 ) >= INT_MIN)) (PreH26 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= 1)) (PreH27 : (j < i)) (PreH28 : (1 <= n)) (PreH29 : (n <= 5000)) (PreH30 : (10 <= m)) (PreH31 : (m <= 1000000000)) (PreH32 : (1 <= i)) (PreH33 : (i <= n)) (PreH34 : (1 <= j)) (PreH35 : (j <= i)) (PreH36 : (0 <= blocked)) (PreH37 : (blocked < m)) (PreH38 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH39 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH40 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH41 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH42 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH43 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH44 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH45 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH46 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH47 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (Int64Array.full A (n + 2 ) lA )
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ (0 <= (((i - j ) - j ) - 1 )) ”
  &&  “ ((((i - j ) - j ) - 1 ) < ((2 * n ) + 4 )) ”
  &&  “ ((((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) <= INT64_MAX) ”
  &&  “ ((((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) >= INT64_MIN) ”
  &&  “ (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) <= INT_MAX) ”
  &&  “ (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= INT_MIN) ”
  &&  “ ((((i - j ) - j ) - 1 ) >= 0) ”
  &&  “ (0 <= ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) )) ”
  &&  “ (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < (n + 1 )) ”
  &&  “ (blocked <= INT64_MAX) ”
  &&  “ (m <= INT64_MAX) ”
  &&  “ ((1 % ( m ) ) <= INT64_MAX) ”
  &&  “ (blocked >= INT64_MIN) ”
  &&  “ (m >= INT64_MIN) ”
  &&  “ ((1 % ( m ) ) >= INT64_MIN) ”
  &&  “ (j <= INT_MAX) ”
  &&  “ (i <= INT_MAX) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ ((i - j ) <= INT_MAX) ”
  &&  “ (((((i - j ) + j ) + 2 ) ÷ 2 ) <= INT_MAX) ”
  &&  “ (j >= INT_MIN) ”
  &&  “ (i >= INT_MIN) ”
  &&  “ (n >= INT_MIN) ”
  &&  “ ((i - j ) >= INT_MIN) ”
  &&  “ (((((i - j ) + j ) + 2 ) ÷ 2 ) >= INT_MIN) ”
  &&  “ (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= 1) ”
  &&  “ (j < i) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 5000) ”
  &&  “ (10 <= m) ”
  &&  “ (m <= 1000000000) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (1 <= j) ”
  &&  “ (j <= i) ”
  &&  “ (0 <= blocked) ”
  &&  “ (blocked < m) ”
  &&  “ (((@Zlength Z) (lA)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (lpow2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (lQ)) = ((2 * n ) + 4 )) ”
  &&  “ (((@Zlength Z) (lBrow)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (lP)) = (n + 2 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m)))) ”
  &&  “ (lA = (DPA (m) (n) ((i - 1 )))) ”
  &&  “ (lQ = (DPQ (m) (n) ((i - 1 )))) ”
  &&  “ (blocked = (RowBlocked (m) (n) (i) ((j - 1 )))) ”
  &&  “ forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj)))) ”
  &&  (((Brow + (j * sizeof(INT64)))) # Int64  |->_)
  **  (Int64Array.missing_i Brow j 0 (n + 2 ) lBrow )
  **  (Int64Array.full A (n + 2 ) lA )
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  (Int64Array.full P (n + 2 ) lP )
.

Definition solver_partial_solve_wit_18 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (0 <= (((i - j ) - j ) - 1 ))) (PreH2 : ((((i - j ) - j ) - 1 ) < ((2 * n ) + 4 ))) (PreH3 : (blocked <= INT64_MAX)) (PreH4 : (m <= INT64_MAX)) (PreH5 : ((1 % ( m ) ) <= INT64_MAX)) (PreH6 : (blocked >= INT64_MIN)) (PreH7 : (m >= INT64_MIN)) (PreH8 : ((1 % ( m ) ) >= INT64_MIN)) (PreH9 : (j <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : ((i - j ) <= INT_MAX)) (PreH13 : (((((i - j ) + j ) + 2 ) ÷ 2 ) <= INT_MAX)) (PreH14 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : ((i - j ) >= INT_MIN)) (PreH19 : (((((i - j ) + j ) + 2 ) ÷ 2 ) >= INT_MIN)) (PreH20 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= INT_MIN)) (PreH21 : ((((i - j ) - j ) - 1 ) >= 0)) (PreH22 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < 1)) (PreH23 : (j < i)) (PreH24 : (1 <= n)) (PreH25 : (n <= 5000)) (PreH26 : (10 <= m)) (PreH27 : (m <= 1000000000)) (PreH28 : (1 <= i)) (PreH29 : (i <= n)) (PreH30 : (1 <= j)) (PreH31 : (j <= i)) (PreH32 : (0 <= blocked)) (PreH33 : (blocked < m)) (PreH34 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH35 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH36 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH37 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH38 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH39 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH40 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH41 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH42 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH43 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  (Int64Array.full A (n + 2 ) lA )
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ (0 <= (((i - j ) - j ) - 1 )) ”
  &&  “ ((((i - j ) - j ) - 1 ) < ((2 * n ) + 4 )) ”
  &&  “ (blocked <= INT64_MAX) ”
  &&  “ (m <= INT64_MAX) ”
  &&  “ ((1 % ( m ) ) <= INT64_MAX) ”
  &&  “ (blocked >= INT64_MIN) ”
  &&  “ (m >= INT64_MIN) ”
  &&  “ ((1 % ( m ) ) >= INT64_MIN) ”
  &&  “ (j <= INT_MAX) ”
  &&  “ (i <= INT_MAX) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ ((i - j ) <= INT_MAX) ”
  &&  “ (((((i - j ) + j ) + 2 ) ÷ 2 ) <= INT_MAX) ”
  &&  “ (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) <= INT_MAX) ”
  &&  “ (j >= INT_MIN) ”
  &&  “ (i >= INT_MIN) ”
  &&  “ (n >= INT_MIN) ”
  &&  “ ((i - j ) >= INT_MIN) ”
  &&  “ (((((i - j ) + j ) + 2 ) ÷ 2 ) >= INT_MIN) ”
  &&  “ (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= INT_MIN) ”
  &&  “ ((((i - j ) - j ) - 1 ) >= 0) ”
  &&  “ (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < 1) ”
  &&  “ (j < i) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 5000) ”
  &&  “ (10 <= m) ”
  &&  “ (m <= 1000000000) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (1 <= j) ”
  &&  “ (j <= i) ”
  &&  “ (0 <= blocked) ”
  &&  “ (blocked < m) ”
  &&  “ (((@Zlength Z) (lA)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (lpow2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (lQ)) = ((2 * n ) + 4 )) ”
  &&  “ (((@Zlength Z) (lBrow)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (lP)) = (n + 2 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m)))) ”
  &&  “ (lA = (DPA (m) (n) ((i - 1 )))) ”
  &&  “ (lQ = (DPQ (m) (n) ((i - 1 )))) ”
  &&  “ (blocked = (RowBlocked (m) (n) (i) ((j - 1 )))) ”
  &&  “ forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj)))) ”
  &&  (((A + (j * sizeof(INT64)))) # Int64  |-> (Znth j lA 0))
  **  (Int64Array.missing_i A j 0 (n + 2 ) lA )
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  (Int64Array.full P (n + 2 ) lP )
.

Definition solver_partial_solve_wit_19 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (0 <= (((i - j ) - j ) - 1 ))) (PreH2 : ((((i - j ) - j ) - 1 ) < ((2 * n ) + 4 ))) (PreH3 : (blocked <= INT64_MAX)) (PreH4 : (m <= INT64_MAX)) (PreH5 : ((1 % ( m ) ) <= INT64_MAX)) (PreH6 : (blocked >= INT64_MIN)) (PreH7 : (m >= INT64_MIN)) (PreH8 : ((1 % ( m ) ) >= INT64_MIN)) (PreH9 : (j <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : ((i - j ) <= INT_MAX)) (PreH13 : (((((i - j ) + j ) + 2 ) ÷ 2 ) <= INT_MAX)) (PreH14 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : ((i - j ) >= INT_MIN)) (PreH19 : (((((i - j ) + j ) + 2 ) ÷ 2 ) >= INT_MIN)) (PreH20 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= INT_MIN)) (PreH21 : ((((i - j ) - j ) - 1 ) >= 0)) (PreH22 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < 1)) (PreH23 : (j < i)) (PreH24 : (1 <= n)) (PreH25 : (n <= 5000)) (PreH26 : (10 <= m)) (PreH27 : (m <= 1000000000)) (PreH28 : (1 <= i)) (PreH29 : (i <= n)) (PreH30 : (1 <= j)) (PreH31 : (j <= i)) (PreH32 : (0 <= blocked)) (PreH33 : (blocked < m)) (PreH34 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH35 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH36 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH37 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH38 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH39 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH40 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH41 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH42 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH43 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (Int64Array.full A (n + 2 ) lA )
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ (0 <= (((i - j ) - j ) - 1 )) ”
  &&  “ ((((i - j ) - j ) - 1 ) < ((2 * n ) + 4 )) ”
  &&  “ (blocked <= INT64_MAX) ”
  &&  “ (m <= INT64_MAX) ”
  &&  “ ((1 % ( m ) ) <= INT64_MAX) ”
  &&  “ (blocked >= INT64_MIN) ”
  &&  “ (m >= INT64_MIN) ”
  &&  “ ((1 % ( m ) ) >= INT64_MIN) ”
  &&  “ (j <= INT_MAX) ”
  &&  “ (i <= INT_MAX) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ ((i - j ) <= INT_MAX) ”
  &&  “ (((((i - j ) + j ) + 2 ) ÷ 2 ) <= INT_MAX) ”
  &&  “ (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) <= INT_MAX) ”
  &&  “ (j >= INT_MIN) ”
  &&  “ (i >= INT_MIN) ”
  &&  “ (n >= INT_MIN) ”
  &&  “ ((i - j ) >= INT_MIN) ”
  &&  “ (((((i - j ) + j ) + 2 ) ÷ 2 ) >= INT_MIN) ”
  &&  “ (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= INT_MIN) ”
  &&  “ ((((i - j ) - j ) - 1 ) >= 0) ”
  &&  “ (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < 1) ”
  &&  “ (j < i) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 5000) ”
  &&  “ (10 <= m) ”
  &&  “ (m <= 1000000000) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (1 <= j) ”
  &&  “ (j <= i) ”
  &&  “ (0 <= blocked) ”
  &&  “ (blocked < m) ”
  &&  “ (((@Zlength Z) (lA)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (lpow2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (lQ)) = ((2 * n ) + 4 )) ”
  &&  “ (((@Zlength Z) (lBrow)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (lP)) = (n + 2 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m)))) ”
  &&  “ (lA = (DPA (m) (n) ((i - 1 )))) ”
  &&  “ (lQ = (DPQ (m) (n) ((i - 1 )))) ”
  &&  “ (blocked = (RowBlocked (m) (n) (i) ((j - 1 )))) ”
  &&  “ forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj)))) ”
  &&  (((Brow + (j * sizeof(INT64)))) # Int64  |->_)
  **  (Int64Array.missing_i Brow j 0 (n + 2 ) lBrow )
  **  (Int64Array.full A (n + 2 ) lA )
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  (Int64Array.full P (n + 2 ) lP )
.

Definition solver_partial_solve_wit_20 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : ((((i - j ) - j ) - 1 ) < 0)) (PreH2 : (0 <= ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))) (PreH3 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < (n + 1 ))) (PreH4 : (blocked <= INT64_MAX)) (PreH5 : (m <= INT64_MAX)) (PreH6 : ((1 % ( m ) ) <= INT64_MAX)) (PreH7 : (blocked >= INT64_MIN)) (PreH8 : (m >= INT64_MIN)) (PreH9 : ((1 % ( m ) ) >= INT64_MIN)) (PreH10 : (j <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : ((i - j ) <= INT_MAX)) (PreH14 : (((((i - j ) + j ) + 2 ) ÷ 2 ) <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : ((i - j ) >= INT_MIN)) (PreH19 : (((((i - j ) + j ) + 2 ) ÷ 2 ) >= INT_MIN)) (PreH20 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= 1)) (PreH21 : (j < i)) (PreH22 : (1 <= n)) (PreH23 : (n <= 5000)) (PreH24 : (10 <= m)) (PreH25 : (m <= 1000000000)) (PreH26 : (1 <= i)) (PreH27 : (i <= n)) (PreH28 : (1 <= j)) (PreH29 : (j <= i)) (PreH30 : (0 <= blocked)) (PreH31 : (blocked < m)) (PreH32 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH33 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH34 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH35 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH36 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH37 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH38 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH39 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH40 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH41 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.full A (n + 2 ) lA )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ ((((i - j ) - j ) - 1 ) < 0) ”
  &&  “ (0 <= ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) )) ”
  &&  “ (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < (n + 1 )) ”
  &&  “ (blocked <= INT64_MAX) ”
  &&  “ (m <= INT64_MAX) ”
  &&  “ ((1 % ( m ) ) <= INT64_MAX) ”
  &&  “ (blocked >= INT64_MIN) ”
  &&  “ (m >= INT64_MIN) ”
  &&  “ ((1 % ( m ) ) >= INT64_MIN) ”
  &&  “ (j <= INT_MAX) ”
  &&  “ (i <= INT_MAX) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ ((i - j ) <= INT_MAX) ”
  &&  “ (((((i - j ) + j ) + 2 ) ÷ 2 ) <= INT_MAX) ”
  &&  “ (j >= INT_MIN) ”
  &&  “ (i >= INT_MIN) ”
  &&  “ (n >= INT_MIN) ”
  &&  “ ((i - j ) >= INT_MIN) ”
  &&  “ (((((i - j ) + j ) + 2 ) ÷ 2 ) >= INT_MIN) ”
  &&  “ (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= 1) ”
  &&  “ (j < i) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 5000) ”
  &&  “ (10 <= m) ”
  &&  “ (m <= 1000000000) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (1 <= j) ”
  &&  “ (j <= i) ”
  &&  “ (0 <= blocked) ”
  &&  “ (blocked < m) ”
  &&  “ (((@Zlength Z) (lA)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (lpow2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (lQ)) = ((2 * n ) + 4 )) ”
  &&  “ (((@Zlength Z) (lBrow)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (lP)) = (n + 2 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m)))) ”
  &&  “ (lA = (DPA (m) (n) ((i - 1 )))) ”
  &&  “ (lQ = (DPQ (m) (n) ((i - 1 )))) ”
  &&  “ (blocked = (RowBlocked (m) (n) (i) ((j - 1 )))) ”
  &&  “ forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj)))) ”
  &&  (((A + (j * sizeof(INT64)))) # Int64  |-> (Znth j lA 0))
  **  (Int64Array.missing_i A j 0 (n + 2 ) lA )
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  (Int64Array.full P (n + 2 ) lP )
.

Definition solver_partial_solve_wit_21 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : ((((i - j ) - j ) - 1 ) < 0)) (PreH2 : (0 <= ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))) (PreH3 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < (n + 1 ))) (PreH4 : (blocked <= INT64_MAX)) (PreH5 : (m <= INT64_MAX)) (PreH6 : ((1 % ( m ) ) <= INT64_MAX)) (PreH7 : (blocked >= INT64_MIN)) (PreH8 : (m >= INT64_MIN)) (PreH9 : ((1 % ( m ) ) >= INT64_MIN)) (PreH10 : (j <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : ((i - j ) <= INT_MAX)) (PreH14 : (((((i - j ) + j ) + 2 ) ÷ 2 ) <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : ((i - j ) >= INT_MIN)) (PreH19 : (((((i - j ) + j ) + 2 ) ÷ 2 ) >= INT_MIN)) (PreH20 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= 1)) (PreH21 : (j < i)) (PreH22 : (1 <= n)) (PreH23 : (n <= 5000)) (PreH24 : (10 <= m)) (PreH25 : (m <= 1000000000)) (PreH26 : (1 <= i)) (PreH27 : (i <= n)) (PreH28 : (1 <= j)) (PreH29 : (j <= i)) (PreH30 : (0 <= blocked)) (PreH31 : (blocked < m)) (PreH32 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH33 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH34 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH35 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH36 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH37 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH38 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH39 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH40 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH41 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (Int64Array.full A (n + 2 ) lA )
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ ((((i - j ) - j ) - 1 ) < 0) ”
  &&  “ (0 <= ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) )) ”
  &&  “ (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < (n + 1 )) ”
  &&  “ (blocked <= INT64_MAX) ”
  &&  “ (m <= INT64_MAX) ”
  &&  “ ((1 % ( m ) ) <= INT64_MAX) ”
  &&  “ (blocked >= INT64_MIN) ”
  &&  “ (m >= INT64_MIN) ”
  &&  “ ((1 % ( m ) ) >= INT64_MIN) ”
  &&  “ (j <= INT_MAX) ”
  &&  “ (i <= INT_MAX) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ ((i - j ) <= INT_MAX) ”
  &&  “ (((((i - j ) + j ) + 2 ) ÷ 2 ) <= INT_MAX) ”
  &&  “ (j >= INT_MIN) ”
  &&  “ (i >= INT_MIN) ”
  &&  “ (n >= INT_MIN) ”
  &&  “ ((i - j ) >= INT_MIN) ”
  &&  “ (((((i - j ) + j ) + 2 ) ÷ 2 ) >= INT_MIN) ”
  &&  “ (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= 1) ”
  &&  “ (j < i) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 5000) ”
  &&  “ (10 <= m) ”
  &&  “ (m <= 1000000000) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (1 <= j) ”
  &&  “ (j <= i) ”
  &&  “ (0 <= blocked) ”
  &&  “ (blocked < m) ”
  &&  “ (((@Zlength Z) (lA)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (lpow2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (lQ)) = ((2 * n ) + 4 )) ”
  &&  “ (((@Zlength Z) (lBrow)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (lP)) = (n + 2 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m)))) ”
  &&  “ (lA = (DPA (m) (n) ((i - 1 )))) ”
  &&  “ (lQ = (DPQ (m) (n) ((i - 1 )))) ”
  &&  “ (blocked = (RowBlocked (m) (n) (i) ((j - 1 )))) ”
  &&  “ forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj)))) ”
  &&  (((Brow + (j * sizeof(INT64)))) # Int64  |->_)
  **  (Int64Array.missing_i Brow j 0 (n + 2 ) lBrow )
  **  (Int64Array.full A (n + 2 ) lA )
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  (Int64Array.full P (n + 2 ) lP )
.

Definition solver_partial_solve_wit_22 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : ((((i - j ) - j ) - 1 ) < 0)) (PreH2 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < 1)) (PreH3 : (j < i)) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (10 <= m)) (PreH7 : (m <= 1000000000)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (1 <= j)) (PreH11 : (j <= i)) (PreH12 : (0 <= blocked)) (PreH13 : (blocked < m)) (PreH14 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH15 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH16 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH17 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH18 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH20 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH21 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH22 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH23 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (Int64Array.full A (n + 2 ) lA )
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ ((((i - j ) - j ) - 1 ) < 0) ”
  &&  “ (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < 1) ”
  &&  “ (j < i) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 5000) ”
  &&  “ (10 <= m) ”
  &&  “ (m <= 1000000000) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (1 <= j) ”
  &&  “ (j <= i) ”
  &&  “ (0 <= blocked) ”
  &&  “ (blocked < m) ”
  &&  “ (((@Zlength Z) (lA)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (lpow2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (lQ)) = ((2 * n ) + 4 )) ”
  &&  “ (((@Zlength Z) (lBrow)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (lP)) = (n + 2 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m)))) ”
  &&  “ (lA = (DPA (m) (n) ((i - 1 )))) ”
  &&  “ (lQ = (DPQ (m) (n) ((i - 1 )))) ”
  &&  “ (blocked = (RowBlocked (m) (n) (i) ((j - 1 )))) ”
  &&  “ forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj)))) ”
  &&  (((A + (j * sizeof(INT64)))) # Int64  |-> (Znth j lA 0))
  **  (Int64Array.missing_i A j 0 (n + 2 ) lA )
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  (Int64Array.full P (n + 2 ) lP )
.

Definition solver_partial_solve_wit_23 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : ((((i - j ) - j ) - 1 ) < 0)) (PreH2 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < 1)) (PreH3 : (j < i)) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (10 <= m)) (PreH7 : (m <= 1000000000)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (1 <= j)) (PreH11 : (j <= i)) (PreH12 : (0 <= blocked)) (PreH13 : (blocked < m)) (PreH14 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH15 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH16 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH17 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH18 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH20 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH21 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH22 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH23 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (Int64Array.full A (n + 2 ) lA )
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ ((((i - j ) - j ) - 1 ) < 0) ”
  &&  “ (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < 1) ”
  &&  “ (j < i) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 5000) ”
  &&  “ (10 <= m) ”
  &&  “ (m <= 1000000000) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (1 <= j) ”
  &&  “ (j <= i) ”
  &&  “ (0 <= blocked) ”
  &&  “ (blocked < m) ”
  &&  “ (((@Zlength Z) (lA)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (lpow2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (lQ)) = ((2 * n ) + 4 )) ”
  &&  “ (((@Zlength Z) (lBrow)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (lP)) = (n + 2 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m)))) ”
  &&  “ (lA = (DPA (m) (n) ((i - 1 )))) ”
  &&  “ (lQ = (DPQ (m) (n) ((i - 1 )))) ”
  &&  “ (blocked = (RowBlocked (m) (n) (i) ((j - 1 )))) ”
  &&  “ forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj)))) ”
  &&  (((Brow + (j * sizeof(INT64)))) # Int64  |->_)
  **  (Int64Array.missing_i Brow j 0 (n + 2 ) lBrow )
  **  (Int64Array.full A (n + 2 ) lA )
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  (Int64Array.full P (n + 2 ) lP )
.

Definition solver_partial_solve_wit_24 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (0 <= (((i - j ) - j ) - 1 ))) (PreH2 : ((((i - j ) - j ) - 1 ) < ((2 * n ) + 4 ))) (PreH3 : ((((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) <= INT64_MAX)) (PreH4 : ((((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) >= INT64_MIN)) (PreH5 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) <= INT_MAX)) (PreH6 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= INT_MIN)) (PreH7 : ((((i - j ) - j ) - 1 ) >= 0)) (PreH8 : (0 <= ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))) (PreH9 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < (n + 1 ))) (PreH10 : (blocked <= INT64_MAX)) (PreH11 : (m <= INT64_MAX)) (PreH12 : ((1 % ( m ) ) <= INT64_MAX)) (PreH13 : (blocked >= INT64_MIN)) (PreH14 : (m >= INT64_MIN)) (PreH15 : ((1 % ( m ) ) >= INT64_MIN)) (PreH16 : (j <= INT_MAX)) (PreH17 : (i <= INT_MAX)) (PreH18 : (n <= INT_MAX)) (PreH19 : ((i - j ) <= INT_MAX)) (PreH20 : (((((i - j ) + j ) + 2 ) ÷ 2 ) <= INT_MAX)) (PreH21 : (j >= INT_MIN)) (PreH22 : (i >= INT_MIN)) (PreH23 : (n >= INT_MIN)) (PreH24 : ((i - j ) >= INT_MIN)) (PreH25 : (((((i - j ) + j ) + 2 ) ÷ 2 ) >= INT_MIN)) (PreH26 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= 1)) (PreH27 : (j < i)) (PreH28 : (1 <= n)) (PreH29 : (n <= 5000)) (PreH30 : (10 <= m)) (PreH31 : (m <= 1000000000)) (PreH32 : (1 <= i)) (PreH33 : (i <= n)) (PreH34 : (1 <= j)) (PreH35 : (j <= i)) (PreH36 : (0 <= blocked)) (PreH37 : (blocked < m)) (PreH38 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH39 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH40 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH41 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH42 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH43 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH44 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH45 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH46 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH47 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (Int64Array.full Brow (n + 2 ) ((@replace_Znth Z) (j) ((((Znth j lA 0) * (((((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) + (Znth (((i - j ) - j ) - 1 ) lQ 0) ) % ( m ) ) ) % ( m ) )) (lBrow)) )
  **  (Int64Array.full A (n + 2 ) lA )
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ (0 <= (((i - j ) - j ) - 1 )) ”
  &&  “ ((((i - j ) - j ) - 1 ) < ((2 * n ) + 4 )) ”
  &&  “ ((((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) <= INT64_MAX) ”
  &&  “ ((((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) >= INT64_MIN) ”
  &&  “ (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) <= INT_MAX) ”
  &&  “ (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= INT_MIN) ”
  &&  “ ((((i - j ) - j ) - 1 ) >= 0) ”
  &&  “ (0 <= ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) )) ”
  &&  “ (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < (n + 1 )) ”
  &&  “ (blocked <= INT64_MAX) ”
  &&  “ (m <= INT64_MAX) ”
  &&  “ ((1 % ( m ) ) <= INT64_MAX) ”
  &&  “ (blocked >= INT64_MIN) ”
  &&  “ (m >= INT64_MIN) ”
  &&  “ ((1 % ( m ) ) >= INT64_MIN) ”
  &&  “ (j <= INT_MAX) ”
  &&  “ (i <= INT_MAX) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ ((i - j ) <= INT_MAX) ”
  &&  “ (((((i - j ) + j ) + 2 ) ÷ 2 ) <= INT_MAX) ”
  &&  “ (j >= INT_MIN) ”
  &&  “ (i >= INT_MIN) ”
  &&  “ (n >= INT_MIN) ”
  &&  “ ((i - j ) >= INT_MIN) ”
  &&  “ (((((i - j ) + j ) + 2 ) ÷ 2 ) >= INT_MIN) ”
  &&  “ (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= 1) ”
  &&  “ (j < i) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 5000) ”
  &&  “ (10 <= m) ”
  &&  “ (m <= 1000000000) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (1 <= j) ”
  &&  “ (j <= i) ”
  &&  “ (0 <= blocked) ”
  &&  “ (blocked < m) ”
  &&  “ (((@Zlength Z) (lA)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (lpow2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (lQ)) = ((2 * n ) + 4 )) ”
  &&  “ (((@Zlength Z) (lBrow)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (lP)) = (n + 2 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m)))) ”
  &&  “ (lA = (DPA (m) (n) ((i - 1 )))) ”
  &&  “ (lQ = (DPQ (m) (n) ((i - 1 )))) ”
  &&  “ (blocked = (RowBlocked (m) (n) (i) ((j - 1 )))) ”
  &&  “ forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj)))) ”
  &&  (((Brow + (j * sizeof(INT64)))) # Int64  |-> (Znth j ((@replace_Znth Z) (j) ((((Znth j lA 0) * (((((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) + (Znth (((i - j ) - j ) - 1 ) lQ 0) ) % ( m ) ) ) % ( m ) )) (lBrow)) 0))
  **  (Int64Array.missing_i Brow j 0 (n + 2 ) ((@replace_Znth Z) (j) ((((Znth j lA 0) * (((((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) + (Znth (((i - j ) - j ) - 1 ) lQ 0) ) % ( m ) ) ) % ( m ) )) (lBrow)) )
  **  (Int64Array.full A (n + 2 ) lA )
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  (Int64Array.full P (n + 2 ) lP )
.

Definition solver_partial_solve_wit_25 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (0 <= (((i - j ) - j ) - 1 ))) (PreH2 : ((((i - j ) - j ) - 1 ) < ((2 * n ) + 4 ))) (PreH3 : (blocked <= INT64_MAX)) (PreH4 : (m <= INT64_MAX)) (PreH5 : ((1 % ( m ) ) <= INT64_MAX)) (PreH6 : (blocked >= INT64_MIN)) (PreH7 : (m >= INT64_MIN)) (PreH8 : ((1 % ( m ) ) >= INT64_MIN)) (PreH9 : (j <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : ((i - j ) <= INT_MAX)) (PreH13 : (((((i - j ) + j ) + 2 ) ÷ 2 ) <= INT_MAX)) (PreH14 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : ((i - j ) >= INT_MIN)) (PreH19 : (((((i - j ) + j ) + 2 ) ÷ 2 ) >= INT_MIN)) (PreH20 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= INT_MIN)) (PreH21 : ((((i - j ) - j ) - 1 ) >= 0)) (PreH22 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < 1)) (PreH23 : (j < i)) (PreH24 : (1 <= n)) (PreH25 : (n <= 5000)) (PreH26 : (10 <= m)) (PreH27 : (m <= 1000000000)) (PreH28 : (1 <= i)) (PreH29 : (i <= n)) (PreH30 : (1 <= j)) (PreH31 : (j <= i)) (PreH32 : (0 <= blocked)) (PreH33 : (blocked < m)) (PreH34 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH35 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH36 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH37 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH38 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH39 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH40 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH41 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH42 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH43 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (Int64Array.full Brow (n + 2 ) ((@replace_Znth Z) (j) ((((Znth j lA 0) * (((1 % ( m ) ) + (Znth (((i - j ) - j ) - 1 ) lQ 0) ) % ( m ) ) ) % ( m ) )) (lBrow)) )
  **  (Int64Array.full A (n + 2 ) lA )
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ (0 <= (((i - j ) - j ) - 1 )) ”
  &&  “ ((((i - j ) - j ) - 1 ) < ((2 * n ) + 4 )) ”
  &&  “ (blocked <= INT64_MAX) ”
  &&  “ (m <= INT64_MAX) ”
  &&  “ ((1 % ( m ) ) <= INT64_MAX) ”
  &&  “ (blocked >= INT64_MIN) ”
  &&  “ (m >= INT64_MIN) ”
  &&  “ ((1 % ( m ) ) >= INT64_MIN) ”
  &&  “ (j <= INT_MAX) ”
  &&  “ (i <= INT_MAX) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ ((i - j ) <= INT_MAX) ”
  &&  “ (((((i - j ) + j ) + 2 ) ÷ 2 ) <= INT_MAX) ”
  &&  “ (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) <= INT_MAX) ”
  &&  “ (j >= INT_MIN) ”
  &&  “ (i >= INT_MIN) ”
  &&  “ (n >= INT_MIN) ”
  &&  “ ((i - j ) >= INT_MIN) ”
  &&  “ (((((i - j ) + j ) + 2 ) ÷ 2 ) >= INT_MIN) ”
  &&  “ (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= INT_MIN) ”
  &&  “ ((((i - j ) - j ) - 1 ) >= 0) ”
  &&  “ (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < 1) ”
  &&  “ (j < i) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 5000) ”
  &&  “ (10 <= m) ”
  &&  “ (m <= 1000000000) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (1 <= j) ”
  &&  “ (j <= i) ”
  &&  “ (0 <= blocked) ”
  &&  “ (blocked < m) ”
  &&  “ (((@Zlength Z) (lA)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (lpow2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (lQ)) = ((2 * n ) + 4 )) ”
  &&  “ (((@Zlength Z) (lBrow)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (lP)) = (n + 2 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m)))) ”
  &&  “ (lA = (DPA (m) (n) ((i - 1 )))) ”
  &&  “ (lQ = (DPQ (m) (n) ((i - 1 )))) ”
  &&  “ (blocked = (RowBlocked (m) (n) (i) ((j - 1 )))) ”
  &&  “ forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj)))) ”
  &&  (((Brow + (j * sizeof(INT64)))) # Int64  |-> (Znth j ((@replace_Znth Z) (j) ((((Znth j lA 0) * (((1 % ( m ) ) + (Znth (((i - j ) - j ) - 1 ) lQ 0) ) % ( m ) ) ) % ( m ) )) (lBrow)) 0))
  **  (Int64Array.missing_i Brow j 0 (n + 2 ) ((@replace_Znth Z) (j) ((((Znth j lA 0) * (((1 % ( m ) ) + (Znth (((i - j ) - j ) - 1 ) lQ 0) ) % ( m ) ) ) % ( m ) )) (lBrow)) )
  **  (Int64Array.full A (n + 2 ) lA )
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  (Int64Array.full P (n + 2 ) lP )
.

Definition solver_partial_solve_wit_26 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : ((((i - j ) - j ) - 1 ) < 0)) (PreH2 : (0 <= ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ))) (PreH3 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < (n + 1 ))) (PreH4 : (blocked <= INT64_MAX)) (PreH5 : (m <= INT64_MAX)) (PreH6 : ((1 % ( m ) ) <= INT64_MAX)) (PreH7 : (blocked >= INT64_MIN)) (PreH8 : (m >= INT64_MIN)) (PreH9 : ((1 % ( m ) ) >= INT64_MIN)) (PreH10 : (j <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : ((i - j ) <= INT_MAX)) (PreH14 : (((((i - j ) + j ) + 2 ) ÷ 2 ) <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : ((i - j ) >= INT_MIN)) (PreH19 : (((((i - j ) + j ) + 2 ) ÷ 2 ) >= INT_MIN)) (PreH20 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= 1)) (PreH21 : (j < i)) (PreH22 : (1 <= n)) (PreH23 : (n <= 5000)) (PreH24 : (10 <= m)) (PreH25 : (m <= 1000000000)) (PreH26 : (1 <= i)) (PreH27 : (i <= n)) (PreH28 : (1 <= j)) (PreH29 : (j <= i)) (PreH30 : (0 <= blocked)) (PreH31 : (blocked < m)) (PreH32 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH33 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH34 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH35 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH36 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH37 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH38 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH39 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH40 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH41 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (Int64Array.full Brow (n + 2 ) ((@replace_Znth Z) (j) ((((Znth j lA 0) * (((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) ) % ( m ) )) (lBrow)) )
  **  (Int64Array.full A (n + 2 ) lA )
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ ((((i - j ) - j ) - 1 ) < 0) ”
  &&  “ (0 <= ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) )) ”
  &&  “ (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < (n + 1 )) ”
  &&  “ (blocked <= INT64_MAX) ”
  &&  “ (m <= INT64_MAX) ”
  &&  “ ((1 % ( m ) ) <= INT64_MAX) ”
  &&  “ (blocked >= INT64_MIN) ”
  &&  “ (m >= INT64_MIN) ”
  &&  “ ((1 % ( m ) ) >= INT64_MIN) ”
  &&  “ (j <= INT_MAX) ”
  &&  “ (i <= INT_MAX) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ ((i - j ) <= INT_MAX) ”
  &&  “ (((((i - j ) + j ) + 2 ) ÷ 2 ) <= INT_MAX) ”
  &&  “ (j >= INT_MIN) ”
  &&  “ (i >= INT_MIN) ”
  &&  “ (n >= INT_MIN) ”
  &&  “ ((i - j ) >= INT_MIN) ”
  &&  “ (((((i - j ) + j ) + 2 ) ÷ 2 ) >= INT_MIN) ”
  &&  “ (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) >= 1) ”
  &&  “ (j < i) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 5000) ”
  &&  “ (10 <= m) ”
  &&  “ (m <= 1000000000) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (1 <= j) ”
  &&  “ (j <= i) ”
  &&  “ (0 <= blocked) ”
  &&  “ (blocked < m) ”
  &&  “ (((@Zlength Z) (lA)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (lpow2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (lQ)) = ((2 * n ) + 4 )) ”
  &&  “ (((@Zlength Z) (lBrow)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (lP)) = (n + 2 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m)))) ”
  &&  “ (lA = (DPA (m) (n) ((i - 1 )))) ”
  &&  “ (lQ = (DPQ (m) (n) ((i - 1 )))) ”
  &&  “ (blocked = (RowBlocked (m) (n) (i) ((j - 1 )))) ”
  &&  “ forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj)))) ”
  &&  (((Brow + (j * sizeof(INT64)))) # Int64  |-> (Znth j ((@replace_Znth Z) (j) ((((Znth j lA 0) * (((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) ) % ( m ) )) (lBrow)) 0))
  **  (Int64Array.missing_i Brow j 0 (n + 2 ) ((@replace_Znth Z) (j) ((((Znth j lA 0) * (((((1 % ( m ) ) + (Znth ((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) lpow2 0) ) - (1 % ( m ) ) ) + m ) % ( m ) ) ) % ( m ) )) (lBrow)) )
  **  (Int64Array.full A (n + 2 ) lA )
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  (Int64Array.full P (n + 2 ) lP )
.

Definition solver_partial_solve_wit_27 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : ((((i - j ) - j ) - 1 ) < 0)) (PreH2 : (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < 1)) (PreH3 : (j < i)) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (10 <= m)) (PreH7 : (m <= 1000000000)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (1 <= j)) (PreH11 : (j <= i)) (PreH12 : (0 <= blocked)) (PreH13 : (blocked < m)) (PreH14 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH15 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH16 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH17 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH18 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH20 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH21 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH22 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH23 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (Int64Array.full Brow (n + 2 ) ((@replace_Znth Z) (j) ((((Znth j lA 0) * (1 % ( m ) ) ) % ( m ) )) (lBrow)) )
  **  (Int64Array.full A (n + 2 ) lA )
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ ((((i - j ) - j ) - 1 ) < 0) ”
  &&  “ (((i - j ) - ((((i - j ) + j ) + 2 ) ÷ 2 ) ) < 1) ”
  &&  “ (j < i) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 5000) ”
  &&  “ (10 <= m) ”
  &&  “ (m <= 1000000000) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (1 <= j) ”
  &&  “ (j <= i) ”
  &&  “ (0 <= blocked) ”
  &&  “ (blocked < m) ”
  &&  “ (((@Zlength Z) (lA)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (lpow2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (lQ)) = ((2 * n ) + 4 )) ”
  &&  “ (((@Zlength Z) (lBrow)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (lP)) = (n + 2 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m)))) ”
  &&  “ (lA = (DPA (m) (n) ((i - 1 )))) ”
  &&  “ (lQ = (DPQ (m) (n) ((i - 1 )))) ”
  &&  “ (blocked = (RowBlocked (m) (n) (i) ((j - 1 )))) ”
  &&  “ forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj)))) ”
  &&  (((Brow + (j * sizeof(INT64)))) # Int64  |-> (Znth j ((@replace_Znth Z) (j) ((((Znth j lA 0) * (1 % ( m ) ) ) % ( m ) )) (lBrow)) 0))
  **  (Int64Array.missing_i Brow j 0 (n + 2 ) ((@replace_Znth Z) (j) ((((Znth j lA 0) * (1 % ( m ) ) ) % ( m ) )) (lBrow)) )
  **  (Int64Array.full A (n + 2 ) lA )
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  (Int64Array.full P (n + 2 ) lP )
.

Definition solver_partial_solve_wit_28 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (j >= i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (1 <= j)) (PreH9 : (j <= i)) (PreH10 : (0 <= blocked)) (PreH11 : (blocked < m)) (PreH12 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH13 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH14 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH15 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH16 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH18 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH19 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH20 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH21 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (Int64Array.full A (n + 2 ) lA )
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ (j >= i) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 5000) ”
  &&  “ (10 <= m) ”
  &&  “ (m <= 1000000000) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (1 <= j) ”
  &&  “ (j <= i) ”
  &&  “ (0 <= blocked) ”
  &&  “ (blocked < m) ”
  &&  “ (((@Zlength Z) (lA)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (lpow2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (lQ)) = ((2 * n ) + 4 )) ”
  &&  “ (((@Zlength Z) (lBrow)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (lP)) = (n + 2 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m)))) ”
  &&  “ (lA = (DPA (m) (n) ((i - 1 )))) ”
  &&  “ (lQ = (DPQ (m) (n) ((i - 1 )))) ”
  &&  “ (blocked = (RowBlocked (m) (n) (i) ((j - 1 )))) ”
  &&  “ forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj)))) ”
  &&  (((pow2 + ((i - 1 ) * sizeof(INT64)))) # Int64  |-> (Znth (i - 1 ) lpow2 0))
  **  (Int64Array.missing_i pow2 (i - 1 ) 0 (n + 1 ) lpow2 )
  **  (Int64Array.full A (n + 2 ) lA )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  (Int64Array.full P (n + 2 ) lP )
.

Definition solver_partial_solve_wit_29 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (j: Z) (blocked: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (j >= i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (1 <= j)) (PreH9 : (j <= i)) (PreH10 : (0 <= blocked)) (PreH11 : (blocked < m)) (PreH12 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH13 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH14 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH15 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH16 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH18 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH19 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH20 : (blocked = (RowBlocked (m) (n) (i) ((j - 1 ))))) (PreH21 : forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))),
  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.full A (n + 2 ) lA )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ (j >= i) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 5000) ”
  &&  “ (10 <= m) ”
  &&  “ (m <= 1000000000) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (1 <= j) ”
  &&  “ (j <= i) ”
  &&  “ (0 <= blocked) ”
  &&  “ (blocked < m) ”
  &&  “ (((@Zlength Z) (lA)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (lpow2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (lQ)) = ((2 * n ) + 4 )) ”
  &&  “ (((@Zlength Z) (lBrow)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (lP)) = (n + 2 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m)))) ”
  &&  “ (lA = (DPA (m) (n) ((i - 1 )))) ”
  &&  “ (lQ = (DPQ (m) (n) ((i - 1 )))) ”
  &&  “ (blocked = (RowBlocked (m) (n) (i) ((j - 1 )))) ”
  &&  “ forall (jj : Z), (((1 <= jj) /\ (jj < j)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj)))) ”
  &&  (((A + (i * sizeof(INT64)))) # Int64  |->_)
  **  (Int64Array.missing_i A i 0 (n + 2 ) lA )
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  (Int64Array.full P (n + 2 ) lP )
.

Definition solver_partial_solve_wit_30 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (q: Z) (blocked: Z) (run: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (q < i)) (PreH2 : (q <> 0)) (PreH3 : (q <= i)) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (10 <= m)) (PreH7 : (m <= 1000000000)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= q)) (PreH11 : (q <= (i + 1 ))) (PreH12 : (0 <= blocked)) (PreH13 : (blocked < m)) (PreH14 : (0 <= run)) (PreH15 : (run < m)) (PreH16 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH17 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH18 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH19 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH20 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH22 : (lA = (DPA (m) (n) (i)))) (PreH23 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH24 : (blocked = (RowBlocked (m) (n) (i) ((i - 1 ))))) (PreH25 : (run = (RowRun (m) (n) (i) (q)))) (PreH26 : forall (jj : Z), (((1 <= jj) /\ (jj < i)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))) (PreH27 : forall (qq : Z), (((0 <= qq) /\ (qq < q)) -> (((@Znth Z) (qq) (lP) (0)) = (RowP (m) (n) (i) (qq))))),
  (Int64Array.full A (n + 2 ) lA )
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ (q < i) ”
  &&  “ (q <> 0) ”
  &&  “ (q <= i) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 5000) ”
  &&  “ (10 <= m) ”
  &&  “ (m <= 1000000000) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= q) ”
  &&  “ (q <= (i + 1 )) ”
  &&  “ (0 <= blocked) ”
  &&  “ (blocked < m) ”
  &&  “ (0 <= run) ”
  &&  “ (run < m) ”
  &&  “ (((@Zlength Z) (lA)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (lpow2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (lQ)) = ((2 * n ) + 4 )) ”
  &&  “ (((@Zlength Z) (lBrow)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (lP)) = (n + 2 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m)))) ”
  &&  “ (lA = (DPA (m) (n) (i))) ”
  &&  “ (lQ = (DPQ (m) (n) ((i - 1 )))) ”
  &&  “ (blocked = (RowBlocked (m) (n) (i) ((i - 1 )))) ”
  &&  “ (run = (RowRun (m) (n) (i) (q))) ”
  &&  “ forall (jj : Z), (((1 <= jj) /\ (jj < i)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj)))) ”
  &&  “ forall (qq : Z), (((0 <= qq) /\ (qq < q)) -> (((@Znth Z) (qq) (lP) (0)) = (RowP (m) (n) (i) (qq)))) ”
  &&  (((Brow + (q * sizeof(INT64)))) # Int64  |-> (Znth q lBrow 0))
  **  (Int64Array.missing_i Brow q 0 (n + 2 ) lBrow )
  **  (Int64Array.full A (n + 2 ) lA )
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  (Int64Array.full P (n + 2 ) lP )
.

Definition solver_partial_solve_wit_31 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (q: Z) (blocked: Z) (run: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (q >= i)) (PreH2 : (q <> 0)) (PreH3 : (q <= i)) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (10 <= m)) (PreH7 : (m <= 1000000000)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= q)) (PreH11 : (q <= (i + 1 ))) (PreH12 : (0 <= blocked)) (PreH13 : (blocked < m)) (PreH14 : (0 <= run)) (PreH15 : (run < m)) (PreH16 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH17 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH18 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH19 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH20 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH22 : (lA = (DPA (m) (n) (i)))) (PreH23 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH24 : (blocked = (RowBlocked (m) (n) (i) ((i - 1 ))))) (PreH25 : (run = (RowRun (m) (n) (i) (q)))) (PreH26 : forall (jj : Z), (((1 <= jj) /\ (jj < i)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))) (PreH27 : forall (qq : Z), (((0 <= qq) /\ (qq < q)) -> (((@Znth Z) (qq) (lP) (0)) = (RowP (m) (n) (i) (qq))))),
  (Int64Array.full A (n + 2 ) lA )
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ (q >= i) ”
  &&  “ (q <> 0) ”
  &&  “ (q <= i) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 5000) ”
  &&  “ (10 <= m) ”
  &&  “ (m <= 1000000000) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= q) ”
  &&  “ (q <= (i + 1 )) ”
  &&  “ (0 <= blocked) ”
  &&  “ (blocked < m) ”
  &&  “ (0 <= run) ”
  &&  “ (run < m) ”
  &&  “ (((@Zlength Z) (lA)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (lpow2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (lQ)) = ((2 * n ) + 4 )) ”
  &&  “ (((@Zlength Z) (lBrow)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (lP)) = (n + 2 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m)))) ”
  &&  “ (lA = (DPA (m) (n) (i))) ”
  &&  “ (lQ = (DPQ (m) (n) ((i - 1 )))) ”
  &&  “ (blocked = (RowBlocked (m) (n) (i) ((i - 1 )))) ”
  &&  “ (run = (RowRun (m) (n) (i) (q))) ”
  &&  “ forall (jj : Z), (((1 <= jj) /\ (jj < i)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj)))) ”
  &&  “ forall (qq : Z), (((0 <= qq) /\ (qq < q)) -> (((@Znth Z) (qq) (lP) (0)) = (RowP (m) (n) (i) (qq)))) ”
  &&  (((A + (i * sizeof(INT64)))) # Int64  |-> (Znth i lA 0))
  **  (Int64Array.missing_i A i 0 (n + 2 ) lA )
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  (Int64Array.full P (n + 2 ) lP )
.

Definition solver_partial_solve_wit_32 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (q: Z) (blocked: Z) (run: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (q = 0)) (PreH2 : (q <= i)) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (10 <= m)) (PreH6 : (m <= 1000000000)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= q)) (PreH10 : (q <= (i + 1 ))) (PreH11 : (0 <= blocked)) (PreH12 : (blocked < m)) (PreH13 : (0 <= run)) (PreH14 : (run < m)) (PreH15 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH16 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH17 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH18 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH19 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH21 : (lA = (DPA (m) (n) (i)))) (PreH22 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH23 : (blocked = (RowBlocked (m) (n) (i) ((i - 1 ))))) (PreH24 : (run = (RowRun (m) (n) (i) (q)))) (PreH25 : forall (jj : Z), (((1 <= jj) /\ (jj < i)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))) (PreH26 : forall (qq : Z), (((0 <= qq) /\ (qq < q)) -> (((@Znth Z) (qq) (lP) (0)) = (RowP (m) (n) (i) (qq))))),
  (Int64Array.full A (n + 2 ) lA )
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ (q = 0) ”
  &&  “ (q <= i) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 5000) ”
  &&  “ (10 <= m) ”
  &&  “ (m <= 1000000000) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= q) ”
  &&  “ (q <= (i + 1 )) ”
  &&  “ (0 <= blocked) ”
  &&  “ (blocked < m) ”
  &&  “ (0 <= run) ”
  &&  “ (run < m) ”
  &&  “ (((@Zlength Z) (lA)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (lpow2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (lQ)) = ((2 * n ) + 4 )) ”
  &&  “ (((@Zlength Z) (lBrow)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (lP)) = (n + 2 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m)))) ”
  &&  “ (lA = (DPA (m) (n) (i))) ”
  &&  “ (lQ = (DPQ (m) (n) ((i - 1 )))) ”
  &&  “ (blocked = (RowBlocked (m) (n) (i) ((i - 1 )))) ”
  &&  “ (run = (RowRun (m) (n) (i) (q))) ”
  &&  “ forall (jj : Z), (((1 <= jj) /\ (jj < i)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj)))) ”
  &&  “ forall (qq : Z), (((0 <= qq) /\ (qq < q)) -> (((@Znth Z) (qq) (lP) (0)) = (RowP (m) (n) (i) (qq)))) ”
  &&  (((P + (q * sizeof(INT64)))) # Int64  |->_)
  **  (Int64Array.missing_i P q 0 (n + 2 ) lP )
  **  (Int64Array.full A (n + 2 ) lA )
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  (Int64Array.full Brow (n + 2 ) lBrow )
.

Definition solver_partial_solve_wit_33 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (q: Z) (blocked: Z) (run: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (q < i)) (PreH2 : (q <> 0)) (PreH3 : (q <= i)) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (10 <= m)) (PreH7 : (m <= 1000000000)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= q)) (PreH11 : (q <= (i + 1 ))) (PreH12 : (0 <= blocked)) (PreH13 : (blocked < m)) (PreH14 : (0 <= run)) (PreH15 : (run < m)) (PreH16 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH17 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH18 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH19 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH20 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH22 : (lA = (DPA (m) (n) (i)))) (PreH23 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH24 : (blocked = (RowBlocked (m) (n) (i) ((i - 1 ))))) (PreH25 : (run = (RowRun (m) (n) (i) (q)))) (PreH26 : forall (jj : Z), (((1 <= jj) /\ (jj < i)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))) (PreH27 : forall (qq : Z), (((0 <= qq) /\ (qq < q)) -> (((@Znth Z) (qq) (lP) (0)) = (RowP (m) (n) (i) (qq))))),
  (Int64Array.full Brow (n + 2 ) lBrow )
  **  (Int64Array.full A (n + 2 ) lA )
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ (q < i) ”
  &&  “ (q <> 0) ”
  &&  “ (q <= i) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 5000) ”
  &&  “ (10 <= m) ”
  &&  “ (m <= 1000000000) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= q) ”
  &&  “ (q <= (i + 1 )) ”
  &&  “ (0 <= blocked) ”
  &&  “ (blocked < m) ”
  &&  “ (0 <= run) ”
  &&  “ (run < m) ”
  &&  “ (((@Zlength Z) (lA)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (lpow2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (lQ)) = ((2 * n ) + 4 )) ”
  &&  “ (((@Zlength Z) (lBrow)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (lP)) = (n + 2 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m)))) ”
  &&  “ (lA = (DPA (m) (n) (i))) ”
  &&  “ (lQ = (DPQ (m) (n) ((i - 1 )))) ”
  &&  “ (blocked = (RowBlocked (m) (n) (i) ((i - 1 )))) ”
  &&  “ (run = (RowRun (m) (n) (i) (q))) ”
  &&  “ forall (jj : Z), (((1 <= jj) /\ (jj < i)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj)))) ”
  &&  “ forall (qq : Z), (((0 <= qq) /\ (qq < q)) -> (((@Znth Z) (qq) (lP) (0)) = (RowP (m) (n) (i) (qq)))) ”
  &&  (((P + (q * sizeof(INT64)))) # Int64  |->_)
  **  (Int64Array.missing_i P q 0 (n + 2 ) lP )
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  (Int64Array.full A (n + 2 ) lA )
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
.

Definition solver_partial_solve_wit_34 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (q: Z) (blocked: Z) (run: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (q >= i)) (PreH2 : (q <> 0)) (PreH3 : (q <= i)) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (10 <= m)) (PreH7 : (m <= 1000000000)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= q)) (PreH11 : (q <= (i + 1 ))) (PreH12 : (0 <= blocked)) (PreH13 : (blocked < m)) (PreH14 : (0 <= run)) (PreH15 : (run < m)) (PreH16 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH17 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH18 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH19 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH20 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH22 : (lA = (DPA (m) (n) (i)))) (PreH23 : (lQ = (DPQ (m) (n) ((i - 1 ))))) (PreH24 : (blocked = (RowBlocked (m) (n) (i) ((i - 1 ))))) (PreH25 : (run = (RowRun (m) (n) (i) (q)))) (PreH26 : forall (jj : Z), (((1 <= jj) /\ (jj < i)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj))))) (PreH27 : forall (qq : Z), (((0 <= qq) /\ (qq < q)) -> (((@Znth Z) (qq) (lP) (0)) = (RowP (m) (n) (i) (qq))))),
  (Int64Array.full A (n + 2 ) lA )
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ (q >= i) ”
  &&  “ (q <> 0) ”
  &&  “ (q <= i) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 5000) ”
  &&  “ (10 <= m) ”
  &&  “ (m <= 1000000000) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= q) ”
  &&  “ (q <= (i + 1 )) ”
  &&  “ (0 <= blocked) ”
  &&  “ (blocked < m) ”
  &&  “ (0 <= run) ”
  &&  “ (run < m) ”
  &&  “ (((@Zlength Z) (lA)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (lpow2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (lQ)) = ((2 * n ) + 4 )) ”
  &&  “ (((@Zlength Z) (lBrow)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (lP)) = (n + 2 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m)))) ”
  &&  “ (lA = (DPA (m) (n) (i))) ”
  &&  “ (lQ = (DPQ (m) (n) ((i - 1 )))) ”
  &&  “ (blocked = (RowBlocked (m) (n) (i) ((i - 1 )))) ”
  &&  “ (run = (RowRun (m) (n) (i) (q))) ”
  &&  “ forall (jj : Z), (((1 <= jj) /\ (jj < i)) -> (((@Znth Z) (jj) (lBrow) (0)) = (RowBrow (m) (n) (i) (jj)))) ”
  &&  “ forall (qq : Z), (((0 <= qq) /\ (qq < q)) -> (((@Znth Z) (qq) (lP) (0)) = (RowP (m) (n) (i) (qq)))) ”
  &&  (((P + (q * sizeof(INT64)))) # Int64  |->_)
  **  (Int64Array.missing_i P q 0 (n + 2 ) lP )
  **  (Int64Array.full A (n + 2 ) lA )
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  (Int64Array.full Brow (n + 2 ) lBrow )
.

Definition solver_partial_solve_wit_35 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (t: Z) (blocked: Z) (run: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : ((i + t ) <= (2 * n ))) (PreH2 : (t < i)) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (10 <= m)) (PreH6 : (m <= 1000000000)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= t)) (PreH10 : (t <= i)) (PreH11 : (0 <= blocked)) (PreH12 : (blocked < m)) (PreH13 : (0 <= run)) (PreH14 : (run < m)) (PreH15 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH16 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH17 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH18 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH19 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH21 : (lA = (DPA (m) (n) (i)))) (PreH22 : (lQ = (QPartial (m) (n) (i) (t)))) (PreH23 : (blocked = (RowBlocked (m) (n) (i) ((i - 1 ))))) (PreH24 : (run = (RowRun (m) (n) (i) ((i + 1 ))))) (PreH25 : forall (qq : Z), (((0 <= qq) /\ (qq <= i)) -> (((@Znth Z) (qq) (lP) (0)) = (RowP (m) (n) (i) (qq))))),
  (Int64Array.full A (n + 2 ) lA )
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ ((i + t ) <= (2 * n )) ”
  &&  “ (t < i) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 5000) ”
  &&  “ (10 <= m) ”
  &&  “ (m <= 1000000000) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= t) ”
  &&  “ (t <= i) ”
  &&  “ (0 <= blocked) ”
  &&  “ (blocked < m) ”
  &&  “ (0 <= run) ”
  &&  “ (run < m) ”
  &&  “ (((@Zlength Z) (lA)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (lpow2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (lQ)) = ((2 * n ) + 4 )) ”
  &&  “ (((@Zlength Z) (lBrow)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (lP)) = (n + 2 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m)))) ”
  &&  “ (lA = (DPA (m) (n) (i))) ”
  &&  “ (lQ = (QPartial (m) (n) (i) (t))) ”
  &&  “ (blocked = (RowBlocked (m) (n) (i) ((i - 1 )))) ”
  &&  “ (run = (RowRun (m) (n) (i) ((i + 1 )))) ”
  &&  “ forall (qq : Z), (((0 <= qq) /\ (qq <= i)) -> (((@Znth Z) (qq) (lP) (0)) = (RowP (m) (n) (i) (qq)))) ”
  &&  (((Q + ((i + t ) * sizeof(INT64)))) # Int64  |-> (Znth (i + t ) lQ 0))
  **  (Int64Array.missing_i Q (i + t ) 0 ((2 * n ) + 4 ) lQ )
  **  (Int64Array.full A (n + 2 ) lA )
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  (Int64Array.full P (n + 2 ) lP )
.

Definition solver_partial_solve_wit_36 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (t: Z) (blocked: Z) (run: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : ((i + t ) <= (2 * n ))) (PreH2 : (t < i)) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (10 <= m)) (PreH6 : (m <= 1000000000)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= t)) (PreH10 : (t <= i)) (PreH11 : (0 <= blocked)) (PreH12 : (blocked < m)) (PreH13 : (0 <= run)) (PreH14 : (run < m)) (PreH15 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH16 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH17 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH18 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH19 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH21 : (lA = (DPA (m) (n) (i)))) (PreH22 : (lQ = (QPartial (m) (n) (i) (t)))) (PreH23 : (blocked = (RowBlocked (m) (n) (i) ((i - 1 ))))) (PreH24 : (run = (RowRun (m) (n) (i) ((i + 1 ))))) (PreH25 : forall (qq : Z), (((0 <= qq) /\ (qq <= i)) -> (((@Znth Z) (qq) (lP) (0)) = (RowP (m) (n) (i) (qq))))),
  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  (Int64Array.full A (n + 2 ) lA )
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ ((i + t ) <= (2 * n )) ”
  &&  “ (t < i) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 5000) ”
  &&  “ (10 <= m) ”
  &&  “ (m <= 1000000000) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= t) ”
  &&  “ (t <= i) ”
  &&  “ (0 <= blocked) ”
  &&  “ (blocked < m) ”
  &&  “ (0 <= run) ”
  &&  “ (run < m) ”
  &&  “ (((@Zlength Z) (lA)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (lpow2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (lQ)) = ((2 * n ) + 4 )) ”
  &&  “ (((@Zlength Z) (lBrow)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (lP)) = (n + 2 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m)))) ”
  &&  “ (lA = (DPA (m) (n) (i))) ”
  &&  “ (lQ = (QPartial (m) (n) (i) (t))) ”
  &&  “ (blocked = (RowBlocked (m) (n) (i) ((i - 1 )))) ”
  &&  “ (run = (RowRun (m) (n) (i) ((i + 1 )))) ”
  &&  “ forall (qq : Z), (((0 <= qq) /\ (qq <= i)) -> (((@Znth Z) (qq) (lP) (0)) = (RowP (m) (n) (i) (qq)))) ”
  &&  (((P + (t * sizeof(INT64)))) # Int64  |-> (Znth t lP 0))
  **  (Int64Array.missing_i P t 0 (n + 2 ) lP )
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  (Int64Array.full A (n + 2 ) lA )
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  (Int64Array.full Brow (n + 2 ) lBrow )
.

Definition solver_partial_solve_wit_37 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (t: Z) (blocked: Z) (run: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : ((i + t ) <= (2 * n ))) (PreH2 : (t < i)) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (10 <= m)) (PreH6 : (m <= 1000000000)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= t)) (PreH10 : (t <= i)) (PreH11 : (0 <= blocked)) (PreH12 : (blocked < m)) (PreH13 : (0 <= run)) (PreH14 : (run < m)) (PreH15 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH16 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH17 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH18 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH19 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH21 : (lA = (DPA (m) (n) (i)))) (PreH22 : (lQ = (QPartial (m) (n) (i) (t)))) (PreH23 : (blocked = (RowBlocked (m) (n) (i) ((i - 1 ))))) (PreH24 : (run = (RowRun (m) (n) (i) ((i + 1 ))))) (PreH25 : forall (qq : Z), (((0 <= qq) /\ (qq <= i)) -> (((@Znth Z) (qq) (lP) (0)) = (RowP (m) (n) (i) (qq))))),
  (Int64Array.full P (n + 2 ) lP )
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  (Int64Array.full A (n + 2 ) lA )
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  (Int64Array.full Brow (n + 2 ) lBrow )
|--
  “ ((i + t ) <= (2 * n )) ”
  &&  “ (t < i) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 5000) ”
  &&  “ (10 <= m) ”
  &&  “ (m <= 1000000000) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= t) ”
  &&  “ (t <= i) ”
  &&  “ (0 <= blocked) ”
  &&  “ (blocked < m) ”
  &&  “ (0 <= run) ”
  &&  “ (run < m) ”
  &&  “ (((@Zlength Z) (lA)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (lpow2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (lQ)) = ((2 * n ) + 4 )) ”
  &&  “ (((@Zlength Z) (lBrow)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (lP)) = (n + 2 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m)))) ”
  &&  “ (lA = (DPA (m) (n) (i))) ”
  &&  “ (lQ = (QPartial (m) (n) (i) (t))) ”
  &&  “ (blocked = (RowBlocked (m) (n) (i) ((i - 1 )))) ”
  &&  “ (run = (RowRun (m) (n) (i) ((i + 1 )))) ”
  &&  “ forall (qq : Z), (((0 <= qq) /\ (qq <= i)) -> (((@Znth Z) (qq) (lP) (0)) = (RowP (m) (n) (i) (qq)))) ”
  &&  (((Q + ((i + t ) * sizeof(INT64)))) # Int64  |->_)
  **  (Int64Array.missing_i Q (i + t ) 0 ((2 * n ) + 4 ) lQ )
  **  (Int64Array.full P (n + 2 ) lP )
  **  (Int64Array.full A (n + 2 ) lA )
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  (Int64Array.full Brow (n + 2 ) lBrow )
.

Definition solver_partial_solve_wit_38 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lpow2: (@list Z)) (lQ: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (i: Z) (A: Z) (pow2: Z) (Q: Z) (Brow: Z) (P: Z)  (PreH1 : (i > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= (n + 1 ))) (PreH8 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH9 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH10 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH11 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH12 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m))))) (PreH14 : (lA = (DPA (m) (n) ((i - 1 ))))) (PreH15 : (lQ = (DPQ (m) (n) ((i - 1 ))))),
  (Int64Array.full A (n + 2 ) lA )
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  (Int64Array.full P (n + 2 ) lP )
|--
  “ (i > n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 5000) ”
  &&  “ (10 <= m) ”
  &&  “ (m <= 1000000000) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= (n + 1 )) ”
  &&  “ (((@Zlength Z) (lA)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (lpow2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (lQ)) = ((2 * n ) + 4 )) ”
  &&  “ (((@Zlength Z) (lBrow)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (lP)) = (n + 2 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((@Znth Z) (k) (lpow2) (0)) = (Pow2Mod (k) (m)))) ”
  &&  “ (lA = (DPA (m) (n) ((i - 1 )))) ”
  &&  “ (lQ = (DPQ (m) (n) ((i - 1 )))) ”
  &&  (((A + (n * sizeof(INT64)))) # Int64  |-> (Znth n lA 0))
  **  (Int64Array.missing_i A n 0 (n + 2 ) lA )
  **  (Int64Array.full pow2 (n + 1 ) lpow2 )
  **  (Int64Array.undef_seg pow2 (n + 1 ) (n + 2 ) )
  **  (Int64Array.full Q ((2 * n ) + 4 ) lQ )
  **  (Int64Array.full Brow (n + 2 ) lBrow )
  **  (Int64Array.full P (n + 2 ) lP )
.

Definition solver_partial_solve_wit_39 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lQ: (@list Z)) (lpow2: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (cA: (@list (@option Z))) (cQ: (@list (@option Z))) (cpow2: (@list (@option Z))) (cBrow: (@list (@option Z))) (cP: (@list (@option Z))) (i: Z) (ans: Z) (A: Z) (Q: Z) (pow2: Z) (Brow: Z) (P: Z)  (PreH1 : (i = (n + 1 ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH7 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH8 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH10 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH11 : (lA = (DPA (m) (n) (n)))) (PreH12 : (ans = ((@Znth Z) (n) (lA) (0)))) (PreH13 : (Spec n m ans )) (PreH14 : (cA = (SomeList (lA)))) (PreH15 : (cQ = (SomeList (lQ)))) (PreH16 : (cpow2 = (SomeListUndefTail (lpow2)))) (PreH17 : (cBrow = (SomeList (lBrow)))) (PreH18 : (cP = (SomeList (lP)))) (PreH19 : (((@Zlength (@option Z)) (cA)) = (n + 2 ))) (PreH20 : (((@Zlength (@option Z)) (cQ)) = ((2 * n ) + 4 ))) (PreH21 : (((@Zlength (@option Z)) (cpow2)) = (n + 2 ))) (PreH22 : (((@Zlength (@option Z)) (cBrow)) = (n + 2 ))) (PreH23 : (((@Zlength (@option Z)) (cP)) = (n + 2 ))),
  (Int64Array.mixed_full A ((@Zlength (@option Z)) (cA)) cA )
  **  (Int64Array.mixed_full Q ((@Zlength (@option Z)) (cQ)) cQ )
  **  (Int64Array.mixed_full pow2 ((@Zlength (@option Z)) (cpow2)) cpow2 )
  **  (Int64Array.mixed_full Brow ((@Zlength (@option Z)) (cBrow)) cBrow )
  **  (Int64Array.mixed_full P ((@Zlength (@option Z)) (cP)) cP )
|--
  “ (0 <= ((@Zlength (@option Z)) ((SomeList (lA))))) ”
  &&  “ (((@Zlength (@option Z)) ((SomeList (lA)))) = ((@Zlength (@option Z)) ((SomeList (lA))))) ”
  &&  “ (i = (n + 1 )) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 5000) ”
  &&  “ (10 <= m) ”
  &&  “ (m <= 1000000000) ”
  &&  “ (((@Zlength Z) (lA)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (lQ)) = ((2 * n ) + 4 )) ”
  &&  “ (((@Zlength Z) (lpow2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (lBrow)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (lP)) = (n + 2 )) ”
  &&  “ (lA = (DPA (m) (n) (n))) ”
  &&  “ (ans = ((@Znth Z) (n) (lA) (0))) ”
  &&  “ (Spec n m ans ) ”
  &&  “ (cA = (SomeList (lA))) ”
  &&  “ (cQ = (SomeList (lQ))) ”
  &&  “ (cpow2 = (SomeListUndefTail (lpow2))) ”
  &&  “ (cBrow = (SomeList (lBrow))) ”
  &&  “ (cP = (SomeList (lP))) ”
  &&  “ (((@Zlength (@option Z)) (cA)) = (n + 2 )) ”
  &&  “ (((@Zlength (@option Z)) (cQ)) = ((2 * n ) + 4 )) ”
  &&  “ (((@Zlength (@option Z)) (cpow2)) = (n + 2 )) ”
  &&  “ (((@Zlength (@option Z)) (cBrow)) = (n + 2 )) ”
  &&  “ (((@Zlength (@option Z)) (cP)) = (n + 2 )) ”
  &&  (Int64Array.mixed_full A ((@Zlength (@option Z)) ((SomeList (lA)))) (SomeList (lA)) )
  **  (Int64Array.mixed_full Q ((@Zlength (@option Z)) (cQ)) cQ )
  **  (Int64Array.mixed_full pow2 ((@Zlength (@option Z)) (cpow2)) cpow2 )
  **  (Int64Array.mixed_full Brow ((@Zlength (@option Z)) (cBrow)) cBrow )
  **  (Int64Array.mixed_full P ((@Zlength (@option Z)) (cP)) cP )
.

Definition solver_partial_solve_wit_40 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lQ: (@list Z)) (lpow2: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (cA: (@list (@option Z))) (cQ: (@list (@option Z))) (cpow2: (@list (@option Z))) (cBrow: (@list (@option Z))) (cP: (@list (@option Z))) (i: Z) (ans: Z) (Q: Z) (pow2: Z) (Brow: Z) (P: Z)  (PreH1 : (i = (n + 1 ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH7 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH8 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH10 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH11 : (lA = (DPA (m) (n) (n)))) (PreH12 : (ans = ((@Znth Z) (n) (lA) (0)))) (PreH13 : (Spec n m ans )) (PreH14 : (cA = (SomeList (lA)))) (PreH15 : (cQ = (SomeList (lQ)))) (PreH16 : (cpow2 = (SomeListUndefTail (lpow2)))) (PreH17 : (cBrow = (SomeList (lBrow)))) (PreH18 : (cP = (SomeList (lP)))) (PreH19 : (((@Zlength (@option Z)) (cA)) = (n + 2 ))) (PreH20 : (((@Zlength (@option Z)) (cQ)) = ((2 * n ) + 4 ))) (PreH21 : (((@Zlength (@option Z)) (cpow2)) = (n + 2 ))) (PreH22 : (((@Zlength (@option Z)) (cBrow)) = (n + 2 ))) (PreH23 : (((@Zlength (@option Z)) (cP)) = (n + 2 ))),
  (Int64Array.mixed_full Q ((@Zlength (@option Z)) (cQ)) cQ )
  **  (Int64Array.mixed_full pow2 ((@Zlength (@option Z)) (cpow2)) cpow2 )
  **  (Int64Array.mixed_full Brow ((@Zlength (@option Z)) (cBrow)) cBrow )
  **  (Int64Array.mixed_full P ((@Zlength (@option Z)) (cP)) cP )
|--
  “ (0 <= ((@Zlength (@option Z)) ((SomeList (lQ))))) ”
  &&  “ (((@Zlength (@option Z)) ((SomeList (lQ)))) = ((@Zlength (@option Z)) ((SomeList (lQ))))) ”
  &&  “ (i = (n + 1 )) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 5000) ”
  &&  “ (10 <= m) ”
  &&  “ (m <= 1000000000) ”
  &&  “ (((@Zlength Z) (lA)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (lQ)) = ((2 * n ) + 4 )) ”
  &&  “ (((@Zlength Z) (lpow2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (lBrow)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (lP)) = (n + 2 )) ”
  &&  “ (lA = (DPA (m) (n) (n))) ”
  &&  “ (ans = ((@Znth Z) (n) (lA) (0))) ”
  &&  “ (Spec n m ans ) ”
  &&  “ (cA = (SomeList (lA))) ”
  &&  “ (cQ = (SomeList (lQ))) ”
  &&  “ (cpow2 = (SomeListUndefTail (lpow2))) ”
  &&  “ (cBrow = (SomeList (lBrow))) ”
  &&  “ (cP = (SomeList (lP))) ”
  &&  “ (((@Zlength (@option Z)) (cA)) = (n + 2 )) ”
  &&  “ (((@Zlength (@option Z)) (cQ)) = ((2 * n ) + 4 )) ”
  &&  “ (((@Zlength (@option Z)) (cpow2)) = (n + 2 )) ”
  &&  “ (((@Zlength (@option Z)) (cBrow)) = (n + 2 )) ”
  &&  “ (((@Zlength (@option Z)) (cP)) = (n + 2 )) ”
  &&  (Int64Array.mixed_full Q ((@Zlength (@option Z)) ((SomeList (lQ)))) (SomeList (lQ)) )
  **  (Int64Array.mixed_full pow2 ((@Zlength (@option Z)) (cpow2)) cpow2 )
  **  (Int64Array.mixed_full Brow ((@Zlength (@option Z)) (cBrow)) cBrow )
  **  (Int64Array.mixed_full P ((@Zlength (@option Z)) (cP)) cP )
.

Definition solver_partial_solve_wit_41 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lQ: (@list Z)) (lpow2: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (cA: (@list (@option Z))) (cQ: (@list (@option Z))) (cpow2: (@list (@option Z))) (cBrow: (@list (@option Z))) (cP: (@list (@option Z))) (i: Z) (ans: Z) (pow2: Z) (Brow: Z) (P: Z)  (PreH1 : (i = (n + 1 ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH7 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH8 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH10 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH11 : (lA = (DPA (m) (n) (n)))) (PreH12 : (ans = ((@Znth Z) (n) (lA) (0)))) (PreH13 : (Spec n m ans )) (PreH14 : (cA = (SomeList (lA)))) (PreH15 : (cQ = (SomeList (lQ)))) (PreH16 : (cpow2 = (SomeListUndefTail (lpow2)))) (PreH17 : (cBrow = (SomeList (lBrow)))) (PreH18 : (cP = (SomeList (lP)))) (PreH19 : (((@Zlength (@option Z)) (cA)) = (n + 2 ))) (PreH20 : (((@Zlength (@option Z)) (cQ)) = ((2 * n ) + 4 ))) (PreH21 : (((@Zlength (@option Z)) (cpow2)) = (n + 2 ))) (PreH22 : (((@Zlength (@option Z)) (cBrow)) = (n + 2 ))) (PreH23 : (((@Zlength (@option Z)) (cP)) = (n + 2 ))),
  (Int64Array.mixed_full pow2 ((@Zlength (@option Z)) (cpow2)) cpow2 )
  **  (Int64Array.mixed_full Brow ((@Zlength (@option Z)) (cBrow)) cBrow )
  **  (Int64Array.mixed_full P ((@Zlength (@option Z)) (cP)) cP )
|--
  “ (0 <= ((@Zlength (@option Z)) ((SomeListUndefTail (lpow2))))) ”
  &&  “ (((@Zlength (@option Z)) ((SomeListUndefTail (lpow2)))) = ((@Zlength (@option Z)) ((SomeListUndefTail (lpow2))))) ”
  &&  “ (i = (n + 1 )) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 5000) ”
  &&  “ (10 <= m) ”
  &&  “ (m <= 1000000000) ”
  &&  “ (((@Zlength Z) (lA)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (lQ)) = ((2 * n ) + 4 )) ”
  &&  “ (((@Zlength Z) (lpow2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (lBrow)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (lP)) = (n + 2 )) ”
  &&  “ (lA = (DPA (m) (n) (n))) ”
  &&  “ (ans = ((@Znth Z) (n) (lA) (0))) ”
  &&  “ (Spec n m ans ) ”
  &&  “ (cA = (SomeList (lA))) ”
  &&  “ (cQ = (SomeList (lQ))) ”
  &&  “ (cpow2 = (SomeListUndefTail (lpow2))) ”
  &&  “ (cBrow = (SomeList (lBrow))) ”
  &&  “ (cP = (SomeList (lP))) ”
  &&  “ (((@Zlength (@option Z)) (cA)) = (n + 2 )) ”
  &&  “ (((@Zlength (@option Z)) (cQ)) = ((2 * n ) + 4 )) ”
  &&  “ (((@Zlength (@option Z)) (cpow2)) = (n + 2 )) ”
  &&  “ (((@Zlength (@option Z)) (cBrow)) = (n + 2 )) ”
  &&  “ (((@Zlength (@option Z)) (cP)) = (n + 2 )) ”
  &&  (Int64Array.mixed_full pow2 ((@Zlength (@option Z)) ((SomeListUndefTail (lpow2)))) (SomeListUndefTail (lpow2)) )
  **  (Int64Array.mixed_full Brow ((@Zlength (@option Z)) (cBrow)) cBrow )
  **  (Int64Array.mixed_full P ((@Zlength (@option Z)) (cP)) cP )
.

Definition solver_partial_solve_wit_42 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lQ: (@list Z)) (lpow2: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (cA: (@list (@option Z))) (cQ: (@list (@option Z))) (cpow2: (@list (@option Z))) (cBrow: (@list (@option Z))) (cP: (@list (@option Z))) (i: Z) (ans: Z) (Brow: Z) (P: Z)  (PreH1 : (i = (n + 1 ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH7 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH8 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH10 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH11 : (lA = (DPA (m) (n) (n)))) (PreH12 : (ans = ((@Znth Z) (n) (lA) (0)))) (PreH13 : (Spec n m ans )) (PreH14 : (cA = (SomeList (lA)))) (PreH15 : (cQ = (SomeList (lQ)))) (PreH16 : (cpow2 = (SomeListUndefTail (lpow2)))) (PreH17 : (cBrow = (SomeList (lBrow)))) (PreH18 : (cP = (SomeList (lP)))) (PreH19 : (((@Zlength (@option Z)) (cA)) = (n + 2 ))) (PreH20 : (((@Zlength (@option Z)) (cQ)) = ((2 * n ) + 4 ))) (PreH21 : (((@Zlength (@option Z)) (cpow2)) = (n + 2 ))) (PreH22 : (((@Zlength (@option Z)) (cBrow)) = (n + 2 ))) (PreH23 : (((@Zlength (@option Z)) (cP)) = (n + 2 ))),
  (Int64Array.mixed_full Brow ((@Zlength (@option Z)) (cBrow)) cBrow )
  **  (Int64Array.mixed_full P ((@Zlength (@option Z)) (cP)) cP )
|--
  “ (0 <= ((@Zlength (@option Z)) ((SomeList (lBrow))))) ”
  &&  “ (((@Zlength (@option Z)) ((SomeList (lBrow)))) = ((@Zlength (@option Z)) ((SomeList (lBrow))))) ”
  &&  “ (i = (n + 1 )) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 5000) ”
  &&  “ (10 <= m) ”
  &&  “ (m <= 1000000000) ”
  &&  “ (((@Zlength Z) (lA)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (lQ)) = ((2 * n ) + 4 )) ”
  &&  “ (((@Zlength Z) (lpow2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (lBrow)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (lP)) = (n + 2 )) ”
  &&  “ (lA = (DPA (m) (n) (n))) ”
  &&  “ (ans = ((@Znth Z) (n) (lA) (0))) ”
  &&  “ (Spec n m ans ) ”
  &&  “ (cA = (SomeList (lA))) ”
  &&  “ (cQ = (SomeList (lQ))) ”
  &&  “ (cpow2 = (SomeListUndefTail (lpow2))) ”
  &&  “ (cBrow = (SomeList (lBrow))) ”
  &&  “ (cP = (SomeList (lP))) ”
  &&  “ (((@Zlength (@option Z)) (cA)) = (n + 2 )) ”
  &&  “ (((@Zlength (@option Z)) (cQ)) = ((2 * n ) + 4 )) ”
  &&  “ (((@Zlength (@option Z)) (cpow2)) = (n + 2 )) ”
  &&  “ (((@Zlength (@option Z)) (cBrow)) = (n + 2 )) ”
  &&  “ (((@Zlength (@option Z)) (cP)) = (n + 2 )) ”
  &&  (Int64Array.mixed_full Brow ((@Zlength (@option Z)) ((SomeList (lBrow)))) (SomeList (lBrow)) )
  **  (Int64Array.mixed_full P ((@Zlength (@option Z)) (cP)) cP )
.

Definition solver_partial_solve_wit_43 :=
forall (n: Z) (m: Z) (lA: (@list Z)) (lQ: (@list Z)) (lpow2: (@list Z)) (lBrow: (@list Z)) (lP: (@list Z)) (cA: (@list (@option Z))) (cQ: (@list (@option Z))) (cpow2: (@list (@option Z))) (cBrow: (@list (@option Z))) (cP: (@list (@option Z))) (i: Z) (ans: Z) (P: Z)  (PreH1 : (i = (n + 1 ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (((@Zlength Z) (lA)) = (n + 2 ))) (PreH7 : (((@Zlength Z) (lQ)) = ((2 * n ) + 4 ))) (PreH8 : (((@Zlength Z) (lpow2)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (lBrow)) = (n + 2 ))) (PreH10 : (((@Zlength Z) (lP)) = (n + 2 ))) (PreH11 : (lA = (DPA (m) (n) (n)))) (PreH12 : (ans = ((@Znth Z) (n) (lA) (0)))) (PreH13 : (Spec n m ans )) (PreH14 : (cA = (SomeList (lA)))) (PreH15 : (cQ = (SomeList (lQ)))) (PreH16 : (cpow2 = (SomeListUndefTail (lpow2)))) (PreH17 : (cBrow = (SomeList (lBrow)))) (PreH18 : (cP = (SomeList (lP)))) (PreH19 : (((@Zlength (@option Z)) (cA)) = (n + 2 ))) (PreH20 : (((@Zlength (@option Z)) (cQ)) = ((2 * n ) + 4 ))) (PreH21 : (((@Zlength (@option Z)) (cpow2)) = (n + 2 ))) (PreH22 : (((@Zlength (@option Z)) (cBrow)) = (n + 2 ))) (PreH23 : (((@Zlength (@option Z)) (cP)) = (n + 2 ))),
  (Int64Array.mixed_full P ((@Zlength (@option Z)) (cP)) cP )
|--
  “ (0 <= ((@Zlength (@option Z)) ((SomeList (lP))))) ”
  &&  “ (((@Zlength (@option Z)) ((SomeList (lP)))) = ((@Zlength (@option Z)) ((SomeList (lP))))) ”
  &&  “ (i = (n + 1 )) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 5000) ”
  &&  “ (10 <= m) ”
  &&  “ (m <= 1000000000) ”
  &&  “ (((@Zlength Z) (lA)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (lQ)) = ((2 * n ) + 4 )) ”
  &&  “ (((@Zlength Z) (lpow2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (lBrow)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (lP)) = (n + 2 )) ”
  &&  “ (lA = (DPA (m) (n) (n))) ”
  &&  “ (ans = ((@Znth Z) (n) (lA) (0))) ”
  &&  “ (Spec n m ans ) ”
  &&  “ (cA = (SomeList (lA))) ”
  &&  “ (cQ = (SomeList (lQ))) ”
  &&  “ (cpow2 = (SomeListUndefTail (lpow2))) ”
  &&  “ (cBrow = (SomeList (lBrow))) ”
  &&  “ (cP = (SomeList (lP))) ”
  &&  “ (((@Zlength (@option Z)) (cA)) = (n + 2 )) ”
  &&  “ (((@Zlength (@option Z)) (cQ)) = ((2 * n ) + 4 )) ”
  &&  “ (((@Zlength (@option Z)) (cpow2)) = (n + 2 )) ”
  &&  “ (((@Zlength (@option Z)) (cBrow)) = (n + 2 )) ”
  &&  “ (((@Zlength (@option Z)) (cP)) = (n + 2 )) ”
  &&  (Int64Array.mixed_full P ((@Zlength (@option Z)) ((SomeList (lP)))) (SomeList (lP)) )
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
Axiom proof_of_solver_safety_wit_111 : solver_safety_wit_111.
Axiom proof_of_solver_safety_wit_112 : solver_safety_wit_112.
Axiom proof_of_solver_safety_wit_113 : solver_safety_wit_113.
Axiom proof_of_solver_safety_wit_114 : solver_safety_wit_114.
Axiom proof_of_solver_safety_wit_115 : solver_safety_wit_115.
Axiom proof_of_solver_safety_wit_116 : solver_safety_wit_116.
Axiom proof_of_solver_safety_wit_117 : solver_safety_wit_117.
Axiom proof_of_solver_safety_wit_118 : solver_safety_wit_118.
Axiom proof_of_solver_safety_wit_119 : solver_safety_wit_119.
Axiom proof_of_solver_safety_wit_120 : solver_safety_wit_120.
Axiom proof_of_solver_safety_wit_121 : solver_safety_wit_121.
Axiom proof_of_solver_safety_wit_122 : solver_safety_wit_122.
Axiom proof_of_solver_safety_wit_123 : solver_safety_wit_123.
Axiom proof_of_solver_safety_wit_124 : solver_safety_wit_124.
Axiom proof_of_solver_safety_wit_125 : solver_safety_wit_125.
Axiom proof_of_solver_safety_wit_126 : solver_safety_wit_126.
Axiom proof_of_solver_safety_wit_127 : solver_safety_wit_127.
Axiom proof_of_solver_safety_wit_128 : solver_safety_wit_128.
Axiom proof_of_solver_safety_wit_129 : solver_safety_wit_129.
Axiom proof_of_solver_entail_wit_1 : solver_entail_wit_1.
Axiom proof_of_solver_entail_wit_2 : solver_entail_wit_2.
Axiom proof_of_solver_entail_wit_3 : solver_entail_wit_3.
Axiom proof_of_solver_entail_wit_4 : solver_entail_wit_4.
Axiom proof_of_solver_entail_wit_5 : solver_entail_wit_5.
Axiom proof_of_solver_entail_wit_6 : solver_entail_wit_6.
Axiom proof_of_solver_entail_wit_7 : solver_entail_wit_7.
Axiom proof_of_solver_entail_wit_8 : solver_entail_wit_8.
Axiom proof_of_solver_entail_wit_9 : solver_entail_wit_9.
Axiom proof_of_solver_entail_wit_10_1 : solver_entail_wit_10_1.
Axiom proof_of_solver_entail_wit_10_2 : solver_entail_wit_10_2.
Axiom proof_of_solver_entail_wit_11_1 : solver_entail_wit_11_1.
Axiom proof_of_solver_entail_wit_11_2 : solver_entail_wit_11_2.
Axiom proof_of_solver_entail_wit_11_3 : solver_entail_wit_11_3.
Axiom proof_of_solver_entail_wit_11_4 : solver_entail_wit_11_4.
Axiom proof_of_solver_entail_wit_12 : solver_entail_wit_12.
Axiom proof_of_solver_entail_wit_13 : solver_entail_wit_13.
Axiom proof_of_solver_entail_wit_14_1 : solver_entail_wit_14_1.
Axiom proof_of_solver_entail_wit_14_2 : solver_entail_wit_14_2.
Axiom proof_of_solver_entail_wit_14_3 : solver_entail_wit_14_3.
Axiom proof_of_solver_entail_wit_15 : solver_entail_wit_15.
Axiom proof_of_solver_entail_wit_16 : solver_entail_wit_16.
Axiom proof_of_solver_entail_wit_17 : solver_entail_wit_17.
Axiom proof_of_solver_entail_wit_18 : solver_entail_wit_18.
Axiom proof_of_solver_entail_wit_19 : solver_entail_wit_19.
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

End VC_Correct.
