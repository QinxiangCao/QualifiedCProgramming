From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P053_1393C_pinkie_pie_eats_patty_cakes_lib.
Local Open Scope sac.

Module Specs.
Module solver.
Definition default : naive_C_Rules.Spec ([ * i32; i32], i32)%ctype :=
  fun F =>
ALL (values: (@list Z)),
HoareFun ([ * i32; i32], i32)%ctype
  (fun '((_ as a), (_ as n)) =>
  (“ (2 <= ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (values)) <= 100000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (values)))) -> ((1 <= (Znth i values 0)) /\ ((Znth i values 0) <= ((@Zlength Z) (values))))) ”
  &&  “ (Pre values ) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  (IntArray.full a n values )))
  (fun '((_ as a), (_ as n)) retval =>
  (“ (Spec values retval ) ”
  &&  (IntArray.full a n values )))
  F.
End solver.
Module free.
Definition free_int : naive_C_Rules.Spec ([ * void], void)%ctype :=
  fun F =>
HoareFun ([ * void], void)%ctype
  (fun ptr =>
  (EX (values: (@list Z))  (cap: Z) ,
  (IntArray.full ptr cap values )))
  (fun ptr (_ : unit) =>
  (TT && emp ))
  F.
End free.
Module calloc.
Definition calloc_int : naive_C_Rules.Spec ([u32; u32],  * void)%ctype :=
  fun F =>
ALL (cap: Z),
HoareFun ([u32; u32],  * void)%ctype
  (fun '((_ as nmemb), (_ as size)) =>
  (“ (0 <= cap) ”
  &&  “ (nmemb = cap) ”
  &&  “ (size = sizeof(INT)) ”
  &&  emp))
  (fun '((_ as nmemb), (_ as size)) retval =>
  (“ (retval <> 0) ”
  &&  (IntArray.full retval cap ((@repeat_Z Z) (0) (cap)) )))
  F.
End calloc.
End Specs.

Module FnPtrSpec.
Module solver.
Definition default : Assertion :=
  func_ptr_spec ( &( "solver" ) ) Specs.solver.default.
End solver.
Module free.
Definition free_int : Assertion :=
  func_ptr_spec ( &( "free" ) ) Specs.free.free_int.
End free.
Module calloc.
Definition calloc_int : Assertion :=
  func_ptr_spec ( &( "calloc" ) ) Specs.calloc.calloc_int.
End calloc.
End FnPtrSpec.

(*----- Function solver -----*)

Definition solver_safety_wit_1 :=
forall (values: (@list Z)) (a: Z) (n: Z)  (PreH1 : (2 <= ((@Zlength Z) (values)))) (PreH2 : (((@Zlength Z) (values)) <= 100000)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (values)))) -> ((1 <= (Znth i values 0)) /\ ((Znth i values 0) <= ((@Zlength Z) (values)))))) (PreH4 : (Pre values )) (PreH5 : (n = ((@Zlength Z) (values)))),
  ((( &( "cnt" ) )) # Ptr  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.full a n values )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_2 :=
forall (values: (@list Z)) (a: Z) (n: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (2 <= ((@Zlength Z) (values)))) (PreH3 : (((@Zlength Z) (values)) <= 100000)) (PreH4 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (values)))) -> ((1 <= (Znth i values 0)) /\ ((Znth i values 0) <= ((@Zlength Z) (values)))))) (PreH5 : (Pre values )) (PreH6 : (n = ((@Zlength Z) (values)))),
  ((( &( "mx" ) )) # Int  |->_)
  **  (IntArray.full retval (n + 1 ) ((@repeat_Z Z) (0) ((n + 1 ))) )
  **  ((( &( "cnt" ) )) # Ptr  |-> retval)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.full a n values )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_3 :=
forall (values: (@list Z)) (a: Z) (n: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (2 <= ((@Zlength Z) (values)))) (PreH3 : (((@Zlength Z) (values)) <= 100000)) (PreH4 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (values)))) -> ((1 <= (Znth i values 0)) /\ ((Znth i values 0) <= ((@Zlength Z) (values)))))) (PreH5 : (Pre values )) (PreH6 : (n = ((@Zlength Z) (values)))),
  ((( &( "c" ) )) # Int  |->_)
  **  ((( &( "mx" ) )) # Int  |-> 0)
  **  (IntArray.full retval (n + 1 ) ((@repeat_Z Z) (0) ((n + 1 ))) )
  **  ((( &( "cnt" ) )) # Ptr  |-> retval)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.full a n values )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_4 :=
forall (values: (@list Z)) (a: Z) (n: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (2 <= ((@Zlength Z) (values)))) (PreH3 : (((@Zlength Z) (values)) <= 100000)) (PreH4 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (values)))) -> ((1 <= (Znth i values 0)) /\ ((Znth i values 0) <= ((@Zlength Z) (values)))))) (PreH5 : (Pre values )) (PreH6 : (n = ((@Zlength Z) (values)))),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "c" ) )) # Int  |-> 0)
  **  ((( &( "mx" ) )) # Int  |-> 0)
  **  (IntArray.full retval (n + 1 ) ((@repeat_Z Z) (0) ((n + 1 ))) )
  **  ((( &( "cnt" ) )) # Ptr  |-> retval)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.full a n values )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_5 :=
forall (values: (@list Z)) (a: Z) (n: Z) (counts: (@list Z)) (cnt: Z) (mx: Z) (c: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (cnt <> 0)) (PreH3 : (mx = 0)) (PreH4 : (c = 0)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (2 <= ((@Zlength Z) (values)))) (PreH7 : (((@Zlength Z) (values)) <= 100000)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= ((@Zlength Z) (values)))))) (PreH9 : (Pre values )) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (CountPrefix values i counts )) (PreH13 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k counts 0)) /\ ((Znth k counts 0) <= i)))),
  (IntArray.full cnt (n + 1 ) counts )
  **  (IntArray.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cnt" ) )) # Ptr  |-> cnt)
  **  ((( &( "mx" ) )) # Int  |-> mx)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (((Znth (Znth i values 0) counts 0) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth (Znth i values 0) counts 0) + 1 )) ”
.

Definition solver_safety_wit_6 :=
forall (values: (@list Z)) (a: Z) (n: Z) (counts: (@list Z)) (cnt: Z) (mx: Z) (c: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (cnt <> 0)) (PreH3 : (mx = 0)) (PreH4 : (c = 0)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (2 <= ((@Zlength Z) (values)))) (PreH7 : (((@Zlength Z) (values)) <= 100000)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= ((@Zlength Z) (values)))))) (PreH9 : (Pre values )) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (CountPrefix values i counts )) (PreH13 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k counts 0)) /\ ((Znth k counts 0) <= i)))),
  (IntArray.full cnt (n + 1 ) counts )
  **  (IntArray.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cnt" ) )) # Ptr  |-> cnt)
  **  ((( &( "mx" ) )) # Int  |-> mx)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_7 :=
forall (values: (@list Z)) (a: Z) (n: Z) (counts: (@list Z)) (cnt: Z) (mx: Z) (c: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (cnt <> 0)) (PreH3 : (mx = 0)) (PreH4 : (c = 0)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (2 <= ((@Zlength Z) (values)))) (PreH7 : (((@Zlength Z) (values)) <= 100000)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= ((@Zlength Z) (values)))))) (PreH9 : (Pre values )) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (CountPrefix values i counts )) (PreH13 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k counts 0)) /\ ((Znth k counts 0) <= i)))),
  (IntArray.full cnt (n + 1 ) ((@replace_Znth Z) ((Znth i values 0)) (((Znth (Znth i values 0) counts 0) + 1 )) (counts)) )
  **  (IntArray.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cnt" ) )) # Ptr  |-> cnt)
  **  ((( &( "mx" ) )) # Int  |-> mx)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_8 :=
forall (values: (@list Z)) (a: Z) (n: Z) (counts: (@list Z)) (cnt: Z) (mx: Z) (c: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (cnt <> 0)) (PreH3 : (mx = 0)) (PreH4 : (c = 0)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (2 <= ((@Zlength Z) (values)))) (PreH7 : (((@Zlength Z) (values)) <= 100000)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= ((@Zlength Z) (values)))))) (PreH9 : (Pre values )) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (CountPrefix values i counts )) (PreH13 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k counts 0)) /\ ((Znth k counts 0) <= i)))),
  (IntArray.full cnt (n + 1 ) ((@replace_Znth Z) ((Znth i values 0)) (((Znth (Znth i values 0) counts 0) + 1 )) (counts)) )
  **  (IntArray.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cnt" ) )) # Ptr  |-> cnt)
  **  ((( &( "mx" ) )) # Int  |-> mx)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_9 :=
forall (values: (@list Z)) (a: Z) (n: Z) (counts: (@list Z)) (cnt: Z) (mx: Z) (c: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (cnt <> 0)) (PreH3 : (mx = 0)) (PreH4 : (c = 0)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (2 <= ((@Zlength Z) (values)))) (PreH7 : (((@Zlength Z) (values)) <= 100000)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= ((@Zlength Z) (values)))))) (PreH9 : (Pre values )) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (CountPrefix values i counts )) (PreH13 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k counts 0)) /\ ((Znth k counts 0) <= i)))),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cnt" ) )) # Ptr  |-> cnt)
  **  ((( &( "mx" ) )) # Int  |-> mx)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  (IntArray.full a n values )
  **  (IntArray.full cnt (n + 1 ) counts )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_10 :=
forall (values: (@list Z)) (a: Z) (n: Z) (counts: (@list Z)) (cnt: Z) (i: Z) (mx: Z) (c: Z)  (PreH1 : ((Znth i counts 0) > mx)) (PreH2 : (i <= n)) (PreH3 : (cnt <> 0)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : (2 <= ((@Zlength Z) (values)))) (PreH6 : (((@Zlength Z) (values)) <= 100000)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= ((@Zlength Z) (values)))))) (PreH8 : (Pre values )) (PreH9 : (1 <= i)) (PreH10 : (i <= (n + 1 ))) (PreH11 : (0 <= mx)) (PreH12 : (mx <= n)) (PreH13 : (0 <= c)) (PreH14 : (c <= (i - 1 ))) (PreH15 : (CountPrefix values n counts )) (PreH16 : (MaximumFrequencyPrefix counts i mx c )) (PreH17 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k counts 0)) /\ ((Znth k counts 0) <= n)))),
  (IntArray.full cnt (n + 1 ) counts )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cnt" ) )) # Ptr  |-> cnt)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "mx" ) )) # Int  |-> (Znth i counts 0))
  **  ((( &( "c" ) )) # Int  |-> c)
  **  (IntArray.full a n values )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_11 :=
forall (values: (@list Z)) (a: Z) (n: Z) (counts: (@list Z)) (cnt: Z) (i: Z) (mx: Z) (c: Z)  (PreH1 : ((Znth i counts 0) = mx)) (PreH2 : ((Znth i counts 0) <= mx)) (PreH3 : (i <= n)) (PreH4 : (cnt <> 0)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (2 <= ((@Zlength Z) (values)))) (PreH7 : (((@Zlength Z) (values)) <= 100000)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= ((@Zlength Z) (values)))))) (PreH9 : (Pre values )) (PreH10 : (1 <= i)) (PreH11 : (i <= (n + 1 ))) (PreH12 : (0 <= mx)) (PreH13 : (mx <= n)) (PreH14 : (0 <= c)) (PreH15 : (c <= (i - 1 ))) (PreH16 : (CountPrefix values n counts )) (PreH17 : (MaximumFrequencyPrefix counts i mx c )) (PreH18 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k counts 0)) /\ ((Znth k counts 0) <= n)))),
  (IntArray.full cnt (n + 1 ) counts )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cnt" ) )) # Ptr  |-> cnt)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "mx" ) )) # Int  |-> mx)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  (IntArray.full a n values )
|--
  “ ((c + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (c + 1 )) ”
.

Definition solver_safety_wit_12 :=
forall (values: (@list Z)) (a: Z) (n: Z) (counts: (@list Z)) (cnt: Z) (i: Z) (mx: Z) (c: Z)  (PreH1 : ((Znth i counts 0) = mx)) (PreH2 : ((Znth i counts 0) <= mx)) (PreH3 : (i <= n)) (PreH4 : (cnt <> 0)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (2 <= ((@Zlength Z) (values)))) (PreH7 : (((@Zlength Z) (values)) <= 100000)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= ((@Zlength Z) (values)))))) (PreH9 : (Pre values )) (PreH10 : (1 <= i)) (PreH11 : (i <= (n + 1 ))) (PreH12 : (0 <= mx)) (PreH13 : (mx <= n)) (PreH14 : (0 <= c)) (PreH15 : (c <= (i - 1 ))) (PreH16 : (CountPrefix values n counts )) (PreH17 : (MaximumFrequencyPrefix counts i mx c )) (PreH18 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k counts 0)) /\ ((Znth k counts 0) <= n)))),
  (IntArray.full cnt (n + 1 ) counts )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cnt" ) )) # Ptr  |-> cnt)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "mx" ) )) # Int  |-> mx)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  (IntArray.full a n values )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_13 :=
forall (values: (@list Z)) (a: Z) (n: Z) (counts: (@list Z)) (cnt: Z) (i: Z) (mx: Z) (c: Z)  (PreH1 : ((Znth i counts 0) > mx)) (PreH2 : (i <= n)) (PreH3 : (cnt <> 0)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : (2 <= ((@Zlength Z) (values)))) (PreH6 : (((@Zlength Z) (values)) <= 100000)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= ((@Zlength Z) (values)))))) (PreH8 : (Pre values )) (PreH9 : (1 <= i)) (PreH10 : (i <= (n + 1 ))) (PreH11 : (0 <= mx)) (PreH12 : (mx <= n)) (PreH13 : (0 <= c)) (PreH14 : (c <= (i - 1 ))) (PreH15 : (CountPrefix values n counts )) (PreH16 : (MaximumFrequencyPrefix counts i mx c )) (PreH17 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k counts 0)) /\ ((Znth k counts 0) <= n)))),
  (IntArray.full cnt (n + 1 ) counts )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cnt" ) )) # Ptr  |-> cnt)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "mx" ) )) # Int  |-> (Znth i counts 0))
  **  ((( &( "c" ) )) # Int  |-> 1)
  **  (IntArray.full a n values )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_14 :=
forall (values: (@list Z)) (a: Z) (n: Z) (counts: (@list Z)) (cnt: Z) (i: Z) (mx: Z) (c: Z)  (PreH1 : ((Znth i counts 0) > mx)) (PreH2 : (i <= n)) (PreH3 : (cnt <> 0)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : (2 <= ((@Zlength Z) (values)))) (PreH6 : (((@Zlength Z) (values)) <= 100000)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= ((@Zlength Z) (values)))))) (PreH8 : (Pre values )) (PreH9 : (1 <= i)) (PreH10 : (i <= (n + 1 ))) (PreH11 : (0 <= mx)) (PreH12 : (mx <= n)) (PreH13 : (0 <= c)) (PreH14 : (c <= (i - 1 ))) (PreH15 : (CountPrefix values n counts )) (PreH16 : (MaximumFrequencyPrefix counts i mx c )) (PreH17 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k counts 0)) /\ ((Znth k counts 0) <= n)))),
  (IntArray.full cnt (n + 1 ) counts )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cnt" ) )) # Ptr  |-> cnt)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "mx" ) )) # Int  |-> (Znth i counts 0))
  **  ((( &( "c" ) )) # Int  |-> 1)
  **  (IntArray.full a n values )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_15 :=
forall (values: (@list Z)) (a: Z) (n: Z) (counts: (@list Z)) (cnt: Z) (i: Z) (mx: Z) (c: Z)  (PreH1 : ((Znth i counts 0) = mx)) (PreH2 : ((Znth i counts 0) <= mx)) (PreH3 : (i <= n)) (PreH4 : (cnt <> 0)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (2 <= ((@Zlength Z) (values)))) (PreH7 : (((@Zlength Z) (values)) <= 100000)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= ((@Zlength Z) (values)))))) (PreH9 : (Pre values )) (PreH10 : (1 <= i)) (PreH11 : (i <= (n + 1 ))) (PreH12 : (0 <= mx)) (PreH13 : (mx <= n)) (PreH14 : (0 <= c)) (PreH15 : (c <= (i - 1 ))) (PreH16 : (CountPrefix values n counts )) (PreH17 : (MaximumFrequencyPrefix counts i mx c )) (PreH18 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k counts 0)) /\ ((Znth k counts 0) <= n)))),
  (IntArray.full cnt (n + 1 ) counts )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cnt" ) )) # Ptr  |-> cnt)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "mx" ) )) # Int  |-> mx)
  **  ((( &( "c" ) )) # Int  |-> (c + 1 ))
  **  (IntArray.full a n values )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_16 :=
forall (values: (@list Z)) (a: Z) (n: Z) (counts: (@list Z)) (cnt: Z) (i: Z) (mx: Z) (c: Z)  (PreH1 : ((Znth i counts 0) = mx)) (PreH2 : ((Znth i counts 0) <= mx)) (PreH3 : (i <= n)) (PreH4 : (cnt <> 0)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (2 <= ((@Zlength Z) (values)))) (PreH7 : (((@Zlength Z) (values)) <= 100000)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= ((@Zlength Z) (values)))))) (PreH9 : (Pre values )) (PreH10 : (1 <= i)) (PreH11 : (i <= (n + 1 ))) (PreH12 : (0 <= mx)) (PreH13 : (mx <= n)) (PreH14 : (0 <= c)) (PreH15 : (c <= (i - 1 ))) (PreH16 : (CountPrefix values n counts )) (PreH17 : (MaximumFrequencyPrefix counts i mx c )) (PreH18 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k counts 0)) /\ ((Znth k counts 0) <= n)))),
  (IntArray.full cnt (n + 1 ) counts )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cnt" ) )) # Ptr  |-> cnt)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "mx" ) )) # Int  |-> mx)
  **  ((( &( "c" ) )) # Int  |-> (c + 1 ))
  **  (IntArray.full a n values )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_17 :=
forall (values: (@list Z)) (a: Z) (n: Z) (counts: (@list Z)) (cnt: Z) (i: Z) (mx: Z) (c: Z)  (PreH1 : ((Znth i counts 0) <> mx)) (PreH2 : ((Znth i counts 0) <= mx)) (PreH3 : (i <= n)) (PreH4 : (cnt <> 0)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (2 <= ((@Zlength Z) (values)))) (PreH7 : (((@Zlength Z) (values)) <= 100000)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= ((@Zlength Z) (values)))))) (PreH9 : (Pre values )) (PreH10 : (1 <= i)) (PreH11 : (i <= (n + 1 ))) (PreH12 : (0 <= mx)) (PreH13 : (mx <= n)) (PreH14 : (0 <= c)) (PreH15 : (c <= (i - 1 ))) (PreH16 : (CountPrefix values n counts )) (PreH17 : (MaximumFrequencyPrefix counts i mx c )) (PreH18 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k counts 0)) /\ ((Znth k counts 0) <= n)))),
  (IntArray.full cnt (n + 1 ) counts )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cnt" ) )) # Ptr  |-> cnt)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "mx" ) )) # Int  |-> mx)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  (IntArray.full a n values )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_18 :=
forall (values: (@list Z)) (a: Z) (n: Z) (counts: (@list Z)) (cnt: Z) (i: Z) (mx: Z) (c: Z)  (PreH1 : ((Znth i counts 0) <> mx)) (PreH2 : ((Znth i counts 0) <= mx)) (PreH3 : (i <= n)) (PreH4 : (cnt <> 0)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (2 <= ((@Zlength Z) (values)))) (PreH7 : (((@Zlength Z) (values)) <= 100000)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= ((@Zlength Z) (values)))))) (PreH9 : (Pre values )) (PreH10 : (1 <= i)) (PreH11 : (i <= (n + 1 ))) (PreH12 : (0 <= mx)) (PreH13 : (mx <= n)) (PreH14 : (0 <= c)) (PreH15 : (c <= (i - 1 ))) (PreH16 : (CountPrefix values n counts )) (PreH17 : (MaximumFrequencyPrefix counts i mx c )) (PreH18 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k counts 0)) /\ ((Znth k counts 0) <= n)))),
  (IntArray.full cnt (n + 1 ) counts )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cnt" ) )) # Ptr  |-> cnt)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "mx" ) )) # Int  |-> mx)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  (IntArray.full a n values )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_19 :=
(
forall (values: (@list Z)) (a: Z) (n: Z) (counts: (@list Z)) (cnt: Z) (i: Z) (mx: Z) (c: Z)  (PreH1 : (i > n)) (PreH2 : (cnt <> 0)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (2 <= ((@Zlength Z) (values)))) (PreH5 : (((@Zlength Z) (values)) <= 100000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= ((@Zlength Z) (values)))))) (PreH7 : (Pre values )) (PreH8 : (1 <= i)) (PreH9 : (i <= (n + 1 ))) (PreH10 : (0 <= mx)) (PreH11 : (mx <= n)) (PreH12 : (0 <= c)) (PreH13 : (c <= (i - 1 ))) (PreH14 : (CountPrefix values n counts )) (PreH15 : (MaximumFrequencyPrefix counts i mx c )) (PreH16 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k counts 0)) /\ ((Znth k counts 0) <= n)))),
  ((( &( "ans" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cnt" ) )) # Ptr  |-> cnt)
  **  ((( &( "mx" ) )) # Int  |-> mx)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  (IntArray.full a n values )
  **  (IntArray.full cnt (n + 1 ) counts )
|--
  “ ((((n - c ) ÷ (mx - 1 ) ) - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((n - c ) ÷ (mx - 1 ) ) - 1 )) ”
) \/
(
forall (values: (@list Z)) (a: Z) (n: Z) (counts: (@list Z)) (cnt: Z) (i: Z) (mx: Z) (c: Z)  (PreH1 : (i > n)) (PreH2 : (cnt <> 0)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (2 <= ((@Zlength Z) (values)))) (PreH5 : (((@Zlength Z) (values)) <= 100000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= ((@Zlength Z) (values)))))) (PreH7 : (Pre values )) (PreH8 : (1 <= i)) (PreH9 : (i <= (n + 1 ))) (PreH10 : (0 <= mx)) (PreH11 : (mx <= n)) (PreH12 : (0 <= c)) (PreH13 : (c <= (i - 1 ))) (PreH14 : (CountPrefix values n counts )) (PreH15 : (MaximumFrequencyPrefix counts i mx c )) (PreH16 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k counts 0)) /\ ((Znth k counts 0) <= n)))),
  ((( &( "ans" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cnt" ) )) # Ptr  |-> cnt)
  **  ((( &( "mx" ) )) # Int  |-> mx)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  (IntArray.full a n values )
  **  (IntArray.full cnt (n + 1 ) counts )
|--
  “ ((((n - c ) ÷ (mx - 1 ) ) - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((n - c ) ÷ (mx - 1 ) ) - 1 )) ”
).

Definition solver_safety_wit_19_split_goal_1 :=
forall (values: (@list Z)) (a: Z) (n: Z) (counts: (@list Z)) (cnt: Z) (i: Z) (mx: Z) (c: Z)  (PreH1 : (i > n)) (PreH2 : (cnt <> 0)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (2 <= ((@Zlength Z) (values)))) (PreH5 : (((@Zlength Z) (values)) <= 100000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= ((@Zlength Z) (values)))))) (PreH7 : (Pre values )) (PreH8 : (1 <= i)) (PreH9 : (i <= (n + 1 ))) (PreH10 : (0 <= mx)) (PreH11 : (mx <= n)) (PreH12 : (0 <= c)) (PreH13 : (c <= (i - 1 ))) (PreH14 : (CountPrefix values n counts )) (PreH15 : (MaximumFrequencyPrefix counts i mx c )) (PreH16 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k counts 0)) /\ ((Znth k counts 0) <= n)))),
  ((( &( "ans" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cnt" ) )) # Ptr  |-> cnt)
  **  ((( &( "mx" ) )) # Int  |-> mx)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  (IntArray.full a n values )
  **  (IntArray.full cnt (n + 1 ) counts )
|--
  “ ((((n - c ) ÷ (mx - 1 ) ) - 1 ) <= INT_MAX) ”
.

Definition solver_safety_wit_19_split_goal_2 :=
forall (values: (@list Z)) (a: Z) (n: Z) (counts: (@list Z)) (cnt: Z) (i: Z) (mx: Z) (c: Z)  (PreH1 : (i > n)) (PreH2 : (cnt <> 0)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (2 <= ((@Zlength Z) (values)))) (PreH5 : (((@Zlength Z) (values)) <= 100000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= ((@Zlength Z) (values)))))) (PreH7 : (Pre values )) (PreH8 : (1 <= i)) (PreH9 : (i <= (n + 1 ))) (PreH10 : (0 <= mx)) (PreH11 : (mx <= n)) (PreH12 : (0 <= c)) (PreH13 : (c <= (i - 1 ))) (PreH14 : (CountPrefix values n counts )) (PreH15 : (MaximumFrequencyPrefix counts i mx c )) (PreH16 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k counts 0)) /\ ((Znth k counts 0) <= n)))),
  ((( &( "ans" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cnt" ) )) # Ptr  |-> cnt)
  **  ((( &( "mx" ) )) # Int  |-> mx)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  (IntArray.full a n values )
  **  (IntArray.full cnt (n + 1 ) counts )
|--
  “ ((INT_MIN) <= (((n - c ) ÷ (mx - 1 ) ) - 1 )) ”
.

Definition solver_safety_wit_20 :=
(
forall (values: (@list Z)) (a: Z) (n: Z) (counts: (@list Z)) (cnt: Z) (i: Z) (mx: Z) (c: Z)  (PreH1 : (i > n)) (PreH2 : (cnt <> 0)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (2 <= ((@Zlength Z) (values)))) (PreH5 : (((@Zlength Z) (values)) <= 100000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= ((@Zlength Z) (values)))))) (PreH7 : (Pre values )) (PreH8 : (1 <= i)) (PreH9 : (i <= (n + 1 ))) (PreH10 : (0 <= mx)) (PreH11 : (mx <= n)) (PreH12 : (0 <= c)) (PreH13 : (c <= (i - 1 ))) (PreH14 : (CountPrefix values n counts )) (PreH15 : (MaximumFrequencyPrefix counts i mx c )) (PreH16 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k counts 0)) /\ ((Znth k counts 0) <= n)))),
  ((( &( "ans" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cnt" ) )) # Ptr  |-> cnt)
  **  ((( &( "mx" ) )) # Int  |-> mx)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  (IntArray.full a n values )
  **  (IntArray.full cnt (n + 1 ) counts )
|--
  “ (((n - c ) <> (INT_MIN)) \/ ((mx - 1 ) <> (-1))) ”
  &&  “ ((mx - 1 ) <> 0) ”
) \/
(
forall (values: (@list Z)) (a: Z) (n: Z) (counts: (@list Z)) (cnt: Z) (i: Z) (mx: Z) (c: Z)  (PreH1 : (i > n)) (PreH2 : (cnt <> 0)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (2 <= ((@Zlength Z) (values)))) (PreH5 : (((@Zlength Z) (values)) <= 100000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= ((@Zlength Z) (values)))))) (PreH7 : (Pre values )) (PreH8 : (1 <= i)) (PreH9 : (i <= (n + 1 ))) (PreH10 : (0 <= mx)) (PreH11 : (mx <= n)) (PreH12 : (0 <= c)) (PreH13 : (c <= (i - 1 ))) (PreH14 : (CountPrefix values n counts )) (PreH15 : (MaximumFrequencyPrefix counts i mx c )) (PreH16 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k counts 0)) /\ ((Znth k counts 0) <= n)))),
  ((( &( "ans" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cnt" ) )) # Ptr  |-> cnt)
  **  ((( &( "mx" ) )) # Int  |-> mx)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  (IntArray.full a n values )
  **  (IntArray.full cnt (n + 1 ) counts )
|--
  “ (((n - c ) <> (INT_MIN)) \/ ((mx - 1 ) <> (-1))) ”
  &&  “ ((mx - 1 ) <> 0) ”
).

Definition solver_safety_wit_20_split_goal_1 :=
forall (values: (@list Z)) (a: Z) (n: Z) (counts: (@list Z)) (cnt: Z) (i: Z) (mx: Z) (c: Z)  (PreH1 : (i > n)) (PreH2 : (cnt <> 0)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (2 <= ((@Zlength Z) (values)))) (PreH5 : (((@Zlength Z) (values)) <= 100000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= ((@Zlength Z) (values)))))) (PreH7 : (Pre values )) (PreH8 : (1 <= i)) (PreH9 : (i <= (n + 1 ))) (PreH10 : (0 <= mx)) (PreH11 : (mx <= n)) (PreH12 : (0 <= c)) (PreH13 : (c <= (i - 1 ))) (PreH14 : (CountPrefix values n counts )) (PreH15 : (MaximumFrequencyPrefix counts i mx c )) (PreH16 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k counts 0)) /\ ((Znth k counts 0) <= n)))),
  ((( &( "ans" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cnt" ) )) # Ptr  |-> cnt)
  **  ((( &( "mx" ) )) # Int  |-> mx)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  (IntArray.full a n values )
  **  (IntArray.full cnt (n + 1 ) counts )
|--
  “ (((n - c ) <> (INT_MIN)) \/ ((mx - 1 ) <> (-1))) ”
.

Definition solver_safety_wit_20_split_goal_2 :=
forall (values: (@list Z)) (a: Z) (n: Z) (counts: (@list Z)) (cnt: Z) (i: Z) (mx: Z) (c: Z)  (PreH1 : (i > n)) (PreH2 : (cnt <> 0)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (2 <= ((@Zlength Z) (values)))) (PreH5 : (((@Zlength Z) (values)) <= 100000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= ((@Zlength Z) (values)))))) (PreH7 : (Pre values )) (PreH8 : (1 <= i)) (PreH9 : (i <= (n + 1 ))) (PreH10 : (0 <= mx)) (PreH11 : (mx <= n)) (PreH12 : (0 <= c)) (PreH13 : (c <= (i - 1 ))) (PreH14 : (CountPrefix values n counts )) (PreH15 : (MaximumFrequencyPrefix counts i mx c )) (PreH16 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k counts 0)) /\ ((Znth k counts 0) <= n)))),
  ((( &( "ans" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cnt" ) )) # Ptr  |-> cnt)
  **  ((( &( "mx" ) )) # Int  |-> mx)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  (IntArray.full a n values )
  **  (IntArray.full cnt (n + 1 ) counts )
|--
  “ ((mx - 1 ) <> 0) ”
.

Definition solver_safety_wit_21 :=
forall (values: (@list Z)) (a: Z) (n: Z) (counts: (@list Z)) (cnt: Z) (i: Z) (mx: Z) (c: Z)  (PreH1 : (i > n)) (PreH2 : (cnt <> 0)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (2 <= ((@Zlength Z) (values)))) (PreH5 : (((@Zlength Z) (values)) <= 100000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= ((@Zlength Z) (values)))))) (PreH7 : (Pre values )) (PreH8 : (1 <= i)) (PreH9 : (i <= (n + 1 ))) (PreH10 : (0 <= mx)) (PreH11 : (mx <= n)) (PreH12 : (0 <= c)) (PreH13 : (c <= (i - 1 ))) (PreH14 : (CountPrefix values n counts )) (PreH15 : (MaximumFrequencyPrefix counts i mx c )) (PreH16 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k counts 0)) /\ ((Znth k counts 0) <= n)))),
  ((( &( "ans" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cnt" ) )) # Ptr  |-> cnt)
  **  ((( &( "mx" ) )) # Int  |-> mx)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  (IntArray.full a n values )
  **  (IntArray.full cnt (n + 1 ) counts )
|--
  “ ((mx - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (mx - 1 )) ”
.

Definition solver_safety_wit_22 :=
forall (values: (@list Z)) (a: Z) (n: Z) (counts: (@list Z)) (cnt: Z) (i: Z) (mx: Z) (c: Z)  (PreH1 : (i > n)) (PreH2 : (cnt <> 0)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (2 <= ((@Zlength Z) (values)))) (PreH5 : (((@Zlength Z) (values)) <= 100000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= ((@Zlength Z) (values)))))) (PreH7 : (Pre values )) (PreH8 : (1 <= i)) (PreH9 : (i <= (n + 1 ))) (PreH10 : (0 <= mx)) (PreH11 : (mx <= n)) (PreH12 : (0 <= c)) (PreH13 : (c <= (i - 1 ))) (PreH14 : (CountPrefix values n counts )) (PreH15 : (MaximumFrequencyPrefix counts i mx c )) (PreH16 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k counts 0)) /\ ((Znth k counts 0) <= n)))),
  ((( &( "ans" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cnt" ) )) # Ptr  |-> cnt)
  **  ((( &( "mx" ) )) # Int  |-> mx)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  (IntArray.full a n values )
  **  (IntArray.full cnt (n + 1 ) counts )
|--
  “ ((n - c ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n - c )) ”
.

Definition solver_safety_wit_23 :=
forall (values: (@list Z)) (a: Z) (n: Z) (counts: (@list Z)) (cnt: Z) (i: Z) (mx: Z) (c: Z)  (PreH1 : (i > n)) (PreH2 : (cnt <> 0)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (2 <= ((@Zlength Z) (values)))) (PreH5 : (((@Zlength Z) (values)) <= 100000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= ((@Zlength Z) (values)))))) (PreH7 : (Pre values )) (PreH8 : (1 <= i)) (PreH9 : (i <= (n + 1 ))) (PreH10 : (0 <= mx)) (PreH11 : (mx <= n)) (PreH12 : (0 <= c)) (PreH13 : (c <= (i - 1 ))) (PreH14 : (CountPrefix values n counts )) (PreH15 : (MaximumFrequencyPrefix counts i mx c )) (PreH16 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k counts 0)) /\ ((Znth k counts 0) <= n)))),
  ((( &( "ans" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cnt" ) )) # Ptr  |-> cnt)
  **  ((( &( "mx" ) )) # Int  |-> mx)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  (IntArray.full a n values )
  **  (IntArray.full cnt (n + 1 ) counts )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_24 :=
forall (values: (@list Z)) (a: Z) (n: Z) (counts: (@list Z)) (cnt: Z) (i: Z) (mx: Z) (c: Z)  (PreH1 : (i > n)) (PreH2 : (cnt <> 0)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (2 <= ((@Zlength Z) (values)))) (PreH5 : (((@Zlength Z) (values)) <= 100000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= ((@Zlength Z) (values)))))) (PreH7 : (Pre values )) (PreH8 : (1 <= i)) (PreH9 : (i <= (n + 1 ))) (PreH10 : (0 <= mx)) (PreH11 : (mx <= n)) (PreH12 : (0 <= c)) (PreH13 : (c <= (i - 1 ))) (PreH14 : (CountPrefix values n counts )) (PreH15 : (MaximumFrequencyPrefix counts i mx c )) (PreH16 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k counts 0)) /\ ((Znth k counts 0) <= n)))),
  ((( &( "ans" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cnt" ) )) # Ptr  |-> cnt)
  **  ((( &( "mx" ) )) # Int  |-> mx)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  (IntArray.full a n values )
  **  (IntArray.full cnt (n + 1 ) counts )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_entail_wit_1 :=
(
forall (values: (@list Z)) (a: Z) (n: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (2 <= ((@Zlength Z) (values)))) (PreH3 : (((@Zlength Z) (values)) <= 100000)) (PreH4 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (values)))) -> ((1 <= (Znth i values 0)) /\ ((Znth i values 0) <= ((@Zlength Z) (values)))))) (PreH5 : (Pre values )) (PreH6 : (n = ((@Zlength Z) (values)))),
  (IntArray.full retval (n + 1 ) ((@repeat_Z Z) (0) ((n + 1 ))) )
  **  (IntArray.full a n values )
|--
  EX (counts: (@list Z)) ,
  “ (retval <> 0) ”
  &&  “ (0 = 0) ”
  &&  “ (0 = 0) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (2 <= ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (values)) <= 100000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= ((@Zlength Z) (values))))) ”
  &&  “ (Pre values ) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (CountPrefix values 0 counts ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k counts 0)) /\ ((Znth k counts 0) <= 0))) ”
  &&  (IntArray.full a n values )
  **  (IntArray.full retval (n + 1 ) counts )
) \/
(
forall (values: (@list Z)) (n: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (2 <= ((@Zlength Z) (values)))) (PreH3 : (((@Zlength Z) (values)) <= 100000)) (PreH4 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (values)))) -> ((1 <= (Znth i values 0)) /\ ((Znth i values 0) <= ((@Zlength Z) (values)))))) (PreH5 : (Pre values )) (PreH6 : (n = ((@Zlength Z) (values)))),
  TT && emp 
|--
  “ forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k ((@repeat_Z Z) (0) ((n + 1 ))) 0)) /\ ((Znth k ((@repeat_Z Z) (0) ((n + 1 ))) 0) <= 0))) ”
  &&  “ (CountPrefix values 0 ((@repeat_Z Z) (0) ((n + 1 ))) ) ”
  &&  emp
).

Definition solver_entail_wit_1_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (2 <= ((@Zlength Z) (values)))) (PreH3 : (((@Zlength Z) (values)) <= 100000)) (PreH4 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (values)))) -> ((1 <= (Znth i values 0)) /\ ((Znth i values 0) <= ((@Zlength Z) (values)))))) (PreH5 : (Pre values )) (PreH6 : (n = ((@Zlength Z) (values)))),
  forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k ((@repeat_Z Z) (0) ((n + 1 ))) 0)) /\ ((Znth k ((@repeat_Z Z) (0) ((n + 1 ))) 0) <= 0)))
.

Definition solver_entail_wit_1_split_goal_2 :=
forall (values: (@list Z)) (n: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (2 <= ((@Zlength Z) (values)))) (PreH3 : (((@Zlength Z) (values)) <= 100000)) (PreH4 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (values)))) -> ((1 <= (Znth i values 0)) /\ ((Znth i values 0) <= ((@Zlength Z) (values)))))) (PreH5 : (Pre values )) (PreH6 : (n = ((@Zlength Z) (values)))),
  (CountPrefix values 0 ((@repeat_Z Z) (0) ((n + 1 ))) )
.

Definition solver_entail_wit_2 :=
(
forall (values: (@list Z)) (a: Z) (n: Z) (counts: (@list Z)) (cnt: Z) (mx: Z) (c: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (cnt <> 0)) (PreH3 : (mx = 0)) (PreH4 : (c = 0)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (2 <= ((@Zlength Z) (values)))) (PreH7 : (((@Zlength Z) (values)) <= 100000)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= ((@Zlength Z) (values)))))) (PreH9 : (Pre values )) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (CountPrefix values i counts )) (PreH13 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k counts 0)) /\ ((Znth k counts 0) <= i)))),
  (IntArray.full cnt (n + 1 ) ((@replace_Znth Z) ((Znth i values 0)) (((Znth (Znth i values 0) counts 0) + 1 )) (counts)) )
  **  (IntArray.full a n values )
|--
  EX (counts_2: (@list Z)) ,
  “ (cnt <> 0) ”
  &&  “ (mx = 0) ”
  &&  “ (c = 0) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (2 <= ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (values)) <= 100000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= ((@Zlength Z) (values))))) ”
  &&  “ (Pre values ) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (CountPrefix values (i + 1 ) counts_2 ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k counts_2 0)) /\ ((Znth k counts_2 0) <= (i + 1 )))) ”
  &&  (IntArray.full a n values )
  **  (IntArray.full cnt (n + 1 ) counts_2 )
) \/
(
forall (values: (@list Z)) (n: Z) (counts: (@list Z)) (cnt: Z) (mx: Z) (c: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (cnt <> 0)) (PreH3 : (mx = 0)) (PreH4 : (c = 0)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (2 <= ((@Zlength Z) (values)))) (PreH7 : (((@Zlength Z) (values)) <= 100000)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= ((@Zlength Z) (values)))))) (PreH9 : (Pre values )) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (CountPrefix values i counts )) (PreH13 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k counts 0)) /\ ((Znth k counts 0) <= i)))),
  TT && emp 
|--
  “ forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k ((@replace_Znth Z) ((Znth i values 0)) (((Znth (Znth i values 0) counts 0) + 1 )) (counts)) 0)) /\ ((Znth k ((@replace_Znth Z) ((Znth i values 0)) (((Znth (Znth i values 0) counts 0) + 1 )) (counts)) 0) <= (i + 1 )))) ”
  &&  “ (CountPrefix values (i + 1 ) ((@replace_Znth Z) ((Znth i values 0)) (((Znth (Znth i values 0) counts 0) + 1 )) (counts)) ) ”
  &&  emp
).

Definition solver_entail_wit_2_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (counts: (@list Z)) (cnt: Z) (mx: Z) (c: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (cnt <> 0)) (PreH3 : (mx = 0)) (PreH4 : (c = 0)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (2 <= ((@Zlength Z) (values)))) (PreH7 : (((@Zlength Z) (values)) <= 100000)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= ((@Zlength Z) (values)))))) (PreH9 : (Pre values )) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (CountPrefix values i counts )) (PreH13 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k counts 0)) /\ ((Znth k counts 0) <= i)))),
  forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k ((@replace_Znth Z) ((Znth i values 0)) (((Znth (Znth i values 0) counts 0) + 1 )) (counts)) 0)) /\ ((Znth k ((@replace_Znth Z) ((Znth i values 0)) (((Znth (Znth i values 0) counts 0) + 1 )) (counts)) 0) <= (i + 1 ))))
.

Definition solver_entail_wit_2_split_goal_2 :=
forall (values: (@list Z)) (n: Z) (counts: (@list Z)) (cnt: Z) (mx: Z) (c: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (cnt <> 0)) (PreH3 : (mx = 0)) (PreH4 : (c = 0)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (2 <= ((@Zlength Z) (values)))) (PreH7 : (((@Zlength Z) (values)) <= 100000)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= ((@Zlength Z) (values)))))) (PreH9 : (Pre values )) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (CountPrefix values i counts )) (PreH13 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k counts 0)) /\ ((Znth k counts 0) <= i)))),
  (CountPrefix values (i + 1 ) ((@replace_Znth Z) ((Znth i values 0)) (((Znth (Znth i values 0) counts 0) + 1 )) (counts)) )
.

Definition solver_entail_wit_3 :=
(
forall (values: (@list Z)) (a: Z) (n: Z) (counts: (@list Z)) (cnt: Z) (mx: Z) (c: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (cnt <> 0)) (PreH3 : (mx = 0)) (PreH4 : (c = 0)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (2 <= ((@Zlength Z) (values)))) (PreH7 : (((@Zlength Z) (values)) <= 100000)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= ((@Zlength Z) (values)))))) (PreH9 : (Pre values )) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (CountPrefix values i counts )) (PreH13 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k counts 0)) /\ ((Znth k counts 0) <= i)))),
  (IntArray.full a n values )
  **  (IntArray.full cnt (n + 1 ) counts )
|--
  EX (counts_2: (@list Z)) ,
  “ (cnt <> 0) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (2 <= ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (values)) <= 100000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= ((@Zlength Z) (values))))) ”
  &&  “ (Pre values ) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= (n + 1 )) ”
  &&  “ (0 <= mx) ”
  &&  “ (mx <= n) ”
  &&  “ (0 <= c) ”
  &&  “ (c <= (1 - 1 )) ”
  &&  “ (CountPrefix values n counts_2 ) ”
  &&  “ (MaximumFrequencyPrefix counts_2 1 mx c ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k counts_2 0)) /\ ((Znth k counts_2 0) <= n))) ”
  &&  (IntArray.full a n values )
  **  (IntArray.full cnt (n + 1 ) counts_2 )
) \/
(
forall (values: (@list Z)) (n: Z) (counts: (@list Z)) (cnt: Z) (mx: Z) (c: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (cnt <> 0)) (PreH3 : (mx = 0)) (PreH4 : (c = 0)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (2 <= ((@Zlength Z) (values)))) (PreH7 : (((@Zlength Z) (values)) <= 100000)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= ((@Zlength Z) (values)))))) (PreH9 : (Pre values )) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (CountPrefix values i counts )) (PreH13 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k counts 0)) /\ ((Znth k counts 0) <= i)))),
  TT && emp 
|--
  “ forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k counts 0)) /\ ((Znth k counts 0) <= n))) ”
  &&  “ (MaximumFrequencyPrefix counts 1 0 0 ) ”
  &&  “ (CountPrefix values n counts ) ”
  &&  emp
).

Definition solver_entail_wit_3_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (counts: (@list Z)) (cnt: Z) (mx: Z) (c: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (cnt <> 0)) (PreH3 : (mx = 0)) (PreH4 : (c = 0)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (2 <= ((@Zlength Z) (values)))) (PreH7 : (((@Zlength Z) (values)) <= 100000)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= ((@Zlength Z) (values)))))) (PreH9 : (Pre values )) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (CountPrefix values i counts )) (PreH13 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k counts 0)) /\ ((Znth k counts 0) <= i)))),
  forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k counts 0)) /\ ((Znth k counts 0) <= n)))
.

Definition solver_entail_wit_3_split_goal_2 :=
forall (values: (@list Z)) (n: Z) (counts: (@list Z)) (cnt: Z) (mx: Z) (c: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (cnt <> 0)) (PreH3 : (mx = 0)) (PreH4 : (c = 0)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (2 <= ((@Zlength Z) (values)))) (PreH7 : (((@Zlength Z) (values)) <= 100000)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= ((@Zlength Z) (values)))))) (PreH9 : (Pre values )) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (CountPrefix values i counts )) (PreH13 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k counts 0)) /\ ((Znth k counts 0) <= i)))),
  (MaximumFrequencyPrefix counts 1 0 0 )
.

Definition solver_entail_wit_3_split_goal_3 :=
forall (values: (@list Z)) (n: Z) (counts: (@list Z)) (cnt: Z) (mx: Z) (c: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (cnt <> 0)) (PreH3 : (mx = 0)) (PreH4 : (c = 0)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (2 <= ((@Zlength Z) (values)))) (PreH7 : (((@Zlength Z) (values)) <= 100000)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= ((@Zlength Z) (values)))))) (PreH9 : (Pre values )) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (CountPrefix values i counts )) (PreH13 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k counts 0)) /\ ((Znth k counts 0) <= i)))),
  (CountPrefix values n counts )
.

Definition solver_entail_wit_4_1 :=
(
forall (values: (@list Z)) (a: Z) (n: Z) (counts: (@list Z)) (cnt: Z) (i: Z) (mx: Z) (c: Z)  (PreH1 : ((Znth i counts 0) > mx)) (PreH2 : (i <= n)) (PreH3 : (cnt <> 0)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : (2 <= ((@Zlength Z) (values)))) (PreH6 : (((@Zlength Z) (values)) <= 100000)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= ((@Zlength Z) (values)))))) (PreH8 : (Pre values )) (PreH9 : (1 <= i)) (PreH10 : (i <= (n + 1 ))) (PreH11 : (0 <= mx)) (PreH12 : (mx <= n)) (PreH13 : (0 <= c)) (PreH14 : (c <= (i - 1 ))) (PreH15 : (CountPrefix values n counts )) (PreH16 : (MaximumFrequencyPrefix counts i mx c )) (PreH17 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k counts 0)) /\ ((Znth k counts 0) <= n)))),
  (IntArray.full cnt (n + 1 ) counts )
  **  (IntArray.full a n values )
|--
  EX (counts_2: (@list Z)) ,
  “ (cnt <> 0) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (2 <= ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (values)) <= 100000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= ((@Zlength Z) (values))))) ”
  &&  “ (Pre values ) ”
  &&  “ (1 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= (n + 1 )) ”
  &&  “ (0 <= (Znth i counts 0)) ”
  &&  “ ((Znth i counts 0) <= n) ”
  &&  “ (0 <= 1) ”
  &&  “ (1 <= ((i + 1 ) - 1 )) ”
  &&  “ (CountPrefix values n counts_2 ) ”
  &&  “ (MaximumFrequencyPrefix counts_2 (i + 1 ) (Znth i counts 0) 1 ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k counts_2 0)) /\ ((Znth k counts_2 0) <= n))) ”
  &&  (IntArray.full a n values )
  **  (IntArray.full cnt (n + 1 ) counts_2 )
) \/
(
forall (values: (@list Z)) (n: Z) (counts: (@list Z)) (cnt: Z) (i: Z) (mx: Z) (c: Z)  (PreH1 : ((Znth i counts 0) > mx)) (PreH2 : (i <= n)) (PreH3 : (cnt <> 0)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : (2 <= ((@Zlength Z) (values)))) (PreH6 : (((@Zlength Z) (values)) <= 100000)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= ((@Zlength Z) (values)))))) (PreH8 : (Pre values )) (PreH9 : (1 <= i)) (PreH10 : (i <= (n + 1 ))) (PreH11 : (0 <= mx)) (PreH12 : (mx <= n)) (PreH13 : (0 <= c)) (PreH14 : (c <= (i - 1 ))) (PreH15 : (CountPrefix values n counts )) (PreH16 : (MaximumFrequencyPrefix counts i mx c )) (PreH17 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k counts 0)) /\ ((Znth k counts 0) <= n)))),
  TT && emp 
|--
  “ (MaximumFrequencyPrefix counts (i + 1 ) (Znth i counts 0) 1 ) ”
  &&  emp
).

Definition solver_entail_wit_4_1_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (counts: (@list Z)) (cnt: Z) (i: Z) (mx: Z) (c: Z)  (PreH1 : ((Znth i counts 0) > mx)) (PreH2 : (i <= n)) (PreH3 : (cnt <> 0)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : (2 <= ((@Zlength Z) (values)))) (PreH6 : (((@Zlength Z) (values)) <= 100000)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= ((@Zlength Z) (values)))))) (PreH8 : (Pre values )) (PreH9 : (1 <= i)) (PreH10 : (i <= (n + 1 ))) (PreH11 : (0 <= mx)) (PreH12 : (mx <= n)) (PreH13 : (0 <= c)) (PreH14 : (c <= (i - 1 ))) (PreH15 : (CountPrefix values n counts )) (PreH16 : (MaximumFrequencyPrefix counts i mx c )) (PreH17 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k counts 0)) /\ ((Znth k counts 0) <= n)))),
  (MaximumFrequencyPrefix counts (i + 1 ) (Znth i counts 0) 1 )
.

Definition solver_entail_wit_4_2 :=
(
forall (values: (@list Z)) (a: Z) (n: Z) (counts: (@list Z)) (cnt: Z) (i: Z) (mx: Z) (c: Z)  (PreH1 : ((Znth i counts 0) = mx)) (PreH2 : ((Znth i counts 0) <= mx)) (PreH3 : (i <= n)) (PreH4 : (cnt <> 0)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (2 <= ((@Zlength Z) (values)))) (PreH7 : (((@Zlength Z) (values)) <= 100000)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= ((@Zlength Z) (values)))))) (PreH9 : (Pre values )) (PreH10 : (1 <= i)) (PreH11 : (i <= (n + 1 ))) (PreH12 : (0 <= mx)) (PreH13 : (mx <= n)) (PreH14 : (0 <= c)) (PreH15 : (c <= (i - 1 ))) (PreH16 : (CountPrefix values n counts )) (PreH17 : (MaximumFrequencyPrefix counts i mx c )) (PreH18 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k counts 0)) /\ ((Znth k counts 0) <= n)))),
  (IntArray.full cnt (n + 1 ) counts )
  **  (IntArray.full a n values )
|--
  EX (counts_2: (@list Z)) ,
  “ (cnt <> 0) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (2 <= ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (values)) <= 100000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= ((@Zlength Z) (values))))) ”
  &&  “ (Pre values ) ”
  &&  “ (1 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= (n + 1 )) ”
  &&  “ (0 <= mx) ”
  &&  “ (mx <= n) ”
  &&  “ (0 <= (c + 1 )) ”
  &&  “ ((c + 1 ) <= ((i + 1 ) - 1 )) ”
  &&  “ (CountPrefix values n counts_2 ) ”
  &&  “ (MaximumFrequencyPrefix counts_2 (i + 1 ) mx (c + 1 ) ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k counts_2 0)) /\ ((Znth k counts_2 0) <= n))) ”
  &&  (IntArray.full a n values )
  **  (IntArray.full cnt (n + 1 ) counts_2 )
) \/
(
forall (values: (@list Z)) (n: Z) (counts: (@list Z)) (cnt: Z) (i: Z) (mx: Z) (c: Z)  (PreH1 : ((Znth i counts 0) = mx)) (PreH2 : ((Znth i counts 0) <= mx)) (PreH3 : (i <= n)) (PreH4 : (cnt <> 0)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (2 <= ((@Zlength Z) (values)))) (PreH7 : (((@Zlength Z) (values)) <= 100000)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= ((@Zlength Z) (values)))))) (PreH9 : (Pre values )) (PreH10 : (1 <= i)) (PreH11 : (i <= (n + 1 ))) (PreH12 : (0 <= mx)) (PreH13 : (mx <= n)) (PreH14 : (0 <= c)) (PreH15 : (c <= (i - 1 ))) (PreH16 : (CountPrefix values n counts )) (PreH17 : (MaximumFrequencyPrefix counts i mx c )) (PreH18 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k counts 0)) /\ ((Znth k counts 0) <= n)))),
  TT && emp 
|--
  “ (MaximumFrequencyPrefix counts (i + 1 ) mx (c + 1 ) ) ”
  &&  emp
).

Definition solver_entail_wit_4_2_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (counts: (@list Z)) (cnt: Z) (i: Z) (mx: Z) (c: Z)  (PreH1 : ((Znth i counts 0) = mx)) (PreH2 : ((Znth i counts 0) <= mx)) (PreH3 : (i <= n)) (PreH4 : (cnt <> 0)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (2 <= ((@Zlength Z) (values)))) (PreH7 : (((@Zlength Z) (values)) <= 100000)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= ((@Zlength Z) (values)))))) (PreH9 : (Pre values )) (PreH10 : (1 <= i)) (PreH11 : (i <= (n + 1 ))) (PreH12 : (0 <= mx)) (PreH13 : (mx <= n)) (PreH14 : (0 <= c)) (PreH15 : (c <= (i - 1 ))) (PreH16 : (CountPrefix values n counts )) (PreH17 : (MaximumFrequencyPrefix counts i mx c )) (PreH18 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k counts 0)) /\ ((Znth k counts 0) <= n)))),
  (MaximumFrequencyPrefix counts (i + 1 ) mx (c + 1 ) )
.

Definition solver_entail_wit_4_3 :=
(
forall (values: (@list Z)) (a: Z) (n: Z) (counts: (@list Z)) (cnt: Z) (i: Z) (mx: Z) (c: Z)  (PreH1 : ((Znth i counts 0) <> mx)) (PreH2 : ((Znth i counts 0) <= mx)) (PreH3 : (i <= n)) (PreH4 : (cnt <> 0)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (2 <= ((@Zlength Z) (values)))) (PreH7 : (((@Zlength Z) (values)) <= 100000)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= ((@Zlength Z) (values)))))) (PreH9 : (Pre values )) (PreH10 : (1 <= i)) (PreH11 : (i <= (n + 1 ))) (PreH12 : (0 <= mx)) (PreH13 : (mx <= n)) (PreH14 : (0 <= c)) (PreH15 : (c <= (i - 1 ))) (PreH16 : (CountPrefix values n counts )) (PreH17 : (MaximumFrequencyPrefix counts i mx c )) (PreH18 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k counts 0)) /\ ((Znth k counts 0) <= n)))),
  (IntArray.full cnt (n + 1 ) counts )
  **  (IntArray.full a n values )
|--
  EX (counts_2: (@list Z)) ,
  “ (cnt <> 0) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (2 <= ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (values)) <= 100000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= ((@Zlength Z) (values))))) ”
  &&  “ (Pre values ) ”
  &&  “ (1 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= (n + 1 )) ”
  &&  “ (0 <= mx) ”
  &&  “ (mx <= n) ”
  &&  “ (0 <= c) ”
  &&  “ (c <= ((i + 1 ) - 1 )) ”
  &&  “ (CountPrefix values n counts_2 ) ”
  &&  “ (MaximumFrequencyPrefix counts_2 (i + 1 ) mx c ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k counts_2 0)) /\ ((Znth k counts_2 0) <= n))) ”
  &&  (IntArray.full a n values )
  **  (IntArray.full cnt (n + 1 ) counts_2 )
) \/
(
forall (values: (@list Z)) (n: Z) (counts: (@list Z)) (cnt: Z) (i: Z) (mx: Z) (c: Z)  (PreH1 : ((Znth i counts 0) <> mx)) (PreH2 : ((Znth i counts 0) <= mx)) (PreH3 : (i <= n)) (PreH4 : (cnt <> 0)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (2 <= ((@Zlength Z) (values)))) (PreH7 : (((@Zlength Z) (values)) <= 100000)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= ((@Zlength Z) (values)))))) (PreH9 : (Pre values )) (PreH10 : (1 <= i)) (PreH11 : (i <= (n + 1 ))) (PreH12 : (0 <= mx)) (PreH13 : (mx <= n)) (PreH14 : (0 <= c)) (PreH15 : (c <= (i - 1 ))) (PreH16 : (CountPrefix values n counts )) (PreH17 : (MaximumFrequencyPrefix counts i mx c )) (PreH18 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k counts 0)) /\ ((Znth k counts 0) <= n)))),
  TT && emp 
|--
  “ (MaximumFrequencyPrefix counts (i + 1 ) mx c ) ”
  &&  emp
).

Definition solver_entail_wit_4_3_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (counts: (@list Z)) (cnt: Z) (i: Z) (mx: Z) (c: Z)  (PreH1 : ((Znth i counts 0) <> mx)) (PreH2 : ((Znth i counts 0) <= mx)) (PreH3 : (i <= n)) (PreH4 : (cnt <> 0)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (2 <= ((@Zlength Z) (values)))) (PreH7 : (((@Zlength Z) (values)) <= 100000)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= ((@Zlength Z) (values)))))) (PreH9 : (Pre values )) (PreH10 : (1 <= i)) (PreH11 : (i <= (n + 1 ))) (PreH12 : (0 <= mx)) (PreH13 : (mx <= n)) (PreH14 : (0 <= c)) (PreH15 : (c <= (i - 1 ))) (PreH16 : (CountPrefix values n counts )) (PreH17 : (MaximumFrequencyPrefix counts i mx c )) (PreH18 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k counts 0)) /\ ((Znth k counts 0) <= n)))),
  (MaximumFrequencyPrefix counts (i + 1 ) mx c )
.

Definition solver_entail_wit_5 :=
(
forall (values: (@list Z)) (a: Z) (n: Z) (counts: (@list Z)) (cnt: Z) (i: Z) (mx: Z) (c: Z)  (PreH1 : (i > n)) (PreH2 : (cnt <> 0)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (2 <= ((@Zlength Z) (values)))) (PreH5 : (((@Zlength Z) (values)) <= 100000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= ((@Zlength Z) (values)))))) (PreH7 : (Pre values )) (PreH8 : (1 <= i)) (PreH9 : (i <= (n + 1 ))) (PreH10 : (0 <= mx)) (PreH11 : (mx <= n)) (PreH12 : (0 <= c)) (PreH13 : (c <= (i - 1 ))) (PreH14 : (CountPrefix values n counts )) (PreH15 : (MaximumFrequencyPrefix counts i mx c )) (PreH16 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k counts 0)) /\ ((Znth k counts 0) <= n)))),
  (IntArray.full a n values )
  **  (IntArray.full cnt (n + 1 ) counts )
|--
  EX (counts_2: (@list Z)) ,
  “ (cnt <> 0) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (2 <= ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (values)) <= 100000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= ((@Zlength Z) (values))))) ”
  &&  “ (Pre values ) ”
  &&  “ (2 <= mx) ”
  &&  “ (mx <= n) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= n) ”
  &&  “ ((((n - c ) ÷ (mx - 1 ) ) - 1 ) = (((n - c ) ÷ (mx - 1 ) ) - 1 )) ”
  &&  “ (CountPrefix values n counts_2 ) ”
  &&  “ (MaximumFrequencyPrefix counts_2 (n + 1 ) mx c ) ”
  &&  “ (Spec values (((n - c ) ÷ (mx - 1 ) ) - 1 ) ) ”
  &&  (IntArray.full a n values )
  **  (IntArray.full cnt (n + 1 ) counts_2 )
) \/
(
forall (values: (@list Z)) (n: Z) (counts: (@list Z)) (cnt: Z) (i: Z) (mx: Z) (c: Z)  (PreH1 : (i > n)) (PreH2 : (cnt <> 0)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (2 <= ((@Zlength Z) (values)))) (PreH5 : (((@Zlength Z) (values)) <= 100000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= ((@Zlength Z) (values)))))) (PreH7 : (Pre values )) (PreH8 : (1 <= i)) (PreH9 : (i <= (n + 1 ))) (PreH10 : (0 <= mx)) (PreH11 : (mx <= n)) (PreH12 : (0 <= c)) (PreH13 : (c <= (i - 1 ))) (PreH14 : (CountPrefix values n counts )) (PreH15 : (MaximumFrequencyPrefix counts i mx c )) (PreH16 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k counts 0)) /\ ((Znth k counts 0) <= n)))),
  TT && emp 
|--
  “ (Spec values (((n - c ) ÷ (mx - 1 ) ) - 1 ) ) ”
  &&  “ (MaximumFrequencyPrefix counts (n + 1 ) mx c ) ”
  &&  “ (1 <= c) ”
  &&  “ (2 <= mx) ”
  &&  emp
).

Definition solver_entail_wit_5_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (counts: (@list Z)) (cnt: Z) (i: Z) (mx: Z) (c: Z)  (PreH1 : (i > n)) (PreH2 : (cnt <> 0)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (2 <= ((@Zlength Z) (values)))) (PreH5 : (((@Zlength Z) (values)) <= 100000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= ((@Zlength Z) (values)))))) (PreH7 : (Pre values )) (PreH8 : (1 <= i)) (PreH9 : (i <= (n + 1 ))) (PreH10 : (0 <= mx)) (PreH11 : (mx <= n)) (PreH12 : (0 <= c)) (PreH13 : (c <= (i - 1 ))) (PreH14 : (CountPrefix values n counts )) (PreH15 : (MaximumFrequencyPrefix counts i mx c )) (PreH16 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k counts 0)) /\ ((Znth k counts 0) <= n)))),
  (Spec values (((n - c ) ÷ (mx - 1 ) ) - 1 ) )
.

Definition solver_entail_wit_5_split_goal_2 :=
forall (values: (@list Z)) (n: Z) (counts: (@list Z)) (cnt: Z) (i: Z) (mx: Z) (c: Z)  (PreH1 : (i > n)) (PreH2 : (cnt <> 0)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (2 <= ((@Zlength Z) (values)))) (PreH5 : (((@Zlength Z) (values)) <= 100000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= ((@Zlength Z) (values)))))) (PreH7 : (Pre values )) (PreH8 : (1 <= i)) (PreH9 : (i <= (n + 1 ))) (PreH10 : (0 <= mx)) (PreH11 : (mx <= n)) (PreH12 : (0 <= c)) (PreH13 : (c <= (i - 1 ))) (PreH14 : (CountPrefix values n counts )) (PreH15 : (MaximumFrequencyPrefix counts i mx c )) (PreH16 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k counts 0)) /\ ((Znth k counts 0) <= n)))),
  (MaximumFrequencyPrefix counts (n + 1 ) mx c )
.

Definition solver_entail_wit_5_split_goal_3 :=
forall (values: (@list Z)) (n: Z) (counts: (@list Z)) (cnt: Z) (i: Z) (mx: Z) (c: Z)  (PreH1 : (i > n)) (PreH2 : (cnt <> 0)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (2 <= ((@Zlength Z) (values)))) (PreH5 : (((@Zlength Z) (values)) <= 100000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= ((@Zlength Z) (values)))))) (PreH7 : (Pre values )) (PreH8 : (1 <= i)) (PreH9 : (i <= (n + 1 ))) (PreH10 : (0 <= mx)) (PreH11 : (mx <= n)) (PreH12 : (0 <= c)) (PreH13 : (c <= (i - 1 ))) (PreH14 : (CountPrefix values n counts )) (PreH15 : (MaximumFrequencyPrefix counts i mx c )) (PreH16 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k counts 0)) /\ ((Znth k counts 0) <= n)))),
  (1 <= c)
.

Definition solver_entail_wit_5_split_goal_4 :=
forall (values: (@list Z)) (n: Z) (counts: (@list Z)) (cnt: Z) (i: Z) (mx: Z) (c: Z)  (PreH1 : (i > n)) (PreH2 : (cnt <> 0)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (2 <= ((@Zlength Z) (values)))) (PreH5 : (((@Zlength Z) (values)) <= 100000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= ((@Zlength Z) (values)))))) (PreH7 : (Pre values )) (PreH8 : (1 <= i)) (PreH9 : (i <= (n + 1 ))) (PreH10 : (0 <= mx)) (PreH11 : (mx <= n)) (PreH12 : (0 <= c)) (PreH13 : (c <= (i - 1 ))) (PreH14 : (CountPrefix values n counts )) (PreH15 : (MaximumFrequencyPrefix counts i mx c )) (PreH16 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k counts 0)) /\ ((Znth k counts 0) <= n)))),
  (2 <= mx)
.

Definition solver_return_wit_1 :=
forall (values: (@list Z)) (a: Z) (n: Z) (counts: (@list Z)) (cnt: Z) (mx: Z) (c: Z) (ans: Z)  (PreH1 : (cnt <> 0)) (PreH2 : (n = ((@Zlength Z) (values)))) (PreH3 : (2 <= ((@Zlength Z) (values)))) (PreH4 : (((@Zlength Z) (values)) <= 100000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= ((@Zlength Z) (values)))))) (PreH6 : (Pre values )) (PreH7 : (2 <= mx)) (PreH8 : (mx <= n)) (PreH9 : (1 <= c)) (PreH10 : (c <= n)) (PreH11 : (ans = (((n - c ) ÷ (mx - 1 ) ) - 1 ))) (PreH12 : (CountPrefix values n counts )) (PreH13 : (MaximumFrequencyPrefix counts (n + 1 ) mx c )) (PreH14 : (Spec values ans )),
  (IntArray.full a n values )
|--
  “ (Spec values ans ) ”
  &&  (IntArray.full a n values )
.

Definition solver_partial_solve_wit_1 :=
forall (values: (@list Z)) (a: Z) (n: Z)  (PreH1 : (2 <= ((@Zlength Z) (values)))) (PreH2 : (((@Zlength Z) (values)) <= 100000)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (values)))) -> ((1 <= (Znth i values 0)) /\ ((Znth i values 0) <= ((@Zlength Z) (values)))))) (PreH4 : (Pre values )) (PreH5 : (n = ((@Zlength Z) (values)))),
  (IntArray.full a n values )
|--
  “ (0 <= (n + 1 )) ”
  &&  “ ((n + 1 ) = (n + 1 )) ”
  &&  “ (sizeof(INT) = sizeof(INT)) ”
  &&  “ (2 <= ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (values)) <= 100000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (values)))) -> ((1 <= (Znth i values 0)) /\ ((Znth i values 0) <= ((@Zlength Z) (values))))) ”
  &&  “ (Pre values ) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  (IntArray.full a n values )
.

Definition solver_partial_solve_wit_2 :=
forall (values: (@list Z)) (a: Z) (n: Z) (counts: (@list Z)) (cnt: Z) (mx: Z) (c: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (cnt <> 0)) (PreH3 : (mx = 0)) (PreH4 : (c = 0)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (2 <= ((@Zlength Z) (values)))) (PreH7 : (((@Zlength Z) (values)) <= 100000)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= ((@Zlength Z) (values)))))) (PreH9 : (Pre values )) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (CountPrefix values i counts )) (PreH13 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k counts 0)) /\ ((Znth k counts 0) <= i)))),
  (IntArray.full a n values )
  **  (IntArray.full cnt (n + 1 ) counts )
|--
  “ (i < n) ”
  &&  “ (cnt <> 0) ”
  &&  “ (mx = 0) ”
  &&  “ (c = 0) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (2 <= ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (values)) <= 100000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= ((@Zlength Z) (values))))) ”
  &&  “ (Pre values ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (CountPrefix values i counts ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k counts 0)) /\ ((Znth k counts 0) <= i))) ”
  &&  (((a + (i * sizeof(INT)))) # Int  |-> (Znth i values 0))
  **  (IntArray.missing_i a i 0 n values )
  **  (IntArray.full cnt (n + 1 ) counts )
.

Definition solver_partial_solve_wit_3 :=
forall (values: (@list Z)) (a: Z) (n: Z) (counts: (@list Z)) (cnt: Z) (mx: Z) (c: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (cnt <> 0)) (PreH3 : (mx = 0)) (PreH4 : (c = 0)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (2 <= ((@Zlength Z) (values)))) (PreH7 : (((@Zlength Z) (values)) <= 100000)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= ((@Zlength Z) (values)))))) (PreH9 : (Pre values )) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (CountPrefix values i counts )) (PreH13 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k counts 0)) /\ ((Znth k counts 0) <= i)))),
  (IntArray.full a n values )
  **  (IntArray.full cnt (n + 1 ) counts )
|--
  “ (i < n) ”
  &&  “ (cnt <> 0) ”
  &&  “ (mx = 0) ”
  &&  “ (c = 0) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (2 <= ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (values)) <= 100000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= ((@Zlength Z) (values))))) ”
  &&  “ (Pre values ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (CountPrefix values i counts ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k counts 0)) /\ ((Znth k counts 0) <= i))) ”
  &&  (((cnt + ((Znth i values 0) * sizeof(INT)))) # Int  |-> (Znth (Znth i values 0) counts 0))
  **  (IntArray.missing_i cnt (Znth i values 0) 0 (n + 1 ) counts )
  **  (IntArray.full a n values )
.

Definition solver_partial_solve_wit_4 :=
forall (values: (@list Z)) (a: Z) (n: Z) (counts: (@list Z)) (cnt: Z) (mx: Z) (c: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (cnt <> 0)) (PreH3 : (mx = 0)) (PreH4 : (c = 0)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (2 <= ((@Zlength Z) (values)))) (PreH7 : (((@Zlength Z) (values)) <= 100000)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= ((@Zlength Z) (values)))))) (PreH9 : (Pre values )) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (CountPrefix values i counts )) (PreH13 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k counts 0)) /\ ((Znth k counts 0) <= i)))),
  (IntArray.full cnt (n + 1 ) counts )
  **  (IntArray.full a n values )
|--
  “ (i < n) ”
  &&  “ (cnt <> 0) ”
  &&  “ (mx = 0) ”
  &&  “ (c = 0) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (2 <= ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (values)) <= 100000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= ((@Zlength Z) (values))))) ”
  &&  “ (Pre values ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (CountPrefix values i counts ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k counts 0)) /\ ((Znth k counts 0) <= i))) ”
  &&  (((cnt + ((Znth i values 0) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i cnt (Znth i values 0) 0 (n + 1 ) counts )
  **  (IntArray.full a n values )
.

Definition solver_partial_solve_wit_5 :=
forall (values: (@list Z)) (a: Z) (n: Z) (counts: (@list Z)) (cnt: Z) (i: Z) (mx: Z) (c: Z)  (PreH1 : (i <= n)) (PreH2 : (cnt <> 0)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (2 <= ((@Zlength Z) (values)))) (PreH5 : (((@Zlength Z) (values)) <= 100000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= ((@Zlength Z) (values)))))) (PreH7 : (Pre values )) (PreH8 : (1 <= i)) (PreH9 : (i <= (n + 1 ))) (PreH10 : (0 <= mx)) (PreH11 : (mx <= n)) (PreH12 : (0 <= c)) (PreH13 : (c <= (i - 1 ))) (PreH14 : (CountPrefix values n counts )) (PreH15 : (MaximumFrequencyPrefix counts i mx c )) (PreH16 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k counts 0)) /\ ((Znth k counts 0) <= n)))),
  (IntArray.full a n values )
  **  (IntArray.full cnt (n + 1 ) counts )
|--
  “ (i <= n) ”
  &&  “ (cnt <> 0) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (2 <= ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (values)) <= 100000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= ((@Zlength Z) (values))))) ”
  &&  “ (Pre values ) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= (n + 1 )) ”
  &&  “ (0 <= mx) ”
  &&  “ (mx <= n) ”
  &&  “ (0 <= c) ”
  &&  “ (c <= (i - 1 )) ”
  &&  “ (CountPrefix values n counts ) ”
  &&  “ (MaximumFrequencyPrefix counts i mx c ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k counts 0)) /\ ((Znth k counts 0) <= n))) ”
  &&  (((cnt + (i * sizeof(INT)))) # Int  |-> (Znth i counts 0))
  **  (IntArray.missing_i cnt i 0 (n + 1 ) counts )
  **  (IntArray.full a n values )
.

Definition solver_partial_solve_wit_6 :=
forall (values: (@list Z)) (a: Z) (n: Z) (counts: (@list Z)) (cnt: Z) (i: Z) (mx: Z) (c: Z)  (PreH1 : ((Znth i counts 0) > mx)) (PreH2 : (i <= n)) (PreH3 : (cnt <> 0)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : (2 <= ((@Zlength Z) (values)))) (PreH6 : (((@Zlength Z) (values)) <= 100000)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= ((@Zlength Z) (values)))))) (PreH8 : (Pre values )) (PreH9 : (1 <= i)) (PreH10 : (i <= (n + 1 ))) (PreH11 : (0 <= mx)) (PreH12 : (mx <= n)) (PreH13 : (0 <= c)) (PreH14 : (c <= (i - 1 ))) (PreH15 : (CountPrefix values n counts )) (PreH16 : (MaximumFrequencyPrefix counts i mx c )) (PreH17 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k counts 0)) /\ ((Znth k counts 0) <= n)))),
  (IntArray.full cnt (n + 1 ) counts )
  **  (IntArray.full a n values )
|--
  “ ((Znth i counts 0) > mx) ”
  &&  “ (i <= n) ”
  &&  “ (cnt <> 0) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (2 <= ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (values)) <= 100000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= ((@Zlength Z) (values))))) ”
  &&  “ (Pre values ) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= (n + 1 )) ”
  &&  “ (0 <= mx) ”
  &&  “ (mx <= n) ”
  &&  “ (0 <= c) ”
  &&  “ (c <= (i - 1 )) ”
  &&  “ (CountPrefix values n counts ) ”
  &&  “ (MaximumFrequencyPrefix counts i mx c ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k counts 0)) /\ ((Znth k counts 0) <= n))) ”
  &&  (((cnt + (i * sizeof(INT)))) # Int  |-> (Znth i counts 0))
  **  (IntArray.missing_i cnt i 0 (n + 1 ) counts )
  **  (IntArray.full a n values )
.

Definition solver_partial_solve_wit_7 :=
forall (values: (@list Z)) (a: Z) (n: Z) (counts: (@list Z)) (cnt: Z) (i: Z) (mx: Z) (c: Z)  (PreH1 : ((Znth i counts 0) <= mx)) (PreH2 : (i <= n)) (PreH3 : (cnt <> 0)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : (2 <= ((@Zlength Z) (values)))) (PreH6 : (((@Zlength Z) (values)) <= 100000)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= ((@Zlength Z) (values)))))) (PreH8 : (Pre values )) (PreH9 : (1 <= i)) (PreH10 : (i <= (n + 1 ))) (PreH11 : (0 <= mx)) (PreH12 : (mx <= n)) (PreH13 : (0 <= c)) (PreH14 : (c <= (i - 1 ))) (PreH15 : (CountPrefix values n counts )) (PreH16 : (MaximumFrequencyPrefix counts i mx c )) (PreH17 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k counts 0)) /\ ((Znth k counts 0) <= n)))),
  (IntArray.full cnt (n + 1 ) counts )
  **  (IntArray.full a n values )
|--
  “ ((Znth i counts 0) <= mx) ”
  &&  “ (i <= n) ”
  &&  “ (cnt <> 0) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (2 <= ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (values)) <= 100000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= ((@Zlength Z) (values))))) ”
  &&  “ (Pre values ) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= (n + 1 )) ”
  &&  “ (0 <= mx) ”
  &&  “ (mx <= n) ”
  &&  “ (0 <= c) ”
  &&  “ (c <= (i - 1 )) ”
  &&  “ (CountPrefix values n counts ) ”
  &&  “ (MaximumFrequencyPrefix counts i mx c ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k counts 0)) /\ ((Znth k counts 0) <= n))) ”
  &&  (((cnt + (i * sizeof(INT)))) # Int  |-> (Znth i counts 0))
  **  (IntArray.missing_i cnt i 0 (n + 1 ) counts )
  **  (IntArray.full a n values )
.

Definition solver_partial_solve_wit_8 :=
forall (values: (@list Z)) (a: Z) (n: Z) (counts: (@list Z)) (cnt: Z) (mx: Z) (c: Z) (ans: Z)  (PreH1 : (cnt <> 0)) (PreH2 : (n = ((@Zlength Z) (values)))) (PreH3 : (2 <= ((@Zlength Z) (values)))) (PreH4 : (((@Zlength Z) (values)) <= 100000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= ((@Zlength Z) (values)))))) (PreH6 : (Pre values )) (PreH7 : (2 <= mx)) (PreH8 : (mx <= n)) (PreH9 : (1 <= c)) (PreH10 : (c <= n)) (PreH11 : (ans = (((n - c ) ÷ (mx - 1 ) ) - 1 ))) (PreH12 : (CountPrefix values n counts )) (PreH13 : (MaximumFrequencyPrefix counts (n + 1 ) mx c )) (PreH14 : (Spec values ans )),
  (IntArray.full a n values )
  **  (IntArray.full cnt (n + 1 ) counts )
|--
  “ (cnt <> 0) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (2 <= ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (values)) <= 100000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= ((@Zlength Z) (values))))) ”
  &&  “ (Pre values ) ”
  &&  “ (2 <= mx) ”
  &&  “ (mx <= n) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= n) ”
  &&  “ (ans = (((n - c ) ÷ (mx - 1 ) ) - 1 )) ”
  &&  “ (CountPrefix values n counts ) ”
  &&  “ (MaximumFrequencyPrefix counts (n + 1 ) mx c ) ”
  &&  “ (Spec values ans ) ”
  &&  (IntArray.full cnt (((@Zlength Z) (values)) + 1 ) counts )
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
Axiom proof_of_solver_entail_wit_1 : solver_entail_wit_1.
Axiom proof_of_solver_entail_wit_2 : solver_entail_wit_2.
Axiom proof_of_solver_entail_wit_3 : solver_entail_wit_3.
Axiom proof_of_solver_entail_wit_4_1 : solver_entail_wit_4_1.
Axiom proof_of_solver_entail_wit_4_2 : solver_entail_wit_4_2.
Axiom proof_of_solver_entail_wit_4_3 : solver_entail_wit_4_3.
Axiom proof_of_solver_entail_wit_5 : solver_entail_wit_5.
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
