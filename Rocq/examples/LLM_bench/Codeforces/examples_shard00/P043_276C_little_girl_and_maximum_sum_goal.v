From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P043_276C_little_girl_and_maximum_sum_lib.
Local Open Scope sac.

Module Specs.
Module solver.
Definition default : naive_C_Rules.Spec ([ * i64; i32;  * i32;  * i32; i32], i64)%ctype :=
  fun F =>
ALL (_ : Inhabited (Z * Z)),
ALL (values: (@list Z)),
ALL (queries: (@list (Z * Z))),
ALL (lefts: (@list Z)),
ALL (rights: (@list Z)),
HoareFun ([ * i64; i32;  * i32;  * i32; i32], i64)%ctype
  (fun '((_ as a), ((_ as n), ((_ as left), ((_ as right), (_ as q))))) =>
  (“ (1 <= ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (values)) <= 200000) ”
  &&  “ (1 <= ((@Zlength (Z * Z)) (queries))) ”
  &&  “ (((@Zlength (Z * Z)) (queries)) <= 200000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (values)))) -> ((1 <= (Znth i values 0)) /\ ((Znth i values 0) <= 200000))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < ((@Zlength (Z * Z)) (queries)))) -> (((0 <= ((@fst Z Z) ((Znth i queries inhabitant)))) /\ (((@fst Z Z) ((Znth i queries inhabitant))) <= ((@snd Z Z) ((Znth i queries inhabitant))))) /\ (((@snd Z Z) ((Znth i queries inhabitant))) < ((@Zlength Z) (values))))) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (q = ((@Zlength (Z * Z)) (queries))) ”
  &&  “ (((@Zlength Z) (lefts)) = q) ”
  &&  “ (((@Zlength Z) (rights)) = q) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < q)) -> ((((@fst Z Z) ((Znth i queries inhabitant))) = ((Znth i lefts 0) - 1 )) /\ (((@snd Z Z) ((Znth i queries inhabitant))) = ((Znth i rights 0) - 1 )))) ”
  &&  (Int64Array.full a n values )
  **  (IntArray.full left q lefts )
  **  (IntArray.full right q rights )))
  (fun '((_ as a), ((_ as n), ((_ as left), ((_ as right), (_ as q))))) retval =>
  (EX (values_after: (@list Z)) ,
  “ (Spec values queries retval ) ”
  &&  “ (Permutation values values_after ) ”
  &&  (Int64Array.full a n values_after )
  **  (IntArray.full left q lefts )
  **  (IntArray.full right q rights )))
  F.
End solver.
Module free.
Definition free_int64 : naive_C_Rules.Spec ([ * void], void)%ctype :=
  fun F =>
HoareFun ([ * void], void)%ctype
  (fun ptr =>
  (EX (values: (@list Z))  (cap: Z) ,
  (Int64Array.full ptr cap values )))
  (fun ptr (_ : unit) =>
  (TT && emp ))
  F.
End free.
Module qsort.
Definition default : naive_C_Rules.Spec ([ * i64; u32; u32;  * (fn ( * void,  * void) i32)], void)%ctype :=
  fun F =>
ALL (contents: (@list Z)),
HoareFun ([ * i64; u32; u32;  * (fn ( * void,  * void) i32)], void)%ctype
  (fun '((_ as base), ((_ as nmemb), ((_ as size), (_ as compar)))) =>
  (“ (nmemb = ((@Zlength Z) (contents))) ”
  &&  “ (size = sizeof(INT64)) ”
  &&  (Int64Array.full base nmemb contents )))
  (fun '((_ as base), ((_ as nmemb), ((_ as size), (_ as compar)))) (_ : unit) =>
  (EX (sorted: (@list Z)) ,
  “ (Permutation contents sorted ) ”
  &&  “ (increasing sorted ) ”
  &&  “ (((@Zlength Z) (sorted)) = nmemb) ”
  &&  (Int64Array.full base nmemb sorted )))
  F.
End qsort.
Module calloc.
Definition calloc_int64 : naive_C_Rules.Spec ([u32; u32],  * void)%ctype :=
  fun F =>
ALL (cap: Z),
HoareFun ([u32; u32],  * void)%ctype
  (fun '((_ as nmemb), (_ as size)) =>
  (“ (0 <= cap) ”
  &&  “ (nmemb = cap) ”
  &&  “ (size = sizeof(INT64)) ”
  &&  emp))
  (fun '((_ as nmemb), (_ as size)) retval =>
  (“ (retval <> 0) ”
  &&  (Int64Array.full retval cap ((@repeat_Z Z) (0) (cap)) )))
  F.
End calloc.
End Specs.

Module FnPtrSpec.
Module solver.
Definition default : Assertion :=
  func_ptr_spec ( &( "solver" ) ) Specs.solver.default.
End solver.
Module free.
Definition free_int64 : Assertion :=
  func_ptr_spec ( &( "free" ) ) Specs.free.free_int64.
End free.
Module qsort.
Definition default : Assertion :=
  func_ptr_spec ( &( "qsort" ) ) Specs.qsort.default.
End qsort.
Module calloc.
Definition calloc_int64 : Assertion :=
  func_ptr_spec ( &( "calloc" ) ) Specs.calloc.calloc_int64.
End calloc.
End FnPtrSpec.

(*----- Function cmp_ll -----*)

(*----- Function solver -----*)

Definition solver_safety_wit_1 :=
forall (values: (@list Z)) (queries: (@list (Z * Z))) (lefts: (@list Z)) (rights: (@list Z)) (a: Z) (n: Z) (left: Z) (right: Z) (q: Z)  `(Inhabited (Z * Z)) (PreH1 : (1 <= ((@Zlength Z) (values)))) (PreH2 : (((@Zlength Z) (values)) <= 200000)) (PreH3 : (1 <= ((@Zlength (Z * Z)) (queries)))) (PreH4 : (((@Zlength (Z * Z)) (queries)) <= 200000)) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (values)))) -> ((1 <= (Znth i values 0)) /\ ((Znth i values 0) <= 200000)))) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength (Z * Z)) (queries)))) -> (((0 <= ((@fst Z Z) ((Znth i queries inhabitant)))) /\ (((@fst Z Z) ((Znth i queries inhabitant))) <= ((@snd Z Z) ((Znth i queries inhabitant))))) /\ (((@snd Z Z) ((Znth i queries inhabitant))) < ((@Zlength Z) (values)))))) (PreH7 : (n = ((@Zlength Z) (values)))) (PreH8 : (q = ((@Zlength (Z * Z)) (queries)))) (PreH9 : (((@Zlength Z) (lefts)) = q)) (PreH10 : (((@Zlength Z) (rights)) = q)) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < q)) -> ((((@fst Z Z) ((Znth i queries inhabitant))) = ((Znth i lefts 0) - 1 )) /\ (((@snd Z Z) ((Znth i queries inhabitant))) = ((Znth i rights 0) - 1 ))))),
  ((( &( "diff" ) )) # Ptr  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  (Int64Array.full a n values )
  **  (IntArray.full left q lefts )
  **  (IntArray.full right q rights )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_2 :=
forall (values: (@list Z)) (queries: (@list (Z * Z))) (lefts: (@list Z)) (rights: (@list Z)) (a: Z) (n: Z) (left: Z) (right: Z) (q: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval <> 0)) (PreH2 : (1 <= ((@Zlength Z) (values)))) (PreH3 : (((@Zlength Z) (values)) <= 200000)) (PreH4 : (1 <= ((@Zlength (Z * Z)) (queries)))) (PreH5 : (((@Zlength (Z * Z)) (queries)) <= 200000)) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (values)))) -> ((1 <= (Znth i values 0)) /\ ((Znth i values 0) <= 200000)))) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength (Z * Z)) (queries)))) -> (((0 <= ((@fst Z Z) ((Znth i queries inhabitant)))) /\ (((@fst Z Z) ((Znth i queries inhabitant))) <= ((@snd Z Z) ((Znth i queries inhabitant))))) /\ (((@snd Z Z) ((Znth i queries inhabitant))) < ((@Zlength Z) (values)))))) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : (q = ((@Zlength (Z * Z)) (queries)))) (PreH10 : (((@Zlength Z) (lefts)) = q)) (PreH11 : (((@Zlength Z) (rights)) = q)) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < q)) -> ((((@fst Z Z) ((Znth i queries inhabitant))) = ((Znth i lefts 0) - 1 )) /\ (((@snd Z Z) ((Znth i queries inhabitant))) = ((Znth i rights 0) - 1 ))))),
  ((( &( "i" ) )) # Int  |->_)
  **  (Int64Array.full retval (n + 1 ) ((@repeat_Z Z) (0) ((n + 1 ))) )
  **  ((( &( "diff" ) )) # Ptr  |-> retval)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  (Int64Array.full a n values )
  **  (IntArray.full left q lefts )
  **  (IntArray.full right q rights )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_3 :=
forall (values: (@list Z)) (queries: (@list (Z * Z))) (lefts: (@list Z)) (rights: (@list Z)) (a: Z) (n: Z) (left: Z) (right: Z) (q: Z) (diff_data: (@list Z)) (diff: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : (0 <= ((Znth i lefts 0) - 1 ))) (PreH2 : (((Znth i lefts 0) - 1 ) < n)) (PreH3 : (0 <= (Znth i rights 0))) (PreH4 : ((Znth i rights 0) <= n)) (PreH5 : (q <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (q >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (i < q)) (PreH10 : (diff <> 0)) (PreH11 : (n = ((@Zlength Z) (values)))) (PreH12 : (q = ((@Zlength (Z * Z)) (queries)))) (PreH13 : (((@Zlength Z) (lefts)) = q)) (PreH14 : (((@Zlength Z) (rights)) = q)) (PreH15 : (1 <= n)) (PreH16 : (n <= 200000)) (PreH17 : (1 <= q)) (PreH18 : (q <= 200000)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 200000)))) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < q)) -> (((0 <= ((@fst Z Z) ((Znth k queries inhabitant)))) /\ (((@fst Z Z) ((Znth k queries inhabitant))) <= ((@snd Z Z) ((Znth k queries inhabitant))))) /\ (((@snd Z Z) ((Znth k queries inhabitant))) < n)))) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < q)) -> ((((@fst Z Z) ((Znth k queries inhabitant))) = ((Znth k lefts 0) - 1 )) /\ (((@snd Z Z) ((Znth k queries inhabitant))) = ((Znth k rights 0) - 1 ))))) (PreH22 : (0 <= i)) (PreH23 : (i <= q)) (PreH24 : (DifferencePrefix queries n i diff_data )) (PreH25 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-i) <= (Znth k diff_data 0)) /\ ((Znth k diff_data 0) <= i)))),
  (IntArray.full left q lefts )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "diff" ) )) # Ptr  |-> diff)
  **  (Int64Array.full a n values )
  **  (IntArray.full right q rights )
  **  (Int64Array.full diff (n + 1 ) diff_data )
|--
  “ (((Znth i lefts 0) - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth i lefts 0) - 1 )) ”
.

Definition solver_safety_wit_4 :=
forall (values: (@list Z)) (queries: (@list (Z * Z))) (lefts: (@list Z)) (rights: (@list Z)) (a: Z) (n: Z) (left: Z) (right: Z) (q: Z) (diff_data: (@list Z)) (diff: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : (0 <= ((Znth i lefts 0) - 1 ))) (PreH2 : (((Znth i lefts 0) - 1 ) < n)) (PreH3 : (0 <= (Znth i rights 0))) (PreH4 : ((Znth i rights 0) <= n)) (PreH5 : (q <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (q >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (i < q)) (PreH10 : (diff <> 0)) (PreH11 : (n = ((@Zlength Z) (values)))) (PreH12 : (q = ((@Zlength (Z * Z)) (queries)))) (PreH13 : (((@Zlength Z) (lefts)) = q)) (PreH14 : (((@Zlength Z) (rights)) = q)) (PreH15 : (1 <= n)) (PreH16 : (n <= 200000)) (PreH17 : (1 <= q)) (PreH18 : (q <= 200000)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 200000)))) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < q)) -> (((0 <= ((@fst Z Z) ((Znth k queries inhabitant)))) /\ (((@fst Z Z) ((Znth k queries inhabitant))) <= ((@snd Z Z) ((Znth k queries inhabitant))))) /\ (((@snd Z Z) ((Znth k queries inhabitant))) < n)))) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < q)) -> ((((@fst Z Z) ((Znth k queries inhabitant))) = ((Znth k lefts 0) - 1 )) /\ (((@snd Z Z) ((Znth k queries inhabitant))) = ((Znth k rights 0) - 1 ))))) (PreH22 : (0 <= i)) (PreH23 : (i <= q)) (PreH24 : (DifferencePrefix queries n i diff_data )) (PreH25 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-i) <= (Znth k diff_data 0)) /\ ((Znth k diff_data 0) <= i)))),
  (IntArray.full left q lefts )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "diff" ) )) # Ptr  |-> diff)
  **  (Int64Array.full a n values )
  **  (IntArray.full right q rights )
  **  (Int64Array.full diff (n + 1 ) diff_data )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_5 :=
forall (values: (@list Z)) (queries: (@list (Z * Z))) (lefts: (@list Z)) (rights: (@list Z)) (a: Z) (n: Z) (left: Z) (right: Z) (q: Z) (diff_data: (@list Z)) (diff: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : (0 <= ((Znth i lefts 0) - 1 ))) (PreH2 : (((Znth i lefts 0) - 1 ) < n)) (PreH3 : (0 <= (Znth i rights 0))) (PreH4 : ((Znth i rights 0) <= n)) (PreH5 : (q <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (q >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (i < q)) (PreH10 : (diff <> 0)) (PreH11 : (n = ((@Zlength Z) (values)))) (PreH12 : (q = ((@Zlength (Z * Z)) (queries)))) (PreH13 : (((@Zlength Z) (lefts)) = q)) (PreH14 : (((@Zlength Z) (rights)) = q)) (PreH15 : (1 <= n)) (PreH16 : (n <= 200000)) (PreH17 : (1 <= q)) (PreH18 : (q <= 200000)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 200000)))) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < q)) -> (((0 <= ((@fst Z Z) ((Znth k queries inhabitant)))) /\ (((@fst Z Z) ((Znth k queries inhabitant))) <= ((@snd Z Z) ((Znth k queries inhabitant))))) /\ (((@snd Z Z) ((Znth k queries inhabitant))) < n)))) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < q)) -> ((((@fst Z Z) ((Znth k queries inhabitant))) = ((Znth k lefts 0) - 1 )) /\ (((@snd Z Z) ((Znth k queries inhabitant))) = ((Znth k rights 0) - 1 ))))) (PreH22 : (0 <= i)) (PreH23 : (i <= q)) (PreH24 : (DifferencePrefix queries n i diff_data )) (PreH25 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-i) <= (Znth k diff_data 0)) /\ ((Znth k diff_data 0) <= i)))),
  (Int64Array.full diff (n + 1 ) diff_data )
  **  (IntArray.full left q lefts )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "diff" ) )) # Ptr  |-> diff)
  **  (Int64Array.full a n values )
  **  (IntArray.full right q rights )
|--
  “ (((Znth ((Znth i lefts 0) - 1 ) diff_data 0) + 1 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth ((Znth i lefts 0) - 1 ) diff_data 0) + 1 )) ”
.

Definition solver_safety_wit_6 :=
forall (values: (@list Z)) (queries: (@list (Z * Z))) (lefts: (@list Z)) (rights: (@list Z)) (a: Z) (n: Z) (left: Z) (right: Z) (q: Z) (diff_data: (@list Z)) (diff: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : (0 <= ((Znth i lefts 0) - 1 ))) (PreH2 : (((Znth i lefts 0) - 1 ) < n)) (PreH3 : (0 <= (Znth i rights 0))) (PreH4 : ((Znth i rights 0) <= n)) (PreH5 : (q <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (q >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (i < q)) (PreH10 : (diff <> 0)) (PreH11 : (n = ((@Zlength Z) (values)))) (PreH12 : (q = ((@Zlength (Z * Z)) (queries)))) (PreH13 : (((@Zlength Z) (lefts)) = q)) (PreH14 : (((@Zlength Z) (rights)) = q)) (PreH15 : (1 <= n)) (PreH16 : (n <= 200000)) (PreH17 : (1 <= q)) (PreH18 : (q <= 200000)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 200000)))) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < q)) -> (((0 <= ((@fst Z Z) ((Znth k queries inhabitant)))) /\ (((@fst Z Z) ((Znth k queries inhabitant))) <= ((@snd Z Z) ((Znth k queries inhabitant))))) /\ (((@snd Z Z) ((Znth k queries inhabitant))) < n)))) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < q)) -> ((((@fst Z Z) ((Znth k queries inhabitant))) = ((Znth k lefts 0) - 1 )) /\ (((@snd Z Z) ((Znth k queries inhabitant))) = ((Znth k rights 0) - 1 ))))) (PreH22 : (0 <= i)) (PreH23 : (i <= q)) (PreH24 : (DifferencePrefix queries n i diff_data )) (PreH25 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-i) <= (Znth k diff_data 0)) /\ ((Znth k diff_data 0) <= i)))),
  (Int64Array.full diff (n + 1 ) diff_data )
  **  (IntArray.full left q lefts )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "diff" ) )) # Ptr  |-> diff)
  **  (Int64Array.full a n values )
  **  (IntArray.full right q rights )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_7 :=
(
forall (values: (@list Z)) (queries: (@list (Z * Z))) (lefts: (@list Z)) (rights: (@list Z)) (a: Z) (n: Z) (left: Z) (right: Z) (q: Z) (diff_data: (@list Z)) (diff: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : (0 <= ((Znth i lefts 0) - 1 ))) (PreH2 : (((Znth i lefts 0) - 1 ) < n)) (PreH3 : (0 <= (Znth i rights 0))) (PreH4 : ((Znth i rights 0) <= n)) (PreH5 : (q <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (q >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (i < q)) (PreH10 : (diff <> 0)) (PreH11 : (n = ((@Zlength Z) (values)))) (PreH12 : (q = ((@Zlength (Z * Z)) (queries)))) (PreH13 : (((@Zlength Z) (lefts)) = q)) (PreH14 : (((@Zlength Z) (rights)) = q)) (PreH15 : (1 <= n)) (PreH16 : (n <= 200000)) (PreH17 : (1 <= q)) (PreH18 : (q <= 200000)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 200000)))) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < q)) -> (((0 <= ((@fst Z Z) ((Znth k queries inhabitant)))) /\ (((@fst Z Z) ((Znth k queries inhabitant))) <= ((@snd Z Z) ((Znth k queries inhabitant))))) /\ (((@snd Z Z) ((Znth k queries inhabitant))) < n)))) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < q)) -> ((((@fst Z Z) ((Znth k queries inhabitant))) = ((Znth k lefts 0) - 1 )) /\ (((@snd Z Z) ((Znth k queries inhabitant))) = ((Znth k rights 0) - 1 ))))) (PreH22 : (0 <= i)) (PreH23 : (i <= q)) (PreH24 : (DifferencePrefix queries n i diff_data )) (PreH25 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-i) <= (Znth k diff_data 0)) /\ ((Znth k diff_data 0) <= i)))),
  (Int64Array.full diff (n + 1 ) ((@replace_Znth Z) (((Znth i lefts 0) - 1 )) (((Znth ((Znth i lefts 0) - 1 ) diff_data 0) + 1 )) (diff_data)) )
  **  (IntArray.full right q rights )
  **  (IntArray.full left q lefts )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "diff" ) )) # Ptr  |-> diff)
  **  (Int64Array.full a n values )
|--
  “ (((Znth (Znth i rights 0) ((@replace_Znth Z) (((Znth i lefts 0) - 1 )) (((Znth ((Znth i lefts 0) - 1 ) diff_data 0) + 1 )) (diff_data)) 0) - 1 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth (Znth i rights 0) ((@replace_Znth Z) (((Znth i lefts 0) - 1 )) (((Znth ((Znth i lefts 0) - 1 ) diff_data 0) + 1 )) (diff_data)) 0) - 1 )) ”
) \/
(
forall (values: (@list Z)) (queries: (@list (Z * Z))) (lefts: (@list Z)) (rights: (@list Z)) (a: Z) (n: Z) (left: Z) (right: Z) (q: Z) (diff_data: (@list Z)) (diff: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : (0 <= ((Znth i lefts 0) - 1 ))) (PreH2 : (((Znth i lefts 0) - 1 ) < n)) (PreH3 : (0 <= (Znth i rights 0))) (PreH4 : ((Znth i rights 0) <= n)) (PreH5 : (q <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (q >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (i < q)) (PreH10 : (diff <> 0)) (PreH11 : (n = ((@Zlength Z) (values)))) (PreH12 : (q = ((@Zlength (Z * Z)) (queries)))) (PreH13 : (((@Zlength Z) (lefts)) = q)) (PreH14 : (((@Zlength Z) (rights)) = q)) (PreH15 : (1 <= n)) (PreH16 : (n <= 200000)) (PreH17 : (1 <= q)) (PreH18 : (q <= 200000)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 200000)))) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < q)) -> (((0 <= ((@fst Z Z) ((Znth k queries inhabitant)))) /\ (((@fst Z Z) ((Znth k queries inhabitant))) <= ((@snd Z Z) ((Znth k queries inhabitant))))) /\ (((@snd Z Z) ((Znth k queries inhabitant))) < n)))) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < q)) -> ((((@fst Z Z) ((Znth k queries inhabitant))) = ((Znth k lefts 0) - 1 )) /\ (((@snd Z Z) ((Znth k queries inhabitant))) = ((Znth k rights 0) - 1 ))))) (PreH22 : (0 <= i)) (PreH23 : (i <= q)) (PreH24 : (DifferencePrefix queries n i diff_data )) (PreH25 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-i) <= (Znth k diff_data 0)) /\ ((Znth k diff_data 0) <= i)))),
  (Int64Array.full diff (n + 1 ) ((@replace_Znth Z) (((Znth i lefts 0) - 1 )) (((Znth ((Znth i lefts 0) - 1 ) diff_data 0) + 1 )) (diff_data)) )
  **  (IntArray.full right q rights )
  **  (IntArray.full left q lefts )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "diff" ) )) # Ptr  |-> diff)
  **  (Int64Array.full a n values )
|--
  “ (((Znth (Znth i rights 0) ((@replace_Znth Z) (((Znth i lefts 0) - 1 )) (((Znth ((Znth i lefts 0) - 1 ) diff_data 0) + 1 )) (diff_data)) 0) - 1 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth (Znth i rights 0) ((@replace_Znth Z) (((Znth i lefts 0) - 1 )) (((Znth ((Znth i lefts 0) - 1 ) diff_data 0) + 1 )) (diff_data)) 0) - 1 )) ”
).

Definition solver_safety_wit_7_split_goal_1 :=
forall (values: (@list Z)) (queries: (@list (Z * Z))) (lefts: (@list Z)) (rights: (@list Z)) (a: Z) (n: Z) (left: Z) (right: Z) (q: Z) (diff_data: (@list Z)) (diff: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : (0 <= ((Znth i lefts 0) - 1 ))) (PreH2 : (((Znth i lefts 0) - 1 ) < n)) (PreH3 : (0 <= (Znth i rights 0))) (PreH4 : ((Znth i rights 0) <= n)) (PreH5 : (q <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (q >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (i < q)) (PreH10 : (diff <> 0)) (PreH11 : (n = ((@Zlength Z) (values)))) (PreH12 : (q = ((@Zlength (Z * Z)) (queries)))) (PreH13 : (((@Zlength Z) (lefts)) = q)) (PreH14 : (((@Zlength Z) (rights)) = q)) (PreH15 : (1 <= n)) (PreH16 : (n <= 200000)) (PreH17 : (1 <= q)) (PreH18 : (q <= 200000)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 200000)))) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < q)) -> (((0 <= ((@fst Z Z) ((Znth k queries inhabitant)))) /\ (((@fst Z Z) ((Znth k queries inhabitant))) <= ((@snd Z Z) ((Znth k queries inhabitant))))) /\ (((@snd Z Z) ((Znth k queries inhabitant))) < n)))) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < q)) -> ((((@fst Z Z) ((Znth k queries inhabitant))) = ((Znth k lefts 0) - 1 )) /\ (((@snd Z Z) ((Znth k queries inhabitant))) = ((Znth k rights 0) - 1 ))))) (PreH22 : (0 <= i)) (PreH23 : (i <= q)) (PreH24 : (DifferencePrefix queries n i diff_data )) (PreH25 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-i) <= (Znth k diff_data 0)) /\ ((Znth k diff_data 0) <= i)))),
  (Int64Array.full diff (n + 1 ) ((@replace_Znth Z) (((Znth i lefts 0) - 1 )) (((Znth ((Znth i lefts 0) - 1 ) diff_data 0) + 1 )) (diff_data)) )
  **  (IntArray.full right q rights )
  **  (IntArray.full left q lefts )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "diff" ) )) # Ptr  |-> diff)
  **  (Int64Array.full a n values )
|--
  “ (((Znth (Znth i rights 0) ((@replace_Znth Z) (((Znth i lefts 0) - 1 )) (((Znth ((Znth i lefts 0) - 1 ) diff_data 0) + 1 )) (diff_data)) 0) - 1 ) <= INT64_MAX) ”
.

Definition solver_safety_wit_7_split_goal_2 :=
forall (values: (@list Z)) (queries: (@list (Z * Z))) (lefts: (@list Z)) (rights: (@list Z)) (a: Z) (n: Z) (left: Z) (right: Z) (q: Z) (diff_data: (@list Z)) (diff: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : (0 <= ((Znth i lefts 0) - 1 ))) (PreH2 : (((Znth i lefts 0) - 1 ) < n)) (PreH3 : (0 <= (Znth i rights 0))) (PreH4 : ((Znth i rights 0) <= n)) (PreH5 : (q <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (q >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (i < q)) (PreH10 : (diff <> 0)) (PreH11 : (n = ((@Zlength Z) (values)))) (PreH12 : (q = ((@Zlength (Z * Z)) (queries)))) (PreH13 : (((@Zlength Z) (lefts)) = q)) (PreH14 : (((@Zlength Z) (rights)) = q)) (PreH15 : (1 <= n)) (PreH16 : (n <= 200000)) (PreH17 : (1 <= q)) (PreH18 : (q <= 200000)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 200000)))) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < q)) -> (((0 <= ((@fst Z Z) ((Znth k queries inhabitant)))) /\ (((@fst Z Z) ((Znth k queries inhabitant))) <= ((@snd Z Z) ((Znth k queries inhabitant))))) /\ (((@snd Z Z) ((Znth k queries inhabitant))) < n)))) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < q)) -> ((((@fst Z Z) ((Znth k queries inhabitant))) = ((Znth k lefts 0) - 1 )) /\ (((@snd Z Z) ((Znth k queries inhabitant))) = ((Znth k rights 0) - 1 ))))) (PreH22 : (0 <= i)) (PreH23 : (i <= q)) (PreH24 : (DifferencePrefix queries n i diff_data )) (PreH25 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-i) <= (Znth k diff_data 0)) /\ ((Znth k diff_data 0) <= i)))),
  (Int64Array.full diff (n + 1 ) ((@replace_Znth Z) (((Znth i lefts 0) - 1 )) (((Znth ((Znth i lefts 0) - 1 ) diff_data 0) + 1 )) (diff_data)) )
  **  (IntArray.full right q rights )
  **  (IntArray.full left q lefts )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "diff" ) )) # Ptr  |-> diff)
  **  (Int64Array.full a n values )
|--
  “ ((INT64_MIN) <= ((Znth (Znth i rights 0) ((@replace_Znth Z) (((Znth i lefts 0) - 1 )) (((Znth ((Znth i lefts 0) - 1 ) diff_data 0) + 1 )) (diff_data)) 0) - 1 )) ”
.

Definition solver_safety_wit_8 :=
forall (values: (@list Z)) (queries: (@list (Z * Z))) (lefts: (@list Z)) (rights: (@list Z)) (a: Z) (n: Z) (left: Z) (right: Z) (q: Z) (diff_data: (@list Z)) (diff: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : (0 <= ((Znth i lefts 0) - 1 ))) (PreH2 : (((Znth i lefts 0) - 1 ) < n)) (PreH3 : (0 <= (Znth i rights 0))) (PreH4 : ((Znth i rights 0) <= n)) (PreH5 : (q <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (q >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (i < q)) (PreH10 : (diff <> 0)) (PreH11 : (n = ((@Zlength Z) (values)))) (PreH12 : (q = ((@Zlength (Z * Z)) (queries)))) (PreH13 : (((@Zlength Z) (lefts)) = q)) (PreH14 : (((@Zlength Z) (rights)) = q)) (PreH15 : (1 <= n)) (PreH16 : (n <= 200000)) (PreH17 : (1 <= q)) (PreH18 : (q <= 200000)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 200000)))) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < q)) -> (((0 <= ((@fst Z Z) ((Znth k queries inhabitant)))) /\ (((@fst Z Z) ((Znth k queries inhabitant))) <= ((@snd Z Z) ((Znth k queries inhabitant))))) /\ (((@snd Z Z) ((Znth k queries inhabitant))) < n)))) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < q)) -> ((((@fst Z Z) ((Znth k queries inhabitant))) = ((Znth k lefts 0) - 1 )) /\ (((@snd Z Z) ((Znth k queries inhabitant))) = ((Znth k rights 0) - 1 ))))) (PreH22 : (0 <= i)) (PreH23 : (i <= q)) (PreH24 : (DifferencePrefix queries n i diff_data )) (PreH25 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-i) <= (Znth k diff_data 0)) /\ ((Znth k diff_data 0) <= i)))),
  (Int64Array.full diff (n + 1 ) ((@replace_Znth Z) (((Znth i lefts 0) - 1 )) (((Znth ((Znth i lefts 0) - 1 ) diff_data 0) + 1 )) (diff_data)) )
  **  (IntArray.full right q rights )
  **  (IntArray.full left q lefts )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "diff" ) )) # Ptr  |-> diff)
  **  (Int64Array.full a n values )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_9 :=
forall (values: (@list Z)) (queries: (@list (Z * Z))) (lefts: (@list Z)) (rights: (@list Z)) (a: Z) (n: Z) (left: Z) (right: Z) (q: Z) (diff_data: (@list Z)) (diff: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : (0 <= ((Znth i lefts 0) - 1 ))) (PreH2 : (((Znth i lefts 0) - 1 ) < n)) (PreH3 : (0 <= (Znth i rights 0))) (PreH4 : ((Znth i rights 0) <= n)) (PreH5 : (q <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (q >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (i < q)) (PreH10 : (diff <> 0)) (PreH11 : (n = ((@Zlength Z) (values)))) (PreH12 : (q = ((@Zlength (Z * Z)) (queries)))) (PreH13 : (((@Zlength Z) (lefts)) = q)) (PreH14 : (((@Zlength Z) (rights)) = q)) (PreH15 : (1 <= n)) (PreH16 : (n <= 200000)) (PreH17 : (1 <= q)) (PreH18 : (q <= 200000)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 200000)))) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < q)) -> (((0 <= ((@fst Z Z) ((Znth k queries inhabitant)))) /\ (((@fst Z Z) ((Znth k queries inhabitant))) <= ((@snd Z Z) ((Znth k queries inhabitant))))) /\ (((@snd Z Z) ((Znth k queries inhabitant))) < n)))) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < q)) -> ((((@fst Z Z) ((Znth k queries inhabitant))) = ((Znth k lefts 0) - 1 )) /\ (((@snd Z Z) ((Znth k queries inhabitant))) = ((Znth k rights 0) - 1 ))))) (PreH22 : (0 <= i)) (PreH23 : (i <= q)) (PreH24 : (DifferencePrefix queries n i diff_data )) (PreH25 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-i) <= (Znth k diff_data 0)) /\ ((Znth k diff_data 0) <= i)))),
  (Int64Array.full diff (n + 1 ) ((@replace_Znth Z) ((Znth i rights 0)) (((Znth (Znth i rights 0) ((@replace_Znth Z) (((Znth i lefts 0) - 1 )) (((Znth ((Znth i lefts 0) - 1 ) diff_data 0) + 1 )) (diff_data)) 0) - 1 )) (((@replace_Znth Z) (((Znth i lefts 0) - 1 )) (((Znth ((Znth i lefts 0) - 1 ) diff_data 0) + 1 )) (diff_data)))) )
  **  (IntArray.full right q rights )
  **  (IntArray.full left q lefts )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "diff" ) )) # Ptr  |-> diff)
  **  (Int64Array.full a n values )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_10 :=
forall (values: (@list Z)) (queries: (@list (Z * Z))) (lefts: (@list Z)) (rights: (@list Z)) (a: Z) (n: Z) (left: Z) (right: Z) (q: Z) (diff_data: (@list Z)) (diff: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : (0 <= ((Znth i lefts 0) - 1 ))) (PreH2 : (((Znth i lefts 0) - 1 ) < n)) (PreH3 : (0 <= (Znth i rights 0))) (PreH4 : ((Znth i rights 0) <= n)) (PreH5 : (q <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (q >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (i < q)) (PreH10 : (diff <> 0)) (PreH11 : (n = ((@Zlength Z) (values)))) (PreH12 : (q = ((@Zlength (Z * Z)) (queries)))) (PreH13 : (((@Zlength Z) (lefts)) = q)) (PreH14 : (((@Zlength Z) (rights)) = q)) (PreH15 : (1 <= n)) (PreH16 : (n <= 200000)) (PreH17 : (1 <= q)) (PreH18 : (q <= 200000)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 200000)))) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < q)) -> (((0 <= ((@fst Z Z) ((Znth k queries inhabitant)))) /\ (((@fst Z Z) ((Znth k queries inhabitant))) <= ((@snd Z Z) ((Znth k queries inhabitant))))) /\ (((@snd Z Z) ((Znth k queries inhabitant))) < n)))) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < q)) -> ((((@fst Z Z) ((Znth k queries inhabitant))) = ((Znth k lefts 0) - 1 )) /\ (((@snd Z Z) ((Znth k queries inhabitant))) = ((Znth k rights 0) - 1 ))))) (PreH22 : (0 <= i)) (PreH23 : (i <= q)) (PreH24 : (DifferencePrefix queries n i diff_data )) (PreH25 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-i) <= (Znth k diff_data 0)) /\ ((Znth k diff_data 0) <= i)))),
  (Int64Array.full diff (n + 1 ) ((@replace_Znth Z) ((Znth i rights 0)) (((Znth (Znth i rights 0) ((@replace_Znth Z) (((Znth i lefts 0) - 1 )) (((Znth ((Znth i lefts 0) - 1 ) diff_data 0) + 1 )) (diff_data)) 0) - 1 )) (((@replace_Znth Z) (((Znth i lefts 0) - 1 )) (((Znth ((Znth i lefts 0) - 1 ) diff_data 0) + 1 )) (diff_data)))) )
  **  (IntArray.full right q rights )
  **  (IntArray.full left q lefts )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "diff" ) )) # Ptr  |-> diff)
  **  (Int64Array.full a n values )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_11 :=
forall (values: (@list Z)) (queries: (@list (Z * Z))) (lefts: (@list Z)) (rights: (@list Z)) (a: Z) (n: Z) (left: Z) (right: Z) (q: Z) (diff_data: (@list Z)) (diff: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : (i >= q)) (PreH2 : (diff <> 0)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (q = ((@Zlength (Z * Z)) (queries)))) (PreH5 : (((@Zlength Z) (lefts)) = q)) (PreH6 : (((@Zlength Z) (rights)) = q)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (1 <= q)) (PreH10 : (q <= 200000)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 200000)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < q)) -> (((0 <= ((@fst Z Z) ((Znth k queries inhabitant)))) /\ (((@fst Z Z) ((Znth k queries inhabitant))) <= ((@snd Z Z) ((Znth k queries inhabitant))))) /\ (((@snd Z Z) ((Znth k queries inhabitant))) < n)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < q)) -> ((((@fst Z Z) ((Znth k queries inhabitant))) = ((Znth k lefts 0) - 1 )) /\ (((@snd Z Z) ((Znth k queries inhabitant))) = ((Znth k rights 0) - 1 ))))) (PreH14 : (0 <= i)) (PreH15 : (i <= q)) (PreH16 : (DifferencePrefix queries n i diff_data )) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-i) <= (Znth k diff_data 0)) /\ ((Znth k diff_data 0) <= i)))),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "diff" ) )) # Ptr  |-> diff)
  **  (Int64Array.full a n values )
  **  (IntArray.full left q lefts )
  **  (IntArray.full right q rights )
  **  (Int64Array.full diff (n + 1 ) diff_data )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_12 :=
forall (values: (@list Z)) (queries: (@list (Z * Z))) (lefts: (@list Z)) (rights: (@list Z)) (a: Z) (n: Z) (left: Z) (right: Z) (q: Z) (diff_data: (@list Z)) (diff: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : (i < n)) (PreH2 : (diff <> 0)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (q = ((@Zlength (Z * Z)) (queries)))) (PreH5 : (((@Zlength Z) (lefts)) = q)) (PreH6 : (((@Zlength Z) (rights)) = q)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (1 <= q)) (PreH10 : (q <= 200000)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 200000)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < q)) -> (((0 <= ((@fst Z Z) ((Znth k queries inhabitant)))) /\ (((@fst Z Z) ((Znth k queries inhabitant))) <= ((@snd Z Z) ((Znth k queries inhabitant))))) /\ (((@snd Z Z) ((Znth k queries inhabitant))) < n)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < q)) -> ((((@fst Z Z) ((Znth k queries inhabitant))) = ((Znth k lefts 0) - 1 )) /\ (((@snd Z Z) ((Znth k queries inhabitant))) = ((Znth k rights 0) - 1 ))))) (PreH14 : (1 <= i)) (PreH15 : (i <= n)) (PreH16 : (CoveragePrefixState queries n i diff_data )) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-q) <= (Znth k diff_data 0)) /\ ((Znth k diff_data 0) <= q)))),
  (Int64Array.full diff (n + 1 ) ((@replace_Znth Z) (i) (((Znth i diff_data 0) + (Znth (i - 1 ) diff_data 0) )) (diff_data)) )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "diff" ) )) # Ptr  |-> diff)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full a n values )
  **  (IntArray.full left q lefts )
  **  (IntArray.full right q rights )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_13 :=
forall (values: (@list Z)) (queries: (@list (Z * Z))) (lefts: (@list Z)) (rights: (@list Z)) (a: Z) (n: Z) (left: Z) (right: Z) (q: Z) (diff_data: (@list Z)) (diff: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : (i < n)) (PreH2 : (diff <> 0)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (q = ((@Zlength (Z * Z)) (queries)))) (PreH5 : (((@Zlength Z) (lefts)) = q)) (PreH6 : (((@Zlength Z) (rights)) = q)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (1 <= q)) (PreH10 : (q <= 200000)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 200000)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < q)) -> (((0 <= ((@fst Z Z) ((Znth k queries inhabitant)))) /\ (((@fst Z Z) ((Znth k queries inhabitant))) <= ((@snd Z Z) ((Znth k queries inhabitant))))) /\ (((@snd Z Z) ((Znth k queries inhabitant))) < n)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < q)) -> ((((@fst Z Z) ((Znth k queries inhabitant))) = ((Znth k lefts 0) - 1 )) /\ (((@snd Z Z) ((Znth k queries inhabitant))) = ((Znth k rights 0) - 1 ))))) (PreH14 : (1 <= i)) (PreH15 : (i <= n)) (PreH16 : (CoveragePrefixState queries n i diff_data )) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-q) <= (Znth k diff_data 0)) /\ ((Znth k diff_data 0) <= q)))),
  (Int64Array.full diff (n + 1 ) ((@replace_Znth Z) (i) (((Znth i diff_data 0) + (Znth (i - 1 ) diff_data 0) )) (diff_data)) )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "diff" ) )) # Ptr  |-> diff)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full a n values )
  **  (IntArray.full left q lefts )
  **  (IntArray.full right q rights )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_14 :=
forall (values: (@list Z)) (queries: (@list (Z * Z))) (lefts: (@list Z)) (rights: (@list Z)) (a: Z) (n: Z) (left: Z) (right: Z) (q: Z) (diff_data: (@list Z)) (diff: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : (i < n)) (PreH2 : (diff <> 0)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (q = ((@Zlength (Z * Z)) (queries)))) (PreH5 : (((@Zlength Z) (lefts)) = q)) (PreH6 : (((@Zlength Z) (rights)) = q)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (1 <= q)) (PreH10 : (q <= 200000)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 200000)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < q)) -> (((0 <= ((@fst Z Z) ((Znth k queries inhabitant)))) /\ (((@fst Z Z) ((Znth k queries inhabitant))) <= ((@snd Z Z) ((Znth k queries inhabitant))))) /\ (((@snd Z Z) ((Znth k queries inhabitant))) < n)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < q)) -> ((((@fst Z Z) ((Znth k queries inhabitant))) = ((Znth k lefts 0) - 1 )) /\ (((@snd Z Z) ((Znth k queries inhabitant))) = ((Znth k rights 0) - 1 ))))) (PreH14 : (1 <= i)) (PreH15 : (i <= n)) (PreH16 : (CoveragePrefixState queries n i diff_data )) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-q) <= (Znth k diff_data 0)) /\ ((Znth k diff_data 0) <= q)))),
  (Int64Array.full diff (n + 1 ) diff_data )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "diff" ) )) # Ptr  |-> diff)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full a n values )
  **  (IntArray.full left q lefts )
  **  (IntArray.full right q rights )
|--
  “ (((Znth i diff_data 0) + (Znth (i - 1 ) diff_data 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth i diff_data 0) + (Znth (i - 1 ) diff_data 0) )) ”
.

Definition solver_safety_wit_15 :=
forall (values: (@list Z)) (queries: (@list (Z * Z))) (lefts: (@list Z)) (rights: (@list Z)) (a: Z) (n: Z) (left: Z) (right: Z) (q: Z) (diff_data: (@list Z)) (diff: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : (i < n)) (PreH2 : (diff <> 0)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (q = ((@Zlength (Z * Z)) (queries)))) (PreH5 : (((@Zlength Z) (lefts)) = q)) (PreH6 : (((@Zlength Z) (rights)) = q)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (1 <= q)) (PreH10 : (q <= 200000)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 200000)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < q)) -> (((0 <= ((@fst Z Z) ((Znth k queries inhabitant)))) /\ (((@fst Z Z) ((Znth k queries inhabitant))) <= ((@snd Z Z) ((Znth k queries inhabitant))))) /\ (((@snd Z Z) ((Znth k queries inhabitant))) < n)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < q)) -> ((((@fst Z Z) ((Znth k queries inhabitant))) = ((Znth k lefts 0) - 1 )) /\ (((@snd Z Z) ((Znth k queries inhabitant))) = ((Znth k rights 0) - 1 ))))) (PreH14 : (1 <= i)) (PreH15 : (i <= n)) (PreH16 : (CoveragePrefixState queries n i diff_data )) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-q) <= (Znth k diff_data 0)) /\ ((Znth k diff_data 0) <= q)))),
  (Int64Array.full diff (n + 1 ) diff_data )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "diff" ) )) # Ptr  |-> diff)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full a n values )
  **  (IntArray.full left q lefts )
  **  (IntArray.full right q rights )
|--
  “ ((i - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i - 1 )) ”
.

Definition solver_safety_wit_16 :=
forall (values: (@list Z)) (queries: (@list (Z * Z))) (lefts: (@list Z)) (rights: (@list Z)) (a: Z) (n: Z) (left: Z) (right: Z) (q: Z) (diff_data: (@list Z)) (diff: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : (i < n)) (PreH2 : (diff <> 0)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (q = ((@Zlength (Z * Z)) (queries)))) (PreH5 : (((@Zlength Z) (lefts)) = q)) (PreH6 : (((@Zlength Z) (rights)) = q)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (1 <= q)) (PreH10 : (q <= 200000)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 200000)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < q)) -> (((0 <= ((@fst Z Z) ((Znth k queries inhabitant)))) /\ (((@fst Z Z) ((Znth k queries inhabitant))) <= ((@snd Z Z) ((Znth k queries inhabitant))))) /\ (((@snd Z Z) ((Znth k queries inhabitant))) < n)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < q)) -> ((((@fst Z Z) ((Znth k queries inhabitant))) = ((Znth k lefts 0) - 1 )) /\ (((@snd Z Z) ((Znth k queries inhabitant))) = ((Znth k rights 0) - 1 ))))) (PreH14 : (1 <= i)) (PreH15 : (i <= n)) (PreH16 : (CoveragePrefixState queries n i diff_data )) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-q) <= (Znth k diff_data 0)) /\ ((Znth k diff_data 0) <= q)))),
  (Int64Array.full diff (n + 1 ) diff_data )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "diff" ) )) # Ptr  |-> diff)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full a n values )
  **  (IntArray.full left q lefts )
  **  (IntArray.full right q rights )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_17 :=
forall (values: (@list Z)) (queries: (@list (Z * Z))) (lefts: (@list Z)) (rights: (@list Z)) (a: Z) (n: Z) (left: Z) (right: Z) (q: Z) (values_sorted: (@list Z)) (frequencies: (@list Z)) (frequencies_sorted: (@list Z)) (tail: (@list Z)) (diff: Z)  `(Inhabited (Z * Z)) (PreH1 : (diff <> 0)) (PreH2 : (n = ((@Zlength Z) (values)))) (PreH3 : (q = ((@Zlength (Z * Z)) (queries)))) (PreH4 : (((@Zlength Z) (lefts)) = q)) (PreH5 : (((@Zlength Z) (rights)) = q)) (PreH6 : (1 <= n)) (PreH7 : (n <= 200000)) (PreH8 : (1 <= q)) (PreH9 : (q <= 200000)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 200000)))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < q)) -> (((0 <= ((@fst Z Z) ((Znth k queries inhabitant)))) /\ (((@fst Z Z) ((Znth k queries inhabitant))) <= ((@snd Z Z) ((Znth k queries inhabitant))))) /\ (((@snd Z Z) ((Znth k queries inhabitant))) < n)))) (PreH12 : (((@Zlength Z) (values_sorted)) = n)) (PreH13 : (((@Zlength Z) (frequencies)) = n)) (PreH14 : (((@Zlength Z) (frequencies_sorted)) = n)) (PreH15 : (((@Zlength Z) (tail)) = 1)) (PreH16 : (Permutation values values_sorted )) (PreH17 : (increasing values_sorted )) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values_sorted 0)) /\ ((Znth k values_sorted 0) <= 200000)))) (PreH19 : (CoverageProfile queries n frequencies )) (PreH20 : (Permutation frequencies frequencies_sorted )) (PreH21 : (increasing frequencies_sorted )) (PreH22 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k frequencies_sorted 0)) /\ ((Znth k frequencies_sorted 0) <= q)))),
  ((( &( "answer" ) )) # Int64  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "diff" ) )) # Ptr  |-> diff)
  **  (Int64Array.full a n values_sorted )
  **  (IntArray.full left q lefts )
  **  (IntArray.full right q rights )
  **  (Int64Array.full diff (n + 1 ) ((@app Z) (frequencies_sorted) (tail)) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_18 :=
forall (values: (@list Z)) (queries: (@list (Z * Z))) (lefts: (@list Z)) (rights: (@list Z)) (a: Z) (n: Z) (left: Z) (right: Z) (q: Z) (values_sorted: (@list Z)) (frequencies: (@list Z)) (frequencies_sorted: (@list Z)) (tail: (@list Z)) (diff: Z)  `(Inhabited (Z * Z)) (PreH1 : (diff <> 0)) (PreH2 : (n = ((@Zlength Z) (values)))) (PreH3 : (q = ((@Zlength (Z * Z)) (queries)))) (PreH4 : (((@Zlength Z) (lefts)) = q)) (PreH5 : (((@Zlength Z) (rights)) = q)) (PreH6 : (1 <= n)) (PreH7 : (n <= 200000)) (PreH8 : (1 <= q)) (PreH9 : (q <= 200000)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 200000)))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < q)) -> (((0 <= ((@fst Z Z) ((Znth k queries inhabitant)))) /\ (((@fst Z Z) ((Znth k queries inhabitant))) <= ((@snd Z Z) ((Znth k queries inhabitant))))) /\ (((@snd Z Z) ((Znth k queries inhabitant))) < n)))) (PreH12 : (((@Zlength Z) (values_sorted)) = n)) (PreH13 : (((@Zlength Z) (frequencies)) = n)) (PreH14 : (((@Zlength Z) (frequencies_sorted)) = n)) (PreH15 : (((@Zlength Z) (tail)) = 1)) (PreH16 : (Permutation values values_sorted )) (PreH17 : (increasing values_sorted )) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values_sorted 0)) /\ ((Znth k values_sorted 0) <= 200000)))) (PreH19 : (CoverageProfile queries n frequencies )) (PreH20 : (Permutation frequencies frequencies_sorted )) (PreH21 : (increasing frequencies_sorted )) (PreH22 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k frequencies_sorted 0)) /\ ((Znth k frequencies_sorted 0) <= q)))),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "answer" ) )) # Int64  |-> 0)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "diff" ) )) # Ptr  |-> diff)
  **  (Int64Array.full a n values_sorted )
  **  (IntArray.full left q lefts )
  **  (IntArray.full right q rights )
  **  (Int64Array.full diff (n + 1 ) ((@app Z) (frequencies_sorted) (tail)) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_19 :=
forall (values: (@list Z)) (queries: (@list (Z * Z))) (lefts: (@list Z)) (rights: (@list Z)) (a: Z) (n: Z) (left: Z) (right: Z) (q: Z) (values_sorted: (@list Z)) (frequencies: (@list Z)) (frequencies_sorted: (@list Z)) (tail: (@list Z)) (diff: Z) (i: Z) (answer: Z)  `(Inhabited (Z * Z)) (PreH1 : (i < n)) (PreH2 : (diff <> 0)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (q = ((@Zlength (Z * Z)) (queries)))) (PreH5 : (((@Zlength Z) (lefts)) = q)) (PreH6 : (((@Zlength Z) (rights)) = q)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (1 <= q)) (PreH10 : (q <= 200000)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 200000)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < q)) -> (((0 <= ((@fst Z Z) ((Znth k queries inhabitant)))) /\ (((@fst Z Z) ((Znth k queries inhabitant))) <= ((@snd Z Z) ((Znth k queries inhabitant))))) /\ (((@snd Z Z) ((Znth k queries inhabitant))) < n)))) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : (((@Zlength Z) (values_sorted)) = n)) (PreH16 : (((@Zlength Z) (frequencies)) = n)) (PreH17 : (((@Zlength Z) (frequencies_sorted)) = n)) (PreH18 : (((@Zlength Z) (tail)) = 1)) (PreH19 : (Permutation values values_sorted )) (PreH20 : (increasing values_sorted )) (PreH21 : (CoverageProfile queries n frequencies )) (PreH22 : (Permutation frequencies frequencies_sorted )) (PreH23 : (increasing frequencies_sorted )) (PreH24 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values_sorted 0)) /\ ((Znth k values_sorted 0) <= 200000)))) (PreH25 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k frequencies_sorted 0)) /\ ((Znth k frequencies_sorted 0) <= q)))) (PreH26 : (0 <= answer)) (PreH27 : (answer <= ((i * 200000 ) * q ))) (PreH28 : (DotProductPrefix values_sorted frequencies_sorted i answer )),
  (Int64Array.full diff (n + 1 ) ((@app Z) (frequencies_sorted) (tail)) )
  **  (Int64Array.full a n values_sorted )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "diff" ) )) # Ptr  |-> diff)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "answer" ) )) # Int64  |-> (answer + ((Znth i values_sorted 0) * (Znth i ((@app Z) (frequencies_sorted) (tail)) 0) ) ))
  **  (IntArray.full left q lefts )
  **  (IntArray.full right q rights )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_20 :=
forall (values: (@list Z)) (queries: (@list (Z * Z))) (lefts: (@list Z)) (rights: (@list Z)) (a: Z) (n: Z) (left: Z) (right: Z) (q: Z) (values_sorted: (@list Z)) (frequencies: (@list Z)) (frequencies_sorted: (@list Z)) (tail: (@list Z)) (diff: Z) (i: Z) (answer: Z)  `(Inhabited (Z * Z)) (PreH1 : (i < n)) (PreH2 : (diff <> 0)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (q = ((@Zlength (Z * Z)) (queries)))) (PreH5 : (((@Zlength Z) (lefts)) = q)) (PreH6 : (((@Zlength Z) (rights)) = q)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (1 <= q)) (PreH10 : (q <= 200000)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 200000)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < q)) -> (((0 <= ((@fst Z Z) ((Znth k queries inhabitant)))) /\ (((@fst Z Z) ((Znth k queries inhabitant))) <= ((@snd Z Z) ((Znth k queries inhabitant))))) /\ (((@snd Z Z) ((Znth k queries inhabitant))) < n)))) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : (((@Zlength Z) (values_sorted)) = n)) (PreH16 : (((@Zlength Z) (frequencies)) = n)) (PreH17 : (((@Zlength Z) (frequencies_sorted)) = n)) (PreH18 : (((@Zlength Z) (tail)) = 1)) (PreH19 : (Permutation values values_sorted )) (PreH20 : (increasing values_sorted )) (PreH21 : (CoverageProfile queries n frequencies )) (PreH22 : (Permutation frequencies frequencies_sorted )) (PreH23 : (increasing frequencies_sorted )) (PreH24 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values_sorted 0)) /\ ((Znth k values_sorted 0) <= 200000)))) (PreH25 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k frequencies_sorted 0)) /\ ((Znth k frequencies_sorted 0) <= q)))) (PreH26 : (0 <= answer)) (PreH27 : (answer <= ((i * 200000 ) * q ))) (PreH28 : (DotProductPrefix values_sorted frequencies_sorted i answer )),
  (Int64Array.full diff (n + 1 ) ((@app Z) (frequencies_sorted) (tail)) )
  **  (Int64Array.full a n values_sorted )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "diff" ) )) # Ptr  |-> diff)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "answer" ) )) # Int64  |-> (answer + ((Znth i values_sorted 0) * (Znth i ((@app Z) (frequencies_sorted) (tail)) 0) ) ))
  **  (IntArray.full left q lefts )
  **  (IntArray.full right q rights )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_21 :=
(
forall (values: (@list Z)) (queries: (@list (Z * Z))) (lefts: (@list Z)) (rights: (@list Z)) (a: Z) (n: Z) (left: Z) (right: Z) (q: Z) (values_sorted: (@list Z)) (frequencies: (@list Z)) (frequencies_sorted: (@list Z)) (tail: (@list Z)) (diff: Z) (i: Z) (answer: Z)  `(Inhabited (Z * Z)) (PreH1 : (i < n)) (PreH2 : (diff <> 0)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (q = ((@Zlength (Z * Z)) (queries)))) (PreH5 : (((@Zlength Z) (lefts)) = q)) (PreH6 : (((@Zlength Z) (rights)) = q)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (1 <= q)) (PreH10 : (q <= 200000)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 200000)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < q)) -> (((0 <= ((@fst Z Z) ((Znth k queries inhabitant)))) /\ (((@fst Z Z) ((Znth k queries inhabitant))) <= ((@snd Z Z) ((Znth k queries inhabitant))))) /\ (((@snd Z Z) ((Znth k queries inhabitant))) < n)))) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : (((@Zlength Z) (values_sorted)) = n)) (PreH16 : (((@Zlength Z) (frequencies)) = n)) (PreH17 : (((@Zlength Z) (frequencies_sorted)) = n)) (PreH18 : (((@Zlength Z) (tail)) = 1)) (PreH19 : (Permutation values values_sorted )) (PreH20 : (increasing values_sorted )) (PreH21 : (CoverageProfile queries n frequencies )) (PreH22 : (Permutation frequencies frequencies_sorted )) (PreH23 : (increasing frequencies_sorted )) (PreH24 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values_sorted 0)) /\ ((Znth k values_sorted 0) <= 200000)))) (PreH25 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k frequencies_sorted 0)) /\ ((Znth k frequencies_sorted 0) <= q)))) (PreH26 : (0 <= answer)) (PreH27 : (answer <= ((i * 200000 ) * q ))) (PreH28 : (DotProductPrefix values_sorted frequencies_sorted i answer )),
  (Int64Array.full diff (n + 1 ) ((@app Z) (frequencies_sorted) (tail)) )
  **  (Int64Array.full a n values_sorted )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "diff" ) )) # Ptr  |-> diff)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "answer" ) )) # Int64  |-> answer)
  **  (IntArray.full left q lefts )
  **  (IntArray.full right q rights )
|--
  “ ((answer + ((Znth i values_sorted 0) * (Znth i ((@app Z) (frequencies_sorted) (tail)) 0) ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (answer + ((Znth i values_sorted 0) * (Znth i ((@app Z) (frequencies_sorted) (tail)) 0) ) )) ”
) \/
(
forall (values: (@list Z)) (queries: (@list (Z * Z))) (lefts: (@list Z)) (rights: (@list Z)) (a: Z) (n: Z) (left: Z) (right: Z) (q: Z) (values_sorted: (@list Z)) (frequencies: (@list Z)) (frequencies_sorted: (@list Z)) (tail: (@list Z)) (diff: Z) (i: Z) (answer: Z)  `(Inhabited (Z * Z)) (PreH1 : (i < n)) (PreH2 : (diff <> 0)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (q = ((@Zlength (Z * Z)) (queries)))) (PreH5 : (((@Zlength Z) (lefts)) = q)) (PreH6 : (((@Zlength Z) (rights)) = q)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (1 <= q)) (PreH10 : (q <= 200000)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 200000)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < q)) -> (((0 <= ((@fst Z Z) ((Znth k queries inhabitant)))) /\ (((@fst Z Z) ((Znth k queries inhabitant))) <= ((@snd Z Z) ((Znth k queries inhabitant))))) /\ (((@snd Z Z) ((Znth k queries inhabitant))) < n)))) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : (((@Zlength Z) (values_sorted)) = n)) (PreH16 : (((@Zlength Z) (frequencies)) = n)) (PreH17 : (((@Zlength Z) (frequencies_sorted)) = n)) (PreH18 : (((@Zlength Z) (tail)) = 1)) (PreH19 : (Permutation values values_sorted )) (PreH20 : (increasing values_sorted )) (PreH21 : (CoverageProfile queries n frequencies )) (PreH22 : (Permutation frequencies frequencies_sorted )) (PreH23 : (increasing frequencies_sorted )) (PreH24 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values_sorted 0)) /\ ((Znth k values_sorted 0) <= 200000)))) (PreH25 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k frequencies_sorted 0)) /\ ((Znth k frequencies_sorted 0) <= q)))) (PreH26 : (0 <= answer)) (PreH27 : (answer <= ((i * 200000 ) * q ))) (PreH28 : (DotProductPrefix values_sorted frequencies_sorted i answer )),
  (Int64Array.full diff (n + 1 ) ((@app Z) (frequencies_sorted) (tail)) )
  **  (Int64Array.full a n values_sorted )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "diff" ) )) # Ptr  |-> diff)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "answer" ) )) # Int64  |-> answer)
  **  (IntArray.full left q lefts )
  **  (IntArray.full right q rights )
|--
  “ ((answer + ((Znth i values_sorted 0) * (Znth i ((@app Z) (frequencies_sorted) (tail)) 0) ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (answer + ((Znth i values_sorted 0) * (Znth i ((@app Z) (frequencies_sorted) (tail)) 0) ) )) ”
).

Definition solver_safety_wit_21_split_goal_1 :=
forall (values: (@list Z)) (queries: (@list (Z * Z))) (lefts: (@list Z)) (rights: (@list Z)) (a: Z) (n: Z) (left: Z) (right: Z) (q: Z) (values_sorted: (@list Z)) (frequencies: (@list Z)) (frequencies_sorted: (@list Z)) (tail: (@list Z)) (diff: Z) (i: Z) (answer: Z)  `(Inhabited (Z * Z)) (PreH1 : (i < n)) (PreH2 : (diff <> 0)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (q = ((@Zlength (Z * Z)) (queries)))) (PreH5 : (((@Zlength Z) (lefts)) = q)) (PreH6 : (((@Zlength Z) (rights)) = q)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (1 <= q)) (PreH10 : (q <= 200000)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 200000)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < q)) -> (((0 <= ((@fst Z Z) ((Znth k queries inhabitant)))) /\ (((@fst Z Z) ((Znth k queries inhabitant))) <= ((@snd Z Z) ((Znth k queries inhabitant))))) /\ (((@snd Z Z) ((Znth k queries inhabitant))) < n)))) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : (((@Zlength Z) (values_sorted)) = n)) (PreH16 : (((@Zlength Z) (frequencies)) = n)) (PreH17 : (((@Zlength Z) (frequencies_sorted)) = n)) (PreH18 : (((@Zlength Z) (tail)) = 1)) (PreH19 : (Permutation values values_sorted )) (PreH20 : (increasing values_sorted )) (PreH21 : (CoverageProfile queries n frequencies )) (PreH22 : (Permutation frequencies frequencies_sorted )) (PreH23 : (increasing frequencies_sorted )) (PreH24 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values_sorted 0)) /\ ((Znth k values_sorted 0) <= 200000)))) (PreH25 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k frequencies_sorted 0)) /\ ((Znth k frequencies_sorted 0) <= q)))) (PreH26 : (0 <= answer)) (PreH27 : (answer <= ((i * 200000 ) * q ))) (PreH28 : (DotProductPrefix values_sorted frequencies_sorted i answer )),
  (Int64Array.full diff (n + 1 ) ((@app Z) (frequencies_sorted) (tail)) )
  **  (Int64Array.full a n values_sorted )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "diff" ) )) # Ptr  |-> diff)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "answer" ) )) # Int64  |-> answer)
  **  (IntArray.full left q lefts )
  **  (IntArray.full right q rights )
|--
  “ ((answer + ((Znth i values_sorted 0) * (Znth i ((@app Z) (frequencies_sorted) (tail)) 0) ) ) <= INT64_MAX) ”
.

Definition solver_safety_wit_21_split_goal_2 :=
forall (values: (@list Z)) (queries: (@list (Z * Z))) (lefts: (@list Z)) (rights: (@list Z)) (a: Z) (n: Z) (left: Z) (right: Z) (q: Z) (values_sorted: (@list Z)) (frequencies: (@list Z)) (frequencies_sorted: (@list Z)) (tail: (@list Z)) (diff: Z) (i: Z) (answer: Z)  `(Inhabited (Z * Z)) (PreH1 : (i < n)) (PreH2 : (diff <> 0)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (q = ((@Zlength (Z * Z)) (queries)))) (PreH5 : (((@Zlength Z) (lefts)) = q)) (PreH6 : (((@Zlength Z) (rights)) = q)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (1 <= q)) (PreH10 : (q <= 200000)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 200000)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < q)) -> (((0 <= ((@fst Z Z) ((Znth k queries inhabitant)))) /\ (((@fst Z Z) ((Znth k queries inhabitant))) <= ((@snd Z Z) ((Znth k queries inhabitant))))) /\ (((@snd Z Z) ((Znth k queries inhabitant))) < n)))) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : (((@Zlength Z) (values_sorted)) = n)) (PreH16 : (((@Zlength Z) (frequencies)) = n)) (PreH17 : (((@Zlength Z) (frequencies_sorted)) = n)) (PreH18 : (((@Zlength Z) (tail)) = 1)) (PreH19 : (Permutation values values_sorted )) (PreH20 : (increasing values_sorted )) (PreH21 : (CoverageProfile queries n frequencies )) (PreH22 : (Permutation frequencies frequencies_sorted )) (PreH23 : (increasing frequencies_sorted )) (PreH24 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values_sorted 0)) /\ ((Znth k values_sorted 0) <= 200000)))) (PreH25 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k frequencies_sorted 0)) /\ ((Znth k frequencies_sorted 0) <= q)))) (PreH26 : (0 <= answer)) (PreH27 : (answer <= ((i * 200000 ) * q ))) (PreH28 : (DotProductPrefix values_sorted frequencies_sorted i answer )),
  (Int64Array.full diff (n + 1 ) ((@app Z) (frequencies_sorted) (tail)) )
  **  (Int64Array.full a n values_sorted )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "diff" ) )) # Ptr  |-> diff)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "answer" ) )) # Int64  |-> answer)
  **  (IntArray.full left q lefts )
  **  (IntArray.full right q rights )
|--
  “ ((INT64_MIN) <= (answer + ((Znth i values_sorted 0) * (Znth i ((@app Z) (frequencies_sorted) (tail)) 0) ) )) ”
.

Definition solver_safety_wit_22 :=
(
forall (values: (@list Z)) (queries: (@list (Z * Z))) (lefts: (@list Z)) (rights: (@list Z)) (a: Z) (n: Z) (left: Z) (right: Z) (q: Z) (values_sorted: (@list Z)) (frequencies: (@list Z)) (frequencies_sorted: (@list Z)) (tail: (@list Z)) (diff: Z) (i: Z) (answer: Z)  `(Inhabited (Z * Z)) (PreH1 : (i < n)) (PreH2 : (diff <> 0)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (q = ((@Zlength (Z * Z)) (queries)))) (PreH5 : (((@Zlength Z) (lefts)) = q)) (PreH6 : (((@Zlength Z) (rights)) = q)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (1 <= q)) (PreH10 : (q <= 200000)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 200000)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < q)) -> (((0 <= ((@fst Z Z) ((Znth k queries inhabitant)))) /\ (((@fst Z Z) ((Znth k queries inhabitant))) <= ((@snd Z Z) ((Znth k queries inhabitant))))) /\ (((@snd Z Z) ((Znth k queries inhabitant))) < n)))) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : (((@Zlength Z) (values_sorted)) = n)) (PreH16 : (((@Zlength Z) (frequencies)) = n)) (PreH17 : (((@Zlength Z) (frequencies_sorted)) = n)) (PreH18 : (((@Zlength Z) (tail)) = 1)) (PreH19 : (Permutation values values_sorted )) (PreH20 : (increasing values_sorted )) (PreH21 : (CoverageProfile queries n frequencies )) (PreH22 : (Permutation frequencies frequencies_sorted )) (PreH23 : (increasing frequencies_sorted )) (PreH24 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values_sorted 0)) /\ ((Znth k values_sorted 0) <= 200000)))) (PreH25 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k frequencies_sorted 0)) /\ ((Znth k frequencies_sorted 0) <= q)))) (PreH26 : (0 <= answer)) (PreH27 : (answer <= ((i * 200000 ) * q ))) (PreH28 : (DotProductPrefix values_sorted frequencies_sorted i answer )),
  (Int64Array.full diff (n + 1 ) ((@app Z) (frequencies_sorted) (tail)) )
  **  (Int64Array.full a n values_sorted )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "diff" ) )) # Ptr  |-> diff)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "answer" ) )) # Int64  |-> answer)
  **  (IntArray.full left q lefts )
  **  (IntArray.full right q rights )
|--
  “ (((Znth i values_sorted 0) * (Znth i ((@app Z) (frequencies_sorted) (tail)) 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth i values_sorted 0) * (Znth i ((@app Z) (frequencies_sorted) (tail)) 0) )) ”
) \/
(
forall (values: (@list Z)) (queries: (@list (Z * Z))) (lefts: (@list Z)) (rights: (@list Z)) (a: Z) (n: Z) (left: Z) (right: Z) (q: Z) (values_sorted: (@list Z)) (frequencies: (@list Z)) (frequencies_sorted: (@list Z)) (tail: (@list Z)) (diff: Z) (i: Z) (answer: Z)  `(Inhabited (Z * Z)) (PreH1 : (i < n)) (PreH2 : (diff <> 0)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (q = ((@Zlength (Z * Z)) (queries)))) (PreH5 : (((@Zlength Z) (lefts)) = q)) (PreH6 : (((@Zlength Z) (rights)) = q)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (1 <= q)) (PreH10 : (q <= 200000)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 200000)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < q)) -> (((0 <= ((@fst Z Z) ((Znth k queries inhabitant)))) /\ (((@fst Z Z) ((Znth k queries inhabitant))) <= ((@snd Z Z) ((Znth k queries inhabitant))))) /\ (((@snd Z Z) ((Znth k queries inhabitant))) < n)))) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : (((@Zlength Z) (values_sorted)) = n)) (PreH16 : (((@Zlength Z) (frequencies)) = n)) (PreH17 : (((@Zlength Z) (frequencies_sorted)) = n)) (PreH18 : (((@Zlength Z) (tail)) = 1)) (PreH19 : (Permutation values values_sorted )) (PreH20 : (increasing values_sorted )) (PreH21 : (CoverageProfile queries n frequencies )) (PreH22 : (Permutation frequencies frequencies_sorted )) (PreH23 : (increasing frequencies_sorted )) (PreH24 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values_sorted 0)) /\ ((Znth k values_sorted 0) <= 200000)))) (PreH25 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k frequencies_sorted 0)) /\ ((Znth k frequencies_sorted 0) <= q)))) (PreH26 : (0 <= answer)) (PreH27 : (answer <= ((i * 200000 ) * q ))) (PreH28 : (DotProductPrefix values_sorted frequencies_sorted i answer )),
  (Int64Array.full diff (n + 1 ) ((@app Z) (frequencies_sorted) (tail)) )
  **  (Int64Array.full a n values_sorted )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "diff" ) )) # Ptr  |-> diff)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "answer" ) )) # Int64  |-> answer)
  **  (IntArray.full left q lefts )
  **  (IntArray.full right q rights )
|--
  “ (((Znth i values_sorted 0) * (Znth i ((@app Z) (frequencies_sorted) (tail)) 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth i values_sorted 0) * (Znth i ((@app Z) (frequencies_sorted) (tail)) 0) )) ”
).

Definition solver_safety_wit_22_split_goal_1 :=
forall (values: (@list Z)) (queries: (@list (Z * Z))) (lefts: (@list Z)) (rights: (@list Z)) (a: Z) (n: Z) (left: Z) (right: Z) (q: Z) (values_sorted: (@list Z)) (frequencies: (@list Z)) (frequencies_sorted: (@list Z)) (tail: (@list Z)) (diff: Z) (i: Z) (answer: Z)  `(Inhabited (Z * Z)) (PreH1 : (i < n)) (PreH2 : (diff <> 0)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (q = ((@Zlength (Z * Z)) (queries)))) (PreH5 : (((@Zlength Z) (lefts)) = q)) (PreH6 : (((@Zlength Z) (rights)) = q)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (1 <= q)) (PreH10 : (q <= 200000)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 200000)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < q)) -> (((0 <= ((@fst Z Z) ((Znth k queries inhabitant)))) /\ (((@fst Z Z) ((Znth k queries inhabitant))) <= ((@snd Z Z) ((Znth k queries inhabitant))))) /\ (((@snd Z Z) ((Znth k queries inhabitant))) < n)))) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : (((@Zlength Z) (values_sorted)) = n)) (PreH16 : (((@Zlength Z) (frequencies)) = n)) (PreH17 : (((@Zlength Z) (frequencies_sorted)) = n)) (PreH18 : (((@Zlength Z) (tail)) = 1)) (PreH19 : (Permutation values values_sorted )) (PreH20 : (increasing values_sorted )) (PreH21 : (CoverageProfile queries n frequencies )) (PreH22 : (Permutation frequencies frequencies_sorted )) (PreH23 : (increasing frequencies_sorted )) (PreH24 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values_sorted 0)) /\ ((Znth k values_sorted 0) <= 200000)))) (PreH25 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k frequencies_sorted 0)) /\ ((Znth k frequencies_sorted 0) <= q)))) (PreH26 : (0 <= answer)) (PreH27 : (answer <= ((i * 200000 ) * q ))) (PreH28 : (DotProductPrefix values_sorted frequencies_sorted i answer )),
  (Int64Array.full diff (n + 1 ) ((@app Z) (frequencies_sorted) (tail)) )
  **  (Int64Array.full a n values_sorted )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "diff" ) )) # Ptr  |-> diff)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "answer" ) )) # Int64  |-> answer)
  **  (IntArray.full left q lefts )
  **  (IntArray.full right q rights )
|--
  “ (((Znth i values_sorted 0) * (Znth i ((@app Z) (frequencies_sorted) (tail)) 0) ) <= INT64_MAX) ”
.

Definition solver_safety_wit_22_split_goal_2 :=
forall (values: (@list Z)) (queries: (@list (Z * Z))) (lefts: (@list Z)) (rights: (@list Z)) (a: Z) (n: Z) (left: Z) (right: Z) (q: Z) (values_sorted: (@list Z)) (frequencies: (@list Z)) (frequencies_sorted: (@list Z)) (tail: (@list Z)) (diff: Z) (i: Z) (answer: Z)  `(Inhabited (Z * Z)) (PreH1 : (i < n)) (PreH2 : (diff <> 0)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (q = ((@Zlength (Z * Z)) (queries)))) (PreH5 : (((@Zlength Z) (lefts)) = q)) (PreH6 : (((@Zlength Z) (rights)) = q)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (1 <= q)) (PreH10 : (q <= 200000)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 200000)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < q)) -> (((0 <= ((@fst Z Z) ((Znth k queries inhabitant)))) /\ (((@fst Z Z) ((Znth k queries inhabitant))) <= ((@snd Z Z) ((Znth k queries inhabitant))))) /\ (((@snd Z Z) ((Znth k queries inhabitant))) < n)))) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : (((@Zlength Z) (values_sorted)) = n)) (PreH16 : (((@Zlength Z) (frequencies)) = n)) (PreH17 : (((@Zlength Z) (frequencies_sorted)) = n)) (PreH18 : (((@Zlength Z) (tail)) = 1)) (PreH19 : (Permutation values values_sorted )) (PreH20 : (increasing values_sorted )) (PreH21 : (CoverageProfile queries n frequencies )) (PreH22 : (Permutation frequencies frequencies_sorted )) (PreH23 : (increasing frequencies_sorted )) (PreH24 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values_sorted 0)) /\ ((Znth k values_sorted 0) <= 200000)))) (PreH25 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k frequencies_sorted 0)) /\ ((Znth k frequencies_sorted 0) <= q)))) (PreH26 : (0 <= answer)) (PreH27 : (answer <= ((i * 200000 ) * q ))) (PreH28 : (DotProductPrefix values_sorted frequencies_sorted i answer )),
  (Int64Array.full diff (n + 1 ) ((@app Z) (frequencies_sorted) (tail)) )
  **  (Int64Array.full a n values_sorted )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "diff" ) )) # Ptr  |-> diff)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "answer" ) )) # Int64  |-> answer)
  **  (IntArray.full left q lefts )
  **  (IntArray.full right q rights )
|--
  “ ((INT64_MIN) <= ((Znth i values_sorted 0) * (Znth i ((@app Z) (frequencies_sorted) (tail)) 0) )) ”
.

Definition solver_entail_wit_1 :=
(
forall (values: (@list Z)) (queries: (@list (Z * Z))) (lefts: (@list Z)) (rights: (@list Z)) (a: Z) (n: Z) (left: Z) (right: Z) (q: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval <> 0)) (PreH2 : (1 <= ((@Zlength Z) (values)))) (PreH3 : (((@Zlength Z) (values)) <= 200000)) (PreH4 : (1 <= ((@Zlength (Z * Z)) (queries)))) (PreH5 : (((@Zlength (Z * Z)) (queries)) <= 200000)) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (values)))) -> ((1 <= (Znth i values 0)) /\ ((Znth i values 0) <= 200000)))) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength (Z * Z)) (queries)))) -> (((0 <= ((@fst Z Z) ((Znth i queries inhabitant)))) /\ (((@fst Z Z) ((Znth i queries inhabitant))) <= ((@snd Z Z) ((Znth i queries inhabitant))))) /\ (((@snd Z Z) ((Znth i queries inhabitant))) < ((@Zlength Z) (values)))))) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : (q = ((@Zlength (Z * Z)) (queries)))) (PreH10 : (((@Zlength Z) (lefts)) = q)) (PreH11 : (((@Zlength Z) (rights)) = q)) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < q)) -> ((((@fst Z Z) ((Znth i queries inhabitant))) = ((Znth i lefts 0) - 1 )) /\ (((@snd Z Z) ((Znth i queries inhabitant))) = ((Znth i rights 0) - 1 ))))),
  (Int64Array.full retval (n + 1 ) ((@repeat_Z Z) (0) ((n + 1 ))) )
  **  (Int64Array.full a n values )
  **  (IntArray.full left q lefts )
  **  (IntArray.full right q rights )
|--
  EX (diff_data: (@list Z)) ,
  “ (retval <> 0) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (q = ((@Zlength (Z * Z)) (queries))) ”
  &&  “ (((@Zlength Z) (lefts)) = q) ”
  &&  “ (((@Zlength Z) (rights)) = q) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= q) ”
  &&  “ (q <= 200000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 200000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < q)) -> (((0 <= ((@fst Z Z) ((Znth k queries inhabitant)))) /\ (((@fst Z Z) ((Znth k queries inhabitant))) <= ((@snd Z Z) ((Znth k queries inhabitant))))) /\ (((@snd Z Z) ((Znth k queries inhabitant))) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < q)) -> ((((@fst Z Z) ((Znth k queries inhabitant))) = ((Znth k lefts 0) - 1 )) /\ (((@snd Z Z) ((Znth k queries inhabitant))) = ((Znth k rights 0) - 1 )))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= q) ”
  &&  “ (DifferencePrefix queries n 0 diff_data ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-0) <= (Znth k diff_data 0)) /\ ((Znth k diff_data 0) <= 0))) ”
  &&  (Int64Array.full a n values )
  **  (IntArray.full left q lefts )
  **  (IntArray.full right q rights )
  **  (Int64Array.full retval (n + 1 ) diff_data )
) \/
(
forall (values: (@list Z)) (queries: (@list (Z * Z))) (lefts: (@list Z)) (rights: (@list Z)) (n: Z) (q: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval <> 0)) (PreH2 : (1 <= ((@Zlength Z) (values)))) (PreH3 : (((@Zlength Z) (values)) <= 200000)) (PreH4 : (1 <= ((@Zlength (Z * Z)) (queries)))) (PreH5 : (((@Zlength (Z * Z)) (queries)) <= 200000)) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (values)))) -> ((1 <= (Znth i values 0)) /\ ((Znth i values 0) <= 200000)))) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength (Z * Z)) (queries)))) -> (((0 <= ((@fst Z Z) ((Znth i queries inhabitant)))) /\ (((@fst Z Z) ((Znth i queries inhabitant))) <= ((@snd Z Z) ((Znth i queries inhabitant))))) /\ (((@snd Z Z) ((Znth i queries inhabitant))) < ((@Zlength Z) (values)))))) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : (q = ((@Zlength (Z * Z)) (queries)))) (PreH10 : (((@Zlength Z) (lefts)) = q)) (PreH11 : (((@Zlength Z) (rights)) = q)) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < q)) -> ((((@fst Z Z) ((Znth i queries inhabitant))) = ((Znth i lefts 0) - 1 )) /\ (((@snd Z Z) ((Znth i queries inhabitant))) = ((Znth i rights 0) - 1 ))))),
  TT && emp 
|--
  “ forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-0) <= (Znth k ((@repeat_Z Z) (0) ((n + 1 ))) 0)) /\ ((Znth k ((@repeat_Z Z) (0) ((n + 1 ))) 0) <= 0))) ”
  &&  “ (DifferencePrefix queries n 0 ((@repeat_Z Z) (0) ((n + 1 ))) ) ”
  &&  emp
).

Definition solver_entail_wit_1_split_goal_1 :=
forall (values: (@list Z)) (queries: (@list (Z * Z))) (lefts: (@list Z)) (rights: (@list Z)) (n: Z) (q: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval <> 0)) (PreH2 : (1 <= ((@Zlength Z) (values)))) (PreH3 : (((@Zlength Z) (values)) <= 200000)) (PreH4 : (1 <= ((@Zlength (Z * Z)) (queries)))) (PreH5 : (((@Zlength (Z * Z)) (queries)) <= 200000)) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (values)))) -> ((1 <= (Znth i values 0)) /\ ((Znth i values 0) <= 200000)))) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength (Z * Z)) (queries)))) -> (((0 <= ((@fst Z Z) ((Znth i queries inhabitant)))) /\ (((@fst Z Z) ((Znth i queries inhabitant))) <= ((@snd Z Z) ((Znth i queries inhabitant))))) /\ (((@snd Z Z) ((Znth i queries inhabitant))) < ((@Zlength Z) (values)))))) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : (q = ((@Zlength (Z * Z)) (queries)))) (PreH10 : (((@Zlength Z) (lefts)) = q)) (PreH11 : (((@Zlength Z) (rights)) = q)) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < q)) -> ((((@fst Z Z) ((Znth i queries inhabitant))) = ((Znth i lefts 0) - 1 )) /\ (((@snd Z Z) ((Znth i queries inhabitant))) = ((Znth i rights 0) - 1 ))))),
  forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-0) <= (Znth k ((@repeat_Z Z) (0) ((n + 1 ))) 0)) /\ ((Znth k ((@repeat_Z Z) (0) ((n + 1 ))) 0) <= 0)))
.

Definition solver_entail_wit_1_split_goal_2 :=
forall (values: (@list Z)) (queries: (@list (Z * Z))) (lefts: (@list Z)) (rights: (@list Z)) (n: Z) (q: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval <> 0)) (PreH2 : (1 <= ((@Zlength Z) (values)))) (PreH3 : (((@Zlength Z) (values)) <= 200000)) (PreH4 : (1 <= ((@Zlength (Z * Z)) (queries)))) (PreH5 : (((@Zlength (Z * Z)) (queries)) <= 200000)) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (values)))) -> ((1 <= (Znth i values 0)) /\ ((Znth i values 0) <= 200000)))) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength (Z * Z)) (queries)))) -> (((0 <= ((@fst Z Z) ((Znth i queries inhabitant)))) /\ (((@fst Z Z) ((Znth i queries inhabitant))) <= ((@snd Z Z) ((Znth i queries inhabitant))))) /\ (((@snd Z Z) ((Znth i queries inhabitant))) < ((@Zlength Z) (values)))))) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : (q = ((@Zlength (Z * Z)) (queries)))) (PreH10 : (((@Zlength Z) (lefts)) = q)) (PreH11 : (((@Zlength Z) (rights)) = q)) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < q)) -> ((((@fst Z Z) ((Znth i queries inhabitant))) = ((Znth i lefts 0) - 1 )) /\ (((@snd Z Z) ((Znth i queries inhabitant))) = ((Znth i rights 0) - 1 ))))),
  (DifferencePrefix queries n 0 ((@repeat_Z Z) (0) ((n + 1 ))) )
.

Definition solver_entail_wit_2 :=
(
forall (values: (@list Z)) (queries: (@list (Z * Z))) (lefts: (@list Z)) (rights: (@list Z)) (a: Z) (n: Z) (left: Z) (right: Z) (q: Z) (diff_data: (@list Z)) (diff: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : (i < q)) (PreH2 : (diff <> 0)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (q = ((@Zlength (Z * Z)) (queries)))) (PreH5 : (((@Zlength Z) (lefts)) = q)) (PreH6 : (((@Zlength Z) (rights)) = q)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (1 <= q)) (PreH10 : (q <= 200000)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 200000)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < q)) -> (((0 <= ((@fst Z Z) ((Znth k queries inhabitant)))) /\ (((@fst Z Z) ((Znth k queries inhabitant))) <= ((@snd Z Z) ((Znth k queries inhabitant))))) /\ (((@snd Z Z) ((Znth k queries inhabitant))) < n)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < q)) -> ((((@fst Z Z) ((Znth k queries inhabitant))) = ((Znth k lefts 0) - 1 )) /\ (((@snd Z Z) ((Znth k queries inhabitant))) = ((Znth k rights 0) - 1 ))))) (PreH14 : (0 <= i)) (PreH15 : (i <= q)) (PreH16 : (DifferencePrefix queries n i diff_data )) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-i) <= (Znth k diff_data 0)) /\ ((Znth k diff_data 0) <= i)))),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "diff" ) )) # Ptr  |-> diff)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full a n values )
  **  (IntArray.full left q lefts )
  **  (IntArray.full right q rights )
  **  (Int64Array.full diff (n + 1 ) diff_data )
|--
  “ (0 <= ((Znth i lefts 0) - 1 )) ”
  &&  “ (((Znth i lefts 0) - 1 ) < n) ”
  &&  “ (0 <= (Znth i rights 0)) ”
  &&  “ ((Znth i rights 0) <= n) ”
  &&  “ (q <= INT_MAX) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (q >= INT_MIN) ”
  &&  “ (n >= INT_MIN) ”
  &&  “ (i < q) ”
  &&  “ (diff <> 0) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (q = ((@Zlength (Z * Z)) (queries))) ”
  &&  “ (((@Zlength Z) (lefts)) = q) ”
  &&  “ (((@Zlength Z) (rights)) = q) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= q) ”
  &&  “ (q <= 200000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 200000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < q)) -> (((0 <= ((@fst Z Z) ((Znth k queries inhabitant)))) /\ (((@fst Z Z) ((Znth k queries inhabitant))) <= ((@snd Z Z) ((Znth k queries inhabitant))))) /\ (((@snd Z Z) ((Znth k queries inhabitant))) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < q)) -> ((((@fst Z Z) ((Znth k queries inhabitant))) = ((Znth k lefts 0) - 1 )) /\ (((@snd Z Z) ((Znth k queries inhabitant))) = ((Znth k rights 0) - 1 )))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= q) ”
  &&  “ (DifferencePrefix queries n i diff_data ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-i) <= (Znth k diff_data 0)) /\ ((Znth k diff_data 0) <= i))) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "diff" ) )) # Ptr  |-> diff)
  **  (Int64Array.full a n values )
  **  (IntArray.full left q lefts )
  **  (IntArray.full right q rights )
  **  (Int64Array.full diff (n + 1 ) diff_data )
) \/
(
forall (values: (@list Z)) (queries: (@list (Z * Z))) (lefts: (@list Z)) (rights: (@list Z)) (n: Z) (q: Z) (diff_data: (@list Z)) (diff: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : (i <= INT_MAX)) (PreH2 : (q <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (i >= INT_MIN)) (PreH5 : (q >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (i < q)) (PreH8 : (diff <> 0)) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : (q = ((@Zlength (Z * Z)) (queries)))) (PreH11 : (((@Zlength Z) (lefts)) = q)) (PreH12 : (((@Zlength Z) (rights)) = q)) (PreH13 : (1 <= n)) (PreH14 : (n <= 200000)) (PreH15 : (1 <= q)) (PreH16 : (q <= 200000)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 200000)))) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < q)) -> (((0 <= ((@fst Z Z) ((Znth k queries inhabitant)))) /\ (((@fst Z Z) ((Znth k queries inhabitant))) <= ((@snd Z Z) ((Znth k queries inhabitant))))) /\ (((@snd Z Z) ((Znth k queries inhabitant))) < n)))) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < q)) -> ((((@fst Z Z) ((Znth k queries inhabitant))) = ((Znth k lefts 0) - 1 )) /\ (((@snd Z Z) ((Znth k queries inhabitant))) = ((Znth k rights 0) - 1 ))))) (PreH20 : (0 <= i)) (PreH21 : (i <= q)) (PreH22 : (DifferencePrefix queries n i diff_data )) (PreH23 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-i) <= (Znth k diff_data 0)) /\ ((Znth k diff_data 0) <= i)))),
  TT && emp 
|--
  “ ((Znth i rights 0) <= n) ”
  &&  “ (0 <= (Znth i rights 0)) ”
  &&  “ (((Znth i lefts 0) - 1 ) < n) ”
  &&  “ (0 <= ((Znth i lefts 0) - 1 )) ”
  &&  emp
).

Definition solver_entail_wit_2_split_goal_1 :=
forall (values: (@list Z)) (queries: (@list (Z * Z))) (lefts: (@list Z)) (rights: (@list Z)) (n: Z) (q: Z) (diff_data: (@list Z)) (diff: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : (i <= INT_MAX)) (PreH2 : (q <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (i >= INT_MIN)) (PreH5 : (q >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (i < q)) (PreH8 : (diff <> 0)) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : (q = ((@Zlength (Z * Z)) (queries)))) (PreH11 : (((@Zlength Z) (lefts)) = q)) (PreH12 : (((@Zlength Z) (rights)) = q)) (PreH13 : (1 <= n)) (PreH14 : (n <= 200000)) (PreH15 : (1 <= q)) (PreH16 : (q <= 200000)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 200000)))) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < q)) -> (((0 <= ((@fst Z Z) ((Znth k queries inhabitant)))) /\ (((@fst Z Z) ((Znth k queries inhabitant))) <= ((@snd Z Z) ((Znth k queries inhabitant))))) /\ (((@snd Z Z) ((Znth k queries inhabitant))) < n)))) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < q)) -> ((((@fst Z Z) ((Znth k queries inhabitant))) = ((Znth k lefts 0) - 1 )) /\ (((@snd Z Z) ((Znth k queries inhabitant))) = ((Znth k rights 0) - 1 ))))) (PreH20 : (0 <= i)) (PreH21 : (i <= q)) (PreH22 : (DifferencePrefix queries n i diff_data )) (PreH23 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-i) <= (Znth k diff_data 0)) /\ ((Znth k diff_data 0) <= i)))),
  ((Znth i rights 0) <= n)
.

Definition solver_entail_wit_2_split_goal_2 :=
forall (values: (@list Z)) (queries: (@list (Z * Z))) (lefts: (@list Z)) (rights: (@list Z)) (n: Z) (q: Z) (diff_data: (@list Z)) (diff: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : (i <= INT_MAX)) (PreH2 : (q <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (i >= INT_MIN)) (PreH5 : (q >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (i < q)) (PreH8 : (diff <> 0)) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : (q = ((@Zlength (Z * Z)) (queries)))) (PreH11 : (((@Zlength Z) (lefts)) = q)) (PreH12 : (((@Zlength Z) (rights)) = q)) (PreH13 : (1 <= n)) (PreH14 : (n <= 200000)) (PreH15 : (1 <= q)) (PreH16 : (q <= 200000)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 200000)))) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < q)) -> (((0 <= ((@fst Z Z) ((Znth k queries inhabitant)))) /\ (((@fst Z Z) ((Znth k queries inhabitant))) <= ((@snd Z Z) ((Znth k queries inhabitant))))) /\ (((@snd Z Z) ((Znth k queries inhabitant))) < n)))) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < q)) -> ((((@fst Z Z) ((Znth k queries inhabitant))) = ((Znth k lefts 0) - 1 )) /\ (((@snd Z Z) ((Znth k queries inhabitant))) = ((Znth k rights 0) - 1 ))))) (PreH20 : (0 <= i)) (PreH21 : (i <= q)) (PreH22 : (DifferencePrefix queries n i diff_data )) (PreH23 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-i) <= (Znth k diff_data 0)) /\ ((Znth k diff_data 0) <= i)))),
  (0 <= (Znth i rights 0))
.

Definition solver_entail_wit_2_split_goal_3 :=
forall (values: (@list Z)) (queries: (@list (Z * Z))) (lefts: (@list Z)) (rights: (@list Z)) (n: Z) (q: Z) (diff_data: (@list Z)) (diff: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : (i <= INT_MAX)) (PreH2 : (q <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (i >= INT_MIN)) (PreH5 : (q >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (i < q)) (PreH8 : (diff <> 0)) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : (q = ((@Zlength (Z * Z)) (queries)))) (PreH11 : (((@Zlength Z) (lefts)) = q)) (PreH12 : (((@Zlength Z) (rights)) = q)) (PreH13 : (1 <= n)) (PreH14 : (n <= 200000)) (PreH15 : (1 <= q)) (PreH16 : (q <= 200000)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 200000)))) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < q)) -> (((0 <= ((@fst Z Z) ((Znth k queries inhabitant)))) /\ (((@fst Z Z) ((Znth k queries inhabitant))) <= ((@snd Z Z) ((Znth k queries inhabitant))))) /\ (((@snd Z Z) ((Znth k queries inhabitant))) < n)))) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < q)) -> ((((@fst Z Z) ((Znth k queries inhabitant))) = ((Znth k lefts 0) - 1 )) /\ (((@snd Z Z) ((Znth k queries inhabitant))) = ((Znth k rights 0) - 1 ))))) (PreH20 : (0 <= i)) (PreH21 : (i <= q)) (PreH22 : (DifferencePrefix queries n i diff_data )) (PreH23 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-i) <= (Znth k diff_data 0)) /\ ((Znth k diff_data 0) <= i)))),
  (((Znth i lefts 0) - 1 ) < n)
.

Definition solver_entail_wit_2_split_goal_4 :=
forall (values: (@list Z)) (queries: (@list (Z * Z))) (lefts: (@list Z)) (rights: (@list Z)) (n: Z) (q: Z) (diff_data: (@list Z)) (diff: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : (i <= INT_MAX)) (PreH2 : (q <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (i >= INT_MIN)) (PreH5 : (q >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (i < q)) (PreH8 : (diff <> 0)) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : (q = ((@Zlength (Z * Z)) (queries)))) (PreH11 : (((@Zlength Z) (lefts)) = q)) (PreH12 : (((@Zlength Z) (rights)) = q)) (PreH13 : (1 <= n)) (PreH14 : (n <= 200000)) (PreH15 : (1 <= q)) (PreH16 : (q <= 200000)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 200000)))) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < q)) -> (((0 <= ((@fst Z Z) ((Znth k queries inhabitant)))) /\ (((@fst Z Z) ((Znth k queries inhabitant))) <= ((@snd Z Z) ((Znth k queries inhabitant))))) /\ (((@snd Z Z) ((Znth k queries inhabitant))) < n)))) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < q)) -> ((((@fst Z Z) ((Znth k queries inhabitant))) = ((Znth k lefts 0) - 1 )) /\ (((@snd Z Z) ((Znth k queries inhabitant))) = ((Znth k rights 0) - 1 ))))) (PreH20 : (0 <= i)) (PreH21 : (i <= q)) (PreH22 : (DifferencePrefix queries n i diff_data )) (PreH23 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-i) <= (Znth k diff_data 0)) /\ ((Znth k diff_data 0) <= i)))),
  (0 <= ((Znth i lefts 0) - 1 ))
.

Definition solver_entail_wit_3 :=
(
forall (values: (@list Z)) (queries: (@list (Z * Z))) (lefts: (@list Z)) (rights: (@list Z)) (a: Z) (n: Z) (left: Z) (right: Z) (q: Z) (diff_data: (@list Z)) (diff: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : (0 <= ((Znth i lefts 0) - 1 ))) (PreH2 : (((Znth i lefts 0) - 1 ) < n)) (PreH3 : (0 <= (Znth i rights 0))) (PreH4 : ((Znth i rights 0) <= n)) (PreH5 : (q <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (q >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (i < q)) (PreH10 : (diff <> 0)) (PreH11 : (n = ((@Zlength Z) (values)))) (PreH12 : (q = ((@Zlength (Z * Z)) (queries)))) (PreH13 : (((@Zlength Z) (lefts)) = q)) (PreH14 : (((@Zlength Z) (rights)) = q)) (PreH15 : (1 <= n)) (PreH16 : (n <= 200000)) (PreH17 : (1 <= q)) (PreH18 : (q <= 200000)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 200000)))) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < q)) -> (((0 <= ((@fst Z Z) ((Znth k queries inhabitant)))) /\ (((@fst Z Z) ((Znth k queries inhabitant))) <= ((@snd Z Z) ((Znth k queries inhabitant))))) /\ (((@snd Z Z) ((Znth k queries inhabitant))) < n)))) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < q)) -> ((((@fst Z Z) ((Znth k queries inhabitant))) = ((Znth k lefts 0) - 1 )) /\ (((@snd Z Z) ((Znth k queries inhabitant))) = ((Znth k rights 0) - 1 ))))) (PreH22 : (0 <= i)) (PreH23 : (i <= q)) (PreH24 : (DifferencePrefix queries n i diff_data )) (PreH25 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-i) <= (Znth k diff_data 0)) /\ ((Znth k diff_data 0) <= i)))),
  (Int64Array.full diff (n + 1 ) ((@replace_Znth Z) ((Znth i rights 0)) (((Znth (Znth i rights 0) ((@replace_Znth Z) (((Znth i lefts 0) - 1 )) (((Znth ((Znth i lefts 0) - 1 ) diff_data 0) + 1 )) (diff_data)) 0) - 1 )) (((@replace_Znth Z) (((Znth i lefts 0) - 1 )) (((Znth ((Znth i lefts 0) - 1 ) diff_data 0) + 1 )) (diff_data)))) )
  **  (IntArray.full right q rights )
  **  (IntArray.full left q lefts )
  **  (Int64Array.full a n values )
|--
  EX (diff_data_2: (@list Z)) ,
  “ (diff <> 0) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (q = ((@Zlength (Z * Z)) (queries))) ”
  &&  “ (((@Zlength Z) (lefts)) = q) ”
  &&  “ (((@Zlength Z) (rights)) = q) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= q) ”
  &&  “ (q <= 200000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 200000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < q)) -> (((0 <= ((@fst Z Z) ((Znth k queries inhabitant)))) /\ (((@fst Z Z) ((Znth k queries inhabitant))) <= ((@snd Z Z) ((Znth k queries inhabitant))))) /\ (((@snd Z Z) ((Znth k queries inhabitant))) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < q)) -> ((((@fst Z Z) ((Znth k queries inhabitant))) = ((Znth k lefts 0) - 1 )) /\ (((@snd Z Z) ((Znth k queries inhabitant))) = ((Znth k rights 0) - 1 )))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= q) ”
  &&  “ (DifferencePrefix queries n (i + 1 ) diff_data_2 ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-(i + 1 )) <= (Znth k diff_data_2 0)) /\ ((Znth k diff_data_2 0) <= (i + 1 )))) ”
  &&  (Int64Array.full a n values )
  **  (IntArray.full left q lefts )
  **  (IntArray.full right q rights )
  **  (Int64Array.full diff (n + 1 ) diff_data_2 )
) \/
(
forall (values: (@list Z)) (queries: (@list (Z * Z))) (lefts: (@list Z)) (rights: (@list Z)) (n: Z) (q: Z) (diff_data: (@list Z)) (diff: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : (0 <= ((Znth i lefts 0) - 1 ))) (PreH2 : (((Znth i lefts 0) - 1 ) < n)) (PreH3 : (0 <= (Znth i rights 0))) (PreH4 : ((Znth i rights 0) <= n)) (PreH5 : (q <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (q >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (i < q)) (PreH10 : (diff <> 0)) (PreH11 : (n = ((@Zlength Z) (values)))) (PreH12 : (q = ((@Zlength (Z * Z)) (queries)))) (PreH13 : (((@Zlength Z) (lefts)) = q)) (PreH14 : (((@Zlength Z) (rights)) = q)) (PreH15 : (1 <= n)) (PreH16 : (n <= 200000)) (PreH17 : (1 <= q)) (PreH18 : (q <= 200000)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 200000)))) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < q)) -> (((0 <= ((@fst Z Z) ((Znth k queries inhabitant)))) /\ (((@fst Z Z) ((Znth k queries inhabitant))) <= ((@snd Z Z) ((Znth k queries inhabitant))))) /\ (((@snd Z Z) ((Znth k queries inhabitant))) < n)))) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < q)) -> ((((@fst Z Z) ((Znth k queries inhabitant))) = ((Znth k lefts 0) - 1 )) /\ (((@snd Z Z) ((Znth k queries inhabitant))) = ((Znth k rights 0) - 1 ))))) (PreH22 : (0 <= i)) (PreH23 : (i <= q)) (PreH24 : (DifferencePrefix queries n i diff_data )) (PreH25 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-i) <= (Znth k diff_data 0)) /\ ((Znth k diff_data 0) <= i)))),
  TT && emp 
|--
  “ forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-(i + 1 )) <= (Znth k ((@replace_Znth Z) ((Znth i rights 0)) (((Znth (Znth i rights 0) ((@replace_Znth Z) (((Znth i lefts 0) - 1 )) (((Znth ((Znth i lefts 0) - 1 ) diff_data 0) + 1 )) (diff_data)) 0) - 1 )) (((@replace_Znth Z) (((Znth i lefts 0) - 1 )) (((Znth ((Znth i lefts 0) - 1 ) diff_data 0) + 1 )) (diff_data)))) 0)) /\ ((Znth k ((@replace_Znth Z) ((Znth i rights 0)) (((Znth (Znth i rights 0) ((@replace_Znth Z) (((Znth i lefts 0) - 1 )) (((Znth ((Znth i lefts 0) - 1 ) diff_data 0) + 1 )) (diff_data)) 0) - 1 )) (((@replace_Znth Z) (((Znth i lefts 0) - 1 )) (((Znth ((Znth i lefts 0) - 1 ) diff_data 0) + 1 )) (diff_data)))) 0) <= (i + 1 )))) ”
  &&  “ (DifferencePrefix queries n (i + 1 ) ((@replace_Znth Z) ((Znth i rights 0)) (((Znth (Znth i rights 0) ((@replace_Znth Z) (((Znth i lefts 0) - 1 )) (((Znth ((Znth i lefts 0) - 1 ) diff_data 0) + 1 )) (diff_data)) 0) - 1 )) (((@replace_Znth Z) (((Znth i lefts 0) - 1 )) (((Znth ((Znth i lefts 0) - 1 ) diff_data 0) + 1 )) (diff_data)))) ) ”
  &&  emp
).

Definition solver_entail_wit_3_split_goal_1 :=
forall (values: (@list Z)) (queries: (@list (Z * Z))) (lefts: (@list Z)) (rights: (@list Z)) (n: Z) (q: Z) (diff_data: (@list Z)) (diff: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : (0 <= ((Znth i lefts 0) - 1 ))) (PreH2 : (((Znth i lefts 0) - 1 ) < n)) (PreH3 : (0 <= (Znth i rights 0))) (PreH4 : ((Znth i rights 0) <= n)) (PreH5 : (q <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (q >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (i < q)) (PreH10 : (diff <> 0)) (PreH11 : (n = ((@Zlength Z) (values)))) (PreH12 : (q = ((@Zlength (Z * Z)) (queries)))) (PreH13 : (((@Zlength Z) (lefts)) = q)) (PreH14 : (((@Zlength Z) (rights)) = q)) (PreH15 : (1 <= n)) (PreH16 : (n <= 200000)) (PreH17 : (1 <= q)) (PreH18 : (q <= 200000)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 200000)))) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < q)) -> (((0 <= ((@fst Z Z) ((Znth k queries inhabitant)))) /\ (((@fst Z Z) ((Znth k queries inhabitant))) <= ((@snd Z Z) ((Znth k queries inhabitant))))) /\ (((@snd Z Z) ((Znth k queries inhabitant))) < n)))) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < q)) -> ((((@fst Z Z) ((Znth k queries inhabitant))) = ((Znth k lefts 0) - 1 )) /\ (((@snd Z Z) ((Znth k queries inhabitant))) = ((Znth k rights 0) - 1 ))))) (PreH22 : (0 <= i)) (PreH23 : (i <= q)) (PreH24 : (DifferencePrefix queries n i diff_data )) (PreH25 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-i) <= (Znth k diff_data 0)) /\ ((Znth k diff_data 0) <= i)))),
  forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-(i + 1 )) <= (Znth k ((@replace_Znth Z) ((Znth i rights 0)) (((Znth (Znth i rights 0) ((@replace_Znth Z) (((Znth i lefts 0) - 1 )) (((Znth ((Znth i lefts 0) - 1 ) diff_data 0) + 1 )) (diff_data)) 0) - 1 )) (((@replace_Znth Z) (((Znth i lefts 0) - 1 )) (((Znth ((Znth i lefts 0) - 1 ) diff_data 0) + 1 )) (diff_data)))) 0)) /\ ((Znth k ((@replace_Znth Z) ((Znth i rights 0)) (((Znth (Znth i rights 0) ((@replace_Znth Z) (((Znth i lefts 0) - 1 )) (((Znth ((Znth i lefts 0) - 1 ) diff_data 0) + 1 )) (diff_data)) 0) - 1 )) (((@replace_Znth Z) (((Znth i lefts 0) - 1 )) (((Znth ((Znth i lefts 0) - 1 ) diff_data 0) + 1 )) (diff_data)))) 0) <= (i + 1 ))))
.

Definition solver_entail_wit_3_split_goal_2 :=
forall (values: (@list Z)) (queries: (@list (Z * Z))) (lefts: (@list Z)) (rights: (@list Z)) (n: Z) (q: Z) (diff_data: (@list Z)) (diff: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : (0 <= ((Znth i lefts 0) - 1 ))) (PreH2 : (((Znth i lefts 0) - 1 ) < n)) (PreH3 : (0 <= (Znth i rights 0))) (PreH4 : ((Znth i rights 0) <= n)) (PreH5 : (q <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (q >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (i < q)) (PreH10 : (diff <> 0)) (PreH11 : (n = ((@Zlength Z) (values)))) (PreH12 : (q = ((@Zlength (Z * Z)) (queries)))) (PreH13 : (((@Zlength Z) (lefts)) = q)) (PreH14 : (((@Zlength Z) (rights)) = q)) (PreH15 : (1 <= n)) (PreH16 : (n <= 200000)) (PreH17 : (1 <= q)) (PreH18 : (q <= 200000)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 200000)))) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < q)) -> (((0 <= ((@fst Z Z) ((Znth k queries inhabitant)))) /\ (((@fst Z Z) ((Znth k queries inhabitant))) <= ((@snd Z Z) ((Znth k queries inhabitant))))) /\ (((@snd Z Z) ((Znth k queries inhabitant))) < n)))) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < q)) -> ((((@fst Z Z) ((Znth k queries inhabitant))) = ((Znth k lefts 0) - 1 )) /\ (((@snd Z Z) ((Znth k queries inhabitant))) = ((Znth k rights 0) - 1 ))))) (PreH22 : (0 <= i)) (PreH23 : (i <= q)) (PreH24 : (DifferencePrefix queries n i diff_data )) (PreH25 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-i) <= (Znth k diff_data 0)) /\ ((Znth k diff_data 0) <= i)))),
  (DifferencePrefix queries n (i + 1 ) ((@replace_Znth Z) ((Znth i rights 0)) (((Znth (Znth i rights 0) ((@replace_Znth Z) (((Znth i lefts 0) - 1 )) (((Znth ((Znth i lefts 0) - 1 ) diff_data 0) + 1 )) (diff_data)) 0) - 1 )) (((@replace_Znth Z) (((Znth i lefts 0) - 1 )) (((Znth ((Znth i lefts 0) - 1 ) diff_data 0) + 1 )) (diff_data)))) )
.

Definition solver_entail_wit_4 :=
(
forall (values: (@list Z)) (queries: (@list (Z * Z))) (lefts: (@list Z)) (rights: (@list Z)) (a: Z) (n: Z) (left: Z) (right: Z) (q: Z) (diff_data: (@list Z)) (diff: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : (i >= q)) (PreH2 : (diff <> 0)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (q = ((@Zlength (Z * Z)) (queries)))) (PreH5 : (((@Zlength Z) (lefts)) = q)) (PreH6 : (((@Zlength Z) (rights)) = q)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (1 <= q)) (PreH10 : (q <= 200000)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 200000)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < q)) -> (((0 <= ((@fst Z Z) ((Znth k queries inhabitant)))) /\ (((@fst Z Z) ((Znth k queries inhabitant))) <= ((@snd Z Z) ((Znth k queries inhabitant))))) /\ (((@snd Z Z) ((Znth k queries inhabitant))) < n)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < q)) -> ((((@fst Z Z) ((Znth k queries inhabitant))) = ((Znth k lefts 0) - 1 )) /\ (((@snd Z Z) ((Znth k queries inhabitant))) = ((Znth k rights 0) - 1 ))))) (PreH14 : (0 <= i)) (PreH15 : (i <= q)) (PreH16 : (DifferencePrefix queries n i diff_data )) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-i) <= (Znth k diff_data 0)) /\ ((Znth k diff_data 0) <= i)))),
  (Int64Array.full a n values )
  **  (IntArray.full left q lefts )
  **  (IntArray.full right q rights )
  **  (Int64Array.full diff (n + 1 ) diff_data )
|--
  EX (diff_data_2: (@list Z)) ,
  “ (diff <> 0) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (q = ((@Zlength (Z * Z)) (queries))) ”
  &&  “ (((@Zlength Z) (lefts)) = q) ”
  &&  “ (((@Zlength Z) (rights)) = q) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= q) ”
  &&  “ (q <= 200000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 200000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < q)) -> (((0 <= ((@fst Z Z) ((Znth k queries inhabitant)))) /\ (((@fst Z Z) ((Znth k queries inhabitant))) <= ((@snd Z Z) ((Znth k queries inhabitant))))) /\ (((@snd Z Z) ((Znth k queries inhabitant))) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < q)) -> ((((@fst Z Z) ((Znth k queries inhabitant))) = ((Znth k lefts 0) - 1 )) /\ (((@snd Z Z) ((Znth k queries inhabitant))) = ((Znth k rights 0) - 1 )))) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= n) ”
  &&  “ (CoveragePrefixState queries n 1 diff_data_2 ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-q) <= (Znth k diff_data_2 0)) /\ ((Znth k diff_data_2 0) <= q))) ”
  &&  (Int64Array.full a n values )
  **  (IntArray.full left q lefts )
  **  (IntArray.full right q rights )
  **  (Int64Array.full diff (n + 1 ) diff_data_2 )
) \/
(
forall (values: (@list Z)) (queries: (@list (Z * Z))) (lefts: (@list Z)) (rights: (@list Z)) (n: Z) (q: Z) (diff_data: (@list Z)) (diff: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : (i >= q)) (PreH2 : (diff <> 0)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (q = ((@Zlength (Z * Z)) (queries)))) (PreH5 : (((@Zlength Z) (lefts)) = q)) (PreH6 : (((@Zlength Z) (rights)) = q)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (1 <= q)) (PreH10 : (q <= 200000)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 200000)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < q)) -> (((0 <= ((@fst Z Z) ((Znth k queries inhabitant)))) /\ (((@fst Z Z) ((Znth k queries inhabitant))) <= ((@snd Z Z) ((Znth k queries inhabitant))))) /\ (((@snd Z Z) ((Znth k queries inhabitant))) < n)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < q)) -> ((((@fst Z Z) ((Znth k queries inhabitant))) = ((Znth k lefts 0) - 1 )) /\ (((@snd Z Z) ((Znth k queries inhabitant))) = ((Znth k rights 0) - 1 ))))) (PreH14 : (0 <= i)) (PreH15 : (i <= q)) (PreH16 : (DifferencePrefix queries n i diff_data )) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-i) <= (Znth k diff_data 0)) /\ ((Znth k diff_data 0) <= i)))),
  TT && emp 
|--
  “ forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-q) <= (Znth k diff_data 0)) /\ ((Znth k diff_data 0) <= q))) ”
  &&  “ (CoveragePrefixState queries n 1 diff_data ) ”
  &&  emp
).

Definition solver_entail_wit_4_split_goal_1 :=
forall (values: (@list Z)) (queries: (@list (Z * Z))) (lefts: (@list Z)) (rights: (@list Z)) (n: Z) (q: Z) (diff_data: (@list Z)) (diff: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : (i >= q)) (PreH2 : (diff <> 0)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (q = ((@Zlength (Z * Z)) (queries)))) (PreH5 : (((@Zlength Z) (lefts)) = q)) (PreH6 : (((@Zlength Z) (rights)) = q)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (1 <= q)) (PreH10 : (q <= 200000)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 200000)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < q)) -> (((0 <= ((@fst Z Z) ((Znth k queries inhabitant)))) /\ (((@fst Z Z) ((Znth k queries inhabitant))) <= ((@snd Z Z) ((Znth k queries inhabitant))))) /\ (((@snd Z Z) ((Znth k queries inhabitant))) < n)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < q)) -> ((((@fst Z Z) ((Znth k queries inhabitant))) = ((Znth k lefts 0) - 1 )) /\ (((@snd Z Z) ((Znth k queries inhabitant))) = ((Znth k rights 0) - 1 ))))) (PreH14 : (0 <= i)) (PreH15 : (i <= q)) (PreH16 : (DifferencePrefix queries n i diff_data )) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-i) <= (Znth k diff_data 0)) /\ ((Znth k diff_data 0) <= i)))),
  forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-q) <= (Znth k diff_data 0)) /\ ((Znth k diff_data 0) <= q)))
.

Definition solver_entail_wit_4_split_goal_2 :=
forall (values: (@list Z)) (queries: (@list (Z * Z))) (lefts: (@list Z)) (rights: (@list Z)) (n: Z) (q: Z) (diff_data: (@list Z)) (diff: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : (i >= q)) (PreH2 : (diff <> 0)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (q = ((@Zlength (Z * Z)) (queries)))) (PreH5 : (((@Zlength Z) (lefts)) = q)) (PreH6 : (((@Zlength Z) (rights)) = q)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (1 <= q)) (PreH10 : (q <= 200000)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 200000)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < q)) -> (((0 <= ((@fst Z Z) ((Znth k queries inhabitant)))) /\ (((@fst Z Z) ((Znth k queries inhabitant))) <= ((@snd Z Z) ((Znth k queries inhabitant))))) /\ (((@snd Z Z) ((Znth k queries inhabitant))) < n)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < q)) -> ((((@fst Z Z) ((Znth k queries inhabitant))) = ((Znth k lefts 0) - 1 )) /\ (((@snd Z Z) ((Znth k queries inhabitant))) = ((Znth k rights 0) - 1 ))))) (PreH14 : (0 <= i)) (PreH15 : (i <= q)) (PreH16 : (DifferencePrefix queries n i diff_data )) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-i) <= (Znth k diff_data 0)) /\ ((Znth k diff_data 0) <= i)))),
  (CoveragePrefixState queries n 1 diff_data )
.

Definition solver_entail_wit_5 :=
(
forall (values: (@list Z)) (queries: (@list (Z * Z))) (lefts: (@list Z)) (rights: (@list Z)) (a: Z) (n: Z) (left: Z) (right: Z) (q: Z) (diff_data: (@list Z)) (diff: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : (i < n)) (PreH2 : (diff <> 0)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (q = ((@Zlength (Z * Z)) (queries)))) (PreH5 : (((@Zlength Z) (lefts)) = q)) (PreH6 : (((@Zlength Z) (rights)) = q)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (1 <= q)) (PreH10 : (q <= 200000)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 200000)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < q)) -> (((0 <= ((@fst Z Z) ((Znth k queries inhabitant)))) /\ (((@fst Z Z) ((Znth k queries inhabitant))) <= ((@snd Z Z) ((Znth k queries inhabitant))))) /\ (((@snd Z Z) ((Znth k queries inhabitant))) < n)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < q)) -> ((((@fst Z Z) ((Znth k queries inhabitant))) = ((Znth k lefts 0) - 1 )) /\ (((@snd Z Z) ((Znth k queries inhabitant))) = ((Znth k rights 0) - 1 ))))) (PreH14 : (1 <= i)) (PreH15 : (i <= n)) (PreH16 : (CoveragePrefixState queries n i diff_data )) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-q) <= (Znth k diff_data 0)) /\ ((Znth k diff_data 0) <= q)))),
  (Int64Array.full diff (n + 1 ) ((@replace_Znth Z) (i) (((Znth i diff_data 0) + (Znth (i - 1 ) diff_data 0) )) (diff_data)) )
  **  (Int64Array.full a n values )
  **  (IntArray.full left q lefts )
  **  (IntArray.full right q rights )
|--
  EX (diff_data_2: (@list Z)) ,
  “ (diff <> 0) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (q = ((@Zlength (Z * Z)) (queries))) ”
  &&  “ (((@Zlength Z) (lefts)) = q) ”
  &&  “ (((@Zlength Z) (rights)) = q) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= q) ”
  &&  “ (q <= 200000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 200000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < q)) -> (((0 <= ((@fst Z Z) ((Znth k queries inhabitant)))) /\ (((@fst Z Z) ((Znth k queries inhabitant))) <= ((@snd Z Z) ((Znth k queries inhabitant))))) /\ (((@snd Z Z) ((Znth k queries inhabitant))) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < q)) -> ((((@fst Z Z) ((Znth k queries inhabitant))) = ((Znth k lefts 0) - 1 )) /\ (((@snd Z Z) ((Znth k queries inhabitant))) = ((Znth k rights 0) - 1 )))) ”
  &&  “ (1 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (CoveragePrefixState queries n (i + 1 ) diff_data_2 ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-q) <= (Znth k diff_data_2 0)) /\ ((Znth k diff_data_2 0) <= q))) ”
  &&  (Int64Array.full a n values )
  **  (IntArray.full left q lefts )
  **  (IntArray.full right q rights )
  **  (Int64Array.full diff (n + 1 ) diff_data_2 )
) \/
(
forall (values: (@list Z)) (queries: (@list (Z * Z))) (lefts: (@list Z)) (rights: (@list Z)) (n: Z) (q: Z) (diff_data: (@list Z)) (diff: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : (i < n)) (PreH2 : (diff <> 0)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (q = ((@Zlength (Z * Z)) (queries)))) (PreH5 : (((@Zlength Z) (lefts)) = q)) (PreH6 : (((@Zlength Z) (rights)) = q)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (1 <= q)) (PreH10 : (q <= 200000)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 200000)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < q)) -> (((0 <= ((@fst Z Z) ((Znth k queries inhabitant)))) /\ (((@fst Z Z) ((Znth k queries inhabitant))) <= ((@snd Z Z) ((Znth k queries inhabitant))))) /\ (((@snd Z Z) ((Znth k queries inhabitant))) < n)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < q)) -> ((((@fst Z Z) ((Znth k queries inhabitant))) = ((Znth k lefts 0) - 1 )) /\ (((@snd Z Z) ((Znth k queries inhabitant))) = ((Znth k rights 0) - 1 ))))) (PreH14 : (1 <= i)) (PreH15 : (i <= n)) (PreH16 : (CoveragePrefixState queries n i diff_data )) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-q) <= (Znth k diff_data 0)) /\ ((Znth k diff_data 0) <= q)))),
  TT && emp 
|--
  “ forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-q) <= (Znth k ((@replace_Znth Z) (i) (((Znth i diff_data 0) + (Znth (i - 1 ) diff_data 0) )) (diff_data)) 0)) /\ ((Znth k ((@replace_Znth Z) (i) (((Znth i diff_data 0) + (Znth (i - 1 ) diff_data 0) )) (diff_data)) 0) <= q))) ”
  &&  “ (CoveragePrefixState queries n (i + 1 ) ((@replace_Znth Z) (i) (((Znth i diff_data 0) + (Znth (i - 1 ) diff_data 0) )) (diff_data)) ) ”
  &&  emp
).

Definition solver_entail_wit_5_split_goal_1 :=
forall (values: (@list Z)) (queries: (@list (Z * Z))) (lefts: (@list Z)) (rights: (@list Z)) (n: Z) (q: Z) (diff_data: (@list Z)) (diff: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : (i < n)) (PreH2 : (diff <> 0)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (q = ((@Zlength (Z * Z)) (queries)))) (PreH5 : (((@Zlength Z) (lefts)) = q)) (PreH6 : (((@Zlength Z) (rights)) = q)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (1 <= q)) (PreH10 : (q <= 200000)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 200000)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < q)) -> (((0 <= ((@fst Z Z) ((Znth k queries inhabitant)))) /\ (((@fst Z Z) ((Znth k queries inhabitant))) <= ((@snd Z Z) ((Znth k queries inhabitant))))) /\ (((@snd Z Z) ((Znth k queries inhabitant))) < n)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < q)) -> ((((@fst Z Z) ((Znth k queries inhabitant))) = ((Znth k lefts 0) - 1 )) /\ (((@snd Z Z) ((Znth k queries inhabitant))) = ((Znth k rights 0) - 1 ))))) (PreH14 : (1 <= i)) (PreH15 : (i <= n)) (PreH16 : (CoveragePrefixState queries n i diff_data )) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-q) <= (Znth k diff_data 0)) /\ ((Znth k diff_data 0) <= q)))),
  forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-q) <= (Znth k ((@replace_Znth Z) (i) (((Znth i diff_data 0) + (Znth (i - 1 ) diff_data 0) )) (diff_data)) 0)) /\ ((Znth k ((@replace_Znth Z) (i) (((Znth i diff_data 0) + (Znth (i - 1 ) diff_data 0) )) (diff_data)) 0) <= q)))
.

Definition solver_entail_wit_5_split_goal_2 :=
forall (values: (@list Z)) (queries: (@list (Z * Z))) (lefts: (@list Z)) (rights: (@list Z)) (n: Z) (q: Z) (diff_data: (@list Z)) (diff: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : (i < n)) (PreH2 : (diff <> 0)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (q = ((@Zlength (Z * Z)) (queries)))) (PreH5 : (((@Zlength Z) (lefts)) = q)) (PreH6 : (((@Zlength Z) (rights)) = q)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (1 <= q)) (PreH10 : (q <= 200000)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 200000)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < q)) -> (((0 <= ((@fst Z Z) ((Znth k queries inhabitant)))) /\ (((@fst Z Z) ((Znth k queries inhabitant))) <= ((@snd Z Z) ((Znth k queries inhabitant))))) /\ (((@snd Z Z) ((Znth k queries inhabitant))) < n)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < q)) -> ((((@fst Z Z) ((Znth k queries inhabitant))) = ((Znth k lefts 0) - 1 )) /\ (((@snd Z Z) ((Znth k queries inhabitant))) = ((Znth k rights 0) - 1 ))))) (PreH14 : (1 <= i)) (PreH15 : (i <= n)) (PreH16 : (CoveragePrefixState queries n i diff_data )) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-q) <= (Znth k diff_data 0)) /\ ((Znth k diff_data 0) <= q)))),
  (CoveragePrefixState queries n (i + 1 ) ((@replace_Znth Z) (i) (((Znth i diff_data 0) + (Znth (i - 1 ) diff_data 0) )) (diff_data)) )
.

Definition solver_entail_wit_6 :=
(
forall (values: (@list Z)) (queries: (@list (Z * Z))) (lefts: (@list Z)) (rights: (@list Z)) (a: Z) (n: Z) (left: Z) (right: Z) (q: Z) (diff_data: (@list Z)) (diff: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : (i >= n)) (PreH2 : (diff <> 0)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (q = ((@Zlength (Z * Z)) (queries)))) (PreH5 : (((@Zlength Z) (lefts)) = q)) (PreH6 : (((@Zlength Z) (rights)) = q)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (1 <= q)) (PreH10 : (q <= 200000)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 200000)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < q)) -> (((0 <= ((@fst Z Z) ((Znth k queries inhabitant)))) /\ (((@fst Z Z) ((Znth k queries inhabitant))) <= ((@snd Z Z) ((Znth k queries inhabitant))))) /\ (((@snd Z Z) ((Znth k queries inhabitant))) < n)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < q)) -> ((((@fst Z Z) ((Znth k queries inhabitant))) = ((Znth k lefts 0) - 1 )) /\ (((@snd Z Z) ((Znth k queries inhabitant))) = ((Znth k rights 0) - 1 ))))) (PreH14 : (1 <= i)) (PreH15 : (i <= n)) (PreH16 : (CoveragePrefixState queries n i diff_data )) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-q) <= (Znth k diff_data 0)) /\ ((Znth k diff_data 0) <= q)))),
  (Int64Array.full a n values )
  **  (IntArray.full left q lefts )
  **  (IntArray.full right q rights )
  **  (Int64Array.full diff (n + 1 ) diff_data )
|--
  EX (frequencies: (@list Z))  (tail: (@list Z)) ,
  “ (diff <> 0) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (q = ((@Zlength (Z * Z)) (queries))) ”
  &&  “ (((@Zlength Z) (lefts)) = q) ”
  &&  “ (((@Zlength Z) (rights)) = q) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= q) ”
  &&  “ (q <= 200000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 200000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < q)) -> (((0 <= ((@fst Z Z) ((Znth k queries inhabitant)))) /\ (((@fst Z Z) ((Znth k queries inhabitant))) <= ((@snd Z Z) ((Znth k queries inhabitant))))) /\ (((@snd Z Z) ((Znth k queries inhabitant))) < n))) ”
  &&  “ (((@Zlength Z) (frequencies)) = n) ”
  &&  “ (((@Zlength Z) (tail)) = 1) ”
  &&  “ (CoverageProfile queries n frequencies ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k frequencies 0)) /\ ((Znth k frequencies 0) <= q))) ”
  &&  (Int64Array.full a n values )
  **  (IntArray.full left q lefts )
  **  (IntArray.full right q rights )
  **  (Int64Array.full diff n frequencies )
  **  (Int64Array.full (diff + (n * sizeof(INT64))) 1 tail )
) \/
(
forall (values: (@list Z)) (queries: (@list (Z * Z))) (lefts: (@list Z)) (rights: (@list Z)) (n: Z) (q: Z) (diff_data: (@list Z)) (diff: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : (i >= n)) (PreH2 : (diff <> 0)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (q = ((@Zlength (Z * Z)) (queries)))) (PreH5 : (((@Zlength Z) (lefts)) = q)) (PreH6 : (((@Zlength Z) (rights)) = q)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (1 <= q)) (PreH10 : (q <= 200000)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 200000)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < q)) -> (((0 <= ((@fst Z Z) ((Znth k queries inhabitant)))) /\ (((@fst Z Z) ((Znth k queries inhabitant))) <= ((@snd Z Z) ((Znth k queries inhabitant))))) /\ (((@snd Z Z) ((Znth k queries inhabitant))) < n)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < q)) -> ((((@fst Z Z) ((Znth k queries inhabitant))) = ((Znth k lefts 0) - 1 )) /\ (((@snd Z Z) ((Znth k queries inhabitant))) = ((Znth k rights 0) - 1 ))))) (PreH14 : (1 <= i)) (PreH15 : (i <= n)) (PreH16 : (CoveragePrefixState queries n i diff_data )) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-q) <= (Znth k diff_data 0)) /\ ((Znth k diff_data 0) <= q)))),
  (Int64Array.full diff (n + 1 ) diff_data )
|--
  EX (frequencies: (@list Z))  (tail: (@list Z)) ,
  “ (diff <> 0) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (q = ((@Zlength (Z * Z)) (queries))) ”
  &&  “ (((@Zlength Z) (lefts)) = q) ”
  &&  “ (((@Zlength Z) (rights)) = q) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= q) ”
  &&  “ (q <= 200000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 200000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < q)) -> (((0 <= ((@fst Z Z) ((Znth k queries inhabitant)))) /\ (((@fst Z Z) ((Znth k queries inhabitant))) <= ((@snd Z Z) ((Znth k queries inhabitant))))) /\ (((@snd Z Z) ((Znth k queries inhabitant))) < n))) ”
  &&  “ (((@Zlength Z) (frequencies)) = n) ”
  &&  “ (((@Zlength Z) (tail)) = 1) ”
  &&  “ (CoverageProfile queries n frequencies ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k frequencies 0)) /\ ((Znth k frequencies 0) <= q))) ”
  &&  (Int64Array.full diff n frequencies )
  **  (Int64Array.full (diff + (n * sizeof(INT64))) 1 tail )
).

Definition solver_entail_wit_7 :=
(
forall (values: (@list Z)) (queries: (@list (Z * Z))) (lefts: (@list Z)) (rights: (@list Z)) (a: Z) (n: Z) (left: Z) (right: Z) (q: Z) (frequencies: (@list Z)) (tail: (@list Z)) (diff: Z) (sorted: (@list Z))  `(Inhabited (Z * Z)) (PreH1 : (Permutation values sorted )) (PreH2 : (increasing sorted )) (PreH3 : (((@Zlength Z) (sorted)) = n)) (PreH4 : (diff <> 0)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (q = ((@Zlength (Z * Z)) (queries)))) (PreH7 : (((@Zlength Z) (lefts)) = q)) (PreH8 : (((@Zlength Z) (rights)) = q)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (1 <= q)) (PreH12 : (q <= 200000)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 200000)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < q)) -> (((0 <= ((@fst Z Z) ((Znth k queries inhabitant)))) /\ (((@fst Z Z) ((Znth k queries inhabitant))) <= ((@snd Z Z) ((Znth k queries inhabitant))))) /\ (((@snd Z Z) ((Znth k queries inhabitant))) < n)))) (PreH15 : (((@Zlength Z) (frequencies)) = n)) (PreH16 : (((@Zlength Z) (tail)) = 1)) (PreH17 : (CoverageProfile queries n frequencies )) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k frequencies 0)) /\ ((Znth k frequencies 0) <= q)))),
  (Int64Array.full a n sorted )
  **  (IntArray.full left q lefts )
  **  (IntArray.full right q rights )
  **  (Int64Array.full diff n frequencies )
  **  (Int64Array.full (diff + (n * sizeof(INT64))) 1 tail )
|--
  EX (values_sorted: (@list Z))  (frequencies_2: (@list Z))  (tail_2: (@list Z)) ,
  “ (diff <> 0) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (q = ((@Zlength (Z * Z)) (queries))) ”
  &&  “ (((@Zlength Z) (lefts)) = q) ”
  &&  “ (((@Zlength Z) (rights)) = q) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= q) ”
  &&  “ (q <= 200000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 200000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < q)) -> (((0 <= ((@fst Z Z) ((Znth k queries inhabitant)))) /\ (((@fst Z Z) ((Znth k queries inhabitant))) <= ((@snd Z Z) ((Znth k queries inhabitant))))) /\ (((@snd Z Z) ((Znth k queries inhabitant))) < n))) ”
  &&  “ (((@Zlength Z) (values_sorted)) = n) ”
  &&  “ (((@Zlength Z) (frequencies_2)) = n) ”
  &&  “ (((@Zlength Z) (tail_2)) = 1) ”
  &&  “ (Permutation values values_sorted ) ”
  &&  “ (increasing values_sorted ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values_sorted 0)) /\ ((Znth k values_sorted 0) <= 200000))) ”
  &&  “ (CoverageProfile queries n frequencies_2 ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k frequencies_2 0)) /\ ((Znth k frequencies_2 0) <= q))) ”
  &&  (Int64Array.full a n values_sorted )
  **  (IntArray.full left q lefts )
  **  (IntArray.full right q rights )
  **  (Int64Array.full diff n frequencies_2 )
  **  (Int64Array.full (diff + (n * sizeof(INT64))) 1 tail_2 )
) \/
(
forall (values: (@list Z)) (queries: (@list (Z * Z))) (lefts: (@list Z)) (rights: (@list Z)) (n: Z) (q: Z) (frequencies: (@list Z)) (tail: (@list Z)) (diff: Z) (sorted: (@list Z))  `(Inhabited (Z * Z)) (PreH1 : (Permutation values sorted )) (PreH2 : (increasing sorted )) (PreH3 : (((@Zlength Z) (sorted)) = n)) (PreH4 : (diff <> 0)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (q = ((@Zlength (Z * Z)) (queries)))) (PreH7 : (((@Zlength Z) (lefts)) = q)) (PreH8 : (((@Zlength Z) (rights)) = q)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (1 <= q)) (PreH12 : (q <= 200000)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 200000)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < q)) -> (((0 <= ((@fst Z Z) ((Znth k queries inhabitant)))) /\ (((@fst Z Z) ((Znth k queries inhabitant))) <= ((@snd Z Z) ((Znth k queries inhabitant))))) /\ (((@snd Z Z) ((Znth k queries inhabitant))) < n)))) (PreH15 : (((@Zlength Z) (frequencies)) = n)) (PreH16 : (((@Zlength Z) (tail)) = 1)) (PreH17 : (CoverageProfile queries n frequencies )) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k frequencies 0)) /\ ((Znth k frequencies 0) <= q)))),
  TT && emp 
|--
  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 200000))) ”
  &&  emp
).

Definition solver_entail_wit_7_split_goal_1 :=
forall (values: (@list Z)) (queries: (@list (Z * Z))) (lefts: (@list Z)) (rights: (@list Z)) (n: Z) (q: Z) (frequencies: (@list Z)) (tail: (@list Z)) (diff: Z) (sorted: (@list Z))  `(Inhabited (Z * Z)) (PreH1 : (Permutation values sorted )) (PreH2 : (increasing sorted )) (PreH3 : (((@Zlength Z) (sorted)) = n)) (PreH4 : (diff <> 0)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (q = ((@Zlength (Z * Z)) (queries)))) (PreH7 : (((@Zlength Z) (lefts)) = q)) (PreH8 : (((@Zlength Z) (rights)) = q)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (1 <= q)) (PreH12 : (q <= 200000)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 200000)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < q)) -> (((0 <= ((@fst Z Z) ((Znth k queries inhabitant)))) /\ (((@fst Z Z) ((Znth k queries inhabitant))) <= ((@snd Z Z) ((Znth k queries inhabitant))))) /\ (((@snd Z Z) ((Znth k queries inhabitant))) < n)))) (PreH15 : (((@Zlength Z) (frequencies)) = n)) (PreH16 : (((@Zlength Z) (tail)) = 1)) (PreH17 : (CoverageProfile queries n frequencies )) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k frequencies 0)) /\ ((Znth k frequencies 0) <= q)))),
  forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 200000)))
.

Definition solver_entail_wit_8 :=
(
forall (values: (@list Z)) (queries: (@list (Z * Z))) (lefts: (@list Z)) (rights: (@list Z)) (a: Z) (n: Z) (left: Z) (right: Z) (q: Z) (values_sorted: (@list Z)) (frequencies: (@list Z)) (tail: (@list Z)) (diff: Z) (sorted: (@list Z))  `(Inhabited (Z * Z)) (PreH1 : (Permutation frequencies sorted )) (PreH2 : (increasing sorted )) (PreH3 : (((@Zlength Z) (sorted)) = n)) (PreH4 : (diff <> 0)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (q = ((@Zlength (Z * Z)) (queries)))) (PreH7 : (((@Zlength Z) (lefts)) = q)) (PreH8 : (((@Zlength Z) (rights)) = q)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (1 <= q)) (PreH12 : (q <= 200000)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 200000)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < q)) -> (((0 <= ((@fst Z Z) ((Znth k queries inhabitant)))) /\ (((@fst Z Z) ((Znth k queries inhabitant))) <= ((@snd Z Z) ((Znth k queries inhabitant))))) /\ (((@snd Z Z) ((Znth k queries inhabitant))) < n)))) (PreH15 : (((@Zlength Z) (values_sorted)) = n)) (PreH16 : (((@Zlength Z) (frequencies)) = n)) (PreH17 : (((@Zlength Z) (tail)) = 1)) (PreH18 : (Permutation values values_sorted )) (PreH19 : (increasing values_sorted )) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values_sorted 0)) /\ ((Znth k values_sorted 0) <= 200000)))) (PreH21 : (CoverageProfile queries n frequencies )) (PreH22 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k frequencies 0)) /\ ((Znth k frequencies 0) <= q)))),
  (Int64Array.full diff n sorted )
  **  (Int64Array.full a n values_sorted )
  **  (IntArray.full left q lefts )
  **  (IntArray.full right q rights )
  **  (Int64Array.full (diff + (n * sizeof(INT64))) 1 tail )
|--
  EX (values_sorted_2: (@list Z))  (frequencies_2: (@list Z))  (frequencies_sorted: (@list Z))  (tail_2: (@list Z)) ,
  “ (diff <> 0) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (q = ((@Zlength (Z * Z)) (queries))) ”
  &&  “ (((@Zlength Z) (lefts)) = q) ”
  &&  “ (((@Zlength Z) (rights)) = q) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= q) ”
  &&  “ (q <= 200000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 200000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < q)) -> (((0 <= ((@fst Z Z) ((Znth k queries inhabitant)))) /\ (((@fst Z Z) ((Znth k queries inhabitant))) <= ((@snd Z Z) ((Znth k queries inhabitant))))) /\ (((@snd Z Z) ((Znth k queries inhabitant))) < n))) ”
  &&  “ (((@Zlength Z) (values_sorted_2)) = n) ”
  &&  “ (((@Zlength Z) (frequencies_2)) = n) ”
  &&  “ (((@Zlength Z) (frequencies_sorted)) = n) ”
  &&  “ (((@Zlength Z) (tail_2)) = 1) ”
  &&  “ (Permutation values values_sorted_2 ) ”
  &&  “ (increasing values_sorted_2 ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values_sorted_2 0)) /\ ((Znth k values_sorted_2 0) <= 200000))) ”
  &&  “ (CoverageProfile queries n frequencies_2 ) ”
  &&  “ (Permutation frequencies_2 frequencies_sorted ) ”
  &&  “ (increasing frequencies_sorted ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k frequencies_sorted 0)) /\ ((Znth k frequencies_sorted 0) <= q))) ”
  &&  (Int64Array.full a n values_sorted_2 )
  **  (IntArray.full left q lefts )
  **  (IntArray.full right q rights )
  **  (Int64Array.full diff (n + 1 ) ((@app Z) (frequencies_sorted) (tail_2)) )
) \/
(
forall (values: (@list Z)) (queries: (@list (Z * Z))) (lefts: (@list Z)) (rights: (@list Z)) (n: Z) (q: Z) (values_sorted: (@list Z)) (frequencies: (@list Z)) (tail: (@list Z)) (diff: Z) (sorted: (@list Z))  `(Inhabited (Z * Z)) (PreH1 : (Permutation frequencies sorted )) (PreH2 : (increasing sorted )) (PreH3 : (((@Zlength Z) (sorted)) = n)) (PreH4 : (diff <> 0)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (q = ((@Zlength (Z * Z)) (queries)))) (PreH7 : (((@Zlength Z) (lefts)) = q)) (PreH8 : (((@Zlength Z) (rights)) = q)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (1 <= q)) (PreH12 : (q <= 200000)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 200000)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < q)) -> (((0 <= ((@fst Z Z) ((Znth k queries inhabitant)))) /\ (((@fst Z Z) ((Znth k queries inhabitant))) <= ((@snd Z Z) ((Znth k queries inhabitant))))) /\ (((@snd Z Z) ((Znth k queries inhabitant))) < n)))) (PreH15 : (((@Zlength Z) (values_sorted)) = n)) (PreH16 : (((@Zlength Z) (frequencies)) = n)) (PreH17 : (((@Zlength Z) (tail)) = 1)) (PreH18 : (Permutation values values_sorted )) (PreH19 : (increasing values_sorted )) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values_sorted 0)) /\ ((Znth k values_sorted 0) <= 200000)))) (PreH21 : (CoverageProfile queries n frequencies )) (PreH22 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k frequencies 0)) /\ ((Znth k frequencies 0) <= q)))),
  (Int64Array.full diff n sorted )
  **  (Int64Array.full (diff + (n * sizeof(INT64))) 1 tail )
|--
  EX (frequencies_2: (@list Z))  (frequencies_sorted: (@list Z))  (tail_2: (@list Z)) ,
  “ (diff <> 0) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (q = ((@Zlength (Z * Z)) (queries))) ”
  &&  “ (((@Zlength Z) (lefts)) = q) ”
  &&  “ (((@Zlength Z) (rights)) = q) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= q) ”
  &&  “ (q <= 200000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 200000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < q)) -> (((0 <= ((@fst Z Z) ((Znth k queries inhabitant)))) /\ (((@fst Z Z) ((Znth k queries inhabitant))) <= ((@snd Z Z) ((Znth k queries inhabitant))))) /\ (((@snd Z Z) ((Znth k queries inhabitant))) < n))) ”
  &&  “ (((@Zlength Z) (values_sorted)) = n) ”
  &&  “ (((@Zlength Z) (frequencies_2)) = n) ”
  &&  “ (((@Zlength Z) (frequencies_sorted)) = n) ”
  &&  “ (((@Zlength Z) (tail_2)) = 1) ”
  &&  “ (Permutation values values_sorted ) ”
  &&  “ (increasing values_sorted ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values_sorted 0)) /\ ((Znth k values_sorted 0) <= 200000))) ”
  &&  “ (CoverageProfile queries n frequencies_2 ) ”
  &&  “ (Permutation frequencies_2 frequencies_sorted ) ”
  &&  “ (increasing frequencies_sorted ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k frequencies_sorted 0)) /\ ((Znth k frequencies_sorted 0) <= q))) ”
  &&  (Int64Array.full diff (n + 1 ) ((@app Z) (frequencies_sorted) (tail_2)) )
).

Definition solver_entail_wit_9 :=
(
forall (values: (@list Z)) (queries: (@list (Z * Z))) (lefts: (@list Z)) (rights: (@list Z)) (a: Z) (n: Z) (left: Z) (right: Z) (q: Z) (values_sorted: (@list Z)) (frequencies: (@list Z)) (frequencies_sorted: (@list Z)) (tail: (@list Z)) (diff: Z)  `(Inhabited (Z * Z)) (PreH1 : (diff <> 0)) (PreH2 : (n = ((@Zlength Z) (values)))) (PreH3 : (q = ((@Zlength (Z * Z)) (queries)))) (PreH4 : (((@Zlength Z) (lefts)) = q)) (PreH5 : (((@Zlength Z) (rights)) = q)) (PreH6 : (1 <= n)) (PreH7 : (n <= 200000)) (PreH8 : (1 <= q)) (PreH9 : (q <= 200000)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 200000)))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < q)) -> (((0 <= ((@fst Z Z) ((Znth k queries inhabitant)))) /\ (((@fst Z Z) ((Znth k queries inhabitant))) <= ((@snd Z Z) ((Znth k queries inhabitant))))) /\ (((@snd Z Z) ((Znth k queries inhabitant))) < n)))) (PreH12 : (((@Zlength Z) (values_sorted)) = n)) (PreH13 : (((@Zlength Z) (frequencies)) = n)) (PreH14 : (((@Zlength Z) (frequencies_sorted)) = n)) (PreH15 : (((@Zlength Z) (tail)) = 1)) (PreH16 : (Permutation values values_sorted )) (PreH17 : (increasing values_sorted )) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values_sorted 0)) /\ ((Znth k values_sorted 0) <= 200000)))) (PreH19 : (CoverageProfile queries n frequencies )) (PreH20 : (Permutation frequencies frequencies_sorted )) (PreH21 : (increasing frequencies_sorted )) (PreH22 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k frequencies_sorted 0)) /\ ((Znth k frequencies_sorted 0) <= q)))),
  (Int64Array.full a n values_sorted )
  **  (IntArray.full left q lefts )
  **  (IntArray.full right q rights )
  **  (Int64Array.full diff (n + 1 ) ((@app Z) (frequencies_sorted) (tail)) )
|--
  EX (values_sorted_2: (@list Z))  (frequencies_2: (@list Z))  (frequencies_sorted_2: (@list Z))  (tail_2: (@list Z)) ,
  “ (diff <> 0) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (q = ((@Zlength (Z * Z)) (queries))) ”
  &&  “ (((@Zlength Z) (lefts)) = q) ”
  &&  “ (((@Zlength Z) (rights)) = q) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= q) ”
  &&  “ (q <= 200000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 200000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < q)) -> (((0 <= ((@fst Z Z) ((Znth k queries inhabitant)))) /\ (((@fst Z Z) ((Znth k queries inhabitant))) <= ((@snd Z Z) ((Znth k queries inhabitant))))) /\ (((@snd Z Z) ((Znth k queries inhabitant))) < n))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (((@Zlength Z) (values_sorted_2)) = n) ”
  &&  “ (((@Zlength Z) (frequencies_2)) = n) ”
  &&  “ (((@Zlength Z) (frequencies_sorted_2)) = n) ”
  &&  “ (((@Zlength Z) (tail_2)) = 1) ”
  &&  “ (Permutation values values_sorted_2 ) ”
  &&  “ (increasing values_sorted_2 ) ”
  &&  “ (CoverageProfile queries n frequencies_2 ) ”
  &&  “ (Permutation frequencies_2 frequencies_sorted_2 ) ”
  &&  “ (increasing frequencies_sorted_2 ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values_sorted_2 0)) /\ ((Znth k values_sorted_2 0) <= 200000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k frequencies_sorted_2 0)) /\ ((Znth k frequencies_sorted_2 0) <= q))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= ((0 * 200000 ) * q )) ”
  &&  “ (DotProductPrefix values_sorted_2 frequencies_sorted_2 0 0 ) ”
  &&  (Int64Array.full a n values_sorted_2 )
  **  (IntArray.full left q lefts )
  **  (IntArray.full right q rights )
  **  (Int64Array.full diff (n + 1 ) ((@app Z) (frequencies_sorted_2) (tail_2)) )
) \/
(
forall (values: (@list Z)) (queries: (@list (Z * Z))) (lefts: (@list Z)) (rights: (@list Z)) (n: Z) (q: Z) (values_sorted: (@list Z)) (frequencies: (@list Z)) (frequencies_sorted: (@list Z)) (tail: (@list Z)) (diff: Z)  `(Inhabited (Z * Z)) (PreH1 : (diff <> 0)) (PreH2 : (n = ((@Zlength Z) (values)))) (PreH3 : (q = ((@Zlength (Z * Z)) (queries)))) (PreH4 : (((@Zlength Z) (lefts)) = q)) (PreH5 : (((@Zlength Z) (rights)) = q)) (PreH6 : (1 <= n)) (PreH7 : (n <= 200000)) (PreH8 : (1 <= q)) (PreH9 : (q <= 200000)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 200000)))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < q)) -> (((0 <= ((@fst Z Z) ((Znth k queries inhabitant)))) /\ (((@fst Z Z) ((Znth k queries inhabitant))) <= ((@snd Z Z) ((Znth k queries inhabitant))))) /\ (((@snd Z Z) ((Znth k queries inhabitant))) < n)))) (PreH12 : (((@Zlength Z) (values_sorted)) = n)) (PreH13 : (((@Zlength Z) (frequencies)) = n)) (PreH14 : (((@Zlength Z) (frequencies_sorted)) = n)) (PreH15 : (((@Zlength Z) (tail)) = 1)) (PreH16 : (Permutation values values_sorted )) (PreH17 : (increasing values_sorted )) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values_sorted 0)) /\ ((Znth k values_sorted 0) <= 200000)))) (PreH19 : (CoverageProfile queries n frequencies )) (PreH20 : (Permutation frequencies frequencies_sorted )) (PreH21 : (increasing frequencies_sorted )) (PreH22 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k frequencies_sorted 0)) /\ ((Znth k frequencies_sorted 0) <= q)))),
  TT && emp 
|--
  “ (DotProductPrefix values_sorted frequencies_sorted 0 0 ) ”
  &&  “ (Permutation values frequencies_sorted ) ”
  &&  “ (CoverageProfile queries n values ) ”
  &&  emp
).

Definition solver_entail_wit_9_split_goal_1 :=
forall (values: (@list Z)) (queries: (@list (Z * Z))) (lefts: (@list Z)) (rights: (@list Z)) (n: Z) (q: Z) (values_sorted: (@list Z)) (frequencies: (@list Z)) (frequencies_sorted: (@list Z)) (tail: (@list Z)) (diff: Z)  `(Inhabited (Z * Z)) (PreH1 : (diff <> 0)) (PreH2 : (n = ((@Zlength Z) (values)))) (PreH3 : (q = ((@Zlength (Z * Z)) (queries)))) (PreH4 : (((@Zlength Z) (lefts)) = q)) (PreH5 : (((@Zlength Z) (rights)) = q)) (PreH6 : (1 <= n)) (PreH7 : (n <= 200000)) (PreH8 : (1 <= q)) (PreH9 : (q <= 200000)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 200000)))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < q)) -> (((0 <= ((@fst Z Z) ((Znth k queries inhabitant)))) /\ (((@fst Z Z) ((Znth k queries inhabitant))) <= ((@snd Z Z) ((Znth k queries inhabitant))))) /\ (((@snd Z Z) ((Znth k queries inhabitant))) < n)))) (PreH12 : (((@Zlength Z) (values_sorted)) = n)) (PreH13 : (((@Zlength Z) (frequencies)) = n)) (PreH14 : (((@Zlength Z) (frequencies_sorted)) = n)) (PreH15 : (((@Zlength Z) (tail)) = 1)) (PreH16 : (Permutation values values_sorted )) (PreH17 : (increasing values_sorted )) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values_sorted 0)) /\ ((Znth k values_sorted 0) <= 200000)))) (PreH19 : (CoverageProfile queries n frequencies )) (PreH20 : (Permutation frequencies frequencies_sorted )) (PreH21 : (increasing frequencies_sorted )) (PreH22 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k frequencies_sorted 0)) /\ ((Znth k frequencies_sorted 0) <= q)))),
  (DotProductPrefix values_sorted frequencies_sorted 0 0 )
.

Definition solver_entail_wit_9_split_goal_2 :=
forall (values: (@list Z)) (queries: (@list (Z * Z))) (lefts: (@list Z)) (rights: (@list Z)) (n: Z) (q: Z) (values_sorted: (@list Z)) (frequencies: (@list Z)) (frequencies_sorted: (@list Z)) (tail: (@list Z)) (diff: Z)  `(Inhabited (Z * Z)) (PreH1 : (diff <> 0)) (PreH2 : (n = ((@Zlength Z) (values)))) (PreH3 : (q = ((@Zlength (Z * Z)) (queries)))) (PreH4 : (((@Zlength Z) (lefts)) = q)) (PreH5 : (((@Zlength Z) (rights)) = q)) (PreH6 : (1 <= n)) (PreH7 : (n <= 200000)) (PreH8 : (1 <= q)) (PreH9 : (q <= 200000)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 200000)))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < q)) -> (((0 <= ((@fst Z Z) ((Znth k queries inhabitant)))) /\ (((@fst Z Z) ((Znth k queries inhabitant))) <= ((@snd Z Z) ((Znth k queries inhabitant))))) /\ (((@snd Z Z) ((Znth k queries inhabitant))) < n)))) (PreH12 : (((@Zlength Z) (values_sorted)) = n)) (PreH13 : (((@Zlength Z) (frequencies)) = n)) (PreH14 : (((@Zlength Z) (frequencies_sorted)) = n)) (PreH15 : (((@Zlength Z) (tail)) = 1)) (PreH16 : (Permutation values values_sorted )) (PreH17 : (increasing values_sorted )) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values_sorted 0)) /\ ((Znth k values_sorted 0) <= 200000)))) (PreH19 : (CoverageProfile queries n frequencies )) (PreH20 : (Permutation frequencies frequencies_sorted )) (PreH21 : (increasing frequencies_sorted )) (PreH22 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k frequencies_sorted 0)) /\ ((Znth k frequencies_sorted 0) <= q)))),
  (Permutation values frequencies_sorted )
.

Definition solver_entail_wit_9_split_goal_3 :=
forall (values: (@list Z)) (queries: (@list (Z * Z))) (lefts: (@list Z)) (rights: (@list Z)) (n: Z) (q: Z) (values_sorted: (@list Z)) (frequencies: (@list Z)) (frequencies_sorted: (@list Z)) (tail: (@list Z)) (diff: Z)  `(Inhabited (Z * Z)) (PreH1 : (diff <> 0)) (PreH2 : (n = ((@Zlength Z) (values)))) (PreH3 : (q = ((@Zlength (Z * Z)) (queries)))) (PreH4 : (((@Zlength Z) (lefts)) = q)) (PreH5 : (((@Zlength Z) (rights)) = q)) (PreH6 : (1 <= n)) (PreH7 : (n <= 200000)) (PreH8 : (1 <= q)) (PreH9 : (q <= 200000)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 200000)))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < q)) -> (((0 <= ((@fst Z Z) ((Znth k queries inhabitant)))) /\ (((@fst Z Z) ((Znth k queries inhabitant))) <= ((@snd Z Z) ((Znth k queries inhabitant))))) /\ (((@snd Z Z) ((Znth k queries inhabitant))) < n)))) (PreH12 : (((@Zlength Z) (values_sorted)) = n)) (PreH13 : (((@Zlength Z) (frequencies)) = n)) (PreH14 : (((@Zlength Z) (frequencies_sorted)) = n)) (PreH15 : (((@Zlength Z) (tail)) = 1)) (PreH16 : (Permutation values values_sorted )) (PreH17 : (increasing values_sorted )) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values_sorted 0)) /\ ((Znth k values_sorted 0) <= 200000)))) (PreH19 : (CoverageProfile queries n frequencies )) (PreH20 : (Permutation frequencies frequencies_sorted )) (PreH21 : (increasing frequencies_sorted )) (PreH22 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k frequencies_sorted 0)) /\ ((Znth k frequencies_sorted 0) <= q)))),
  (CoverageProfile queries n values )
.

Definition solver_entail_wit_10 :=
(
forall (values: (@list Z)) (queries: (@list (Z * Z))) (lefts: (@list Z)) (rights: (@list Z)) (a: Z) (n: Z) (left: Z) (right: Z) (q: Z) (values_sorted: (@list Z)) (frequencies: (@list Z)) (frequencies_sorted: (@list Z)) (tail: (@list Z)) (diff: Z) (i: Z) (answer: Z)  `(Inhabited (Z * Z)) (PreH1 : (i < n)) (PreH2 : (diff <> 0)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (q = ((@Zlength (Z * Z)) (queries)))) (PreH5 : (((@Zlength Z) (lefts)) = q)) (PreH6 : (((@Zlength Z) (rights)) = q)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (1 <= q)) (PreH10 : (q <= 200000)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 200000)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < q)) -> (((0 <= ((@fst Z Z) ((Znth k queries inhabitant)))) /\ (((@fst Z Z) ((Znth k queries inhabitant))) <= ((@snd Z Z) ((Znth k queries inhabitant))))) /\ (((@snd Z Z) ((Znth k queries inhabitant))) < n)))) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : (((@Zlength Z) (values_sorted)) = n)) (PreH16 : (((@Zlength Z) (frequencies)) = n)) (PreH17 : (((@Zlength Z) (frequencies_sorted)) = n)) (PreH18 : (((@Zlength Z) (tail)) = 1)) (PreH19 : (Permutation values values_sorted )) (PreH20 : (increasing values_sorted )) (PreH21 : (CoverageProfile queries n frequencies )) (PreH22 : (Permutation frequencies frequencies_sorted )) (PreH23 : (increasing frequencies_sorted )) (PreH24 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values_sorted 0)) /\ ((Znth k values_sorted 0) <= 200000)))) (PreH25 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k frequencies_sorted 0)) /\ ((Znth k frequencies_sorted 0) <= q)))) (PreH26 : (0 <= answer)) (PreH27 : (answer <= ((i * 200000 ) * q ))) (PreH28 : (DotProductPrefix values_sorted frequencies_sorted i answer )),
  (Int64Array.full diff (n + 1 ) ((@app Z) (frequencies_sorted) (tail)) )
  **  (Int64Array.full a n values_sorted )
  **  (IntArray.full left q lefts )
  **  (IntArray.full right q rights )
|--
  EX (values_sorted_2: (@list Z))  (frequencies_2: (@list Z))  (frequencies_sorted_2: (@list Z))  (tail_2: (@list Z)) ,
  “ (diff <> 0) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (q = ((@Zlength (Z * Z)) (queries))) ”
  &&  “ (((@Zlength Z) (lefts)) = q) ”
  &&  “ (((@Zlength Z) (rights)) = q) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= q) ”
  &&  “ (q <= 200000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 200000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < q)) -> (((0 <= ((@fst Z Z) ((Znth k queries inhabitant)))) /\ (((@fst Z Z) ((Znth k queries inhabitant))) <= ((@snd Z Z) ((Znth k queries inhabitant))))) /\ (((@snd Z Z) ((Znth k queries inhabitant))) < n))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (((@Zlength Z) (values_sorted_2)) = n) ”
  &&  “ (((@Zlength Z) (frequencies_2)) = n) ”
  &&  “ (((@Zlength Z) (frequencies_sorted_2)) = n) ”
  &&  “ (((@Zlength Z) (tail_2)) = 1) ”
  &&  “ (Permutation values values_sorted_2 ) ”
  &&  “ (increasing values_sorted_2 ) ”
  &&  “ (CoverageProfile queries n frequencies_2 ) ”
  &&  “ (Permutation frequencies_2 frequencies_sorted_2 ) ”
  &&  “ (increasing frequencies_sorted_2 ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values_sorted_2 0)) /\ ((Znth k values_sorted_2 0) <= 200000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k frequencies_sorted_2 0)) /\ ((Znth k frequencies_sorted_2 0) <= q))) ”
  &&  “ (0 <= (answer + ((Znth i values_sorted 0) * (Znth i ((@app Z) (frequencies_sorted) (tail)) 0) ) )) ”
  &&  “ ((answer + ((Znth i values_sorted 0) * (Znth i ((@app Z) (frequencies_sorted) (tail)) 0) ) ) <= (((i + 1 ) * 200000 ) * q )) ”
  &&  “ (DotProductPrefix values_sorted_2 frequencies_sorted_2 (i + 1 ) (answer + ((Znth i values_sorted 0) * (Znth i ((@app Z) (frequencies_sorted) (tail)) 0) ) ) ) ”
  &&  (Int64Array.full a n values_sorted_2 )
  **  (IntArray.full left q lefts )
  **  (IntArray.full right q rights )
  **  (Int64Array.full diff (n + 1 ) ((@app Z) (frequencies_sorted_2) (tail_2)) )
) \/
(
forall (values: (@list Z)) (queries: (@list (Z * Z))) (lefts: (@list Z)) (rights: (@list Z)) (n: Z) (q: Z) (values_sorted: (@list Z)) (frequencies: (@list Z)) (frequencies_sorted: (@list Z)) (tail: (@list Z)) (diff: Z) (i: Z) (answer: Z)  `(Inhabited (Z * Z)) (PreH1 : (i < n)) (PreH2 : (diff <> 0)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (q = ((@Zlength (Z * Z)) (queries)))) (PreH5 : (((@Zlength Z) (lefts)) = q)) (PreH6 : (((@Zlength Z) (rights)) = q)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (1 <= q)) (PreH10 : (q <= 200000)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 200000)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < q)) -> (((0 <= ((@fst Z Z) ((Znth k queries inhabitant)))) /\ (((@fst Z Z) ((Znth k queries inhabitant))) <= ((@snd Z Z) ((Znth k queries inhabitant))))) /\ (((@snd Z Z) ((Znth k queries inhabitant))) < n)))) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : (((@Zlength Z) (values_sorted)) = n)) (PreH16 : (((@Zlength Z) (frequencies)) = n)) (PreH17 : (((@Zlength Z) (frequencies_sorted)) = n)) (PreH18 : (((@Zlength Z) (tail)) = 1)) (PreH19 : (Permutation values values_sorted )) (PreH20 : (increasing values_sorted )) (PreH21 : (CoverageProfile queries n frequencies )) (PreH22 : (Permutation frequencies frequencies_sorted )) (PreH23 : (increasing frequencies_sorted )) (PreH24 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values_sorted 0)) /\ ((Znth k values_sorted 0) <= 200000)))) (PreH25 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k frequencies_sorted 0)) /\ ((Znth k frequencies_sorted 0) <= q)))) (PreH26 : (0 <= answer)) (PreH27 : (answer <= ((i * 200000 ) * q ))) (PreH28 : (DotProductPrefix values_sorted frequencies_sorted i answer )),
  TT && emp 
|--
  “ (DotProductPrefix values_sorted frequencies_sorted (i + 1 ) (answer + ((Znth i values_sorted 0) * (Znth i ((@app Z) (frequencies_sorted) (tail)) 0) ) ) ) ”
  &&  “ ((answer + ((Znth i values_sorted 0) * (Znth i ((@app Z) (frequencies_sorted) (tail)) 0) ) ) <= (((i + 1 ) * 200000 ) * q )) ”
  &&  “ (0 <= (answer + ((Znth i values_sorted 0) * (Znth i ((@app Z) (frequencies_sorted) (tail)) 0) ) )) ”
  &&  “ (Permutation values frequencies_sorted ) ”
  &&  “ (CoverageProfile queries n values ) ”
  &&  emp
).

Definition solver_entail_wit_10_split_goal_1 :=
forall (values: (@list Z)) (queries: (@list (Z * Z))) (lefts: (@list Z)) (rights: (@list Z)) (n: Z) (q: Z) (values_sorted: (@list Z)) (frequencies: (@list Z)) (frequencies_sorted: (@list Z)) (tail: (@list Z)) (diff: Z) (i: Z) (answer: Z)  `(Inhabited (Z * Z)) (PreH1 : (i < n)) (PreH2 : (diff <> 0)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (q = ((@Zlength (Z * Z)) (queries)))) (PreH5 : (((@Zlength Z) (lefts)) = q)) (PreH6 : (((@Zlength Z) (rights)) = q)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (1 <= q)) (PreH10 : (q <= 200000)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 200000)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < q)) -> (((0 <= ((@fst Z Z) ((Znth k queries inhabitant)))) /\ (((@fst Z Z) ((Znth k queries inhabitant))) <= ((@snd Z Z) ((Znth k queries inhabitant))))) /\ (((@snd Z Z) ((Znth k queries inhabitant))) < n)))) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : (((@Zlength Z) (values_sorted)) = n)) (PreH16 : (((@Zlength Z) (frequencies)) = n)) (PreH17 : (((@Zlength Z) (frequencies_sorted)) = n)) (PreH18 : (((@Zlength Z) (tail)) = 1)) (PreH19 : (Permutation values values_sorted )) (PreH20 : (increasing values_sorted )) (PreH21 : (CoverageProfile queries n frequencies )) (PreH22 : (Permutation frequencies frequencies_sorted )) (PreH23 : (increasing frequencies_sorted )) (PreH24 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values_sorted 0)) /\ ((Znth k values_sorted 0) <= 200000)))) (PreH25 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k frequencies_sorted 0)) /\ ((Znth k frequencies_sorted 0) <= q)))) (PreH26 : (0 <= answer)) (PreH27 : (answer <= ((i * 200000 ) * q ))) (PreH28 : (DotProductPrefix values_sorted frequencies_sorted i answer )),
  (DotProductPrefix values_sorted frequencies_sorted (i + 1 ) (answer + ((Znth i values_sorted 0) * (Znth i ((@app Z) (frequencies_sorted) (tail)) 0) ) ) )
.

Definition solver_entail_wit_10_split_goal_2 :=
forall (values: (@list Z)) (queries: (@list (Z * Z))) (lefts: (@list Z)) (rights: (@list Z)) (n: Z) (q: Z) (values_sorted: (@list Z)) (frequencies: (@list Z)) (frequencies_sorted: (@list Z)) (tail: (@list Z)) (diff: Z) (i: Z) (answer: Z)  `(Inhabited (Z * Z)) (PreH1 : (i < n)) (PreH2 : (diff <> 0)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (q = ((@Zlength (Z * Z)) (queries)))) (PreH5 : (((@Zlength Z) (lefts)) = q)) (PreH6 : (((@Zlength Z) (rights)) = q)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (1 <= q)) (PreH10 : (q <= 200000)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 200000)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < q)) -> (((0 <= ((@fst Z Z) ((Znth k queries inhabitant)))) /\ (((@fst Z Z) ((Znth k queries inhabitant))) <= ((@snd Z Z) ((Znth k queries inhabitant))))) /\ (((@snd Z Z) ((Znth k queries inhabitant))) < n)))) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : (((@Zlength Z) (values_sorted)) = n)) (PreH16 : (((@Zlength Z) (frequencies)) = n)) (PreH17 : (((@Zlength Z) (frequencies_sorted)) = n)) (PreH18 : (((@Zlength Z) (tail)) = 1)) (PreH19 : (Permutation values values_sorted )) (PreH20 : (increasing values_sorted )) (PreH21 : (CoverageProfile queries n frequencies )) (PreH22 : (Permutation frequencies frequencies_sorted )) (PreH23 : (increasing frequencies_sorted )) (PreH24 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values_sorted 0)) /\ ((Znth k values_sorted 0) <= 200000)))) (PreH25 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k frequencies_sorted 0)) /\ ((Znth k frequencies_sorted 0) <= q)))) (PreH26 : (0 <= answer)) (PreH27 : (answer <= ((i * 200000 ) * q ))) (PreH28 : (DotProductPrefix values_sorted frequencies_sorted i answer )),
  ((answer + ((Znth i values_sorted 0) * (Znth i ((@app Z) (frequencies_sorted) (tail)) 0) ) ) <= (((i + 1 ) * 200000 ) * q ))
.

Definition solver_entail_wit_10_split_goal_3 :=
forall (values: (@list Z)) (queries: (@list (Z * Z))) (lefts: (@list Z)) (rights: (@list Z)) (n: Z) (q: Z) (values_sorted: (@list Z)) (frequencies: (@list Z)) (frequencies_sorted: (@list Z)) (tail: (@list Z)) (diff: Z) (i: Z) (answer: Z)  `(Inhabited (Z * Z)) (PreH1 : (i < n)) (PreH2 : (diff <> 0)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (q = ((@Zlength (Z * Z)) (queries)))) (PreH5 : (((@Zlength Z) (lefts)) = q)) (PreH6 : (((@Zlength Z) (rights)) = q)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (1 <= q)) (PreH10 : (q <= 200000)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 200000)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < q)) -> (((0 <= ((@fst Z Z) ((Znth k queries inhabitant)))) /\ (((@fst Z Z) ((Znth k queries inhabitant))) <= ((@snd Z Z) ((Znth k queries inhabitant))))) /\ (((@snd Z Z) ((Znth k queries inhabitant))) < n)))) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : (((@Zlength Z) (values_sorted)) = n)) (PreH16 : (((@Zlength Z) (frequencies)) = n)) (PreH17 : (((@Zlength Z) (frequencies_sorted)) = n)) (PreH18 : (((@Zlength Z) (tail)) = 1)) (PreH19 : (Permutation values values_sorted )) (PreH20 : (increasing values_sorted )) (PreH21 : (CoverageProfile queries n frequencies )) (PreH22 : (Permutation frequencies frequencies_sorted )) (PreH23 : (increasing frequencies_sorted )) (PreH24 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values_sorted 0)) /\ ((Znth k values_sorted 0) <= 200000)))) (PreH25 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k frequencies_sorted 0)) /\ ((Znth k frequencies_sorted 0) <= q)))) (PreH26 : (0 <= answer)) (PreH27 : (answer <= ((i * 200000 ) * q ))) (PreH28 : (DotProductPrefix values_sorted frequencies_sorted i answer )),
  (0 <= (answer + ((Znth i values_sorted 0) * (Znth i ((@app Z) (frequencies_sorted) (tail)) 0) ) ))
.

Definition solver_entail_wit_10_split_goal_4 :=
forall (values: (@list Z)) (queries: (@list (Z * Z))) (lefts: (@list Z)) (rights: (@list Z)) (n: Z) (q: Z) (values_sorted: (@list Z)) (frequencies: (@list Z)) (frequencies_sorted: (@list Z)) (tail: (@list Z)) (diff: Z) (i: Z) (answer: Z)  `(Inhabited (Z * Z)) (PreH1 : (i < n)) (PreH2 : (diff <> 0)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (q = ((@Zlength (Z * Z)) (queries)))) (PreH5 : (((@Zlength Z) (lefts)) = q)) (PreH6 : (((@Zlength Z) (rights)) = q)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (1 <= q)) (PreH10 : (q <= 200000)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 200000)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < q)) -> (((0 <= ((@fst Z Z) ((Znth k queries inhabitant)))) /\ (((@fst Z Z) ((Znth k queries inhabitant))) <= ((@snd Z Z) ((Znth k queries inhabitant))))) /\ (((@snd Z Z) ((Znth k queries inhabitant))) < n)))) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : (((@Zlength Z) (values_sorted)) = n)) (PreH16 : (((@Zlength Z) (frequencies)) = n)) (PreH17 : (((@Zlength Z) (frequencies_sorted)) = n)) (PreH18 : (((@Zlength Z) (tail)) = 1)) (PreH19 : (Permutation values values_sorted )) (PreH20 : (increasing values_sorted )) (PreH21 : (CoverageProfile queries n frequencies )) (PreH22 : (Permutation frequencies frequencies_sorted )) (PreH23 : (increasing frequencies_sorted )) (PreH24 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values_sorted 0)) /\ ((Znth k values_sorted 0) <= 200000)))) (PreH25 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k frequencies_sorted 0)) /\ ((Znth k frequencies_sorted 0) <= q)))) (PreH26 : (0 <= answer)) (PreH27 : (answer <= ((i * 200000 ) * q ))) (PreH28 : (DotProductPrefix values_sorted frequencies_sorted i answer )),
  (Permutation values frequencies_sorted )
.

Definition solver_entail_wit_10_split_goal_5 :=
forall (values: (@list Z)) (queries: (@list (Z * Z))) (lefts: (@list Z)) (rights: (@list Z)) (n: Z) (q: Z) (values_sorted: (@list Z)) (frequencies: (@list Z)) (frequencies_sorted: (@list Z)) (tail: (@list Z)) (diff: Z) (i: Z) (answer: Z)  `(Inhabited (Z * Z)) (PreH1 : (i < n)) (PreH2 : (diff <> 0)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (q = ((@Zlength (Z * Z)) (queries)))) (PreH5 : (((@Zlength Z) (lefts)) = q)) (PreH6 : (((@Zlength Z) (rights)) = q)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (1 <= q)) (PreH10 : (q <= 200000)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 200000)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < q)) -> (((0 <= ((@fst Z Z) ((Znth k queries inhabitant)))) /\ (((@fst Z Z) ((Znth k queries inhabitant))) <= ((@snd Z Z) ((Znth k queries inhabitant))))) /\ (((@snd Z Z) ((Znth k queries inhabitant))) < n)))) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : (((@Zlength Z) (values_sorted)) = n)) (PreH16 : (((@Zlength Z) (frequencies)) = n)) (PreH17 : (((@Zlength Z) (frequencies_sorted)) = n)) (PreH18 : (((@Zlength Z) (tail)) = 1)) (PreH19 : (Permutation values values_sorted )) (PreH20 : (increasing values_sorted )) (PreH21 : (CoverageProfile queries n frequencies )) (PreH22 : (Permutation frequencies frequencies_sorted )) (PreH23 : (increasing frequencies_sorted )) (PreH24 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values_sorted 0)) /\ ((Znth k values_sorted 0) <= 200000)))) (PreH25 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k frequencies_sorted 0)) /\ ((Znth k frequencies_sorted 0) <= q)))) (PreH26 : (0 <= answer)) (PreH27 : (answer <= ((i * 200000 ) * q ))) (PreH28 : (DotProductPrefix values_sorted frequencies_sorted i answer )),
  (CoverageProfile queries n values )
.

Definition solver_return_wit_1 :=
(
forall (values: (@list Z)) (queries: (@list (Z * Z))) (lefts: (@list Z)) (rights: (@list Z)) (a: Z) (n: Z) (left: Z) (right: Z) (q: Z) (values_sorted: (@list Z)) (frequencies: (@list Z)) (frequencies_sorted: (@list Z)) (tail: (@list Z)) (diff: Z) (i: Z) (answer: Z)  `(Inhabited (Z * Z)) (PreH1 : (i >= n)) (PreH2 : (diff <> 0)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (q = ((@Zlength (Z * Z)) (queries)))) (PreH5 : (((@Zlength Z) (lefts)) = q)) (PreH6 : (((@Zlength Z) (rights)) = q)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (1 <= q)) (PreH10 : (q <= 200000)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 200000)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < q)) -> (((0 <= ((@fst Z Z) ((Znth k queries inhabitant)))) /\ (((@fst Z Z) ((Znth k queries inhabitant))) <= ((@snd Z Z) ((Znth k queries inhabitant))))) /\ (((@snd Z Z) ((Znth k queries inhabitant))) < n)))) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : (((@Zlength Z) (values_sorted)) = n)) (PreH16 : (((@Zlength Z) (frequencies)) = n)) (PreH17 : (((@Zlength Z) (frequencies_sorted)) = n)) (PreH18 : (((@Zlength Z) (tail)) = 1)) (PreH19 : (Permutation values values_sorted )) (PreH20 : (increasing values_sorted )) (PreH21 : (CoverageProfile queries n frequencies )) (PreH22 : (Permutation frequencies frequencies_sorted )) (PreH23 : (increasing frequencies_sorted )) (PreH24 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values_sorted 0)) /\ ((Znth k values_sorted 0) <= 200000)))) (PreH25 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k frequencies_sorted 0)) /\ ((Znth k frequencies_sorted 0) <= q)))) (PreH26 : (0 <= answer)) (PreH27 : (answer <= ((i * 200000 ) * q ))) (PreH28 : (DotProductPrefix values_sorted frequencies_sorted i answer )),
  (Int64Array.full a n values_sorted )
  **  (IntArray.full left q lefts )
  **  (IntArray.full right q rights )
|--
  EX (values_after: (@list Z)) ,
  “ (Spec values queries answer ) ”
  &&  “ (Permutation values values_after ) ”
  &&  (Int64Array.full a n values_after )
  **  (IntArray.full left q lefts )
  **  (IntArray.full right q rights )
) \/
(
forall (values: (@list Z)) (queries: (@list (Z * Z))) (lefts: (@list Z)) (rights: (@list Z)) (n: Z) (q: Z) (values_sorted: (@list Z)) (frequencies: (@list Z)) (frequencies_sorted: (@list Z)) (tail: (@list Z)) (diff: Z) (i: Z) (answer: Z)  `(Inhabited (Z * Z)) (PreH1 : (i >= n)) (PreH2 : (diff <> 0)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (q = ((@Zlength (Z * Z)) (queries)))) (PreH5 : (((@Zlength Z) (lefts)) = q)) (PreH6 : (((@Zlength Z) (rights)) = q)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (1 <= q)) (PreH10 : (q <= 200000)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 200000)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < q)) -> (((0 <= ((@fst Z Z) ((Znth k queries inhabitant)))) /\ (((@fst Z Z) ((Znth k queries inhabitant))) <= ((@snd Z Z) ((Znth k queries inhabitant))))) /\ (((@snd Z Z) ((Znth k queries inhabitant))) < n)))) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : (((@Zlength Z) (values_sorted)) = n)) (PreH16 : (((@Zlength Z) (frequencies)) = n)) (PreH17 : (((@Zlength Z) (frequencies_sorted)) = n)) (PreH18 : (((@Zlength Z) (tail)) = 1)) (PreH19 : (Permutation values values_sorted )) (PreH20 : (increasing values_sorted )) (PreH21 : (CoverageProfile queries n frequencies )) (PreH22 : (Permutation frequencies frequencies_sorted )) (PreH23 : (increasing frequencies_sorted )) (PreH24 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values_sorted 0)) /\ ((Znth k values_sorted 0) <= 200000)))) (PreH25 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k frequencies_sorted 0)) /\ ((Znth k frequencies_sorted 0) <= q)))) (PreH26 : (0 <= answer)) (PreH27 : (answer <= ((i * 200000 ) * q ))) (PreH28 : (DotProductPrefix values_sorted frequencies_sorted i answer )),
  TT && emp 
|--
  “ (Spec values queries answer ) ”
  &&  emp
).

Definition solver_return_wit_1_split_goal_1 :=
forall (values: (@list Z)) (queries: (@list (Z * Z))) (lefts: (@list Z)) (rights: (@list Z)) (n: Z) (q: Z) (values_sorted: (@list Z)) (frequencies: (@list Z)) (frequencies_sorted: (@list Z)) (tail: (@list Z)) (diff: Z) (i: Z) (answer: Z)  `(Inhabited (Z * Z)) (PreH1 : (i >= n)) (PreH2 : (diff <> 0)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (q = ((@Zlength (Z * Z)) (queries)))) (PreH5 : (((@Zlength Z) (lefts)) = q)) (PreH6 : (((@Zlength Z) (rights)) = q)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (1 <= q)) (PreH10 : (q <= 200000)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 200000)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < q)) -> (((0 <= ((@fst Z Z) ((Znth k queries inhabitant)))) /\ (((@fst Z Z) ((Znth k queries inhabitant))) <= ((@snd Z Z) ((Znth k queries inhabitant))))) /\ (((@snd Z Z) ((Znth k queries inhabitant))) < n)))) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : (((@Zlength Z) (values_sorted)) = n)) (PreH16 : (((@Zlength Z) (frequencies)) = n)) (PreH17 : (((@Zlength Z) (frequencies_sorted)) = n)) (PreH18 : (((@Zlength Z) (tail)) = 1)) (PreH19 : (Permutation values values_sorted )) (PreH20 : (increasing values_sorted )) (PreH21 : (CoverageProfile queries n frequencies )) (PreH22 : (Permutation frequencies frequencies_sorted )) (PreH23 : (increasing frequencies_sorted )) (PreH24 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values_sorted 0)) /\ ((Znth k values_sorted 0) <= 200000)))) (PreH25 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k frequencies_sorted 0)) /\ ((Znth k frequencies_sorted 0) <= q)))) (PreH26 : (0 <= answer)) (PreH27 : (answer <= ((i * 200000 ) * q ))) (PreH28 : (DotProductPrefix values_sorted frequencies_sorted i answer )),
  (Spec values queries answer )
.

Definition solver_partial_solve_wit_1 :=
forall (values: (@list Z)) (queries: (@list (Z * Z))) (lefts: (@list Z)) (rights: (@list Z)) (a: Z) (n: Z) (left: Z) (right: Z) (q: Z)  `(Inhabited (Z * Z)) (PreH1 : (1 <= ((@Zlength Z) (values)))) (PreH2 : (((@Zlength Z) (values)) <= 200000)) (PreH3 : (1 <= ((@Zlength (Z * Z)) (queries)))) (PreH4 : (((@Zlength (Z * Z)) (queries)) <= 200000)) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (values)))) -> ((1 <= (Znth i values 0)) /\ ((Znth i values 0) <= 200000)))) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength (Z * Z)) (queries)))) -> (((0 <= ((@fst Z Z) ((Znth i queries inhabitant)))) /\ (((@fst Z Z) ((Znth i queries inhabitant))) <= ((@snd Z Z) ((Znth i queries inhabitant))))) /\ (((@snd Z Z) ((Znth i queries inhabitant))) < ((@Zlength Z) (values)))))) (PreH7 : (n = ((@Zlength Z) (values)))) (PreH8 : (q = ((@Zlength (Z * Z)) (queries)))) (PreH9 : (((@Zlength Z) (lefts)) = q)) (PreH10 : (((@Zlength Z) (rights)) = q)) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < q)) -> ((((@fst Z Z) ((Znth i queries inhabitant))) = ((Znth i lefts 0) - 1 )) /\ (((@snd Z Z) ((Znth i queries inhabitant))) = ((Znth i rights 0) - 1 ))))),
  (Int64Array.full a n values )
  **  (IntArray.full left q lefts )
  **  (IntArray.full right q rights )
|--
  “ (0 <= (n + 1 )) ”
  &&  “ ((n + 1 ) = (n + 1 )) ”
  &&  “ (sizeof(INT64) = sizeof(INT64)) ”
  &&  “ (1 <= ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (values)) <= 200000) ”
  &&  “ (1 <= ((@Zlength (Z * Z)) (queries))) ”
  &&  “ (((@Zlength (Z * Z)) (queries)) <= 200000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (values)))) -> ((1 <= (Znth i values 0)) /\ ((Znth i values 0) <= 200000))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < ((@Zlength (Z * Z)) (queries)))) -> (((0 <= ((@fst Z Z) ((Znth i queries inhabitant)))) /\ (((@fst Z Z) ((Znth i queries inhabitant))) <= ((@snd Z Z) ((Znth i queries inhabitant))))) /\ (((@snd Z Z) ((Znth i queries inhabitant))) < ((@Zlength Z) (values))))) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (q = ((@Zlength (Z * Z)) (queries))) ”
  &&  “ (((@Zlength Z) (lefts)) = q) ”
  &&  “ (((@Zlength Z) (rights)) = q) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < q)) -> ((((@fst Z Z) ((Znth i queries inhabitant))) = ((Znth i lefts 0) - 1 )) /\ (((@snd Z Z) ((Znth i queries inhabitant))) = ((Znth i rights 0) - 1 )))) ”
  &&  (Int64Array.full a n values )
  **  (IntArray.full left q lefts )
  **  (IntArray.full right q rights )
.

Definition solver_partial_solve_wit_2 :=
forall (values: (@list Z)) (queries: (@list (Z * Z))) (lefts: (@list Z)) (rights: (@list Z)) (a: Z) (n: Z) (left: Z) (right: Z) (q: Z) (diff_data: (@list Z)) (diff: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : (0 <= ((Znth i lefts 0) - 1 ))) (PreH2 : (((Znth i lefts 0) - 1 ) < n)) (PreH3 : (0 <= (Znth i rights 0))) (PreH4 : ((Znth i rights 0) <= n)) (PreH5 : (q <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (q >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (i < q)) (PreH10 : (diff <> 0)) (PreH11 : (n = ((@Zlength Z) (values)))) (PreH12 : (q = ((@Zlength (Z * Z)) (queries)))) (PreH13 : (((@Zlength Z) (lefts)) = q)) (PreH14 : (((@Zlength Z) (rights)) = q)) (PreH15 : (1 <= n)) (PreH16 : (n <= 200000)) (PreH17 : (1 <= q)) (PreH18 : (q <= 200000)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 200000)))) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < q)) -> (((0 <= ((@fst Z Z) ((Znth k queries inhabitant)))) /\ (((@fst Z Z) ((Znth k queries inhabitant))) <= ((@snd Z Z) ((Znth k queries inhabitant))))) /\ (((@snd Z Z) ((Znth k queries inhabitant))) < n)))) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < q)) -> ((((@fst Z Z) ((Znth k queries inhabitant))) = ((Znth k lefts 0) - 1 )) /\ (((@snd Z Z) ((Znth k queries inhabitant))) = ((Znth k rights 0) - 1 ))))) (PreH22 : (0 <= i)) (PreH23 : (i <= q)) (PreH24 : (DifferencePrefix queries n i diff_data )) (PreH25 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-i) <= (Znth k diff_data 0)) /\ ((Znth k diff_data 0) <= i)))),
  (Int64Array.full a n values )
  **  (IntArray.full left q lefts )
  **  (IntArray.full right q rights )
  **  (Int64Array.full diff (n + 1 ) diff_data )
|--
  “ (0 <= ((Znth i lefts 0) - 1 )) ”
  &&  “ (((Znth i lefts 0) - 1 ) < n) ”
  &&  “ (0 <= (Znth i rights 0)) ”
  &&  “ ((Znth i rights 0) <= n) ”
  &&  “ (q <= INT_MAX) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (q >= INT_MIN) ”
  &&  “ (n >= INT_MIN) ”
  &&  “ (i < q) ”
  &&  “ (diff <> 0) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (q = ((@Zlength (Z * Z)) (queries))) ”
  &&  “ (((@Zlength Z) (lefts)) = q) ”
  &&  “ (((@Zlength Z) (rights)) = q) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= q) ”
  &&  “ (q <= 200000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 200000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < q)) -> (((0 <= ((@fst Z Z) ((Znth k queries inhabitant)))) /\ (((@fst Z Z) ((Znth k queries inhabitant))) <= ((@snd Z Z) ((Znth k queries inhabitant))))) /\ (((@snd Z Z) ((Znth k queries inhabitant))) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < q)) -> ((((@fst Z Z) ((Znth k queries inhabitant))) = ((Znth k lefts 0) - 1 )) /\ (((@snd Z Z) ((Znth k queries inhabitant))) = ((Znth k rights 0) - 1 )))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= q) ”
  &&  “ (DifferencePrefix queries n i diff_data ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-i) <= (Znth k diff_data 0)) /\ ((Znth k diff_data 0) <= i))) ”
  &&  (((left + (i * sizeof(INT)))) # Int  |-> (Znth i lefts 0))
  **  (IntArray.missing_i left i 0 q lefts )
  **  (Int64Array.full a n values )
  **  (IntArray.full right q rights )
  **  (Int64Array.full diff (n + 1 ) diff_data )
.

Definition solver_partial_solve_wit_3 :=
forall (values: (@list Z)) (queries: (@list (Z * Z))) (lefts: (@list Z)) (rights: (@list Z)) (a: Z) (n: Z) (left: Z) (right: Z) (q: Z) (diff_data: (@list Z)) (diff: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : (0 <= ((Znth i lefts 0) - 1 ))) (PreH2 : (((Znth i lefts 0) - 1 ) < n)) (PreH3 : (0 <= (Znth i rights 0))) (PreH4 : ((Znth i rights 0) <= n)) (PreH5 : (q <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (q >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (i < q)) (PreH10 : (diff <> 0)) (PreH11 : (n = ((@Zlength Z) (values)))) (PreH12 : (q = ((@Zlength (Z * Z)) (queries)))) (PreH13 : (((@Zlength Z) (lefts)) = q)) (PreH14 : (((@Zlength Z) (rights)) = q)) (PreH15 : (1 <= n)) (PreH16 : (n <= 200000)) (PreH17 : (1 <= q)) (PreH18 : (q <= 200000)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 200000)))) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < q)) -> (((0 <= ((@fst Z Z) ((Znth k queries inhabitant)))) /\ (((@fst Z Z) ((Znth k queries inhabitant))) <= ((@snd Z Z) ((Znth k queries inhabitant))))) /\ (((@snd Z Z) ((Znth k queries inhabitant))) < n)))) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < q)) -> ((((@fst Z Z) ((Znth k queries inhabitant))) = ((Znth k lefts 0) - 1 )) /\ (((@snd Z Z) ((Znth k queries inhabitant))) = ((Znth k rights 0) - 1 ))))) (PreH22 : (0 <= i)) (PreH23 : (i <= q)) (PreH24 : (DifferencePrefix queries n i diff_data )) (PreH25 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-i) <= (Znth k diff_data 0)) /\ ((Znth k diff_data 0) <= i)))),
  (IntArray.full left q lefts )
  **  (Int64Array.full a n values )
  **  (IntArray.full right q rights )
  **  (Int64Array.full diff (n + 1 ) diff_data )
|--
  “ (0 <= ((Znth i lefts 0) - 1 )) ”
  &&  “ (((Znth i lefts 0) - 1 ) < n) ”
  &&  “ (0 <= (Znth i rights 0)) ”
  &&  “ ((Znth i rights 0) <= n) ”
  &&  “ (q <= INT_MAX) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (q >= INT_MIN) ”
  &&  “ (n >= INT_MIN) ”
  &&  “ (i < q) ”
  &&  “ (diff <> 0) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (q = ((@Zlength (Z * Z)) (queries))) ”
  &&  “ (((@Zlength Z) (lefts)) = q) ”
  &&  “ (((@Zlength Z) (rights)) = q) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= q) ”
  &&  “ (q <= 200000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 200000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < q)) -> (((0 <= ((@fst Z Z) ((Znth k queries inhabitant)))) /\ (((@fst Z Z) ((Znth k queries inhabitant))) <= ((@snd Z Z) ((Znth k queries inhabitant))))) /\ (((@snd Z Z) ((Znth k queries inhabitant))) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < q)) -> ((((@fst Z Z) ((Znth k queries inhabitant))) = ((Znth k lefts 0) - 1 )) /\ (((@snd Z Z) ((Znth k queries inhabitant))) = ((Znth k rights 0) - 1 )))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= q) ”
  &&  “ (DifferencePrefix queries n i diff_data ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-i) <= (Znth k diff_data 0)) /\ ((Znth k diff_data 0) <= i))) ”
  &&  (((diff + (((Znth i lefts 0) - 1 ) * sizeof(INT64)))) # Int64  |-> (Znth ((Znth i lefts 0) - 1 ) diff_data 0))
  **  (Int64Array.missing_i diff ((Znth i lefts 0) - 1 ) 0 (n + 1 ) diff_data )
  **  (IntArray.full left q lefts )
  **  (Int64Array.full a n values )
  **  (IntArray.full right q rights )
.

Definition solver_partial_solve_wit_4 :=
forall (values: (@list Z)) (queries: (@list (Z * Z))) (lefts: (@list Z)) (rights: (@list Z)) (a: Z) (n: Z) (left: Z) (right: Z) (q: Z) (diff_data: (@list Z)) (diff: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : (0 <= ((Znth i lefts 0) - 1 ))) (PreH2 : (((Znth i lefts 0) - 1 ) < n)) (PreH3 : (0 <= (Znth i rights 0))) (PreH4 : ((Znth i rights 0) <= n)) (PreH5 : (q <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (q >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (i < q)) (PreH10 : (diff <> 0)) (PreH11 : (n = ((@Zlength Z) (values)))) (PreH12 : (q = ((@Zlength (Z * Z)) (queries)))) (PreH13 : (((@Zlength Z) (lefts)) = q)) (PreH14 : (((@Zlength Z) (rights)) = q)) (PreH15 : (1 <= n)) (PreH16 : (n <= 200000)) (PreH17 : (1 <= q)) (PreH18 : (q <= 200000)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 200000)))) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < q)) -> (((0 <= ((@fst Z Z) ((Znth k queries inhabitant)))) /\ (((@fst Z Z) ((Znth k queries inhabitant))) <= ((@snd Z Z) ((Znth k queries inhabitant))))) /\ (((@snd Z Z) ((Znth k queries inhabitant))) < n)))) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < q)) -> ((((@fst Z Z) ((Znth k queries inhabitant))) = ((Znth k lefts 0) - 1 )) /\ (((@snd Z Z) ((Znth k queries inhabitant))) = ((Znth k rights 0) - 1 ))))) (PreH22 : (0 <= i)) (PreH23 : (i <= q)) (PreH24 : (DifferencePrefix queries n i diff_data )) (PreH25 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-i) <= (Znth k diff_data 0)) /\ ((Znth k diff_data 0) <= i)))),
  (Int64Array.full diff (n + 1 ) diff_data )
  **  (IntArray.full left q lefts )
  **  (Int64Array.full a n values )
  **  (IntArray.full right q rights )
|--
  “ (0 <= ((Znth i lefts 0) - 1 )) ”
  &&  “ (((Znth i lefts 0) - 1 ) < n) ”
  &&  “ (0 <= (Znth i rights 0)) ”
  &&  “ ((Znth i rights 0) <= n) ”
  &&  “ (q <= INT_MAX) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (q >= INT_MIN) ”
  &&  “ (n >= INT_MIN) ”
  &&  “ (i < q) ”
  &&  “ (diff <> 0) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (q = ((@Zlength (Z * Z)) (queries))) ”
  &&  “ (((@Zlength Z) (lefts)) = q) ”
  &&  “ (((@Zlength Z) (rights)) = q) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= q) ”
  &&  “ (q <= 200000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 200000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < q)) -> (((0 <= ((@fst Z Z) ((Znth k queries inhabitant)))) /\ (((@fst Z Z) ((Znth k queries inhabitant))) <= ((@snd Z Z) ((Znth k queries inhabitant))))) /\ (((@snd Z Z) ((Znth k queries inhabitant))) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < q)) -> ((((@fst Z Z) ((Znth k queries inhabitant))) = ((Znth k lefts 0) - 1 )) /\ (((@snd Z Z) ((Znth k queries inhabitant))) = ((Znth k rights 0) - 1 )))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= q) ”
  &&  “ (DifferencePrefix queries n i diff_data ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-i) <= (Znth k diff_data 0)) /\ ((Znth k diff_data 0) <= i))) ”
  &&  (((diff + (((Znth i lefts 0) - 1 ) * sizeof(INT64)))) # Int64  |->_)
  **  (Int64Array.missing_i diff ((Znth i lefts 0) - 1 ) 0 (n + 1 ) diff_data )
  **  (IntArray.full left q lefts )
  **  (Int64Array.full a n values )
  **  (IntArray.full right q rights )
.

Definition solver_partial_solve_wit_5 :=
forall (values: (@list Z)) (queries: (@list (Z * Z))) (lefts: (@list Z)) (rights: (@list Z)) (a: Z) (n: Z) (left: Z) (right: Z) (q: Z) (diff_data: (@list Z)) (diff: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : (0 <= ((Znth i lefts 0) - 1 ))) (PreH2 : (((Znth i lefts 0) - 1 ) < n)) (PreH3 : (0 <= (Znth i rights 0))) (PreH4 : ((Znth i rights 0) <= n)) (PreH5 : (q <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (q >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (i < q)) (PreH10 : (diff <> 0)) (PreH11 : (n = ((@Zlength Z) (values)))) (PreH12 : (q = ((@Zlength (Z * Z)) (queries)))) (PreH13 : (((@Zlength Z) (lefts)) = q)) (PreH14 : (((@Zlength Z) (rights)) = q)) (PreH15 : (1 <= n)) (PreH16 : (n <= 200000)) (PreH17 : (1 <= q)) (PreH18 : (q <= 200000)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 200000)))) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < q)) -> (((0 <= ((@fst Z Z) ((Znth k queries inhabitant)))) /\ (((@fst Z Z) ((Znth k queries inhabitant))) <= ((@snd Z Z) ((Znth k queries inhabitant))))) /\ (((@snd Z Z) ((Znth k queries inhabitant))) < n)))) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < q)) -> ((((@fst Z Z) ((Znth k queries inhabitant))) = ((Znth k lefts 0) - 1 )) /\ (((@snd Z Z) ((Znth k queries inhabitant))) = ((Znth k rights 0) - 1 ))))) (PreH22 : (0 <= i)) (PreH23 : (i <= q)) (PreH24 : (DifferencePrefix queries n i diff_data )) (PreH25 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-i) <= (Znth k diff_data 0)) /\ ((Znth k diff_data 0) <= i)))),
  (Int64Array.full diff (n + 1 ) ((@replace_Znth Z) (((Znth i lefts 0) - 1 )) (((Znth ((Znth i lefts 0) - 1 ) diff_data 0) + 1 )) (diff_data)) )
  **  (IntArray.full left q lefts )
  **  (Int64Array.full a n values )
  **  (IntArray.full right q rights )
|--
  “ (0 <= ((Znth i lefts 0) - 1 )) ”
  &&  “ (((Znth i lefts 0) - 1 ) < n) ”
  &&  “ (0 <= (Znth i rights 0)) ”
  &&  “ ((Znth i rights 0) <= n) ”
  &&  “ (q <= INT_MAX) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (q >= INT_MIN) ”
  &&  “ (n >= INT_MIN) ”
  &&  “ (i < q) ”
  &&  “ (diff <> 0) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (q = ((@Zlength (Z * Z)) (queries))) ”
  &&  “ (((@Zlength Z) (lefts)) = q) ”
  &&  “ (((@Zlength Z) (rights)) = q) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= q) ”
  &&  “ (q <= 200000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 200000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < q)) -> (((0 <= ((@fst Z Z) ((Znth k queries inhabitant)))) /\ (((@fst Z Z) ((Znth k queries inhabitant))) <= ((@snd Z Z) ((Znth k queries inhabitant))))) /\ (((@snd Z Z) ((Znth k queries inhabitant))) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < q)) -> ((((@fst Z Z) ((Znth k queries inhabitant))) = ((Znth k lefts 0) - 1 )) /\ (((@snd Z Z) ((Znth k queries inhabitant))) = ((Znth k rights 0) - 1 )))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= q) ”
  &&  “ (DifferencePrefix queries n i diff_data ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-i) <= (Znth k diff_data 0)) /\ ((Znth k diff_data 0) <= i))) ”
  &&  (((right + (i * sizeof(INT)))) # Int  |-> (Znth i rights 0))
  **  (IntArray.missing_i right i 0 q rights )
  **  (Int64Array.full diff (n + 1 ) ((@replace_Znth Z) (((Znth i lefts 0) - 1 )) (((Znth ((Znth i lefts 0) - 1 ) diff_data 0) + 1 )) (diff_data)) )
  **  (IntArray.full left q lefts )
  **  (Int64Array.full a n values )
.

Definition solver_partial_solve_wit_6 :=
forall (values: (@list Z)) (queries: (@list (Z * Z))) (lefts: (@list Z)) (rights: (@list Z)) (a: Z) (n: Z) (left: Z) (right: Z) (q: Z) (diff_data: (@list Z)) (diff: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : (0 <= ((Znth i lefts 0) - 1 ))) (PreH2 : (((Znth i lefts 0) - 1 ) < n)) (PreH3 : (0 <= (Znth i rights 0))) (PreH4 : ((Znth i rights 0) <= n)) (PreH5 : (q <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (q >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (i < q)) (PreH10 : (diff <> 0)) (PreH11 : (n = ((@Zlength Z) (values)))) (PreH12 : (q = ((@Zlength (Z * Z)) (queries)))) (PreH13 : (((@Zlength Z) (lefts)) = q)) (PreH14 : (((@Zlength Z) (rights)) = q)) (PreH15 : (1 <= n)) (PreH16 : (n <= 200000)) (PreH17 : (1 <= q)) (PreH18 : (q <= 200000)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 200000)))) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < q)) -> (((0 <= ((@fst Z Z) ((Znth k queries inhabitant)))) /\ (((@fst Z Z) ((Znth k queries inhabitant))) <= ((@snd Z Z) ((Znth k queries inhabitant))))) /\ (((@snd Z Z) ((Znth k queries inhabitant))) < n)))) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < q)) -> ((((@fst Z Z) ((Znth k queries inhabitant))) = ((Znth k lefts 0) - 1 )) /\ (((@snd Z Z) ((Znth k queries inhabitant))) = ((Znth k rights 0) - 1 ))))) (PreH22 : (0 <= i)) (PreH23 : (i <= q)) (PreH24 : (DifferencePrefix queries n i diff_data )) (PreH25 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-i) <= (Znth k diff_data 0)) /\ ((Znth k diff_data 0) <= i)))),
  (IntArray.full right q rights )
  **  (Int64Array.full diff (n + 1 ) ((@replace_Znth Z) (((Znth i lefts 0) - 1 )) (((Znth ((Znth i lefts 0) - 1 ) diff_data 0) + 1 )) (diff_data)) )
  **  (IntArray.full left q lefts )
  **  (Int64Array.full a n values )
|--
  “ (0 <= ((Znth i lefts 0) - 1 )) ”
  &&  “ (((Znth i lefts 0) - 1 ) < n) ”
  &&  “ (0 <= (Znth i rights 0)) ”
  &&  “ ((Znth i rights 0) <= n) ”
  &&  “ (q <= INT_MAX) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (q >= INT_MIN) ”
  &&  “ (n >= INT_MIN) ”
  &&  “ (i < q) ”
  &&  “ (diff <> 0) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (q = ((@Zlength (Z * Z)) (queries))) ”
  &&  “ (((@Zlength Z) (lefts)) = q) ”
  &&  “ (((@Zlength Z) (rights)) = q) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= q) ”
  &&  “ (q <= 200000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 200000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < q)) -> (((0 <= ((@fst Z Z) ((Znth k queries inhabitant)))) /\ (((@fst Z Z) ((Znth k queries inhabitant))) <= ((@snd Z Z) ((Znth k queries inhabitant))))) /\ (((@snd Z Z) ((Znth k queries inhabitant))) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < q)) -> ((((@fst Z Z) ((Znth k queries inhabitant))) = ((Znth k lefts 0) - 1 )) /\ (((@snd Z Z) ((Znth k queries inhabitant))) = ((Znth k rights 0) - 1 )))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= q) ”
  &&  “ (DifferencePrefix queries n i diff_data ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-i) <= (Znth k diff_data 0)) /\ ((Znth k diff_data 0) <= i))) ”
  &&  (((diff + ((Znth i rights 0) * sizeof(INT64)))) # Int64  |-> (Znth (Znth i rights 0) ((@replace_Znth Z) (((Znth i lefts 0) - 1 )) (((Znth ((Znth i lefts 0) - 1 ) diff_data 0) + 1 )) (diff_data)) 0))
  **  (Int64Array.missing_i diff (Znth i rights 0) 0 (n + 1 ) ((@replace_Znth Z) (((Znth i lefts 0) - 1 )) (((Znth ((Znth i lefts 0) - 1 ) diff_data 0) + 1 )) (diff_data)) )
  **  (IntArray.full right q rights )
  **  (IntArray.full left q lefts )
  **  (Int64Array.full a n values )
.

Definition solver_partial_solve_wit_7 :=
forall (values: (@list Z)) (queries: (@list (Z * Z))) (lefts: (@list Z)) (rights: (@list Z)) (a: Z) (n: Z) (left: Z) (right: Z) (q: Z) (diff_data: (@list Z)) (diff: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : (0 <= ((Znth i lefts 0) - 1 ))) (PreH2 : (((Znth i lefts 0) - 1 ) < n)) (PreH3 : (0 <= (Znth i rights 0))) (PreH4 : ((Znth i rights 0) <= n)) (PreH5 : (q <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (q >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (i < q)) (PreH10 : (diff <> 0)) (PreH11 : (n = ((@Zlength Z) (values)))) (PreH12 : (q = ((@Zlength (Z * Z)) (queries)))) (PreH13 : (((@Zlength Z) (lefts)) = q)) (PreH14 : (((@Zlength Z) (rights)) = q)) (PreH15 : (1 <= n)) (PreH16 : (n <= 200000)) (PreH17 : (1 <= q)) (PreH18 : (q <= 200000)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 200000)))) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < q)) -> (((0 <= ((@fst Z Z) ((Znth k queries inhabitant)))) /\ (((@fst Z Z) ((Znth k queries inhabitant))) <= ((@snd Z Z) ((Znth k queries inhabitant))))) /\ (((@snd Z Z) ((Znth k queries inhabitant))) < n)))) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < q)) -> ((((@fst Z Z) ((Znth k queries inhabitant))) = ((Znth k lefts 0) - 1 )) /\ (((@snd Z Z) ((Znth k queries inhabitant))) = ((Znth k rights 0) - 1 ))))) (PreH22 : (0 <= i)) (PreH23 : (i <= q)) (PreH24 : (DifferencePrefix queries n i diff_data )) (PreH25 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-i) <= (Znth k diff_data 0)) /\ ((Znth k diff_data 0) <= i)))),
  (Int64Array.full diff (n + 1 ) ((@replace_Znth Z) (((Znth i lefts 0) - 1 )) (((Znth ((Znth i lefts 0) - 1 ) diff_data 0) + 1 )) (diff_data)) )
  **  (IntArray.full right q rights )
  **  (IntArray.full left q lefts )
  **  (Int64Array.full a n values )
|--
  “ (0 <= ((Znth i lefts 0) - 1 )) ”
  &&  “ (((Znth i lefts 0) - 1 ) < n) ”
  &&  “ (0 <= (Znth i rights 0)) ”
  &&  “ ((Znth i rights 0) <= n) ”
  &&  “ (q <= INT_MAX) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (q >= INT_MIN) ”
  &&  “ (n >= INT_MIN) ”
  &&  “ (i < q) ”
  &&  “ (diff <> 0) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (q = ((@Zlength (Z * Z)) (queries))) ”
  &&  “ (((@Zlength Z) (lefts)) = q) ”
  &&  “ (((@Zlength Z) (rights)) = q) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= q) ”
  &&  “ (q <= 200000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 200000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < q)) -> (((0 <= ((@fst Z Z) ((Znth k queries inhabitant)))) /\ (((@fst Z Z) ((Znth k queries inhabitant))) <= ((@snd Z Z) ((Znth k queries inhabitant))))) /\ (((@snd Z Z) ((Znth k queries inhabitant))) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < q)) -> ((((@fst Z Z) ((Znth k queries inhabitant))) = ((Znth k lefts 0) - 1 )) /\ (((@snd Z Z) ((Znth k queries inhabitant))) = ((Znth k rights 0) - 1 )))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= q) ”
  &&  “ (DifferencePrefix queries n i diff_data ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-i) <= (Znth k diff_data 0)) /\ ((Znth k diff_data 0) <= i))) ”
  &&  (((diff + ((Znth i rights 0) * sizeof(INT64)))) # Int64  |->_)
  **  (Int64Array.missing_i diff (Znth i rights 0) 0 (n + 1 ) ((@replace_Znth Z) (((Znth i lefts 0) - 1 )) (((Znth ((Znth i lefts 0) - 1 ) diff_data 0) + 1 )) (diff_data)) )
  **  (IntArray.full right q rights )
  **  (IntArray.full left q lefts )
  **  (Int64Array.full a n values )
.

Definition solver_partial_solve_wit_8 :=
forall (values: (@list Z)) (queries: (@list (Z * Z))) (lefts: (@list Z)) (rights: (@list Z)) (a: Z) (n: Z) (left: Z) (right: Z) (q: Z) (diff_data: (@list Z)) (diff: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : (i < n)) (PreH2 : (diff <> 0)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (q = ((@Zlength (Z * Z)) (queries)))) (PreH5 : (((@Zlength Z) (lefts)) = q)) (PreH6 : (((@Zlength Z) (rights)) = q)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (1 <= q)) (PreH10 : (q <= 200000)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 200000)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < q)) -> (((0 <= ((@fst Z Z) ((Znth k queries inhabitant)))) /\ (((@fst Z Z) ((Znth k queries inhabitant))) <= ((@snd Z Z) ((Znth k queries inhabitant))))) /\ (((@snd Z Z) ((Znth k queries inhabitant))) < n)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < q)) -> ((((@fst Z Z) ((Znth k queries inhabitant))) = ((Znth k lefts 0) - 1 )) /\ (((@snd Z Z) ((Znth k queries inhabitant))) = ((Znth k rights 0) - 1 ))))) (PreH14 : (1 <= i)) (PreH15 : (i <= n)) (PreH16 : (CoveragePrefixState queries n i diff_data )) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-q) <= (Znth k diff_data 0)) /\ ((Znth k diff_data 0) <= q)))),
  (Int64Array.full a n values )
  **  (IntArray.full left q lefts )
  **  (IntArray.full right q rights )
  **  (Int64Array.full diff (n + 1 ) diff_data )
|--
  “ (i < n) ”
  &&  “ (diff <> 0) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (q = ((@Zlength (Z * Z)) (queries))) ”
  &&  “ (((@Zlength Z) (lefts)) = q) ”
  &&  “ (((@Zlength Z) (rights)) = q) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= q) ”
  &&  “ (q <= 200000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 200000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < q)) -> (((0 <= ((@fst Z Z) ((Znth k queries inhabitant)))) /\ (((@fst Z Z) ((Znth k queries inhabitant))) <= ((@snd Z Z) ((Znth k queries inhabitant))))) /\ (((@snd Z Z) ((Znth k queries inhabitant))) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < q)) -> ((((@fst Z Z) ((Znth k queries inhabitant))) = ((Znth k lefts 0) - 1 )) /\ (((@snd Z Z) ((Znth k queries inhabitant))) = ((Znth k rights 0) - 1 )))) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (CoveragePrefixState queries n i diff_data ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-q) <= (Znth k diff_data 0)) /\ ((Znth k diff_data 0) <= q))) ”
  &&  (((diff + (i * sizeof(INT64)))) # Int64  |-> (Znth i diff_data 0))
  **  (Int64Array.missing_i diff i 0 (n + 1 ) diff_data )
  **  (Int64Array.full a n values )
  **  (IntArray.full left q lefts )
  **  (IntArray.full right q rights )
.

Definition solver_partial_solve_wit_9 :=
forall (values: (@list Z)) (queries: (@list (Z * Z))) (lefts: (@list Z)) (rights: (@list Z)) (a: Z) (n: Z) (left: Z) (right: Z) (q: Z) (diff_data: (@list Z)) (diff: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : (i < n)) (PreH2 : (diff <> 0)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (q = ((@Zlength (Z * Z)) (queries)))) (PreH5 : (((@Zlength Z) (lefts)) = q)) (PreH6 : (((@Zlength Z) (rights)) = q)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (1 <= q)) (PreH10 : (q <= 200000)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 200000)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < q)) -> (((0 <= ((@fst Z Z) ((Znth k queries inhabitant)))) /\ (((@fst Z Z) ((Znth k queries inhabitant))) <= ((@snd Z Z) ((Znth k queries inhabitant))))) /\ (((@snd Z Z) ((Znth k queries inhabitant))) < n)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < q)) -> ((((@fst Z Z) ((Znth k queries inhabitant))) = ((Znth k lefts 0) - 1 )) /\ (((@snd Z Z) ((Znth k queries inhabitant))) = ((Znth k rights 0) - 1 ))))) (PreH14 : (1 <= i)) (PreH15 : (i <= n)) (PreH16 : (CoveragePrefixState queries n i diff_data )) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-q) <= (Znth k diff_data 0)) /\ ((Znth k diff_data 0) <= q)))),
  (Int64Array.full diff (n + 1 ) diff_data )
  **  (Int64Array.full a n values )
  **  (IntArray.full left q lefts )
  **  (IntArray.full right q rights )
|--
  “ (i < n) ”
  &&  “ (diff <> 0) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (q = ((@Zlength (Z * Z)) (queries))) ”
  &&  “ (((@Zlength Z) (lefts)) = q) ”
  &&  “ (((@Zlength Z) (rights)) = q) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= q) ”
  &&  “ (q <= 200000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 200000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < q)) -> (((0 <= ((@fst Z Z) ((Znth k queries inhabitant)))) /\ (((@fst Z Z) ((Znth k queries inhabitant))) <= ((@snd Z Z) ((Znth k queries inhabitant))))) /\ (((@snd Z Z) ((Znth k queries inhabitant))) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < q)) -> ((((@fst Z Z) ((Znth k queries inhabitant))) = ((Znth k lefts 0) - 1 )) /\ (((@snd Z Z) ((Znth k queries inhabitant))) = ((Znth k rights 0) - 1 )))) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (CoveragePrefixState queries n i diff_data ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-q) <= (Znth k diff_data 0)) /\ ((Znth k diff_data 0) <= q))) ”
  &&  (((diff + ((i - 1 ) * sizeof(INT64)))) # Int64  |-> (Znth (i - 1 ) diff_data 0))
  **  (Int64Array.missing_i diff (i - 1 ) 0 (n + 1 ) diff_data )
  **  (Int64Array.full a n values )
  **  (IntArray.full left q lefts )
  **  (IntArray.full right q rights )
.

Definition solver_partial_solve_wit_10 :=
forall (values: (@list Z)) (queries: (@list (Z * Z))) (lefts: (@list Z)) (rights: (@list Z)) (a: Z) (n: Z) (left: Z) (right: Z) (q: Z) (diff_data: (@list Z)) (diff: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : (i < n)) (PreH2 : (diff <> 0)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (q = ((@Zlength (Z * Z)) (queries)))) (PreH5 : (((@Zlength Z) (lefts)) = q)) (PreH6 : (((@Zlength Z) (rights)) = q)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (1 <= q)) (PreH10 : (q <= 200000)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 200000)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < q)) -> (((0 <= ((@fst Z Z) ((Znth k queries inhabitant)))) /\ (((@fst Z Z) ((Znth k queries inhabitant))) <= ((@snd Z Z) ((Znth k queries inhabitant))))) /\ (((@snd Z Z) ((Znth k queries inhabitant))) < n)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < q)) -> ((((@fst Z Z) ((Znth k queries inhabitant))) = ((Znth k lefts 0) - 1 )) /\ (((@snd Z Z) ((Znth k queries inhabitant))) = ((Znth k rights 0) - 1 ))))) (PreH14 : (1 <= i)) (PreH15 : (i <= n)) (PreH16 : (CoveragePrefixState queries n i diff_data )) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-q) <= (Znth k diff_data 0)) /\ ((Znth k diff_data 0) <= q)))),
  (Int64Array.full diff (n + 1 ) diff_data )
  **  (Int64Array.full a n values )
  **  (IntArray.full left q lefts )
  **  (IntArray.full right q rights )
|--
  “ (i < n) ”
  &&  “ (diff <> 0) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (q = ((@Zlength (Z * Z)) (queries))) ”
  &&  “ (((@Zlength Z) (lefts)) = q) ”
  &&  “ (((@Zlength Z) (rights)) = q) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= q) ”
  &&  “ (q <= 200000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 200000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < q)) -> (((0 <= ((@fst Z Z) ((Znth k queries inhabitant)))) /\ (((@fst Z Z) ((Znth k queries inhabitant))) <= ((@snd Z Z) ((Znth k queries inhabitant))))) /\ (((@snd Z Z) ((Znth k queries inhabitant))) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < q)) -> ((((@fst Z Z) ((Znth k queries inhabitant))) = ((Znth k lefts 0) - 1 )) /\ (((@snd Z Z) ((Znth k queries inhabitant))) = ((Znth k rights 0) - 1 )))) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (CoveragePrefixState queries n i diff_data ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> (((-q) <= (Znth k diff_data 0)) /\ ((Znth k diff_data 0) <= q))) ”
  &&  (((diff + (i * sizeof(INT64)))) # Int64  |->_)
  **  (Int64Array.missing_i diff i 0 (n + 1 ) diff_data )
  **  (Int64Array.full a n values )
  **  (IntArray.full left q lefts )
  **  (IntArray.full right q rights )
.

Definition solver_partial_solve_wit_11 :=
forall (values: (@list Z)) (queries: (@list (Z * Z))) (lefts: (@list Z)) (rights: (@list Z)) (a: Z) (n: Z) (left: Z) (right: Z) (q: Z) (frequencies: (@list Z)) (tail: (@list Z)) (diff: Z)  `(Inhabited (Z * Z)) (PreH1 : (diff <> 0)) (PreH2 : (n = ((@Zlength Z) (values)))) (PreH3 : (q = ((@Zlength (Z * Z)) (queries)))) (PreH4 : (((@Zlength Z) (lefts)) = q)) (PreH5 : (((@Zlength Z) (rights)) = q)) (PreH6 : (1 <= n)) (PreH7 : (n <= 200000)) (PreH8 : (1 <= q)) (PreH9 : (q <= 200000)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 200000)))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < q)) -> (((0 <= ((@fst Z Z) ((Znth k queries inhabitant)))) /\ (((@fst Z Z) ((Znth k queries inhabitant))) <= ((@snd Z Z) ((Znth k queries inhabitant))))) /\ (((@snd Z Z) ((Znth k queries inhabitant))) < n)))) (PreH12 : (((@Zlength Z) (frequencies)) = n)) (PreH13 : (((@Zlength Z) (tail)) = 1)) (PreH14 : (CoverageProfile queries n frequencies )) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k frequencies 0)) /\ ((Znth k frequencies 0) <= q)))),
  (Int64Array.full a n values )
  **  (IntArray.full left q lefts )
  **  (IntArray.full right q rights )
  **  (Int64Array.full diff n frequencies )
  **  (Int64Array.full (diff + (n * sizeof(INT64))) 1 tail )
|--
  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (sizeof(INT64) = sizeof(INT64)) ”
  &&  “ (diff <> 0) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (q = ((@Zlength (Z * Z)) (queries))) ”
  &&  “ (((@Zlength Z) (lefts)) = q) ”
  &&  “ (((@Zlength Z) (rights)) = q) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= q) ”
  &&  “ (q <= 200000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 200000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < q)) -> (((0 <= ((@fst Z Z) ((Znth k queries inhabitant)))) /\ (((@fst Z Z) ((Znth k queries inhabitant))) <= ((@snd Z Z) ((Znth k queries inhabitant))))) /\ (((@snd Z Z) ((Znth k queries inhabitant))) < n))) ”
  &&  “ (((@Zlength Z) (frequencies)) = n) ”
  &&  “ (((@Zlength Z) (tail)) = 1) ”
  &&  “ (CoverageProfile queries n frequencies ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k frequencies 0)) /\ ((Znth k frequencies 0) <= q))) ”
  &&  (Int64Array.full a n values )
  **  (IntArray.full left q lefts )
  **  (IntArray.full right q rights )
  **  (Int64Array.full diff n frequencies )
  **  (Int64Array.full (diff + (n * sizeof(INT64))) 1 tail )
.

Definition solver_partial_solve_wit_12 :=
forall (values: (@list Z)) (queries: (@list (Z * Z))) (lefts: (@list Z)) (rights: (@list Z)) (a: Z) (n: Z) (left: Z) (right: Z) (q: Z) (values_sorted: (@list Z)) (frequencies: (@list Z)) (tail: (@list Z)) (diff: Z)  `(Inhabited (Z * Z)) (PreH1 : (diff <> 0)) (PreH2 : (n = ((@Zlength Z) (values)))) (PreH3 : (q = ((@Zlength (Z * Z)) (queries)))) (PreH4 : (((@Zlength Z) (lefts)) = q)) (PreH5 : (((@Zlength Z) (rights)) = q)) (PreH6 : (1 <= n)) (PreH7 : (n <= 200000)) (PreH8 : (1 <= q)) (PreH9 : (q <= 200000)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 200000)))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < q)) -> (((0 <= ((@fst Z Z) ((Znth k queries inhabitant)))) /\ (((@fst Z Z) ((Znth k queries inhabitant))) <= ((@snd Z Z) ((Znth k queries inhabitant))))) /\ (((@snd Z Z) ((Znth k queries inhabitant))) < n)))) (PreH12 : (((@Zlength Z) (values_sorted)) = n)) (PreH13 : (((@Zlength Z) (frequencies)) = n)) (PreH14 : (((@Zlength Z) (tail)) = 1)) (PreH15 : (Permutation values values_sorted )) (PreH16 : (increasing values_sorted )) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values_sorted 0)) /\ ((Znth k values_sorted 0) <= 200000)))) (PreH18 : (CoverageProfile queries n frequencies )) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k frequencies 0)) /\ ((Znth k frequencies 0) <= q)))),
  (Int64Array.full a n values_sorted )
  **  (IntArray.full left q lefts )
  **  (IntArray.full right q rights )
  **  (Int64Array.full diff n frequencies )
  **  (Int64Array.full (diff + (n * sizeof(INT64))) 1 tail )
|--
  “ (n = ((@Zlength Z) (frequencies))) ”
  &&  “ (sizeof(INT64) = sizeof(INT64)) ”
  &&  “ (diff <> 0) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (q = ((@Zlength (Z * Z)) (queries))) ”
  &&  “ (((@Zlength Z) (lefts)) = q) ”
  &&  “ (((@Zlength Z) (rights)) = q) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= q) ”
  &&  “ (q <= 200000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 200000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < q)) -> (((0 <= ((@fst Z Z) ((Znth k queries inhabitant)))) /\ (((@fst Z Z) ((Znth k queries inhabitant))) <= ((@snd Z Z) ((Znth k queries inhabitant))))) /\ (((@snd Z Z) ((Znth k queries inhabitant))) < n))) ”
  &&  “ (((@Zlength Z) (values_sorted)) = n) ”
  &&  “ (((@Zlength Z) (frequencies)) = n) ”
  &&  “ (((@Zlength Z) (tail)) = 1) ”
  &&  “ (Permutation values values_sorted ) ”
  &&  “ (increasing values_sorted ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values_sorted 0)) /\ ((Znth k values_sorted 0) <= 200000))) ”
  &&  “ (CoverageProfile queries n frequencies ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k frequencies 0)) /\ ((Znth k frequencies 0) <= q))) ”
  &&  (Int64Array.full diff n frequencies )
  **  (Int64Array.full a n values_sorted )
  **  (IntArray.full left q lefts )
  **  (IntArray.full right q rights )
  **  (Int64Array.full (diff + (n * sizeof(INT64))) 1 tail )
.

Definition solver_partial_solve_wit_13 :=
forall (values: (@list Z)) (queries: (@list (Z * Z))) (lefts: (@list Z)) (rights: (@list Z)) (a: Z) (n: Z) (left: Z) (right: Z) (q: Z) (values_sorted: (@list Z)) (frequencies: (@list Z)) (frequencies_sorted: (@list Z)) (tail: (@list Z)) (diff: Z) (i: Z) (answer: Z)  `(Inhabited (Z * Z)) (PreH1 : (i < n)) (PreH2 : (diff <> 0)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (q = ((@Zlength (Z * Z)) (queries)))) (PreH5 : (((@Zlength Z) (lefts)) = q)) (PreH6 : (((@Zlength Z) (rights)) = q)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (1 <= q)) (PreH10 : (q <= 200000)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 200000)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < q)) -> (((0 <= ((@fst Z Z) ((Znth k queries inhabitant)))) /\ (((@fst Z Z) ((Znth k queries inhabitant))) <= ((@snd Z Z) ((Znth k queries inhabitant))))) /\ (((@snd Z Z) ((Znth k queries inhabitant))) < n)))) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : (((@Zlength Z) (values_sorted)) = n)) (PreH16 : (((@Zlength Z) (frequencies)) = n)) (PreH17 : (((@Zlength Z) (frequencies_sorted)) = n)) (PreH18 : (((@Zlength Z) (tail)) = 1)) (PreH19 : (Permutation values values_sorted )) (PreH20 : (increasing values_sorted )) (PreH21 : (CoverageProfile queries n frequencies )) (PreH22 : (Permutation frequencies frequencies_sorted )) (PreH23 : (increasing frequencies_sorted )) (PreH24 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values_sorted 0)) /\ ((Znth k values_sorted 0) <= 200000)))) (PreH25 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k frequencies_sorted 0)) /\ ((Znth k frequencies_sorted 0) <= q)))) (PreH26 : (0 <= answer)) (PreH27 : (answer <= ((i * 200000 ) * q ))) (PreH28 : (DotProductPrefix values_sorted frequencies_sorted i answer )),
  (Int64Array.full a n values_sorted )
  **  (IntArray.full left q lefts )
  **  (IntArray.full right q rights )
  **  (Int64Array.full diff (n + 1 ) ((@app Z) (frequencies_sorted) (tail)) )
|--
  “ (i < n) ”
  &&  “ (diff <> 0) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (q = ((@Zlength (Z * Z)) (queries))) ”
  &&  “ (((@Zlength Z) (lefts)) = q) ”
  &&  “ (((@Zlength Z) (rights)) = q) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= q) ”
  &&  “ (q <= 200000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 200000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < q)) -> (((0 <= ((@fst Z Z) ((Znth k queries inhabitant)))) /\ (((@fst Z Z) ((Znth k queries inhabitant))) <= ((@snd Z Z) ((Znth k queries inhabitant))))) /\ (((@snd Z Z) ((Znth k queries inhabitant))) < n))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (((@Zlength Z) (values_sorted)) = n) ”
  &&  “ (((@Zlength Z) (frequencies)) = n) ”
  &&  “ (((@Zlength Z) (frequencies_sorted)) = n) ”
  &&  “ (((@Zlength Z) (tail)) = 1) ”
  &&  “ (Permutation values values_sorted ) ”
  &&  “ (increasing values_sorted ) ”
  &&  “ (CoverageProfile queries n frequencies ) ”
  &&  “ (Permutation frequencies frequencies_sorted ) ”
  &&  “ (increasing frequencies_sorted ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values_sorted 0)) /\ ((Znth k values_sorted 0) <= 200000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k frequencies_sorted 0)) /\ ((Znth k frequencies_sorted 0) <= q))) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= ((i * 200000 ) * q )) ”
  &&  “ (DotProductPrefix values_sorted frequencies_sorted i answer ) ”
  &&  (((a + (i * sizeof(INT64)))) # Int64  |-> (Znth i values_sorted 0))
  **  (Int64Array.missing_i a i 0 n values_sorted )
  **  (IntArray.full left q lefts )
  **  (IntArray.full right q rights )
  **  (Int64Array.full diff (n + 1 ) ((@app Z) (frequencies_sorted) (tail)) )
.

Definition solver_partial_solve_wit_14 :=
forall (values: (@list Z)) (queries: (@list (Z * Z))) (lefts: (@list Z)) (rights: (@list Z)) (a: Z) (n: Z) (left: Z) (right: Z) (q: Z) (values_sorted: (@list Z)) (frequencies: (@list Z)) (frequencies_sorted: (@list Z)) (tail: (@list Z)) (diff: Z) (i: Z) (answer: Z)  `(Inhabited (Z * Z)) (PreH1 : (i < n)) (PreH2 : (diff <> 0)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (q = ((@Zlength (Z * Z)) (queries)))) (PreH5 : (((@Zlength Z) (lefts)) = q)) (PreH6 : (((@Zlength Z) (rights)) = q)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (1 <= q)) (PreH10 : (q <= 200000)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 200000)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < q)) -> (((0 <= ((@fst Z Z) ((Znth k queries inhabitant)))) /\ (((@fst Z Z) ((Znth k queries inhabitant))) <= ((@snd Z Z) ((Znth k queries inhabitant))))) /\ (((@snd Z Z) ((Znth k queries inhabitant))) < n)))) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : (((@Zlength Z) (values_sorted)) = n)) (PreH16 : (((@Zlength Z) (frequencies)) = n)) (PreH17 : (((@Zlength Z) (frequencies_sorted)) = n)) (PreH18 : (((@Zlength Z) (tail)) = 1)) (PreH19 : (Permutation values values_sorted )) (PreH20 : (increasing values_sorted )) (PreH21 : (CoverageProfile queries n frequencies )) (PreH22 : (Permutation frequencies frequencies_sorted )) (PreH23 : (increasing frequencies_sorted )) (PreH24 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values_sorted 0)) /\ ((Znth k values_sorted 0) <= 200000)))) (PreH25 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k frequencies_sorted 0)) /\ ((Znth k frequencies_sorted 0) <= q)))) (PreH26 : (0 <= answer)) (PreH27 : (answer <= ((i * 200000 ) * q ))) (PreH28 : (DotProductPrefix values_sorted frequencies_sorted i answer )),
  (Int64Array.full a n values_sorted )
  **  (IntArray.full left q lefts )
  **  (IntArray.full right q rights )
  **  (Int64Array.full diff (n + 1 ) ((@app Z) (frequencies_sorted) (tail)) )
|--
  “ (i < n) ”
  &&  “ (diff <> 0) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (q = ((@Zlength (Z * Z)) (queries))) ”
  &&  “ (((@Zlength Z) (lefts)) = q) ”
  &&  “ (((@Zlength Z) (rights)) = q) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= q) ”
  &&  “ (q <= 200000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 200000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < q)) -> (((0 <= ((@fst Z Z) ((Znth k queries inhabitant)))) /\ (((@fst Z Z) ((Znth k queries inhabitant))) <= ((@snd Z Z) ((Znth k queries inhabitant))))) /\ (((@snd Z Z) ((Znth k queries inhabitant))) < n))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (((@Zlength Z) (values_sorted)) = n) ”
  &&  “ (((@Zlength Z) (frequencies)) = n) ”
  &&  “ (((@Zlength Z) (frequencies_sorted)) = n) ”
  &&  “ (((@Zlength Z) (tail)) = 1) ”
  &&  “ (Permutation values values_sorted ) ”
  &&  “ (increasing values_sorted ) ”
  &&  “ (CoverageProfile queries n frequencies ) ”
  &&  “ (Permutation frequencies frequencies_sorted ) ”
  &&  “ (increasing frequencies_sorted ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values_sorted 0)) /\ ((Znth k values_sorted 0) <= 200000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k frequencies_sorted 0)) /\ ((Znth k frequencies_sorted 0) <= q))) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= ((i * 200000 ) * q )) ”
  &&  “ (DotProductPrefix values_sorted frequencies_sorted i answer ) ”
  &&  (((diff + (i * sizeof(INT64)))) # Int64  |-> (Znth i ((@app Z) (frequencies_sorted) (tail)) 0))
  **  (Int64Array.missing_i diff i 0 (n + 1 ) ((@app Z) (frequencies_sorted) (tail)) )
  **  (Int64Array.full a n values_sorted )
  **  (IntArray.full left q lefts )
  **  (IntArray.full right q rights )
.

Definition solver_partial_solve_wit_15 :=
forall (values: (@list Z)) (queries: (@list (Z * Z))) (lefts: (@list Z)) (rights: (@list Z)) (a: Z) (n: Z) (left: Z) (right: Z) (q: Z) (values_sorted: (@list Z)) (frequencies: (@list Z)) (frequencies_sorted: (@list Z)) (tail: (@list Z)) (diff: Z) (i: Z) (answer: Z)  `(Inhabited (Z * Z)) (PreH1 : (i >= n)) (PreH2 : (diff <> 0)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (q = ((@Zlength (Z * Z)) (queries)))) (PreH5 : (((@Zlength Z) (lefts)) = q)) (PreH6 : (((@Zlength Z) (rights)) = q)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (1 <= q)) (PreH10 : (q <= 200000)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 200000)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < q)) -> (((0 <= ((@fst Z Z) ((Znth k queries inhabitant)))) /\ (((@fst Z Z) ((Znth k queries inhabitant))) <= ((@snd Z Z) ((Znth k queries inhabitant))))) /\ (((@snd Z Z) ((Znth k queries inhabitant))) < n)))) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : (((@Zlength Z) (values_sorted)) = n)) (PreH16 : (((@Zlength Z) (frequencies)) = n)) (PreH17 : (((@Zlength Z) (frequencies_sorted)) = n)) (PreH18 : (((@Zlength Z) (tail)) = 1)) (PreH19 : (Permutation values values_sorted )) (PreH20 : (increasing values_sorted )) (PreH21 : (CoverageProfile queries n frequencies )) (PreH22 : (Permutation frequencies frequencies_sorted )) (PreH23 : (increasing frequencies_sorted )) (PreH24 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values_sorted 0)) /\ ((Znth k values_sorted 0) <= 200000)))) (PreH25 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k frequencies_sorted 0)) /\ ((Znth k frequencies_sorted 0) <= q)))) (PreH26 : (0 <= answer)) (PreH27 : (answer <= ((i * 200000 ) * q ))) (PreH28 : (DotProductPrefix values_sorted frequencies_sorted i answer )),
  (Int64Array.full a n values_sorted )
  **  (IntArray.full left q lefts )
  **  (IntArray.full right q rights )
  **  (Int64Array.full diff (n + 1 ) ((@app Z) (frequencies_sorted) (tail)) )
|--
  “ (i >= n) ”
  &&  “ (diff <> 0) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (q = ((@Zlength (Z * Z)) (queries))) ”
  &&  “ (((@Zlength Z) (lefts)) = q) ”
  &&  “ (((@Zlength Z) (rights)) = q) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= q) ”
  &&  “ (q <= 200000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 200000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < q)) -> (((0 <= ((@fst Z Z) ((Znth k queries inhabitant)))) /\ (((@fst Z Z) ((Znth k queries inhabitant))) <= ((@snd Z Z) ((Znth k queries inhabitant))))) /\ (((@snd Z Z) ((Znth k queries inhabitant))) < n))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (((@Zlength Z) (values_sorted)) = n) ”
  &&  “ (((@Zlength Z) (frequencies)) = n) ”
  &&  “ (((@Zlength Z) (frequencies_sorted)) = n) ”
  &&  “ (((@Zlength Z) (tail)) = 1) ”
  &&  “ (Permutation values values_sorted ) ”
  &&  “ (increasing values_sorted ) ”
  &&  “ (CoverageProfile queries n frequencies ) ”
  &&  “ (Permutation frequencies frequencies_sorted ) ”
  &&  “ (increasing frequencies_sorted ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values_sorted 0)) /\ ((Znth k values_sorted 0) <= 200000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k frequencies_sorted 0)) /\ ((Znth k frequencies_sorted 0) <= q))) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= ((i * 200000 ) * q )) ”
  &&  “ (DotProductPrefix values_sorted frequencies_sorted i answer ) ”
  &&  (Int64Array.full diff (((@Zlength Z) (values)) + 1 ) ((@app Z) (frequencies_sorted) (tail)) )
  **  (Int64Array.full a n values_sorted )
  **  (IntArray.full left q lefts )
  **  (IntArray.full right q rights )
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
Axiom proof_of_solver_entail_wit_1 : solver_entail_wit_1.
Axiom proof_of_solver_entail_wit_2 : solver_entail_wit_2.
Axiom proof_of_solver_entail_wit_3 : solver_entail_wit_3.
Axiom proof_of_solver_entail_wit_4 : solver_entail_wit_4.
Axiom proof_of_solver_entail_wit_5 : solver_entail_wit_5.
Axiom proof_of_solver_entail_wit_6 : solver_entail_wit_6.
Axiom proof_of_solver_entail_wit_7 : solver_entail_wit_7.
Axiom proof_of_solver_entail_wit_8 : solver_entail_wit_8.
Axiom proof_of_solver_entail_wit_9 : solver_entail_wit_9.
Axiom proof_of_solver_entail_wit_10 : solver_entail_wit_10.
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

End VC_Correct.
