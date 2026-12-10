From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_lib.
Local Open Scope sac.

Module Specs.
Module solver.
Definition default : naive_C_Rules.Spec ([i32; i32;  * i64], i32)%ctype :=
  fun F =>
ALL (values: (@list Z)),
HoareFun ([i32; i32;  * i64], i32)%ctype
  (fun '((_ as n), ((_ as k), (_ as a))) =>
  (“ (1 <= k) ”
  &&  “ (k <= ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (values)) <= 100000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (values)))) -> ((0 <= (Znth i values 0)) /\ ((Znth i values 0) <= 1000000000))) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  (Int64Array.full a n values )))
  (fun '((_ as n), ((_ as k), (_ as a))) retval =>
  (“ (Spec k values retval ) ”
  &&  (Int64Array.full a n values )))
  F.
End solver.
Module free.
Definition free_int_prefix : naive_C_Rules.Spec ([ * void], void)%ctype :=
  fun F =>
ALL (cap: Z),
ALL (used: Z),
ALL (contents: (@list Z)),
HoareFun ([ * void], void)%ctype
  (fun ptr =>
  (“ (0 <= used) ”
  &&  “ (used <= cap) ”
  &&  (IntArray.seg ptr 0 used contents )
  **  (IntArray.undef_seg ptr used cap )))
  (fun ptr (_ : unit) =>
  (TT && emp ))
  F.
End free.
Module qsort.
Definition qsort_int_prefix : naive_C_Rules.Spec ([ * i32; u32; u32;  * (fn ( * void,  * void) i32)], void)%ctype :=
  fun F =>
ALL (contents: (@list Z)),
HoareFun ([ * i32; u32; u32;  * (fn ( * void,  * void) i32)], void)%ctype
  (fun '((_ as base), ((_ as nmemb), ((_ as size), (_ as compar)))) =>
  (“ (nmemb = ((@Zlength Z) (contents))) ”
  &&  “ (size = sizeof(INT)) ”
  &&  (IntArray.seg base 0 nmemb contents )))
  (fun '((_ as base), ((_ as nmemb), ((_ as size), (_ as compar)))) (_ : unit) =>
  (EX (sorted: (@list Z)) ,
  “ (Permutation contents sorted ) ”
  &&  “ (increasing sorted ) ”
  &&  “ (((@Zlength Z) (sorted)) = nmemb) ”
  &&  (IntArray.seg base 0 nmemb sorted )))
  F.
End qsort.
Module malloc.
Definition malloc_int : naive_C_Rules.Spec ([u32],  * void)%ctype :=
  fun F =>
ALL (cap: Z),
HoareFun ([u32],  * void)%ctype
  (fun size =>
  (“ (0 <= cap) ”
  &&  “ (size = (cap * sizeof(INT) )) ”
  &&  emp))
  (fun size retval =>
  (“ (retval <> 0) ”
  &&  (IntArray.undef_full retval cap )))
  F.
End malloc.
Module cmpi.
Definition default : naive_C_Rules.Spec ([ * void;  * void], i32)%ctype :=
  fun F =>
ALL (x: Z),
ALL (y: Z),
HoareFun ([ * void;  * void], i32)%ctype
  (fun '((_ as A), (_ as B)) =>
  (“ (0 <= x) ”
  &&  “ (x <= 100000) ”
  &&  “ (0 <= y) ”
  &&  “ (y <= 100000) ”
  &&  ((A) # Int  |-> x)
  **  ((B) # Int  |-> y)))
  (fun '((_ as A), (_ as B)) retval =>
  (“ (retval = (x - y )) ”
  &&  ((A) # Int  |-> x)
  **  ((B) # Int  |-> y)))
  F.
End cmpi.
Module gcdll.
Definition gcdll_spec : naive_C_Rules.Spec ([i64; i64], i64)%ctype :=
  fun F =>
HoareFun ([i64; i64], i64)%ctype
  (fun '((_ as a), (_ as b)) =>
  (“ (0 <= a) ”
  &&  “ (a <= 1000000000) ”
  &&  “ (0 <= b) ”
  &&  “ (b <= 1000000000) ”
  &&  emp))
  (fun '((_ as a), (_ as b)) retval =>
  (“ (GcdResult a b retval ) ”
  &&  emp))
  F.
End gcdll.
End Specs.

Module FnPtrSpec.
Module solver.
Definition default : Assertion :=
  func_ptr_spec ( &( "solver" ) ) Specs.solver.default.
End solver.
Module free.
Definition free_int_prefix : Assertion :=
  func_ptr_spec ( &( "free" ) ) Specs.free.free_int_prefix.
End free.
Module qsort.
Definition qsort_int_prefix : Assertion :=
  func_ptr_spec ( &( "qsort" ) ) Specs.qsort.qsort_int_prefix.
End qsort.
Module malloc.
Definition malloc_int : Assertion :=
  func_ptr_spec ( &( "malloc" ) ) Specs.malloc.malloc_int.
End malloc.
Module cmpi.
Definition default : Assertion :=
  func_ptr_spec ( &( "cmpi" ) ) Specs.cmpi.default.
End cmpi.
Module gcdll.
Definition gcdll_spec : Assertion :=
  func_ptr_spec ( &( "gcdll" ) ) Specs.gcdll.gcdll_spec.
End gcdll.
End FnPtrSpec.

(*----- Function gcdll -----*)

Definition gcdll_safety_wit_1 :=
forall (a: Z) (b: Z) (g: Z) (a_2: Z) (b_2: Z)  (PreH1 : (0 <= a_2)) (PreH2 : (a_2 <= 1000000000)) (PreH3 : (0 <= b_2)) (PreH4 : (b_2 <= 1000000000)) (PreH5 : (GcdResult a_2 b_2 g )) (PreH6 : (GcdResult a b g )) (PreH7 : (b_2 <> 0)),
  ((( &( "t" ) )) # Int64  |->_)
  **  ((( &( "a" ) )) # Int64  |-> a_2)
  **  ((( &( "b" ) )) # Int64  |-> b_2)
|--
  “ ((a_2 <> (INT64_MIN)) \/ (b_2 <> (-1))) ”
  &&  “ (b_2 <> 0) ”
.

Definition gcdll_entail_wit_1 :=
(
forall (a: Z) (b: Z)  (PreH1 : (0 <= a)) (PreH2 : (a <= 1000000000)) (PreH3 : (0 <= b)) (PreH4 : (b <= 1000000000)),
  TT && emp 
|--
  EX (g: Z) ,
  “ (0 <= a) ”
  &&  “ (a <= 1000000000) ”
  &&  “ (0 <= b) ”
  &&  “ (b <= 1000000000) ”
  &&  “ (GcdResult a b g ) ”
  &&  “ (GcdResult a b g ) ”
  &&  emp
) \/
(
forall (a: Z) (b: Z)  (PreH1 : (0 <= a)) (PreH2 : (a <= 1000000000)) (PreH3 : (0 <= b)) (PreH4 : (b <= 1000000000)),
  TT && emp 
|--
  EX (g: Z) ,
  “ (GcdResult a b g ) ”
  &&  “ (GcdResult a b g ) ”
  &&  emp
).

Definition gcdll_entail_wit_2 :=
(
forall (a: Z) (b: Z) (g: Z) (a_2: Z) (b_2: Z)  (PreH1 : (0 <= a_2)) (PreH2 : (a_2 <= 1000000000)) (PreH3 : (0 <= b_2)) (PreH4 : (b_2 <= 1000000000)) (PreH5 : (GcdResult a_2 b_2 g )) (PreH6 : (GcdResult a b g )) (PreH7 : (b_2 <> 0)),
  TT && emp 
|--
  EX (g_2: Z) ,
  “ (0 <= b_2) ”
  &&  “ (b_2 <= 1000000000) ”
  &&  “ (0 <= (a_2 % ( b_2 ) )) ”
  &&  “ ((a_2 % ( b_2 ) ) <= 1000000000) ”
  &&  “ (GcdResult b_2 (a_2 % ( b_2 ) ) g_2 ) ”
  &&  “ (GcdResult a b g_2 ) ”
  &&  emp
) \/
(
forall (a: Z) (b: Z) (g: Z) (a_2: Z) (b_2: Z)  (PreH1 : (0 <= a_2)) (PreH2 : (a_2 <= 1000000000)) (PreH3 : (0 <= b_2)) (PreH4 : (b_2 <= 1000000000)) (PreH5 : (GcdResult a_2 b_2 g )) (PreH6 : (GcdResult a b g )) (PreH7 : (b_2 <> 0)),
  TT && emp 
|--
  EX (g_2: Z) ,
  “ (0 <= (a_2 % ( b_2 ) )) ”
  &&  “ ((a_2 % ( b_2 ) ) <= 1000000000) ”
  &&  “ (GcdResult b_2 (a_2 % ( b_2 ) ) g_2 ) ”
  &&  “ (GcdResult a b g_2 ) ”
  &&  emp
).

Definition gcdll_return_wit_1 :=
(
forall (a: Z) (b: Z) (g: Z) (a_2: Z) (b_2: Z)  (PreH1 : (0 <= a_2)) (PreH2 : (a_2 <= 1000000000)) (PreH3 : (0 <= b_2)) (PreH4 : (b_2 <= 1000000000)) (PreH5 : (GcdResult a_2 b_2 g )) (PreH6 : (GcdResult a b g )) (PreH7 : (b_2 = 0)),
  TT && emp 
|--
  “ (GcdResult a b a_2 ) ”
  &&  emp
) \/
(
forall (a: Z) (b: Z) (g: Z) (a_2: Z) (b_2: Z)  (PreH1 : (0 <= a_2)) (PreH2 : (a_2 <= 1000000000)) (PreH3 : (0 <= b_2)) (PreH4 : (b_2 <= 1000000000)) (PreH5 : (GcdResult a_2 b_2 g )) (PreH6 : (GcdResult a b g )) (PreH7 : (b_2 = 0)),
  TT && emp 
|--
  “ (GcdResult a b a_2 ) ”
  &&  emp
).

Definition gcdll_return_wit_1_split_goal_1 :=
forall (a: Z) (b: Z) (g: Z) (a_2: Z) (b_2: Z)  (PreH1 : (0 <= a_2)) (PreH2 : (a_2 <= 1000000000)) (PreH3 : (0 <= b_2)) (PreH4 : (b_2 <= 1000000000)) (PreH5 : (GcdResult a_2 b_2 g )) (PreH6 : (GcdResult a b g )) (PreH7 : (b_2 = 0)),
  (GcdResult a b a_2 )
.

(*----- Function cmpi -----*)

Definition cmpi_safety_wit_1 :=
forall (x: Z) (y: Z) (A: Z) (B: Z)  (PreH1 : (0 <= x)) (PreH2 : (x <= 100000)) (PreH3 : (0 <= y)) (PreH4 : (y <= 100000)),
  ((( &( "A" ) )) # Ptr  |-> A)
  **  ((( &( "B" ) )) # Ptr  |-> B)
  **  ((A) # Int  |-> x)
  **  ((B) # Int  |-> y)
|--
  “ ((x - y ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (x - y )) ”
.

Definition cmpi_return_wit_1 :=
forall (x: Z) (y: Z) (A: Z) (B: Z)  (PreH1 : (0 <= x)) (PreH2 : (x <= 100000)) (PreH3 : (0 <= y)) (PreH4 : (y <= 100000)),
  ((A) # Int  |-> x)
  **  ((B) # Int  |-> y)
|--
  “ ((x - y ) = (x - y )) ”
  &&  ((A) # Int  |-> x)
  **  ((B) # Int  |-> y)
.

(*----- Function solver -----*)

Definition solver_safety_wit_1 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z)  (PreH1 : (1 <= k)) (PreH2 : (k <= ((@Zlength Z) (values)))) (PreH3 : (((@Zlength Z) (values)) <= 100000)) (PreH4 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (values)))) -> ((0 <= (Znth i values 0)) /\ ((Znth i values 0) <= 1000000000)))) (PreH5 : (n = ((@Zlength Z) (values)))),
  ((( &( "allone" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  (Int64Array.full a n values )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_2 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z)  (PreH1 : (1 <= k)) (PreH2 : (k <= ((@Zlength Z) (values)))) (PreH3 : (((@Zlength Z) (values)) <= 100000)) (PreH4 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (values)))) -> ((0 <= (Znth i values 0)) /\ ((Znth i values 0) <= 1000000000)))) (PreH5 : (n = ((@Zlength Z) (values)))),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "allone" ) )) # Int  |-> 1)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  (Int64Array.full a n values )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_3 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (i: Z) (allone: Z)  (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Z) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= allone)) (PreH10 : (allone <= 1)) (PreH11 : (AllOnePrefix values i allone )),
  (Int64Array.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "allone" ) )) # Int  |-> allone)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_4 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (i: Z) (allone: Z)  (PreH1 : ((Znth i values 0) <> 1)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= allone)) (PreH11 : (allone <= 1)) (PreH12 : (AllOnePrefix values i allone )),
  (Int64Array.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "allone" ) )) # Int  |-> allone)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_5 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (i: Z) (allone: Z)  (PreH1 : ((Znth i values 0) <> 1)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= allone)) (PreH11 : (allone <= 1)) (PreH12 : (AllOnePrefix values i allone )),
  (Int64Array.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "allone" ) )) # Int  |-> 0)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_6 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (i: Z) (allone: Z)  (PreH1 : ((Znth i values 0) <> 1)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= allone)) (PreH11 : (allone <= 1)) (PreH12 : (AllOnePrefix values i allone )),
  (Int64Array.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "allone" ) )) # Int  |-> 0)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_7 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (i: Z) (allone: Z)  (PreH1 : ((Znth i values 0) = 1)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= allone)) (PreH11 : (allone <= 1)) (PreH12 : (AllOnePrefix values i allone )),
  (Int64Array.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "allone" ) )) # Int  |-> allone)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_8 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (i: Z) (allone: Z)  (PreH1 : ((Znth i values 0) = 1)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= allone)) (PreH11 : (allone <= 1)) (PreH12 : (AllOnePrefix values i allone )),
  (Int64Array.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "allone" ) )) # Int  |-> allone)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_9 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (i: Z) (allone: Z)  (PreH1 : (k = n)) (PreH2 : (i >= n)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= allone)) (PreH11 : (allone <= 1)) (PreH12 : (AllOnePrefix values i allone )) (PreH13 : (allone <> 0)),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "allone" ) )) # Int  |-> allone)
  **  (Int64Array.full a n values )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_10 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (i: Z) (allone: Z)  (PreH1 : (k <> n)) (PreH2 : (i >= n)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= allone)) (PreH11 : (allone <= 1)) (PreH12 : (AllOnePrefix values i allone )) (PreH13 : (allone <> 0)),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "allone" ) )) # Int  |-> allone)
  **  (Int64Array.full a n values )
|--
  “ ((n - k ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n - k )) ”
.

Definition solver_safety_wit_11 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (i: Z) (allone: Z)  (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Z) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= allone)) (PreH10 : (allone <= 1)) (PreH11 : (AllOnePrefix values i allone )) (PreH12 : (allone = 0)),
  ((( &( "two" ) )) # Int  |->_)
  **  ((( &( "sad" ) )) # Int  |-> 0)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "allone" ) )) # Int  |-> allone)
  **  (Int64Array.full a n values )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_12 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (i: Z) (allone: Z)  (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Z) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= allone)) (PreH10 : (allone <= 1)) (PreH11 : (AllOnePrefix values i allone )) (PreH12 : (allone = 0)),
  ((( &( "sad" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "allone" ) )) # Int  |-> allone)
  **  (Int64Array.full a n values )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_13 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (i: Z) (allone: Z)  (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Z) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= allone)) (PreH10 : (allone <= 1)) (PreH11 : (AllOnePrefix values i allone )) (PreH12 : (allone = 0)),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "two" ) )) # Int  |-> 0)
  **  ((( &( "sad" ) )) # Int  |-> 0)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "allone" ) )) # Int  |-> allone)
  **  (Int64Array.full a n values )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_14 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (allone: Z) (two: Z) (i: Z) (sad: Z)  (PreH1 : (n = ((@Zlength Z) (values)))) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 100000)) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH6 : (allone = 0)) (PreH7 : (two = 0)) (PreH8 : (AllOnePrefix values n allone )) (PreH9 : (0 <= i)) (PreH10 : (i <= (n - 1 ))) (PreH11 : (0 <= sad)) (PreH12 : (sad <= i)) (PreH13 : (CoprimeEdgePrefixCount values i sad )),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "allone" ) )) # Int  |-> allone)
  **  ((( &( "two" ) )) # Int  |-> two)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sad" ) )) # Int  |-> sad)
  **  (Int64Array.full a n values )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_15 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (allone: Z) (two: Z) (i: Z) (sad: Z)  (PreH1 : (n = ((@Zlength Z) (values)))) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 100000)) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH6 : (allone = 0)) (PreH7 : (two = 0)) (PreH8 : (AllOnePrefix values n allone )) (PreH9 : (0 <= i)) (PreH10 : (i <= (n - 1 ))) (PreH11 : (0 <= sad)) (PreH12 : (sad <= i)) (PreH13 : (CoprimeEdgePrefixCount values i sad )),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "allone" ) )) # Int  |-> allone)
  **  ((( &( "two" ) )) # Int  |-> two)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sad" ) )) # Int  |-> sad)
  **  (Int64Array.full a n values )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_16 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (allone: Z) (two: Z) (i: Z) (sad: Z)  (PreH1 : ((i + 1 ) < n)) (PreH2 : (n = ((@Zlength Z) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH7 : (allone = 0)) (PreH8 : (two = 0)) (PreH9 : (AllOnePrefix values n allone )) (PreH10 : (0 <= i)) (PreH11 : (i <= (n - 1 ))) (PreH12 : (0 <= sad)) (PreH13 : (sad <= i)) (PreH14 : (CoprimeEdgePrefixCount values i sad )),
  (Int64Array.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "allone" ) )) # Int  |-> allone)
  **  ((( &( "two" ) )) # Int  |-> two)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sad" ) )) # Int  |-> sad)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_17 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (allone: Z) (two: Z) (i: Z) (sad: Z)  (PreH1 : ((i + 1 ) < n)) (PreH2 : (n = ((@Zlength Z) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH7 : (allone = 0)) (PreH8 : (two = 0)) (PreH9 : (AllOnePrefix values n allone )) (PreH10 : (0 <= i)) (PreH11 : (i <= (n - 1 ))) (PreH12 : (0 <= sad)) (PreH13 : (sad <= i)) (PreH14 : (CoprimeEdgePrefixCount values i sad )),
  (Int64Array.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "allone" ) )) # Int  |-> allone)
  **  ((( &( "two" ) )) # Int  |-> two)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sad" ) )) # Int  |-> sad)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_18 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (allone: Z) (two: Z) (i: Z) (sad: Z) (retval: Z)  (PreH1 : (GcdResult (Znth i values 0) (Znth (i + 1 ) values 0) retval )) (PreH2 : ((i + 1 ) < n)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH8 : (allone = 0)) (PreH9 : (two = 0)) (PreH10 : (AllOnePrefix values n allone )) (PreH11 : (0 <= i)) (PreH12 : (i <= (n - 1 ))) (PreH13 : (0 <= sad)) (PreH14 : (sad <= i)) (PreH15 : (CoprimeEdgePrefixCount values i sad )),
  (Int64Array.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "allone" ) )) # Int  |-> allone)
  **  ((( &( "two" ) )) # Int  |-> two)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sad" ) )) # Int  |-> sad)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_19 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (allone: Z) (two: Z) (i: Z) (sad: Z) (retval: Z)  (PreH1 : (retval = 1)) (PreH2 : (GcdResult (Znth i values 0) (Znth (i + 1 ) values 0) retval )) (PreH3 : ((i + 1 ) < n)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : (1 <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 100000)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH9 : (allone = 0)) (PreH10 : (two = 0)) (PreH11 : (AllOnePrefix values n allone )) (PreH12 : (0 <= i)) (PreH13 : (i <= (n - 1 ))) (PreH14 : (0 <= sad)) (PreH15 : (sad <= i)) (PreH16 : (CoprimeEdgePrefixCount values i sad )),
  (Int64Array.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "allone" ) )) # Int  |-> allone)
  **  ((( &( "two" ) )) # Int  |-> two)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sad" ) )) # Int  |-> sad)
|--
  “ ((sad + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (sad + 1 )) ”
.

Definition solver_safety_wit_20 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (allone: Z) (two: Z) (i: Z) (sad: Z) (retval: Z)  (PreH1 : (retval = 1)) (PreH2 : (GcdResult (Znth i values 0) (Znth (i + 1 ) values 0) retval )) (PreH3 : ((i + 1 ) < n)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : (1 <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 100000)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH9 : (allone = 0)) (PreH10 : (two = 0)) (PreH11 : (AllOnePrefix values n allone )) (PreH12 : (0 <= i)) (PreH13 : (i <= (n - 1 ))) (PreH14 : (0 <= sad)) (PreH15 : (sad <= i)) (PreH16 : (CoprimeEdgePrefixCount values i sad )),
  (Int64Array.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "allone" ) )) # Int  |-> allone)
  **  ((( &( "two" ) )) # Int  |-> two)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sad" ) )) # Int  |-> sad)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_21 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (allone: Z) (two: Z) (i: Z) (sad: Z) (retval: Z)  (PreH1 : (retval = 1)) (PreH2 : (GcdResult (Znth i values 0) (Znth (i + 1 ) values 0) retval )) (PreH3 : ((i + 1 ) < n)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : (1 <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 100000)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH9 : (allone = 0)) (PreH10 : (two = 0)) (PreH11 : (AllOnePrefix values n allone )) (PreH12 : (0 <= i)) (PreH13 : (i <= (n - 1 ))) (PreH14 : (0 <= sad)) (PreH15 : (sad <= i)) (PreH16 : (CoprimeEdgePrefixCount values i sad )),
  (Int64Array.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "allone" ) )) # Int  |-> allone)
  **  ((( &( "two" ) )) # Int  |-> two)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sad" ) )) # Int  |-> (sad + 1 ))
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_22 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (allone: Z) (two: Z) (i: Z) (sad: Z) (retval: Z)  (PreH1 : (retval = 1)) (PreH2 : (GcdResult (Znth i values 0) (Znth (i + 1 ) values 0) retval )) (PreH3 : ((i + 1 ) < n)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : (1 <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 100000)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH9 : (allone = 0)) (PreH10 : (two = 0)) (PreH11 : (AllOnePrefix values n allone )) (PreH12 : (0 <= i)) (PreH13 : (i <= (n - 1 ))) (PreH14 : (0 <= sad)) (PreH15 : (sad <= i)) (PreH16 : (CoprimeEdgePrefixCount values i sad )),
  (Int64Array.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "allone" ) )) # Int  |-> allone)
  **  ((( &( "two" ) )) # Int  |-> two)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sad" ) )) # Int  |-> (sad + 1 ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_23 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (allone: Z) (two: Z) (i: Z) (sad: Z) (retval: Z)  (PreH1 : (retval <> 1)) (PreH2 : (GcdResult (Znth i values 0) (Znth (i + 1 ) values 0) retval )) (PreH3 : ((i + 1 ) < n)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : (1 <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 100000)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH9 : (allone = 0)) (PreH10 : (two = 0)) (PreH11 : (AllOnePrefix values n allone )) (PreH12 : (0 <= i)) (PreH13 : (i <= (n - 1 ))) (PreH14 : (0 <= sad)) (PreH15 : (sad <= i)) (PreH16 : (CoprimeEdgePrefixCount values i sad )),
  (Int64Array.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "allone" ) )) # Int  |-> allone)
  **  ((( &( "two" ) )) # Int  |-> two)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sad" ) )) # Int  |-> sad)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_24 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (allone: Z) (two: Z) (i: Z) (sad: Z) (retval: Z)  (PreH1 : (retval <> 1)) (PreH2 : (GcdResult (Znth i values 0) (Znth (i + 1 ) values 0) retval )) (PreH3 : ((i + 1 ) < n)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : (1 <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 100000)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH9 : (allone = 0)) (PreH10 : (two = 0)) (PreH11 : (AllOnePrefix values n allone )) (PreH12 : (0 <= i)) (PreH13 : (i <= (n - 1 ))) (PreH14 : (0 <= sad)) (PreH15 : (sad <= i)) (PreH16 : (CoprimeEdgePrefixCount values i sad )),
  (Int64Array.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "allone" ) )) # Int  |-> allone)
  **  ((( &( "two" ) )) # Int  |-> two)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sad" ) )) # Int  |-> sad)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_25 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (allone: Z) (two: Z) (i: Z) (sad: Z)  (PreH1 : ((i + 1 ) >= n)) (PreH2 : (n = ((@Zlength Z) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH7 : (allone = 0)) (PreH8 : (two = 0)) (PreH9 : (AllOnePrefix values n allone )) (PreH10 : (0 <= i)) (PreH11 : (i <= (n - 1 ))) (PreH12 : (0 <= sad)) (PreH13 : (sad <= i)) (PreH14 : (CoprimeEdgePrefixCount values i sad )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "allone" ) )) # Int  |-> allone)
  **  ((( &( "two" ) )) # Int  |-> two)
  **  ((( &( "sad" ) )) # Int  |-> sad)
  **  (Int64Array.full a n values )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_26 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (allone: Z) (sad: Z) (two: Z)  (PreH1 : (n < n)) (PreH2 : (n = ((@Zlength Z) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH7 : (allone = 0)) (PreH8 : (AllOnePrefix values n allone )) (PreH9 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH10 : (0 <= sad)) (PreH11 : (sad < n)) (PreH12 : (0 <= n)) (PreH13 : (n <= n)) (PreH14 : (0 <= two)) (PreH15 : ((2 * two ) <= n)) (PreH16 : (PairSavingsPrefix values n two )),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "allone" ) )) # Int  |-> allone)
  **  ((( &( "sad" ) )) # Int  |-> sad)
  **  ((( &( "i" ) )) # Int  |-> n)
  **  ((( &( "two" ) )) # Int  |-> two)
  **  (Int64Array.full a n values )
|--
  “ False ”
.

Definition solver_safety_wit_27 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (allone: Z) (sad: Z) (i: Z) (two: Z)  (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Z) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH7 : (allone = 0)) (PreH8 : (AllOnePrefix values n allone )) (PreH9 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH10 : (0 <= sad)) (PreH11 : (sad < n)) (PreH12 : (0 <= i)) (PreH13 : (i <= n)) (PreH14 : (0 <= two)) (PreH15 : ((2 * two ) <= i)) (PreH16 : (i = 0)) (PreH17 : (PairSavingsPrefix values i two )),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "allone" ) )) # Int  |-> allone)
  **  ((( &( "sad" ) )) # Int  |-> sad)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "two" ) )) # Int  |-> two)
  **  (Int64Array.full a n values )
|--
  “ False ”
.

Definition solver_safety_wit_28 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (allone: Z) (sad: Z) (i: Z) (two: Z)  (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Z) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH7 : (allone = 0)) (PreH8 : (AllOnePrefix values n allone )) (PreH9 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH10 : (0 <= sad)) (PreH11 : (sad < n)) (PreH12 : (0 <= i)) (PreH13 : (i <= n)) (PreH14 : (0 <= two)) (PreH15 : ((2 * two ) <= i)) (PreH16 : ((Znth (i - 1 ) values 0) = 1)) (PreH17 : (PairSavingsPrefix values i two )),
  (Int64Array.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "allone" ) )) # Int  |-> allone)
  **  ((( &( "sad" ) )) # Int  |-> sad)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "two" ) )) # Int  |-> two)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_29 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (allone: Z) (sad: Z) (i: Z) (two: Z)  (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Z) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH7 : (allone = 0)) (PreH8 : (AllOnePrefix values n allone )) (PreH9 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH10 : (0 <= sad)) (PreH11 : (sad < n)) (PreH12 : (0 <= i)) (PreH13 : (i <= n)) (PreH14 : (0 <= two)) (PreH15 : ((2 * two ) <= i)) (PreH16 : ((Znth i values 0) = 1)) (PreH17 : (PairSavingsPrefix values i two )),
  (Int64Array.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "allone" ) )) # Int  |-> allone)
  **  ((( &( "sad" ) )) # Int  |-> sad)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "two" ) )) # Int  |-> two)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_30 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (allone: Z) (sad: Z) (i: Z) (two: Z)  (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Z) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH7 : (allone = 0)) (PreH8 : (AllOnePrefix values n allone )) (PreH9 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH10 : (0 <= sad)) (PreH11 : (sad < n)) (PreH12 : (0 <= i)) (PreH13 : (i <= n)) (PreH14 : (0 <= two)) (PreH15 : ((2 * two ) <= i)) (PreH16 : (i = 0)) (PreH17 : (PairSavingsPrefix values i two )),
  (Int64Array.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "allone" ) )) # Int  |-> allone)
  **  ((( &( "sad" ) )) # Int  |-> sad)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "two" ) )) # Int  |-> two)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_31 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (allone: Z) (sad: Z) (i: Z) (two: Z)  (PreH1 : ((Znth i values 0) <> 1)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH8 : (allone = 0)) (PreH9 : (AllOnePrefix values n allone )) (PreH10 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH11 : (0 <= sad)) (PreH12 : (sad < n)) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : (0 <= two)) (PreH16 : ((2 * two ) <= i)) (PreH17 : ((Znth i values 0) = 1)) (PreH18 : (PairSavingsPrefix values i two )),
  (Int64Array.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "allone" ) )) # Int  |-> allone)
  **  ((( &( "sad" ) )) # Int  |-> sad)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "two" ) )) # Int  |-> two)
|--
  “ False ”
.

Definition solver_safety_wit_32 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (allone: Z) (sad: Z) (i: Z) (two: Z)  (PreH1 : ((Znth i values 0) = 1)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH8 : (allone = 0)) (PreH9 : (AllOnePrefix values n allone )) (PreH10 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH11 : (0 <= sad)) (PreH12 : (sad < n)) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : (0 <= two)) (PreH16 : ((2 * two ) <= i)) (PreH17 : ((Znth (i - 1 ) values 0) = 1)) (PreH18 : (PairSavingsPrefix values i two )),
  (Int64Array.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "allone" ) )) # Int  |-> allone)
  **  ((( &( "sad" ) )) # Int  |-> sad)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "two" ) )) # Int  |-> two)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_33 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (allone: Z) (sad: Z) (i: Z) (two: Z)  (PreH1 : ((Znth i values 0) = 1)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH8 : (allone = 0)) (PreH9 : (AllOnePrefix values n allone )) (PreH10 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH11 : (0 <= sad)) (PreH12 : (sad < n)) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : (0 <= two)) (PreH16 : ((2 * two ) <= i)) (PreH17 : ((Znth (i - 1 ) values 0) = 1)) (PreH18 : (PairSavingsPrefix values i two )),
  (Int64Array.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "allone" ) )) # Int  |-> allone)
  **  ((( &( "sad" ) )) # Int  |-> sad)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "two" ) )) # Int  |-> two)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_34 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (allone: Z) (sad: Z) (i: Z) (two: Z)  (PreH1 : ((Znth i values 0) = 1)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH8 : (allone = 0)) (PreH9 : (AllOnePrefix values n allone )) (PreH10 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH11 : (0 <= sad)) (PreH12 : (sad < n)) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : (0 <= two)) (PreH16 : ((2 * two ) <= i)) (PreH17 : ((Znth i values 0) = 1)) (PreH18 : (PairSavingsPrefix values i two )),
  (Int64Array.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "allone" ) )) # Int  |-> allone)
  **  ((( &( "sad" ) )) # Int  |-> sad)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "two" ) )) # Int  |-> two)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_35 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (allone: Z) (sad: Z) (i: Z) (two: Z)  (PreH1 : ((Znth i values 0) = 1)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH8 : (allone = 0)) (PreH9 : (AllOnePrefix values n allone )) (PreH10 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH11 : (0 <= sad)) (PreH12 : (sad < n)) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : (0 <= two)) (PreH16 : ((2 * two ) <= i)) (PreH17 : ((Znth i values 0) = 1)) (PreH18 : (PairSavingsPrefix values i two )),
  (Int64Array.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "allone" ) )) # Int  |-> allone)
  **  ((( &( "sad" ) )) # Int  |-> sad)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "two" ) )) # Int  |-> two)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_36 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (allone: Z) (sad: Z) (i: Z) (two: Z)  (PreH1 : ((Znth i values 0) = 1)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH8 : (allone = 0)) (PreH9 : (AllOnePrefix values n allone )) (PreH10 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH11 : (0 <= sad)) (PreH12 : (sad < n)) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : (0 <= two)) (PreH16 : ((2 * two ) <= i)) (PreH17 : (i = 0)) (PreH18 : (PairSavingsPrefix values i two )),
  (Int64Array.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "allone" ) )) # Int  |-> allone)
  **  ((( &( "sad" ) )) # Int  |-> sad)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "two" ) )) # Int  |-> two)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_37 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (allone: Z) (sad: Z) (i: Z) (two: Z)  (PreH1 : ((Znth i values 0) = 1)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH8 : (allone = 0)) (PreH9 : (AllOnePrefix values n allone )) (PreH10 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH11 : (0 <= sad)) (PreH12 : (sad < n)) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : (0 <= two)) (PreH16 : ((2 * two ) <= i)) (PreH17 : (i = 0)) (PreH18 : (PairSavingsPrefix values i two )),
  (Int64Array.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "allone" ) )) # Int  |-> allone)
  **  ((( &( "sad" ) )) # Int  |-> sad)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "two" ) )) # Int  |-> two)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_38 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (allone: Z) (sad: Z) (i: Z) (two: Z)  (PreH1 : ((Znth i values 0) <> 1)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH8 : (allone = 0)) (PreH9 : (AllOnePrefix values n allone )) (PreH10 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH11 : (0 <= sad)) (PreH12 : (sad < n)) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : (0 <= two)) (PreH16 : ((2 * two ) <= i)) (PreH17 : ((Znth (i - 1 ) values 0) = 1)) (PreH18 : (PairSavingsPrefix values i two )),
  ((( &( "run" ) )) # Int  |->_)
  **  (Int64Array.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "allone" ) )) # Int  |-> allone)
  **  ((( &( "sad" ) )) # Int  |-> sad)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "two" ) )) # Int  |-> two)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_39 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (allone: Z) (sad: Z) (i: Z) (two: Z)  (PreH1 : ((Znth i values 0) <> 1)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH8 : (allone = 0)) (PreH9 : (AllOnePrefix values n allone )) (PreH10 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH11 : (0 <= sad)) (PreH12 : (sad < n)) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : (0 <= two)) (PreH16 : ((2 * two ) <= i)) (PreH17 : (i = 0)) (PreH18 : (PairSavingsPrefix values i two )),
  ((( &( "run" ) )) # Int  |->_)
  **  (Int64Array.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "allone" ) )) # Int  |-> allone)
  **  ((( &( "sad" ) )) # Int  |-> sad)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "two" ) )) # Int  |-> two)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_40 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (allone: Z) (sad: Z) (i: Z) (two: Z) (run: Z) (scan_savings: Z)  (PreH1 : (n = ((@Zlength Z) (values)))) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 100000)) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH6 : (allone = 0)) (PreH7 : (AllOnePrefix values n allone )) (PreH8 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH9 : (0 <= sad)) (PreH10 : (sad < n)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (0 <= two)) (PreH14 : (0 <= run)) (PreH15 : (run <= (i + 1 ))) (PreH16 : (PairRunSuffix values (i + 1 ) run )) (PreH17 : (scan_savings = (two + (run ÷ 2 ) ))) (PreH18 : (PairSavingsScan values (i + 1 ) two run scan_savings )),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "allone" ) )) # Int  |-> allone)
  **  ((( &( "sad" ) )) # Int  |-> sad)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "two" ) )) # Int  |-> two)
  **  ((( &( "run" ) )) # Int  |-> run)
  **  (Int64Array.full a n values )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_41 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (allone: Z) (sad: Z) (i: Z) (two: Z) (run: Z) (scan_savings: Z)  (PreH1 : (n = ((@Zlength Z) (values)))) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 100000)) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH6 : (allone = 0)) (PreH7 : (AllOnePrefix values n allone )) (PreH8 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH9 : (0 <= sad)) (PreH10 : (sad < n)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (0 <= two)) (PreH14 : (0 <= run)) (PreH15 : (run <= (i + 1 ))) (PreH16 : (PairRunSuffix values (i + 1 ) run )) (PreH17 : (scan_savings = (two + (run ÷ 2 ) ))) (PreH18 : (PairSavingsScan values (i + 1 ) two run scan_savings )),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "allone" ) )) # Int  |-> allone)
  **  ((( &( "sad" ) )) # Int  |-> sad)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "two" ) )) # Int  |-> two)
  **  ((( &( "run" ) )) # Int  |-> run)
  **  (Int64Array.full a n values )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_42 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (allone: Z) (sad: Z) (i: Z) (two: Z) (run: Z) (scan_savings: Z)  (PreH1 : ((i + 1 ) < n)) (PreH2 : (n = ((@Zlength Z) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH7 : (allone = 0)) (PreH8 : (AllOnePrefix values n allone )) (PreH9 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH10 : (0 <= sad)) (PreH11 : (sad < n)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (0 <= two)) (PreH15 : (0 <= run)) (PreH16 : (run <= (i + 1 ))) (PreH17 : (PairRunSuffix values (i + 1 ) run )) (PreH18 : (scan_savings = (two + (run ÷ 2 ) ))) (PreH19 : (PairSavingsScan values (i + 1 ) two run scan_savings )),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "allone" ) )) # Int  |-> allone)
  **  ((( &( "sad" ) )) # Int  |-> sad)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "two" ) )) # Int  |-> two)
  **  ((( &( "run" ) )) # Int  |-> run)
  **  (Int64Array.full a n values )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_43 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (allone: Z) (sad: Z) (i: Z) (two: Z) (run: Z) (scan_savings: Z)  (PreH1 : ((i + 1 ) < n)) (PreH2 : (n = ((@Zlength Z) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH7 : (allone = 0)) (PreH8 : (AllOnePrefix values n allone )) (PreH9 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH10 : (0 <= sad)) (PreH11 : (sad < n)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (0 <= two)) (PreH15 : (0 <= run)) (PreH16 : (run <= (i + 1 ))) (PreH17 : (PairRunSuffix values (i + 1 ) run )) (PreH18 : (scan_savings = (two + (run ÷ 2 ) ))) (PreH19 : (PairSavingsScan values (i + 1 ) two run scan_savings )),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "allone" ) )) # Int  |-> allone)
  **  ((( &( "sad" ) )) # Int  |-> sad)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "two" ) )) # Int  |-> two)
  **  ((( &( "run" ) )) # Int  |-> run)
  **  (Int64Array.full a n values )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_44 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (allone: Z) (sad: Z) (i: Z) (two: Z) (run: Z) (scan_savings: Z)  (PreH1 : ((i + 1 ) < n)) (PreH2 : (n = ((@Zlength Z) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH7 : (allone = 0)) (PreH8 : (AllOnePrefix values n allone )) (PreH9 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH10 : (0 <= sad)) (PreH11 : (sad < n)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (0 <= two)) (PreH15 : (0 <= run)) (PreH16 : (run <= (i + 1 ))) (PreH17 : (PairRunSuffix values (i + 1 ) run )) (PreH18 : (scan_savings = (two + (run ÷ 2 ) ))) (PreH19 : (PairSavingsScan values (i + 1 ) two run scan_savings )),
  (Int64Array.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "allone" ) )) # Int  |-> allone)
  **  ((( &( "sad" ) )) # Int  |-> sad)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "two" ) )) # Int  |-> two)
  **  ((( &( "run" ) )) # Int  |-> run)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_45 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (allone: Z) (sad: Z) (i: Z) (two: Z) (run: Z) (scan_savings: Z)  (PreH1 : ((Znth (i + 1 ) values 0) <> 1)) (PreH2 : ((i + 1 ) < n)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH8 : (allone = 0)) (PreH9 : (AllOnePrefix values n allone )) (PreH10 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH11 : (0 <= sad)) (PreH12 : (sad < n)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (0 <= two)) (PreH16 : (0 <= run)) (PreH17 : (run <= (i + 1 ))) (PreH18 : (PairRunSuffix values (i + 1 ) run )) (PreH19 : (scan_savings = (two + (run ÷ 2 ) ))) (PreH20 : (PairSavingsScan values (i + 1 ) two run scan_savings )),
  (Int64Array.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "allone" ) )) # Int  |-> allone)
  **  ((( &( "sad" ) )) # Int  |-> sad)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "two" ) )) # Int  |-> two)
  **  ((( &( "run" ) )) # Int  |-> run)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_46 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (allone: Z) (sad: Z) (i: Z) (two: Z) (run: Z) (scan_savings: Z)  (PreH1 : ((Znth (i + 1 ) values 0) <> 1)) (PreH2 : ((i + 1 ) < n)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH8 : (allone = 0)) (PreH9 : (AllOnePrefix values n allone )) (PreH10 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH11 : (0 <= sad)) (PreH12 : (sad < n)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (0 <= two)) (PreH16 : (0 <= run)) (PreH17 : (run <= (i + 1 ))) (PreH18 : (PairRunSuffix values (i + 1 ) run )) (PreH19 : (scan_savings = (two + (run ÷ 2 ) ))) (PreH20 : (PairSavingsScan values (i + 1 ) two run scan_savings )),
  (Int64Array.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "allone" ) )) # Int  |-> allone)
  **  ((( &( "sad" ) )) # Int  |-> sad)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "two" ) )) # Int  |-> two)
  **  ((( &( "run" ) )) # Int  |-> run)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_47 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (allone: Z) (sad: Z) (i: Z) (two: Z) (run: Z) (scan_savings: Z) (retval: Z)  (PreH1 : (GcdResult (Znth i values 0) (Znth (i + 1 ) values 0) retval )) (PreH2 : ((Znth (i + 1 ) values 0) <> 1)) (PreH3 : ((i + 1 ) < n)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : (1 <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 100000)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH9 : (allone = 0)) (PreH10 : (AllOnePrefix values n allone )) (PreH11 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH12 : (0 <= sad)) (PreH13 : (sad < n)) (PreH14 : (0 <= i)) (PreH15 : (i < n)) (PreH16 : (0 <= two)) (PreH17 : (0 <= run)) (PreH18 : (run <= (i + 1 ))) (PreH19 : (PairRunSuffix values (i + 1 ) run )) (PreH20 : (scan_savings = (two + (run ÷ 2 ) ))) (PreH21 : (PairSavingsScan values (i + 1 ) two run scan_savings )),
  (Int64Array.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "allone" ) )) # Int  |-> allone)
  **  ((( &( "sad" ) )) # Int  |-> sad)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "two" ) )) # Int  |-> two)
  **  ((( &( "run" ) )) # Int  |-> run)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_48 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (allone: Z) (sad: Z) (i: Z) (two: Z) (run: Z) (scan_savings: Z) (retval: Z)  (PreH1 : (retval = 1)) (PreH2 : (GcdResult (Znth i values 0) (Znth (i + 1 ) values 0) retval )) (PreH3 : ((Znth (i + 1 ) values 0) <> 1)) (PreH4 : ((i + 1 ) < n)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 100000)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH10 : (allone = 0)) (PreH11 : (AllOnePrefix values n allone )) (PreH12 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH13 : (0 <= sad)) (PreH14 : (sad < n)) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (0 <= two)) (PreH18 : (0 <= run)) (PreH19 : (run <= (i + 1 ))) (PreH20 : (PairRunSuffix values (i + 1 ) run )) (PreH21 : (scan_savings = (two + (run ÷ 2 ) ))) (PreH22 : (PairSavingsScan values (i + 1 ) two run scan_savings )),
  (Int64Array.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "allone" ) )) # Int  |-> allone)
  **  ((( &( "sad" ) )) # Int  |-> sad)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "two" ) )) # Int  |-> two)
  **  ((( &( "run" ) )) # Int  |-> run)
|--
  “ ((run + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (run + 1 )) ”
.

Definition solver_safety_wit_49 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (allone: Z) (sad: Z) (i: Z) (two: Z) (run: Z) (scan_savings: Z) (retval: Z)  (PreH1 : (retval = 1)) (PreH2 : (GcdResult (Znth i values 0) (Znth (i + 1 ) values 0) retval )) (PreH3 : ((Znth (i + 1 ) values 0) <> 1)) (PreH4 : ((i + 1 ) < n)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 100000)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH10 : (allone = 0)) (PreH11 : (AllOnePrefix values n allone )) (PreH12 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH13 : (0 <= sad)) (PreH14 : (sad < n)) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (0 <= two)) (PreH18 : (0 <= run)) (PreH19 : (run <= (i + 1 ))) (PreH20 : (PairRunSuffix values (i + 1 ) run )) (PreH21 : (scan_savings = (two + (run ÷ 2 ) ))) (PreH22 : (PairSavingsScan values (i + 1 ) two run scan_savings )),
  (Int64Array.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "allone" ) )) # Int  |-> allone)
  **  ((( &( "sad" ) )) # Int  |-> sad)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "two" ) )) # Int  |-> two)
  **  ((( &( "run" ) )) # Int  |-> run)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_50 :=
(
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (allone: Z) (sad: Z) (i: Z) (two: Z) (run: Z) (scan_savings: Z) (retval: Z)  (PreH1 : (retval <> 1)) (PreH2 : (GcdResult (Znth i values 0) (Znth (i + 1 ) values 0) retval )) (PreH3 : ((Znth (i + 1 ) values 0) <> 1)) (PreH4 : ((i + 1 ) < n)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 100000)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH10 : (allone = 0)) (PreH11 : (AllOnePrefix values n allone )) (PreH12 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH13 : (0 <= sad)) (PreH14 : (sad < n)) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (0 <= two)) (PreH18 : (0 <= run)) (PreH19 : (run <= (i + 1 ))) (PreH20 : (PairRunSuffix values (i + 1 ) run )) (PreH21 : (scan_savings = (two + (run ÷ 2 ) ))) (PreH22 : (PairSavingsScan values (i + 1 ) two run scan_savings )),
  (Int64Array.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "allone" ) )) # Int  |-> allone)
  **  ((( &( "sad" ) )) # Int  |-> sad)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "two" ) )) # Int  |-> two)
  **  ((( &( "run" ) )) # Int  |-> run)
|--
  “ ((two + (run ÷ 2 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (two + (run ÷ 2 ) )) ”
) \/
(
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (allone: Z) (sad: Z) (i: Z) (two: Z) (run: Z) (scan_savings: Z) (retval: Z)  (PreH1 : (retval <> 1)) (PreH2 : (GcdResult (Znth i values 0) (Znth (i + 1 ) values 0) retval )) (PreH3 : ((Znth (i + 1 ) values 0) <> 1)) (PreH4 : ((i + 1 ) < n)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 100000)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH10 : (allone = 0)) (PreH11 : (AllOnePrefix values n allone )) (PreH12 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH13 : (0 <= sad)) (PreH14 : (sad < n)) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (0 <= two)) (PreH18 : (0 <= run)) (PreH19 : (run <= (i + 1 ))) (PreH20 : (PairRunSuffix values (i + 1 ) run )) (PreH21 : (scan_savings = (two + (run ÷ 2 ) ))) (PreH22 : (PairSavingsScan values (i + 1 ) two run scan_savings )),
  (Int64Array.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "allone" ) )) # Int  |-> allone)
  **  ((( &( "sad" ) )) # Int  |-> sad)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "two" ) )) # Int  |-> two)
  **  ((( &( "run" ) )) # Int  |-> run)
|--
  “ ((two + (run ÷ 2 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (two + (run ÷ 2 ) )) ”
).

Definition solver_safety_wit_50_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (allone: Z) (sad: Z) (i: Z) (two: Z) (run: Z) (scan_savings: Z) (retval: Z)  (PreH1 : (retval <> 1)) (PreH2 : (GcdResult (Znth i values 0) (Znth (i + 1 ) values 0) retval )) (PreH3 : ((Znth (i + 1 ) values 0) <> 1)) (PreH4 : ((i + 1 ) < n)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 100000)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH10 : (allone = 0)) (PreH11 : (AllOnePrefix values n allone )) (PreH12 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH13 : (0 <= sad)) (PreH14 : (sad < n)) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (0 <= two)) (PreH18 : (0 <= run)) (PreH19 : (run <= (i + 1 ))) (PreH20 : (PairRunSuffix values (i + 1 ) run )) (PreH21 : (scan_savings = (two + (run ÷ 2 ) ))) (PreH22 : (PairSavingsScan values (i + 1 ) two run scan_savings )),
  (Int64Array.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "allone" ) )) # Int  |-> allone)
  **  ((( &( "sad" ) )) # Int  |-> sad)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "two" ) )) # Int  |-> two)
  **  ((( &( "run" ) )) # Int  |-> run)
|--
  “ ((two + (run ÷ 2 ) ) <= INT_MAX) ”
.

Definition solver_safety_wit_50_split_goal_2 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (allone: Z) (sad: Z) (i: Z) (two: Z) (run: Z) (scan_savings: Z) (retval: Z)  (PreH1 : (retval <> 1)) (PreH2 : (GcdResult (Znth i values 0) (Znth (i + 1 ) values 0) retval )) (PreH3 : ((Znth (i + 1 ) values 0) <> 1)) (PreH4 : ((i + 1 ) < n)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 100000)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH10 : (allone = 0)) (PreH11 : (AllOnePrefix values n allone )) (PreH12 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH13 : (0 <= sad)) (PreH14 : (sad < n)) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (0 <= two)) (PreH18 : (0 <= run)) (PreH19 : (run <= (i + 1 ))) (PreH20 : (PairRunSuffix values (i + 1 ) run )) (PreH21 : (scan_savings = (two + (run ÷ 2 ) ))) (PreH22 : (PairSavingsScan values (i + 1 ) two run scan_savings )),
  (Int64Array.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "allone" ) )) # Int  |-> allone)
  **  ((( &( "sad" ) )) # Int  |-> sad)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "two" ) )) # Int  |-> two)
  **  ((( &( "run" ) )) # Int  |-> run)
|--
  “ ((INT_MIN) <= (two + (run ÷ 2 ) )) ”
.

Definition solver_safety_wit_51 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (allone: Z) (sad: Z) (i: Z) (two: Z) (run: Z) (scan_savings: Z) (retval: Z)  (PreH1 : (retval <> 1)) (PreH2 : (GcdResult (Znth i values 0) (Znth (i + 1 ) values 0) retval )) (PreH3 : ((Znth (i + 1 ) values 0) <> 1)) (PreH4 : ((i + 1 ) < n)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 100000)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH10 : (allone = 0)) (PreH11 : (AllOnePrefix values n allone )) (PreH12 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH13 : (0 <= sad)) (PreH14 : (sad < n)) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (0 <= two)) (PreH18 : (0 <= run)) (PreH19 : (run <= (i + 1 ))) (PreH20 : (PairRunSuffix values (i + 1 ) run )) (PreH21 : (scan_savings = (two + (run ÷ 2 ) ))) (PreH22 : (PairSavingsScan values (i + 1 ) two run scan_savings )),
  (Int64Array.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "allone" ) )) # Int  |-> allone)
  **  ((( &( "sad" ) )) # Int  |-> sad)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "two" ) )) # Int  |-> two)
  **  ((( &( "run" ) )) # Int  |-> run)
|--
  “ ((run <> (INT_MIN)) \/ (2 <> (-1))) ”
  &&  “ (2 <> 0) ”
.

Definition solver_safety_wit_52 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (allone: Z) (sad: Z) (i: Z) (two: Z) (run: Z) (scan_savings: Z) (retval: Z)  (PreH1 : (retval <> 1)) (PreH2 : (GcdResult (Znth i values 0) (Znth (i + 1 ) values 0) retval )) (PreH3 : ((Znth (i + 1 ) values 0) <> 1)) (PreH4 : ((i + 1 ) < n)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 100000)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH10 : (allone = 0)) (PreH11 : (AllOnePrefix values n allone )) (PreH12 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH13 : (0 <= sad)) (PreH14 : (sad < n)) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (0 <= two)) (PreH18 : (0 <= run)) (PreH19 : (run <= (i + 1 ))) (PreH20 : (PairRunSuffix values (i + 1 ) run )) (PreH21 : (scan_savings = (two + (run ÷ 2 ) ))) (PreH22 : (PairSavingsScan values (i + 1 ) two run scan_savings )),
  (Int64Array.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "allone" ) )) # Int  |-> allone)
  **  ((( &( "sad" ) )) # Int  |-> sad)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "two" ) )) # Int  |-> two)
  **  ((( &( "run" ) )) # Int  |-> run)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_53 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (allone: Z) (sad: Z) (i: Z) (two: Z) (run: Z) (scan_savings: Z) (retval: Z)  (PreH1 : (retval <> 1)) (PreH2 : (GcdResult (Znth i values 0) (Znth (i + 1 ) values 0) retval )) (PreH3 : ((Znth (i + 1 ) values 0) <> 1)) (PreH4 : ((i + 1 ) < n)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 100000)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH10 : (allone = 0)) (PreH11 : (AllOnePrefix values n allone )) (PreH12 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH13 : (0 <= sad)) (PreH14 : (sad < n)) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (0 <= two)) (PreH18 : (0 <= run)) (PreH19 : (run <= (i + 1 ))) (PreH20 : (PairRunSuffix values (i + 1 ) run )) (PreH21 : (scan_savings = (two + (run ÷ 2 ) ))) (PreH22 : (PairSavingsScan values (i + 1 ) two run scan_savings )),
  (Int64Array.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "allone" ) )) # Int  |-> allone)
  **  ((( &( "sad" ) )) # Int  |-> sad)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "two" ) )) # Int  |-> (two + (run ÷ 2 ) ))
  **  ((( &( "run" ) )) # Int  |-> run)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_54 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (allone: Z) (sad: Z) (i: Z) (two: Z) (run: Z) (scan_savings: Z) (retval: Z)  (PreH1 : (retval = 1)) (PreH2 : (GcdResult (Znth i values 0) (Znth (i + 1 ) values 0) retval )) (PreH3 : ((Znth (i + 1 ) values 0) <> 1)) (PreH4 : ((i + 1 ) < n)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 100000)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH10 : (allone = 0)) (PreH11 : (AllOnePrefix values n allone )) (PreH12 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH13 : (0 <= sad)) (PreH14 : (sad < n)) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (0 <= two)) (PreH18 : (0 <= run)) (PreH19 : (run <= (i + 1 ))) (PreH20 : (PairRunSuffix values (i + 1 ) run )) (PreH21 : (scan_savings = (two + (run ÷ 2 ) ))) (PreH22 : (PairSavingsScan values (i + 1 ) two run scan_savings )),
  (Int64Array.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "allone" ) )) # Int  |-> allone)
  **  ((( &( "sad" ) )) # Int  |-> sad)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "two" ) )) # Int  |-> two)
  **  ((( &( "run" ) )) # Int  |-> (run + 1 ))
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_55 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (allone: Z) (sad: Z) (i: Z) (two: Z) (run: Z) (scan_savings: Z) (retval: Z)  (PreH1 : (retval = 1)) (PreH2 : (GcdResult (Znth i values 0) (Znth (i + 1 ) values 0) retval )) (PreH3 : ((Znth (i + 1 ) values 0) <> 1)) (PreH4 : ((i + 1 ) < n)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 100000)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH10 : (allone = 0)) (PreH11 : (AllOnePrefix values n allone )) (PreH12 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH13 : (0 <= sad)) (PreH14 : (sad < n)) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (0 <= two)) (PreH18 : (0 <= run)) (PreH19 : (run <= (i + 1 ))) (PreH20 : (PairRunSuffix values (i + 1 ) run )) (PreH21 : (scan_savings = (two + (run ÷ 2 ) ))) (PreH22 : (PairSavingsScan values (i + 1 ) two run scan_savings )),
  (Int64Array.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "allone" ) )) # Int  |-> allone)
  **  ((( &( "sad" ) )) # Int  |-> sad)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "two" ) )) # Int  |-> two)
  **  ((( &( "run" ) )) # Int  |-> (run + 1 ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_56 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (allone: Z) (sad: Z) (i: Z) (two: Z) (run: Z) (scan_savings: Z) (retval: Z)  (PreH1 : (retval <> 1)) (PreH2 : (GcdResult (Znth i values 0) (Znth (i + 1 ) values 0) retval )) (PreH3 : ((Znth (i + 1 ) values 0) <> 1)) (PreH4 : ((i + 1 ) < n)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 100000)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH10 : (allone = 0)) (PreH11 : (AllOnePrefix values n allone )) (PreH12 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH13 : (0 <= sad)) (PreH14 : (sad < n)) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (0 <= two)) (PreH18 : (0 <= run)) (PreH19 : (run <= (i + 1 ))) (PreH20 : (PairRunSuffix values (i + 1 ) run )) (PreH21 : (scan_savings = (two + (run ÷ 2 ) ))) (PreH22 : (PairSavingsScan values (i + 1 ) two run scan_savings )),
  (Int64Array.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "allone" ) )) # Int  |-> allone)
  **  ((( &( "sad" ) )) # Int  |-> sad)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "two" ) )) # Int  |-> (two + (run ÷ 2 ) ))
  **  ((( &( "run" ) )) # Int  |-> 0)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_57 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (allone: Z) (sad: Z) (i: Z) (two: Z) (run: Z) (scan_savings: Z) (retval: Z)  (PreH1 : (retval <> 1)) (PreH2 : (GcdResult (Znth i values 0) (Znth (i + 1 ) values 0) retval )) (PreH3 : ((Znth (i + 1 ) values 0) <> 1)) (PreH4 : ((i + 1 ) < n)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 100000)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH10 : (allone = 0)) (PreH11 : (AllOnePrefix values n allone )) (PreH12 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH13 : (0 <= sad)) (PreH14 : (sad < n)) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (0 <= two)) (PreH18 : (0 <= run)) (PreH19 : (run <= (i + 1 ))) (PreH20 : (PairRunSuffix values (i + 1 ) run )) (PreH21 : (scan_savings = (two + (run ÷ 2 ) ))) (PreH22 : (PairSavingsScan values (i + 1 ) two run scan_savings )),
  (Int64Array.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "allone" ) )) # Int  |-> allone)
  **  ((( &( "sad" ) )) # Int  |-> sad)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "two" ) )) # Int  |-> (two + (run ÷ 2 ) ))
  **  ((( &( "run" ) )) # Int  |-> 0)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_58 :=
(
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (allone: Z) (sad: Z) (i: Z) (two: Z) (run: Z) (scan_savings: Z)  (PreH1 : ((i + 1 ) >= n)) (PreH2 : (n = ((@Zlength Z) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH7 : (allone = 0)) (PreH8 : (AllOnePrefix values n allone )) (PreH9 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH10 : (0 <= sad)) (PreH11 : (sad < n)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (0 <= two)) (PreH15 : (0 <= run)) (PreH16 : (run <= (i + 1 ))) (PreH17 : (PairRunSuffix values (i + 1 ) run )) (PreH18 : (scan_savings = (two + (run ÷ 2 ) ))) (PreH19 : (PairSavingsScan values (i + 1 ) two run scan_savings )),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "allone" ) )) # Int  |-> allone)
  **  ((( &( "sad" ) )) # Int  |-> sad)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "two" ) )) # Int  |-> two)
  **  ((( &( "run" ) )) # Int  |-> run)
  **  (Int64Array.full a n values )
|--
  “ ((two + (run ÷ 2 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (two + (run ÷ 2 ) )) ”
) \/
(
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (allone: Z) (sad: Z) (i: Z) (two: Z) (run: Z) (scan_savings: Z)  (PreH1 : ((i + 1 ) >= n)) (PreH2 : (n = ((@Zlength Z) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH7 : (allone = 0)) (PreH8 : (AllOnePrefix values n allone )) (PreH9 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH10 : (0 <= sad)) (PreH11 : (sad < n)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (0 <= two)) (PreH15 : (0 <= run)) (PreH16 : (run <= (i + 1 ))) (PreH17 : (PairRunSuffix values (i + 1 ) run )) (PreH18 : (scan_savings = (two + (run ÷ 2 ) ))) (PreH19 : (PairSavingsScan values (i + 1 ) two run scan_savings )),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "allone" ) )) # Int  |-> allone)
  **  ((( &( "sad" ) )) # Int  |-> sad)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "two" ) )) # Int  |-> two)
  **  ((( &( "run" ) )) # Int  |-> run)
  **  (Int64Array.full a n values )
|--
  “ ((two + (run ÷ 2 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (two + (run ÷ 2 ) )) ”
).

Definition solver_safety_wit_58_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (allone: Z) (sad: Z) (i: Z) (two: Z) (run: Z) (scan_savings: Z)  (PreH1 : ((i + 1 ) >= n)) (PreH2 : (n = ((@Zlength Z) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH7 : (allone = 0)) (PreH8 : (AllOnePrefix values n allone )) (PreH9 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH10 : (0 <= sad)) (PreH11 : (sad < n)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (0 <= two)) (PreH15 : (0 <= run)) (PreH16 : (run <= (i + 1 ))) (PreH17 : (PairRunSuffix values (i + 1 ) run )) (PreH18 : (scan_savings = (two + (run ÷ 2 ) ))) (PreH19 : (PairSavingsScan values (i + 1 ) two run scan_savings )),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "allone" ) )) # Int  |-> allone)
  **  ((( &( "sad" ) )) # Int  |-> sad)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "two" ) )) # Int  |-> two)
  **  ((( &( "run" ) )) # Int  |-> run)
  **  (Int64Array.full a n values )
|--
  “ ((two + (run ÷ 2 ) ) <= INT_MAX) ”
.

Definition solver_safety_wit_58_split_goal_2 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (allone: Z) (sad: Z) (i: Z) (two: Z) (run: Z) (scan_savings: Z)  (PreH1 : ((i + 1 ) >= n)) (PreH2 : (n = ((@Zlength Z) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH7 : (allone = 0)) (PreH8 : (AllOnePrefix values n allone )) (PreH9 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH10 : (0 <= sad)) (PreH11 : (sad < n)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (0 <= two)) (PreH15 : (0 <= run)) (PreH16 : (run <= (i + 1 ))) (PreH17 : (PairRunSuffix values (i + 1 ) run )) (PreH18 : (scan_savings = (two + (run ÷ 2 ) ))) (PreH19 : (PairSavingsScan values (i + 1 ) two run scan_savings )),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "allone" ) )) # Int  |-> allone)
  **  ((( &( "sad" ) )) # Int  |-> sad)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "two" ) )) # Int  |-> two)
  **  ((( &( "run" ) )) # Int  |-> run)
  **  (Int64Array.full a n values )
|--
  “ ((INT_MIN) <= (two + (run ÷ 2 ) )) ”
.

Definition solver_safety_wit_59 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (allone: Z) (sad: Z) (i: Z) (two: Z) (run: Z) (scan_savings: Z)  (PreH1 : ((i + 1 ) >= n)) (PreH2 : (n = ((@Zlength Z) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH7 : (allone = 0)) (PreH8 : (AllOnePrefix values n allone )) (PreH9 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH10 : (0 <= sad)) (PreH11 : (sad < n)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (0 <= two)) (PreH15 : (0 <= run)) (PreH16 : (run <= (i + 1 ))) (PreH17 : (PairRunSuffix values (i + 1 ) run )) (PreH18 : (scan_savings = (two + (run ÷ 2 ) ))) (PreH19 : (PairSavingsScan values (i + 1 ) two run scan_savings )),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "allone" ) )) # Int  |-> allone)
  **  ((( &( "sad" ) )) # Int  |-> sad)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "two" ) )) # Int  |-> two)
  **  ((( &( "run" ) )) # Int  |-> run)
  **  (Int64Array.full a n values )
|--
  “ ((run <> (INT_MIN)) \/ (2 <> (-1))) ”
  &&  “ (2 <> 0) ”
.

Definition solver_safety_wit_60 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (allone: Z) (sad: Z) (i: Z) (two: Z) (run: Z) (scan_savings: Z)  (PreH1 : ((i + 1 ) >= n)) (PreH2 : (n = ((@Zlength Z) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH7 : (allone = 0)) (PreH8 : (AllOnePrefix values n allone )) (PreH9 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH10 : (0 <= sad)) (PreH11 : (sad < n)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (0 <= two)) (PreH15 : (0 <= run)) (PreH16 : (run <= (i + 1 ))) (PreH17 : (PairRunSuffix values (i + 1 ) run )) (PreH18 : (scan_savings = (two + (run ÷ 2 ) ))) (PreH19 : (PairSavingsScan values (i + 1 ) two run scan_savings )),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "allone" ) )) # Int  |-> allone)
  **  ((( &( "sad" ) )) # Int  |-> sad)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "two" ) )) # Int  |-> two)
  **  ((( &( "run" ) )) # Int  |-> run)
  **  (Int64Array.full a n values )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_61 :=
(
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (allone: Z) (sad: Z) (i: Z) (two: Z) (run: Z) (scan_savings: Z)  (PreH1 : ((Znth (i + 1 ) values 0) = 1)) (PreH2 : ((i + 1 ) < n)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH8 : (allone = 0)) (PreH9 : (AllOnePrefix values n allone )) (PreH10 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH11 : (0 <= sad)) (PreH12 : (sad < n)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (0 <= two)) (PreH16 : (0 <= run)) (PreH17 : (run <= (i + 1 ))) (PreH18 : (PairRunSuffix values (i + 1 ) run )) (PreH19 : (scan_savings = (two + (run ÷ 2 ) ))) (PreH20 : (PairSavingsScan values (i + 1 ) two run scan_savings )),
  (Int64Array.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "allone" ) )) # Int  |-> allone)
  **  ((( &( "sad" ) )) # Int  |-> sad)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "two" ) )) # Int  |-> two)
  **  ((( &( "run" ) )) # Int  |-> run)
|--
  “ ((two + (run ÷ 2 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (two + (run ÷ 2 ) )) ”
) \/
(
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (allone: Z) (sad: Z) (i: Z) (two: Z) (run: Z) (scan_savings: Z)  (PreH1 : ((Znth (i + 1 ) values 0) = 1)) (PreH2 : ((i + 1 ) < n)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH8 : (allone = 0)) (PreH9 : (AllOnePrefix values n allone )) (PreH10 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH11 : (0 <= sad)) (PreH12 : (sad < n)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (0 <= two)) (PreH16 : (0 <= run)) (PreH17 : (run <= (i + 1 ))) (PreH18 : (PairRunSuffix values (i + 1 ) run )) (PreH19 : (scan_savings = (two + (run ÷ 2 ) ))) (PreH20 : (PairSavingsScan values (i + 1 ) two run scan_savings )),
  (Int64Array.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "allone" ) )) # Int  |-> allone)
  **  ((( &( "sad" ) )) # Int  |-> sad)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "two" ) )) # Int  |-> two)
  **  ((( &( "run" ) )) # Int  |-> run)
|--
  “ ((two + (run ÷ 2 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (two + (run ÷ 2 ) )) ”
).

Definition solver_safety_wit_61_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (allone: Z) (sad: Z) (i: Z) (two: Z) (run: Z) (scan_savings: Z)  (PreH1 : ((Znth (i + 1 ) values 0) = 1)) (PreH2 : ((i + 1 ) < n)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH8 : (allone = 0)) (PreH9 : (AllOnePrefix values n allone )) (PreH10 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH11 : (0 <= sad)) (PreH12 : (sad < n)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (0 <= two)) (PreH16 : (0 <= run)) (PreH17 : (run <= (i + 1 ))) (PreH18 : (PairRunSuffix values (i + 1 ) run )) (PreH19 : (scan_savings = (two + (run ÷ 2 ) ))) (PreH20 : (PairSavingsScan values (i + 1 ) two run scan_savings )),
  (Int64Array.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "allone" ) )) # Int  |-> allone)
  **  ((( &( "sad" ) )) # Int  |-> sad)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "two" ) )) # Int  |-> two)
  **  ((( &( "run" ) )) # Int  |-> run)
|--
  “ ((two + (run ÷ 2 ) ) <= INT_MAX) ”
.

Definition solver_safety_wit_61_split_goal_2 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (allone: Z) (sad: Z) (i: Z) (two: Z) (run: Z) (scan_savings: Z)  (PreH1 : ((Znth (i + 1 ) values 0) = 1)) (PreH2 : ((i + 1 ) < n)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH8 : (allone = 0)) (PreH9 : (AllOnePrefix values n allone )) (PreH10 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH11 : (0 <= sad)) (PreH12 : (sad < n)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (0 <= two)) (PreH16 : (0 <= run)) (PreH17 : (run <= (i + 1 ))) (PreH18 : (PairRunSuffix values (i + 1 ) run )) (PreH19 : (scan_savings = (two + (run ÷ 2 ) ))) (PreH20 : (PairSavingsScan values (i + 1 ) two run scan_savings )),
  (Int64Array.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "allone" ) )) # Int  |-> allone)
  **  ((( &( "sad" ) )) # Int  |-> sad)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "two" ) )) # Int  |-> two)
  **  ((( &( "run" ) )) # Int  |-> run)
|--
  “ ((INT_MIN) <= (two + (run ÷ 2 ) )) ”
.

Definition solver_safety_wit_62 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (allone: Z) (sad: Z) (i: Z) (two: Z) (run: Z) (scan_savings: Z)  (PreH1 : ((Znth (i + 1 ) values 0) = 1)) (PreH2 : ((i + 1 ) < n)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH8 : (allone = 0)) (PreH9 : (AllOnePrefix values n allone )) (PreH10 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH11 : (0 <= sad)) (PreH12 : (sad < n)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (0 <= two)) (PreH16 : (0 <= run)) (PreH17 : (run <= (i + 1 ))) (PreH18 : (PairRunSuffix values (i + 1 ) run )) (PreH19 : (scan_savings = (two + (run ÷ 2 ) ))) (PreH20 : (PairSavingsScan values (i + 1 ) two run scan_savings )),
  (Int64Array.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "allone" ) )) # Int  |-> allone)
  **  ((( &( "sad" ) )) # Int  |-> sad)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "two" ) )) # Int  |-> two)
  **  ((( &( "run" ) )) # Int  |-> run)
|--
  “ ((run <> (INT_MIN)) \/ (2 <> (-1))) ”
  &&  “ (2 <> 0) ”
.

Definition solver_safety_wit_63 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (allone: Z) (sad: Z) (i: Z) (two: Z) (run: Z) (scan_savings: Z)  (PreH1 : ((Znth (i + 1 ) values 0) = 1)) (PreH2 : ((i + 1 ) < n)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH8 : (allone = 0)) (PreH9 : (AllOnePrefix values n allone )) (PreH10 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH11 : (0 <= sad)) (PreH12 : (sad < n)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (0 <= two)) (PreH16 : (0 <= run)) (PreH17 : (run <= (i + 1 ))) (PreH18 : (PairRunSuffix values (i + 1 ) run )) (PreH19 : (scan_savings = (two + (run ÷ 2 ) ))) (PreH20 : (PairSavingsScan values (i + 1 ) two run scan_savings )),
  (Int64Array.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "allone" ) )) # Int  |-> allone)
  **  ((( &( "sad" ) )) # Int  |-> sad)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "two" ) )) # Int  |-> two)
  **  ((( &( "run" ) )) # Int  |-> run)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_64 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (allone: Z) (sad: Z) (i: Z) (two: Z) (run: Z) (scan_savings: Z)  (PreH1 : ((i + 1 ) >= n)) (PreH2 : (n = ((@Zlength Z) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH7 : (allone = 0)) (PreH8 : (AllOnePrefix values n allone )) (PreH9 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH10 : (0 <= sad)) (PreH11 : (sad < n)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (0 <= two)) (PreH15 : (0 <= run)) (PreH16 : (run <= (i + 1 ))) (PreH17 : (PairRunSuffix values (i + 1 ) run )) (PreH18 : (scan_savings = (two + (run ÷ 2 ) ))) (PreH19 : (PairSavingsScan values (i + 1 ) two run scan_savings )),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "allone" ) )) # Int  |-> allone)
  **  ((( &( "sad" ) )) # Int  |-> sad)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "two" ) )) # Int  |-> (two + (run ÷ 2 ) ))
  **  ((( &( "run" ) )) # Int  |-> run)
  **  (Int64Array.full a n values )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_65 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (allone: Z) (sad: Z) (i: Z) (two: Z) (run: Z) (scan_savings: Z)  (PreH1 : ((i + 1 ) >= n)) (PreH2 : (n = ((@Zlength Z) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH7 : (allone = 0)) (PreH8 : (AllOnePrefix values n allone )) (PreH9 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH10 : (0 <= sad)) (PreH11 : (sad < n)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (0 <= two)) (PreH15 : (0 <= run)) (PreH16 : (run <= (i + 1 ))) (PreH17 : (PairRunSuffix values (i + 1 ) run )) (PreH18 : (scan_savings = (two + (run ÷ 2 ) ))) (PreH19 : (PairSavingsScan values (i + 1 ) two run scan_savings )),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "allone" ) )) # Int  |-> allone)
  **  ((( &( "sad" ) )) # Int  |-> sad)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "two" ) )) # Int  |-> (two + (run ÷ 2 ) ))
  **  ((( &( "run" ) )) # Int  |-> run)
  **  (Int64Array.full a n values )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_66 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (allone: Z) (sad: Z) (i: Z) (two: Z) (run: Z) (scan_savings: Z)  (PreH1 : ((Znth (i + 1 ) values 0) = 1)) (PreH2 : ((i + 1 ) < n)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH8 : (allone = 0)) (PreH9 : (AllOnePrefix values n allone )) (PreH10 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH11 : (0 <= sad)) (PreH12 : (sad < n)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (0 <= two)) (PreH16 : (0 <= run)) (PreH17 : (run <= (i + 1 ))) (PreH18 : (PairRunSuffix values (i + 1 ) run )) (PreH19 : (scan_savings = (two + (run ÷ 2 ) ))) (PreH20 : (PairSavingsScan values (i + 1 ) two run scan_savings )),
  (Int64Array.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "allone" ) )) # Int  |-> allone)
  **  ((( &( "sad" ) )) # Int  |-> sad)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "two" ) )) # Int  |-> (two + (run ÷ 2 ) ))
  **  ((( &( "run" ) )) # Int  |-> run)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_67 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (allone: Z) (sad: Z) (i: Z) (two: Z) (run: Z) (scan_savings: Z)  (PreH1 : ((Znth (i + 1 ) values 0) = 1)) (PreH2 : ((i + 1 ) < n)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH8 : (allone = 0)) (PreH9 : (AllOnePrefix values n allone )) (PreH10 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH11 : (0 <= sad)) (PreH12 : (sad < n)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (0 <= two)) (PreH16 : (0 <= run)) (PreH17 : (run <= (i + 1 ))) (PreH18 : (PairRunSuffix values (i + 1 ) run )) (PreH19 : (scan_savings = (two + (run ÷ 2 ) ))) (PreH20 : (PairSavingsScan values (i + 1 ) two run scan_savings )),
  (Int64Array.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "allone" ) )) # Int  |-> allone)
  **  ((( &( "sad" ) )) # Int  |-> sad)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "two" ) )) # Int  |-> (two + (run ÷ 2 ) ))
  **  ((( &( "run" ) )) # Int  |-> run)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_68 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (allone: Z) (sad: Z) (two: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (n = ((@Zlength Z) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH7 : (allone = 0)) (PreH8 : (AllOnePrefix values n allone )) (PreH9 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH10 : (PairSavingsPrefix values n two )) (PreH11 : (CanonicalExamBlockCollectionCertificate values sad two (@nil Z) )) (PreH12 : (0 <= sad)) (PreH13 : (sad < n)) (PreH14 : (0 <= two)) (PreH15 : ((2 * two ) <= n)),
  ((( &( "oc" ) )) # Int  |->_)
  **  (IntArray.undef_full retval n )
  **  ((( &( "ones" ) )) # Ptr  |-> retval)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "allone" ) )) # Int  |-> allone)
  **  ((( &( "sad" ) )) # Int  |-> sad)
  **  ((( &( "two" ) )) # Int  |-> two)
  **  (Int64Array.full a n values )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_69 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (allone: Z) (sad: Z) (two: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (n = ((@Zlength Z) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH7 : (allone = 0)) (PreH8 : (AllOnePrefix values n allone )) (PreH9 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH10 : (PairSavingsPrefix values n two )) (PreH11 : (CanonicalExamBlockCollectionCertificate values sad two (@nil Z) )) (PreH12 : (0 <= sad)) (PreH13 : (sad < n)) (PreH14 : (0 <= two)) (PreH15 : ((2 * two ) <= n)),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "oc" ) )) # Int  |-> 0)
  **  (IntArray.undef_full retval n )
  **  ((( &( "ones" ) )) # Ptr  |-> retval)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "allone" ) )) # Int  |-> allone)
  **  ((( &( "sad" ) )) # Int  |-> sad)
  **  ((( &( "two" ) )) # Int  |-> two)
  **  (Int64Array.full a n values )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_70 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (blocks: (@list Z)) (allone: Z) (ones: Z) (oc: Z) (sad: Z) (two: Z)  (PreH1 : (n < n)) (PreH2 : (n = ((@Zlength Z) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH7 : (allone = 0)) (PreH8 : (AllOnePrefix values n allone )) (PreH9 : (ones <> 0)) (PreH10 : (0 <= n)) (PreH11 : (n <= n)) (PreH12 : (0 <= oc)) (PreH13 : (oc <= n)) (PreH14 : (((@Zlength Z) (blocks)) = oc)) (PreH15 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH16 : (PairSavingsPrefix values n two )) (PreH17 : (CanonicalInteriorOneRunPrefix values n blocks )) (PreH18 : (JointPairBlockPrefix values n sad two blocks )) (PreH19 : (CanonicalExamBlockCollectionCertificate values sad two blocks )) (PreH20 : (0 <= sad)) (PreH21 : (sad < n)) (PreH22 : (0 <= two)) (PreH23 : ((2 * two ) <= n)),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "allone" ) )) # Int  |-> allone)
  **  ((( &( "ones" ) )) # Ptr  |-> ones)
  **  ((( &( "i" ) )) # Int  |-> n)
  **  ((( &( "oc" ) )) # Int  |-> oc)
  **  ((( &( "sad" ) )) # Int  |-> sad)
  **  ((( &( "two" ) )) # Int  |-> two)
  **  (Int64Array.full a n values )
  **  (IntArray.seg ones 0 oc blocks )
  **  (IntArray.undef_seg ones oc n )
|--
  “ False ”
.

Definition solver_safety_wit_71 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (blocks: (@list Z)) (allone: Z) (ones: Z) (i: Z) (oc: Z) (sad: Z) (two: Z)  (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Z) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH7 : (allone = 0)) (PreH8 : (AllOnePrefix values n allone )) (PreH9 : (ones <> 0)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (0 <= oc)) (PreH13 : (oc <= i)) (PreH14 : (((@Zlength Z) (blocks)) = oc)) (PreH15 : (i = 0)) (PreH16 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH17 : (PairSavingsPrefix values n two )) (PreH18 : (CanonicalInteriorOneRunPrefix values i blocks )) (PreH19 : (JointPairBlockPrefix values i sad two blocks )) (PreH20 : (CanonicalExamBlockCollectionCertificate values sad two blocks )) (PreH21 : (0 <= sad)) (PreH22 : (sad < n)) (PreH23 : (0 <= two)) (PreH24 : ((2 * two ) <= n)),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "allone" ) )) # Int  |-> allone)
  **  ((( &( "ones" ) )) # Ptr  |-> ones)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "oc" ) )) # Int  |-> oc)
  **  ((( &( "sad" ) )) # Int  |-> sad)
  **  ((( &( "two" ) )) # Int  |-> two)
  **  (Int64Array.full a n values )
  **  (IntArray.seg ones 0 oc blocks )
  **  (IntArray.undef_seg ones oc n )
|--
  “ False ”
.

Definition solver_safety_wit_72 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (blocks: (@list Z)) (allone: Z) (ones: Z) (i: Z) (oc: Z) (sad: Z) (two: Z)  (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Z) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH7 : (allone = 0)) (PreH8 : (AllOnePrefix values n allone )) (PreH9 : (ones <> 0)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (0 <= oc)) (PreH13 : (oc <= i)) (PreH14 : (((@Zlength Z) (blocks)) = oc)) (PreH15 : ((Znth (i - 1 ) values 0) <> 1)) (PreH16 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH17 : (PairSavingsPrefix values n two )) (PreH18 : (CanonicalInteriorOneRunPrefix values i blocks )) (PreH19 : (JointPairBlockPrefix values i sad two blocks )) (PreH20 : (CanonicalExamBlockCollectionCertificate values sad two blocks )) (PreH21 : (0 <= sad)) (PreH22 : (sad < n)) (PreH23 : (0 <= two)) (PreH24 : ((2 * two ) <= n)),
  (Int64Array.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "allone" ) )) # Int  |-> allone)
  **  ((( &( "ones" ) )) # Ptr  |-> ones)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "oc" ) )) # Int  |-> oc)
  **  ((( &( "sad" ) )) # Int  |-> sad)
  **  ((( &( "two" ) )) # Int  |-> two)
  **  (IntArray.seg ones 0 oc blocks )
  **  (IntArray.undef_seg ones oc n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_73 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (blocks: (@list Z)) (allone: Z) (ones: Z) (i: Z) (oc: Z) (sad: Z) (two: Z)  (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Z) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH7 : (allone = 0)) (PreH8 : (AllOnePrefix values n allone )) (PreH9 : (ones <> 0)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (0 <= oc)) (PreH13 : (oc <= i)) (PreH14 : (((@Zlength Z) (blocks)) = oc)) (PreH15 : ((Znth i values 0) <> 1)) (PreH16 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH17 : (PairSavingsPrefix values n two )) (PreH18 : (CanonicalInteriorOneRunPrefix values i blocks )) (PreH19 : (JointPairBlockPrefix values i sad two blocks )) (PreH20 : (CanonicalExamBlockCollectionCertificate values sad two blocks )) (PreH21 : (0 <= sad)) (PreH22 : (sad < n)) (PreH23 : (0 <= two)) (PreH24 : ((2 * two ) <= n)),
  (Int64Array.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "allone" ) )) # Int  |-> allone)
  **  ((( &( "ones" ) )) # Ptr  |-> ones)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "oc" ) )) # Int  |-> oc)
  **  ((( &( "sad" ) )) # Int  |-> sad)
  **  ((( &( "two" ) )) # Int  |-> two)
  **  (IntArray.seg ones 0 oc blocks )
  **  (IntArray.undef_seg ones oc n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_74 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (blocks: (@list Z)) (allone: Z) (ones: Z) (i: Z) (oc: Z) (sad: Z) (two: Z)  (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Z) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH7 : (allone = 0)) (PreH8 : (AllOnePrefix values n allone )) (PreH9 : (ones <> 0)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (0 <= oc)) (PreH13 : (oc <= i)) (PreH14 : (((@Zlength Z) (blocks)) = oc)) (PreH15 : (i = 0)) (PreH16 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH17 : (PairSavingsPrefix values n two )) (PreH18 : (CanonicalInteriorOneRunPrefix values i blocks )) (PreH19 : (JointPairBlockPrefix values i sad two blocks )) (PreH20 : (CanonicalExamBlockCollectionCertificate values sad two blocks )) (PreH21 : (0 <= sad)) (PreH22 : (sad < n)) (PreH23 : (0 <= two)) (PreH24 : ((2 * two ) <= n)),
  (Int64Array.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "allone" ) )) # Int  |-> allone)
  **  ((( &( "ones" ) )) # Ptr  |-> ones)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "oc" ) )) # Int  |-> oc)
  **  ((( &( "sad" ) )) # Int  |-> sad)
  **  ((( &( "two" ) )) # Int  |-> two)
  **  (IntArray.seg ones 0 oc blocks )
  **  (IntArray.undef_seg ones oc n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_75 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (blocks: (@list Z)) (allone: Z) (ones: Z) (i: Z) (oc: Z) (sad: Z) (two: Z)  (PreH1 : ((Znth i values 0) = 1)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH8 : (allone = 0)) (PreH9 : (AllOnePrefix values n allone )) (PreH10 : (ones <> 0)) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (0 <= oc)) (PreH14 : (oc <= i)) (PreH15 : (((@Zlength Z) (blocks)) = oc)) (PreH16 : ((Znth i values 0) <> 1)) (PreH17 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH18 : (PairSavingsPrefix values n two )) (PreH19 : (CanonicalInteriorOneRunPrefix values i blocks )) (PreH20 : (JointPairBlockPrefix values i sad two blocks )) (PreH21 : (CanonicalExamBlockCollectionCertificate values sad two blocks )) (PreH22 : (0 <= sad)) (PreH23 : (sad < n)) (PreH24 : (0 <= two)) (PreH25 : ((2 * two ) <= n)),
  (Int64Array.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "allone" ) )) # Int  |-> allone)
  **  ((( &( "ones" ) )) # Ptr  |-> ones)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "oc" ) )) # Int  |-> oc)
  **  ((( &( "sad" ) )) # Int  |-> sad)
  **  ((( &( "two" ) )) # Int  |-> two)
  **  (IntArray.seg ones 0 oc blocks )
  **  (IntArray.undef_seg ones oc n )
|--
  “ False ”
.

Definition solver_safety_wit_76 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (blocks: (@list Z)) (allone: Z) (ones: Z) (i: Z) (oc: Z) (sad: Z) (two: Z)  (PreH1 : ((Znth i values 0) <> 1)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH8 : (allone = 0)) (PreH9 : (AllOnePrefix values n allone )) (PreH10 : (ones <> 0)) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (0 <= oc)) (PreH14 : (oc <= i)) (PreH15 : (((@Zlength Z) (blocks)) = oc)) (PreH16 : ((Znth (i - 1 ) values 0) <> 1)) (PreH17 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH18 : (PairSavingsPrefix values n two )) (PreH19 : (CanonicalInteriorOneRunPrefix values i blocks )) (PreH20 : (JointPairBlockPrefix values i sad two blocks )) (PreH21 : (CanonicalExamBlockCollectionCertificate values sad two blocks )) (PreH22 : (0 <= sad)) (PreH23 : (sad < n)) (PreH24 : (0 <= two)) (PreH25 : ((2 * two ) <= n)),
  (Int64Array.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "allone" ) )) # Int  |-> allone)
  **  ((( &( "ones" ) )) # Ptr  |-> ones)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "oc" ) )) # Int  |-> oc)
  **  ((( &( "sad" ) )) # Int  |-> sad)
  **  ((( &( "two" ) )) # Int  |-> two)
  **  (IntArray.seg ones 0 oc blocks )
  **  (IntArray.undef_seg ones oc n )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_77 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (blocks: (@list Z)) (allone: Z) (ones: Z) (i: Z) (oc: Z) (sad: Z) (two: Z)  (PreH1 : ((Znth i values 0) <> 1)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH8 : (allone = 0)) (PreH9 : (AllOnePrefix values n allone )) (PreH10 : (ones <> 0)) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (0 <= oc)) (PreH14 : (oc <= i)) (PreH15 : (((@Zlength Z) (blocks)) = oc)) (PreH16 : ((Znth (i - 1 ) values 0) <> 1)) (PreH17 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH18 : (PairSavingsPrefix values n two )) (PreH19 : (CanonicalInteriorOneRunPrefix values i blocks )) (PreH20 : (JointPairBlockPrefix values i sad two blocks )) (PreH21 : (CanonicalExamBlockCollectionCertificate values sad two blocks )) (PreH22 : (0 <= sad)) (PreH23 : (sad < n)) (PreH24 : (0 <= two)) (PreH25 : ((2 * two ) <= n)),
  (Int64Array.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "allone" ) )) # Int  |-> allone)
  **  ((( &( "ones" ) )) # Ptr  |-> ones)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "oc" ) )) # Int  |-> oc)
  **  ((( &( "sad" ) )) # Int  |-> sad)
  **  ((( &( "two" ) )) # Int  |-> two)
  **  (IntArray.seg ones 0 oc blocks )
  **  (IntArray.undef_seg ones oc n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_78 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (blocks: (@list Z)) (allone: Z) (ones: Z) (i: Z) (oc: Z) (sad: Z) (two: Z)  (PreH1 : ((Znth i values 0) <> 1)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH8 : (allone = 0)) (PreH9 : (AllOnePrefix values n allone )) (PreH10 : (ones <> 0)) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (0 <= oc)) (PreH14 : (oc <= i)) (PreH15 : (((@Zlength Z) (blocks)) = oc)) (PreH16 : ((Znth i values 0) <> 1)) (PreH17 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH18 : (PairSavingsPrefix values n two )) (PreH19 : (CanonicalInteriorOneRunPrefix values i blocks )) (PreH20 : (JointPairBlockPrefix values i sad two blocks )) (PreH21 : (CanonicalExamBlockCollectionCertificate values sad two blocks )) (PreH22 : (0 <= sad)) (PreH23 : (sad < n)) (PreH24 : (0 <= two)) (PreH25 : ((2 * two ) <= n)),
  (Int64Array.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "allone" ) )) # Int  |-> allone)
  **  ((( &( "ones" ) )) # Ptr  |-> ones)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "oc" ) )) # Int  |-> oc)
  **  ((( &( "sad" ) )) # Int  |-> sad)
  **  ((( &( "two" ) )) # Int  |-> two)
  **  (IntArray.seg ones 0 oc blocks )
  **  (IntArray.undef_seg ones oc n )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_79 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (blocks: (@list Z)) (allone: Z) (ones: Z) (i: Z) (oc: Z) (sad: Z) (two: Z)  (PreH1 : ((Znth i values 0) <> 1)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH8 : (allone = 0)) (PreH9 : (AllOnePrefix values n allone )) (PreH10 : (ones <> 0)) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (0 <= oc)) (PreH14 : (oc <= i)) (PreH15 : (((@Zlength Z) (blocks)) = oc)) (PreH16 : ((Znth i values 0) <> 1)) (PreH17 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH18 : (PairSavingsPrefix values n two )) (PreH19 : (CanonicalInteriorOneRunPrefix values i blocks )) (PreH20 : (JointPairBlockPrefix values i sad two blocks )) (PreH21 : (CanonicalExamBlockCollectionCertificate values sad two blocks )) (PreH22 : (0 <= sad)) (PreH23 : (sad < n)) (PreH24 : (0 <= two)) (PreH25 : ((2 * two ) <= n)),
  (Int64Array.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "allone" ) )) # Int  |-> allone)
  **  ((( &( "ones" ) )) # Ptr  |-> ones)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "oc" ) )) # Int  |-> oc)
  **  ((( &( "sad" ) )) # Int  |-> sad)
  **  ((( &( "two" ) )) # Int  |-> two)
  **  (IntArray.seg ones 0 oc blocks )
  **  (IntArray.undef_seg ones oc n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_80 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (blocks: (@list Z)) (allone: Z) (ones: Z) (i: Z) (oc: Z) (sad: Z) (two: Z)  (PreH1 : ((Znth i values 0) <> 1)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH8 : (allone = 0)) (PreH9 : (AllOnePrefix values n allone )) (PreH10 : (ones <> 0)) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (0 <= oc)) (PreH14 : (oc <= i)) (PreH15 : (((@Zlength Z) (blocks)) = oc)) (PreH16 : (i = 0)) (PreH17 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH18 : (PairSavingsPrefix values n two )) (PreH19 : (CanonicalInteriorOneRunPrefix values i blocks )) (PreH20 : (JointPairBlockPrefix values i sad two blocks )) (PreH21 : (CanonicalExamBlockCollectionCertificate values sad two blocks )) (PreH22 : (0 <= sad)) (PreH23 : (sad < n)) (PreH24 : (0 <= two)) (PreH25 : ((2 * two ) <= n)),
  (Int64Array.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "allone" ) )) # Int  |-> allone)
  **  ((( &( "ones" ) )) # Ptr  |-> ones)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "oc" ) )) # Int  |-> oc)
  **  ((( &( "sad" ) )) # Int  |-> sad)
  **  ((( &( "two" ) )) # Int  |-> two)
  **  (IntArray.seg ones 0 oc blocks )
  **  (IntArray.undef_seg ones oc n )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_81 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (blocks: (@list Z)) (allone: Z) (ones: Z) (i: Z) (oc: Z) (sad: Z) (two: Z)  (PreH1 : ((Znth i values 0) <> 1)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH8 : (allone = 0)) (PreH9 : (AllOnePrefix values n allone )) (PreH10 : (ones <> 0)) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (0 <= oc)) (PreH14 : (oc <= i)) (PreH15 : (((@Zlength Z) (blocks)) = oc)) (PreH16 : (i = 0)) (PreH17 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH18 : (PairSavingsPrefix values n two )) (PreH19 : (CanonicalInteriorOneRunPrefix values i blocks )) (PreH20 : (JointPairBlockPrefix values i sad two blocks )) (PreH21 : (CanonicalExamBlockCollectionCertificate values sad two blocks )) (PreH22 : (0 <= sad)) (PreH23 : (sad < n)) (PreH24 : (0 <= two)) (PreH25 : ((2 * two ) <= n)),
  (Int64Array.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "allone" ) )) # Int  |-> allone)
  **  ((( &( "ones" ) )) # Ptr  |-> ones)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "oc" ) )) # Int  |-> oc)
  **  ((( &( "sad" ) )) # Int  |-> sad)
  **  ((( &( "two" ) )) # Int  |-> two)
  **  (IntArray.seg ones 0 oc blocks )
  **  (IntArray.undef_seg ones oc n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_82 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (blocks: (@list Z)) (allone: Z) (ones: Z) (l: Z) (i: Z) (oc: Z) (sad: Z) (two: Z)  (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Z) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH7 : (allone = 0)) (PreH8 : (AllOnePrefix values n allone )) (PreH9 : (ones <> 0)) (PreH10 : (0 <= l)) (PreH11 : (l <= i)) (PreH12 : (i <= n)) (PreH13 : (0 <= oc)) (PreH14 : (oc <= l)) (PreH15 : (((@Zlength Z) (blocks)) = oc)) (PreH16 : ((Znth (l - 1 ) values 0) <> 1)) (PreH17 : ((Znth l values 0) = 1)) (PreH18 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH19 : (PairSavingsPrefix values n two )) (PreH20 : (CanonicalOneRunScanState values l i blocks )) (PreH21 : (JointPairBlockPrefix values l sad two blocks )) (PreH22 : (CanonicalExamBlockCollectionCertificate values sad two blocks )) (PreH23 : (0 <= sad)) (PreH24 : (sad < n)) (PreH25 : (0 <= two)) (PreH26 : ((2 * two ) <= n)),
  (Int64Array.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "allone" ) )) # Int  |-> allone)
  **  ((( &( "ones" ) )) # Ptr  |-> ones)
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "oc" ) )) # Int  |-> oc)
  **  ((( &( "sad" ) )) # Int  |-> sad)
  **  ((( &( "two" ) )) # Int  |-> two)
  **  (IntArray.seg ones 0 oc blocks )
  **  (IntArray.undef_seg ones oc n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_83 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (blocks: (@list Z)) (allone: Z) (ones: Z) (l: Z) (i: Z) (oc: Z) (sad: Z) (two: Z)  (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Z) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH7 : (allone = 0)) (PreH8 : (AllOnePrefix values n allone )) (PreH9 : (ones <> 0)) (PreH10 : (0 <= l)) (PreH11 : (l <= i)) (PreH12 : (i <= n)) (PreH13 : (0 <= oc)) (PreH14 : (oc <= l)) (PreH15 : (((@Zlength Z) (blocks)) = oc)) (PreH16 : (l = 0)) (PreH17 : ((Znth l values 0) = 1)) (PreH18 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH19 : (PairSavingsPrefix values n two )) (PreH20 : (CanonicalOneRunScanState values l i blocks )) (PreH21 : (JointPairBlockPrefix values l sad two blocks )) (PreH22 : (CanonicalExamBlockCollectionCertificate values sad two blocks )) (PreH23 : (0 <= sad)) (PreH24 : (sad < n)) (PreH25 : (0 <= two)) (PreH26 : ((2 * two ) <= n)),
  (Int64Array.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "allone" ) )) # Int  |-> allone)
  **  ((( &( "ones" ) )) # Ptr  |-> ones)
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "oc" ) )) # Int  |-> oc)
  **  ((( &( "sad" ) )) # Int  |-> sad)
  **  ((( &( "two" ) )) # Int  |-> two)
  **  (IntArray.seg ones 0 oc blocks )
  **  (IntArray.undef_seg ones oc n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_84 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (blocks: (@list Z)) (allone: Z) (ones: Z) (l: Z) (i: Z) (oc: Z) (sad: Z) (two: Z)  (PreH1 : ((Znth i values 0) = 1)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH8 : (allone = 0)) (PreH9 : (AllOnePrefix values n allone )) (PreH10 : (ones <> 0)) (PreH11 : (0 <= l)) (PreH12 : (l <= i)) (PreH13 : (i <= n)) (PreH14 : (0 <= oc)) (PreH15 : (oc <= l)) (PreH16 : (((@Zlength Z) (blocks)) = oc)) (PreH17 : (l = 0)) (PreH18 : ((Znth l values 0) = 1)) (PreH19 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH20 : (PairSavingsPrefix values n two )) (PreH21 : (CanonicalOneRunScanState values l i blocks )) (PreH22 : (JointPairBlockPrefix values l sad two blocks )) (PreH23 : (CanonicalExamBlockCollectionCertificate values sad two blocks )) (PreH24 : (0 <= sad)) (PreH25 : (sad < n)) (PreH26 : (0 <= two)) (PreH27 : ((2 * two ) <= n)),
  (Int64Array.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "allone" ) )) # Int  |-> allone)
  **  ((( &( "ones" ) )) # Ptr  |-> ones)
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "oc" ) )) # Int  |-> oc)
  **  ((( &( "sad" ) )) # Int  |-> sad)
  **  ((( &( "two" ) )) # Int  |-> two)
  **  (IntArray.seg ones 0 oc blocks )
  **  (IntArray.undef_seg ones oc n )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_85 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (blocks: (@list Z)) (allone: Z) (ones: Z) (l: Z) (i: Z) (oc: Z) (sad: Z) (two: Z)  (PreH1 : ((Znth i values 0) = 1)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH8 : (allone = 0)) (PreH9 : (AllOnePrefix values n allone )) (PreH10 : (ones <> 0)) (PreH11 : (0 <= l)) (PreH12 : (l <= i)) (PreH13 : (i <= n)) (PreH14 : (0 <= oc)) (PreH15 : (oc <= l)) (PreH16 : (((@Zlength Z) (blocks)) = oc)) (PreH17 : (l = 0)) (PreH18 : ((Znth l values 0) = 1)) (PreH19 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH20 : (PairSavingsPrefix values n two )) (PreH21 : (CanonicalOneRunScanState values l i blocks )) (PreH22 : (JointPairBlockPrefix values l sad two blocks )) (PreH23 : (CanonicalExamBlockCollectionCertificate values sad two blocks )) (PreH24 : (0 <= sad)) (PreH25 : (sad < n)) (PreH26 : (0 <= two)) (PreH27 : ((2 * two ) <= n)),
  (Int64Array.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "allone" ) )) # Int  |-> allone)
  **  ((( &( "ones" ) )) # Ptr  |-> ones)
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "oc" ) )) # Int  |-> oc)
  **  ((( &( "sad" ) )) # Int  |-> sad)
  **  ((( &( "two" ) )) # Int  |-> two)
  **  (IntArray.seg ones 0 oc blocks )
  **  (IntArray.undef_seg ones oc n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_86 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (blocks: (@list Z)) (allone: Z) (ones: Z) (l: Z) (i: Z) (oc: Z) (sad: Z) (two: Z)  (PreH1 : ((Znth i values 0) = 1)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH8 : (allone = 0)) (PreH9 : (AllOnePrefix values n allone )) (PreH10 : (ones <> 0)) (PreH11 : (0 <= l)) (PreH12 : (l <= i)) (PreH13 : (i <= n)) (PreH14 : (0 <= oc)) (PreH15 : (oc <= l)) (PreH16 : (((@Zlength Z) (blocks)) = oc)) (PreH17 : ((Znth (l - 1 ) values 0) <> 1)) (PreH18 : ((Znth l values 0) = 1)) (PreH19 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH20 : (PairSavingsPrefix values n two )) (PreH21 : (CanonicalOneRunScanState values l i blocks )) (PreH22 : (JointPairBlockPrefix values l sad two blocks )) (PreH23 : (CanonicalExamBlockCollectionCertificate values sad two blocks )) (PreH24 : (0 <= sad)) (PreH25 : (sad < n)) (PreH26 : (0 <= two)) (PreH27 : ((2 * two ) <= n)),
  (Int64Array.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "allone" ) )) # Int  |-> allone)
  **  ((( &( "ones" ) )) # Ptr  |-> ones)
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "oc" ) )) # Int  |-> oc)
  **  ((( &( "sad" ) )) # Int  |-> sad)
  **  ((( &( "two" ) )) # Int  |-> two)
  **  (IntArray.seg ones 0 oc blocks )
  **  (IntArray.undef_seg ones oc n )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_87 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (blocks: (@list Z)) (allone: Z) (ones: Z) (l: Z) (i: Z) (oc: Z) (sad: Z) (two: Z)  (PreH1 : ((Znth i values 0) = 1)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH8 : (allone = 0)) (PreH9 : (AllOnePrefix values n allone )) (PreH10 : (ones <> 0)) (PreH11 : (0 <= l)) (PreH12 : (l <= i)) (PreH13 : (i <= n)) (PreH14 : (0 <= oc)) (PreH15 : (oc <= l)) (PreH16 : (((@Zlength Z) (blocks)) = oc)) (PreH17 : ((Znth (l - 1 ) values 0) <> 1)) (PreH18 : ((Znth l values 0) = 1)) (PreH19 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH20 : (PairSavingsPrefix values n two )) (PreH21 : (CanonicalOneRunScanState values l i blocks )) (PreH22 : (JointPairBlockPrefix values l sad two blocks )) (PreH23 : (CanonicalExamBlockCollectionCertificate values sad two blocks )) (PreH24 : (0 <= sad)) (PreH25 : (sad < n)) (PreH26 : (0 <= two)) (PreH27 : ((2 * two ) <= n)),
  (Int64Array.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "allone" ) )) # Int  |-> allone)
  **  ((( &( "ones" ) )) # Ptr  |-> ones)
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "oc" ) )) # Int  |-> oc)
  **  ((( &( "sad" ) )) # Int  |-> sad)
  **  ((( &( "two" ) )) # Int  |-> two)
  **  (IntArray.seg ones 0 oc blocks )
  **  (IntArray.undef_seg ones oc n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_88 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (blocks: (@list Z)) (allone: Z) (ones: Z) (l: Z) (i: Z) (oc: Z) (sad: Z) (two: Z)  (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Z) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH7 : (allone = 0)) (PreH8 : (AllOnePrefix values n allone )) (PreH9 : (ones <> 0)) (PreH10 : (0 <= l)) (PreH11 : (l <= i)) (PreH12 : (i <= n)) (PreH13 : (0 <= oc)) (PreH14 : (oc <= l)) (PreH15 : (((@Zlength Z) (blocks)) = oc)) (PreH16 : ((Znth (l - 1 ) values 0) <> 1)) (PreH17 : ((Znth l values 0) = 1)) (PreH18 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH19 : (PairSavingsPrefix values n two )) (PreH20 : (CanonicalOneRunScanState values l i blocks )) (PreH21 : (JointPairBlockPrefix values l sad two blocks )) (PreH22 : (CanonicalExamBlockCollectionCertificate values sad two blocks )) (PreH23 : (0 <= sad)) (PreH24 : (sad < n)) (PreH25 : (0 <= two)) (PreH26 : ((2 * two ) <= n)),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "allone" ) )) # Int  |-> allone)
  **  ((( &( "ones" ) )) # Ptr  |-> ones)
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "oc" ) )) # Int  |-> oc)
  **  ((( &( "sad" ) )) # Int  |-> sad)
  **  ((( &( "two" ) )) # Int  |-> two)
  **  (Int64Array.full a n values )
  **  (IntArray.seg ones 0 oc blocks )
  **  (IntArray.undef_seg ones oc n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_89 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (blocks: (@list Z)) (allone: Z) (ones: Z) (l: Z) (i: Z) (oc: Z) (sad: Z) (two: Z)  (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Z) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH7 : (allone = 0)) (PreH8 : (AllOnePrefix values n allone )) (PreH9 : (ones <> 0)) (PreH10 : (0 <= l)) (PreH11 : (l <= i)) (PreH12 : (i <= n)) (PreH13 : (0 <= oc)) (PreH14 : (oc <= l)) (PreH15 : (((@Zlength Z) (blocks)) = oc)) (PreH16 : (l = 0)) (PreH17 : ((Znth l values 0) = 1)) (PreH18 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH19 : (PairSavingsPrefix values n two )) (PreH20 : (CanonicalOneRunScanState values l i blocks )) (PreH21 : (JointPairBlockPrefix values l sad two blocks )) (PreH22 : (CanonicalExamBlockCollectionCertificate values sad two blocks )) (PreH23 : (0 <= sad)) (PreH24 : (sad < n)) (PreH25 : (0 <= two)) (PreH26 : ((2 * two ) <= n)),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "allone" ) )) # Int  |-> allone)
  **  ((( &( "ones" ) )) # Ptr  |-> ones)
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "oc" ) )) # Int  |-> oc)
  **  ((( &( "sad" ) )) # Int  |-> sad)
  **  ((( &( "two" ) )) # Int  |-> two)
  **  (Int64Array.full a n values )
  **  (IntArray.seg ones 0 oc blocks )
  **  (IntArray.undef_seg ones oc n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_90 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (blocks: (@list Z)) (allone: Z) (ones: Z) (l: Z) (i: Z) (oc: Z) (sad: Z) (two: Z)  (PreH1 : ((Znth i values 0) <> 1)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH8 : (allone = 0)) (PreH9 : (AllOnePrefix values n allone )) (PreH10 : (ones <> 0)) (PreH11 : (0 <= l)) (PreH12 : (l <= i)) (PreH13 : (i <= n)) (PreH14 : (0 <= oc)) (PreH15 : (oc <= l)) (PreH16 : (((@Zlength Z) (blocks)) = oc)) (PreH17 : (l = 0)) (PreH18 : ((Znth l values 0) = 1)) (PreH19 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH20 : (PairSavingsPrefix values n two )) (PreH21 : (CanonicalOneRunScanState values l i blocks )) (PreH22 : (JointPairBlockPrefix values l sad two blocks )) (PreH23 : (CanonicalExamBlockCollectionCertificate values sad two blocks )) (PreH24 : (0 <= sad)) (PreH25 : (sad < n)) (PreH26 : (0 <= two)) (PreH27 : ((2 * two ) <= n)),
  (Int64Array.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "allone" ) )) # Int  |-> allone)
  **  ((( &( "ones" ) )) # Ptr  |-> ones)
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "oc" ) )) # Int  |-> oc)
  **  ((( &( "sad" ) )) # Int  |-> sad)
  **  ((( &( "two" ) )) # Int  |-> two)
  **  (IntArray.seg ones 0 oc blocks )
  **  (IntArray.undef_seg ones oc n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_91 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (blocks: (@list Z)) (allone: Z) (ones: Z) (l: Z) (i: Z) (oc: Z) (sad: Z) (two: Z)  (PreH1 : ((Znth i values 0) <> 1)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH8 : (allone = 0)) (PreH9 : (AllOnePrefix values n allone )) (PreH10 : (ones <> 0)) (PreH11 : (0 <= l)) (PreH12 : (l <= i)) (PreH13 : (i <= n)) (PreH14 : (0 <= oc)) (PreH15 : (oc <= l)) (PreH16 : (((@Zlength Z) (blocks)) = oc)) (PreH17 : ((Znth (l - 1 ) values 0) <> 1)) (PreH18 : ((Znth l values 0) = 1)) (PreH19 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH20 : (PairSavingsPrefix values n two )) (PreH21 : (CanonicalOneRunScanState values l i blocks )) (PreH22 : (JointPairBlockPrefix values l sad two blocks )) (PreH23 : (CanonicalExamBlockCollectionCertificate values sad two blocks )) (PreH24 : (0 <= sad)) (PreH25 : (sad < n)) (PreH26 : (0 <= two)) (PreH27 : ((2 * two ) <= n)),
  (Int64Array.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "allone" ) )) # Int  |-> allone)
  **  ((( &( "ones" ) )) # Ptr  |-> ones)
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "oc" ) )) # Int  |-> oc)
  **  ((( &( "sad" ) )) # Int  |-> sad)
  **  ((( &( "two" ) )) # Int  |-> two)
  **  (IntArray.seg ones 0 oc blocks )
  **  (IntArray.undef_seg ones oc n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_92 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (blocks: (@list Z)) (allone: Z) (ones: Z) (l: Z) (i: Z) (oc: Z) (sad: Z) (two: Z)  (PreH1 : (l > 0)) (PreH2 : (i >= n)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH8 : (allone = 0)) (PreH9 : (AllOnePrefix values n allone )) (PreH10 : (ones <> 0)) (PreH11 : (0 <= l)) (PreH12 : (l <= i)) (PreH13 : (i <= n)) (PreH14 : (0 <= oc)) (PreH15 : (oc <= l)) (PreH16 : (((@Zlength Z) (blocks)) = oc)) (PreH17 : (l = 0)) (PreH18 : ((Znth l values 0) = 1)) (PreH19 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH20 : (PairSavingsPrefix values n two )) (PreH21 : (CanonicalOneRunScanState values l i blocks )) (PreH22 : (JointPairBlockPrefix values l sad two blocks )) (PreH23 : (CanonicalExamBlockCollectionCertificate values sad two blocks )) (PreH24 : (0 <= sad)) (PreH25 : (sad < n)) (PreH26 : (0 <= two)) (PreH27 : ((2 * two ) <= n)),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "allone" ) )) # Int  |-> allone)
  **  ((( &( "ones" ) )) # Ptr  |-> ones)
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "oc" ) )) # Int  |-> oc)
  **  ((( &( "sad" ) )) # Int  |-> sad)
  **  ((( &( "two" ) )) # Int  |-> two)
  **  (Int64Array.full a n values )
  **  (IntArray.seg ones 0 oc blocks )
  **  (IntArray.undef_seg ones oc n )
|--
  “ False ”
.

Definition solver_safety_wit_93 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (blocks: (@list Z)) (allone: Z) (ones: Z) (l: Z) (i: Z) (oc: Z) (sad: Z) (two: Z)  (PreH1 : (l > 0)) (PreH2 : ((Znth i values 0) <> 1)) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : (1 <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 100000)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH9 : (allone = 0)) (PreH10 : (AllOnePrefix values n allone )) (PreH11 : (ones <> 0)) (PreH12 : (0 <= l)) (PreH13 : (l <= i)) (PreH14 : (i <= n)) (PreH15 : (0 <= oc)) (PreH16 : (oc <= l)) (PreH17 : (((@Zlength Z) (blocks)) = oc)) (PreH18 : (l = 0)) (PreH19 : ((Znth l values 0) = 1)) (PreH20 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH21 : (PairSavingsPrefix values n two )) (PreH22 : (CanonicalOneRunScanState values l i blocks )) (PreH23 : (JointPairBlockPrefix values l sad two blocks )) (PreH24 : (CanonicalExamBlockCollectionCertificate values sad two blocks )) (PreH25 : (0 <= sad)) (PreH26 : (sad < n)) (PreH27 : (0 <= two)) (PreH28 : ((2 * two ) <= n)),
  (Int64Array.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "allone" ) )) # Int  |-> allone)
  **  ((( &( "ones" ) )) # Ptr  |-> ones)
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "oc" ) )) # Int  |-> oc)
  **  ((( &( "sad" ) )) # Int  |-> sad)
  **  ((( &( "two" ) )) # Int  |-> two)
  **  (IntArray.seg ones 0 oc blocks )
  **  (IntArray.undef_seg ones oc n )
|--
  “ False ”
.

Definition solver_safety_wit_94 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (blocks: (@list Z)) (allone: Z) (ones: Z) (l: Z) (i: Z) (oc: Z) (sad: Z) (two: Z)  (PreH1 : (i >= n)) (PreH2 : (l > 0)) (PreH3 : ((Znth i values 0) <> 1)) (PreH4 : (i < n)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 100000)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH10 : (allone = 0)) (PreH11 : (AllOnePrefix values n allone )) (PreH12 : (ones <> 0)) (PreH13 : (0 <= l)) (PreH14 : (l <= i)) (PreH15 : (i <= n)) (PreH16 : (0 <= oc)) (PreH17 : (oc <= l)) (PreH18 : (((@Zlength Z) (blocks)) = oc)) (PreH19 : ((Znth (l - 1 ) values 0) <> 1)) (PreH20 : ((Znth l values 0) = 1)) (PreH21 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH22 : (PairSavingsPrefix values n two )) (PreH23 : (CanonicalOneRunScanState values l i blocks )) (PreH24 : (JointPairBlockPrefix values l sad two blocks )) (PreH25 : (CanonicalExamBlockCollectionCertificate values sad two blocks )) (PreH26 : (0 <= sad)) (PreH27 : (sad < n)) (PreH28 : (0 <= two)) (PreH29 : ((2 * two ) <= n)),
  (Int64Array.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "allone" ) )) # Int  |-> allone)
  **  ((( &( "ones" ) )) # Ptr  |-> ones)
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "oc" ) )) # Int  |-> oc)
  **  ((( &( "sad" ) )) # Int  |-> sad)
  **  ((( &( "two" ) )) # Int  |-> two)
  **  (IntArray.seg ones 0 oc blocks )
  **  (IntArray.undef_seg ones oc n )
|--
  “ False ”
.

Definition solver_safety_wit_95 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (blocks: (@list Z)) (allone: Z) (ones: Z) (l: Z) (i: Z) (oc: Z) (sad: Z) (two: Z)  (PreH1 : (i < n)) (PreH2 : (l > 0)) (PreH3 : (i >= n)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : (1 <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 100000)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH9 : (allone = 0)) (PreH10 : (AllOnePrefix values n allone )) (PreH11 : (ones <> 0)) (PreH12 : (0 <= l)) (PreH13 : (l <= i)) (PreH14 : (i <= n)) (PreH15 : (0 <= oc)) (PreH16 : (oc <= l)) (PreH17 : (((@Zlength Z) (blocks)) = oc)) (PreH18 : ((Znth (l - 1 ) values 0) <> 1)) (PreH19 : ((Znth l values 0) = 1)) (PreH20 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH21 : (PairSavingsPrefix values n two )) (PreH22 : (CanonicalOneRunScanState values l i blocks )) (PreH23 : (JointPairBlockPrefix values l sad two blocks )) (PreH24 : (CanonicalExamBlockCollectionCertificate values sad two blocks )) (PreH25 : (0 <= sad)) (PreH26 : (sad < n)) (PreH27 : (0 <= two)) (PreH28 : ((2 * two ) <= n)),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "allone" ) )) # Int  |-> allone)
  **  ((( &( "ones" ) )) # Ptr  |-> ones)
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "oc" ) )) # Int  |-> oc)
  **  ((( &( "sad" ) )) # Int  |-> sad)
  **  ((( &( "two" ) )) # Int  |-> two)
  **  (Int64Array.full a n values )
  **  (IntArray.seg ones 0 oc blocks )
  **  (IntArray.undef_seg ones oc n )
|--
  “ False ”
.

Definition solver_safety_wit_96 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (blocks: (@list Z)) (allone: Z) (ones: Z) (l: Z) (i: Z) (oc: Z) (sad: Z) (two: Z)  (PreH1 : (i < n)) (PreH2 : (l > 0)) (PreH3 : ((Znth i values 0) <> 1)) (PreH4 : (i < n)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 100000)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH10 : (allone = 0)) (PreH11 : (AllOnePrefix values n allone )) (PreH12 : (ones <> 0)) (PreH13 : (0 <= l)) (PreH14 : (l <= i)) (PreH15 : (i <= n)) (PreH16 : (0 <= oc)) (PreH17 : (oc <= l)) (PreH18 : (((@Zlength Z) (blocks)) = oc)) (PreH19 : ((Znth (l - 1 ) values 0) <> 1)) (PreH20 : ((Znth l values 0) = 1)) (PreH21 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH22 : (PairSavingsPrefix values n two )) (PreH23 : (CanonicalOneRunScanState values l i blocks )) (PreH24 : (JointPairBlockPrefix values l sad two blocks )) (PreH25 : (CanonicalExamBlockCollectionCertificate values sad two blocks )) (PreH26 : (0 <= sad)) (PreH27 : (sad < n)) (PreH28 : (0 <= two)) (PreH29 : ((2 * two ) <= n)),
  (Int64Array.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "allone" ) )) # Int  |-> allone)
  **  ((( &( "ones" ) )) # Ptr  |-> ones)
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "oc" ) )) # Int  |-> oc)
  **  ((( &( "sad" ) )) # Int  |-> sad)
  **  ((( &( "two" ) )) # Int  |-> two)
  **  (IntArray.seg ones 0 oc blocks )
  **  (IntArray.undef_seg ones oc n )
|--
  “ ((i - l ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i - l )) ”
.

Definition solver_safety_wit_97 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (blocks: (@list Z)) (allone: Z) (ones: Z) (l: Z) (i: Z) (oc: Z) (sad: Z) (two: Z)  (PreH1 : (i < n)) (PreH2 : (l > 0)) (PreH3 : ((Znth i values 0) <> 1)) (PreH4 : (i < n)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 100000)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH10 : (allone = 0)) (PreH11 : (AllOnePrefix values n allone )) (PreH12 : (ones <> 0)) (PreH13 : (0 <= l)) (PreH14 : (l <= i)) (PreH15 : (i <= n)) (PreH16 : (0 <= oc)) (PreH17 : (oc <= l)) (PreH18 : (((@Zlength Z) (blocks)) = oc)) (PreH19 : ((Znth (l - 1 ) values 0) <> 1)) (PreH20 : ((Znth l values 0) = 1)) (PreH21 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH22 : (PairSavingsPrefix values n two )) (PreH23 : (CanonicalOneRunScanState values l i blocks )) (PreH24 : (JointPairBlockPrefix values l sad two blocks )) (PreH25 : (CanonicalExamBlockCollectionCertificate values sad two blocks )) (PreH26 : (0 <= sad)) (PreH27 : (sad < n)) (PreH28 : (0 <= two)) (PreH29 : ((2 * two ) <= n)),
  (IntArray.seg ones 0 (oc + 1 ) ((@app Z) (blocks) (((@cons Z) ((i - l )) ((@nil Z))))) )
  **  (IntArray.undef_seg ones (oc + 1 ) n )
  **  (Int64Array.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "allone" ) )) # Int  |-> allone)
  **  ((( &( "ones" ) )) # Ptr  |-> ones)
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "oc" ) )) # Int  |-> oc)
  **  ((( &( "sad" ) )) # Int  |-> sad)
  **  ((( &( "two" ) )) # Int  |-> two)
|--
  “ ((oc + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (oc + 1 )) ”
.

Definition solver_safety_wit_98 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (blocks: (@list Z)) (allone: Z) (ones: Z) (l: Z) (i: Z) (oc: Z) (sad: Z) (two: Z)  (PreH1 : (i < n)) (PreH2 : (l > 0)) (PreH3 : ((Znth i values 0) <> 1)) (PreH4 : (i < n)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 100000)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH10 : (allone = 0)) (PreH11 : (AllOnePrefix values n allone )) (PreH12 : (ones <> 0)) (PreH13 : (0 <= l)) (PreH14 : (l <= i)) (PreH15 : (i <= n)) (PreH16 : (0 <= oc)) (PreH17 : (oc <= l)) (PreH18 : (((@Zlength Z) (blocks)) = oc)) (PreH19 : ((Znth (l - 1 ) values 0) <> 1)) (PreH20 : ((Znth l values 0) = 1)) (PreH21 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH22 : (PairSavingsPrefix values n two )) (PreH23 : (CanonicalOneRunScanState values l i blocks )) (PreH24 : (JointPairBlockPrefix values l sad two blocks )) (PreH25 : (CanonicalExamBlockCollectionCertificate values sad two blocks )) (PreH26 : (0 <= sad)) (PreH27 : (sad < n)) (PreH28 : (0 <= two)) (PreH29 : ((2 * two ) <= n)),
  (IntArray.seg ones 0 (oc + 1 ) ((@app Z) (blocks) (((@cons Z) ((i - l )) ((@nil Z))))) )
  **  (IntArray.undef_seg ones (oc + 1 ) n )
  **  (Int64Array.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "allone" ) )) # Int  |-> allone)
  **  ((( &( "ones" ) )) # Ptr  |-> ones)
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "oc" ) )) # Int  |-> oc)
  **  ((( &( "sad" ) )) # Int  |-> sad)
  **  ((( &( "two" ) )) # Int  |-> two)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_99 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (blocks: (@list Z)) (allone: Z) (ones: Z) (oc: Z) (sad: Z) (two: Z)  (PreH1 : (k < two)) (PreH2 : (n = ((@Zlength Z) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH7 : (allone = 0)) (PreH8 : (AllOnePrefix values n allone )) (PreH9 : (ones <> 0)) (PreH10 : (0 <= oc)) (PreH11 : (oc <= n)) (PreH12 : (((@Zlength Z) (blocks)) = oc)) (PreH13 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH14 : (PairSavingsPrefix values n two )) (PreH15 : (CanonicalInteriorOneRunPrefix values n blocks )) (PreH16 : (JointPairBlockPrefix values n sad two blocks )) (PreH17 : (CanonicalExamBlockCollectionCertificate values sad two blocks )) (PreH18 : (ExamJointOptimizationCertificate values sad two blocks )) (PreH19 : (ExamOptimizationSummary values sad two blocks )) (PreH20 : (OptimizationSafetyBounds sad two blocks )) (PreH21 : (0 <= sad)) (PreH22 : (sad < n)) (PreH23 : (0 <= two)) (PreH24 : ((2 * two ) <= n)),
  ((( &( "use" ) )) # Int  |-> k)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "allone" ) )) # Int  |-> allone)
  **  ((( &( "ones" ) )) # Ptr  |-> ones)
  **  ((( &( "oc" ) )) # Int  |-> oc)
  **  ((( &( "sad" ) )) # Int  |-> sad)
  **  ((( &( "two" ) )) # Int  |-> two)
  **  (Int64Array.full a n values )
  **  (IntArray.seg ones 0 oc blocks )
  **  (IntArray.undef_seg ones oc n )
|--
  “ ((sad - (2 * k ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (sad - (2 * k ) )) ”
.

Definition solver_safety_wit_100 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (blocks: (@list Z)) (allone: Z) (ones: Z) (oc: Z) (sad: Z) (two: Z)  (PreH1 : (k < two)) (PreH2 : (n = ((@Zlength Z) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH7 : (allone = 0)) (PreH8 : (AllOnePrefix values n allone )) (PreH9 : (ones <> 0)) (PreH10 : (0 <= oc)) (PreH11 : (oc <= n)) (PreH12 : (((@Zlength Z) (blocks)) = oc)) (PreH13 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH14 : (PairSavingsPrefix values n two )) (PreH15 : (CanonicalInteriorOneRunPrefix values n blocks )) (PreH16 : (JointPairBlockPrefix values n sad two blocks )) (PreH17 : (CanonicalExamBlockCollectionCertificate values sad two blocks )) (PreH18 : (ExamJointOptimizationCertificate values sad two blocks )) (PreH19 : (ExamOptimizationSummary values sad two blocks )) (PreH20 : (OptimizationSafetyBounds sad two blocks )) (PreH21 : (0 <= sad)) (PreH22 : (sad < n)) (PreH23 : (0 <= two)) (PreH24 : ((2 * two ) <= n)),
  ((( &( "use" ) )) # Int  |-> k)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "allone" ) )) # Int  |-> allone)
  **  ((( &( "ones" ) )) # Ptr  |-> ones)
  **  ((( &( "oc" ) )) # Int  |-> oc)
  **  ((( &( "sad" ) )) # Int  |-> sad)
  **  ((( &( "two" ) )) # Int  |-> two)
  **  (Int64Array.full a n values )
  **  (IntArray.seg ones 0 oc blocks )
  **  (IntArray.undef_seg ones oc n )
|--
  “ ((2 * k ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (2 * k )) ”
.

Definition solver_safety_wit_101 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (blocks: (@list Z)) (allone: Z) (ones: Z) (oc: Z) (sad: Z) (two: Z)  (PreH1 : (k < two)) (PreH2 : (n = ((@Zlength Z) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH7 : (allone = 0)) (PreH8 : (AllOnePrefix values n allone )) (PreH9 : (ones <> 0)) (PreH10 : (0 <= oc)) (PreH11 : (oc <= n)) (PreH12 : (((@Zlength Z) (blocks)) = oc)) (PreH13 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH14 : (PairSavingsPrefix values n two )) (PreH15 : (CanonicalInteriorOneRunPrefix values n blocks )) (PreH16 : (JointPairBlockPrefix values n sad two blocks )) (PreH17 : (CanonicalExamBlockCollectionCertificate values sad two blocks )) (PreH18 : (ExamJointOptimizationCertificate values sad two blocks )) (PreH19 : (ExamOptimizationSummary values sad two blocks )) (PreH20 : (OptimizationSafetyBounds sad two blocks )) (PreH21 : (0 <= sad)) (PreH22 : (sad < n)) (PreH23 : (0 <= two)) (PreH24 : ((2 * two ) <= n)),
  ((( &( "use" ) )) # Int  |-> k)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "allone" ) )) # Int  |-> allone)
  **  ((( &( "ones" ) )) # Ptr  |-> ones)
  **  ((( &( "oc" ) )) # Int  |-> oc)
  **  ((( &( "sad" ) )) # Int  |-> sad)
  **  ((( &( "two" ) )) # Int  |-> two)
  **  (Int64Array.full a n values )
  **  (IntArray.seg ones 0 oc blocks )
  **  (IntArray.undef_seg ones oc n )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_102 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (blocks: (@list Z)) (allone: Z) (ones: Z) (oc: Z) (sad: Z) (two: Z)  (PreH1 : (k >= two)) (PreH2 : (n = ((@Zlength Z) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH7 : (allone = 0)) (PreH8 : (AllOnePrefix values n allone )) (PreH9 : (ones <> 0)) (PreH10 : (0 <= oc)) (PreH11 : (oc <= n)) (PreH12 : (((@Zlength Z) (blocks)) = oc)) (PreH13 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH14 : (PairSavingsPrefix values n two )) (PreH15 : (CanonicalInteriorOneRunPrefix values n blocks )) (PreH16 : (JointPairBlockPrefix values n sad two blocks )) (PreH17 : (CanonicalExamBlockCollectionCertificate values sad two blocks )) (PreH18 : (ExamJointOptimizationCertificate values sad two blocks )) (PreH19 : (ExamOptimizationSummary values sad two blocks )) (PreH20 : (OptimizationSafetyBounds sad two blocks )) (PreH21 : (0 <= sad)) (PreH22 : (sad < n)) (PreH23 : (0 <= two)) (PreH24 : ((2 * two ) <= n)),
  ((( &( "use" ) )) # Int  |-> two)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "allone" ) )) # Int  |-> allone)
  **  ((( &( "ones" ) )) # Ptr  |-> ones)
  **  ((( &( "oc" ) )) # Int  |-> oc)
  **  ((( &( "sad" ) )) # Int  |-> sad)
  **  ((( &( "two" ) )) # Int  |-> two)
  **  (Int64Array.full a n values )
  **  (IntArray.seg ones 0 oc blocks )
  **  (IntArray.undef_seg ones oc n )
|--
  “ ((sad - (2 * two ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (sad - (2 * two ) )) ”
.

Definition solver_safety_wit_103 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (blocks: (@list Z)) (allone: Z) (ones: Z) (oc: Z) (sad: Z) (two: Z)  (PreH1 : (k >= two)) (PreH2 : (n = ((@Zlength Z) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH7 : (allone = 0)) (PreH8 : (AllOnePrefix values n allone )) (PreH9 : (ones <> 0)) (PreH10 : (0 <= oc)) (PreH11 : (oc <= n)) (PreH12 : (((@Zlength Z) (blocks)) = oc)) (PreH13 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH14 : (PairSavingsPrefix values n two )) (PreH15 : (CanonicalInteriorOneRunPrefix values n blocks )) (PreH16 : (JointPairBlockPrefix values n sad two blocks )) (PreH17 : (CanonicalExamBlockCollectionCertificate values sad two blocks )) (PreH18 : (ExamJointOptimizationCertificate values sad two blocks )) (PreH19 : (ExamOptimizationSummary values sad two blocks )) (PreH20 : (OptimizationSafetyBounds sad two blocks )) (PreH21 : (0 <= sad)) (PreH22 : (sad < n)) (PreH23 : (0 <= two)) (PreH24 : ((2 * two ) <= n)),
  ((( &( "use" ) )) # Int  |-> two)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "allone" ) )) # Int  |-> allone)
  **  ((( &( "ones" ) )) # Ptr  |-> ones)
  **  ((( &( "oc" ) )) # Int  |-> oc)
  **  ((( &( "sad" ) )) # Int  |-> sad)
  **  ((( &( "two" ) )) # Int  |-> two)
  **  (Int64Array.full a n values )
  **  (IntArray.seg ones 0 oc blocks )
  **  (IntArray.undef_seg ones oc n )
|--
  “ ((2 * two ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (2 * two )) ”
.

Definition solver_safety_wit_104 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (blocks: (@list Z)) (allone: Z) (ones: Z) (oc: Z) (sad: Z) (two: Z)  (PreH1 : (k >= two)) (PreH2 : (n = ((@Zlength Z) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH7 : (allone = 0)) (PreH8 : (AllOnePrefix values n allone )) (PreH9 : (ones <> 0)) (PreH10 : (0 <= oc)) (PreH11 : (oc <= n)) (PreH12 : (((@Zlength Z) (blocks)) = oc)) (PreH13 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH14 : (PairSavingsPrefix values n two )) (PreH15 : (CanonicalInteriorOneRunPrefix values n blocks )) (PreH16 : (JointPairBlockPrefix values n sad two blocks )) (PreH17 : (CanonicalExamBlockCollectionCertificate values sad two blocks )) (PreH18 : (ExamJointOptimizationCertificate values sad two blocks )) (PreH19 : (ExamOptimizationSummary values sad two blocks )) (PreH20 : (OptimizationSafetyBounds sad two blocks )) (PreH21 : (0 <= sad)) (PreH22 : (sad < n)) (PreH23 : (0 <= two)) (PreH24 : ((2 * two ) <= n)),
  ((( &( "use" ) )) # Int  |-> two)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "allone" ) )) # Int  |-> allone)
  **  ((( &( "ones" ) )) # Ptr  |-> ones)
  **  ((( &( "oc" ) )) # Int  |-> oc)
  **  ((( &( "sad" ) )) # Int  |-> sad)
  **  ((( &( "two" ) )) # Int  |-> two)
  **  (Int64Array.full a n values )
  **  (IntArray.seg ones 0 oc blocks )
  **  (IntArray.undef_seg ones oc n )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_105 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (blocks: (@list Z)) (allone: Z) (ones: Z) (oc: Z) (sad: Z) (two: Z)  (PreH1 : (k < two)) (PreH2 : (n = ((@Zlength Z) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH7 : (allone = 0)) (PreH8 : (AllOnePrefix values n allone )) (PreH9 : (ones <> 0)) (PreH10 : (0 <= oc)) (PreH11 : (oc <= n)) (PreH12 : (((@Zlength Z) (blocks)) = oc)) (PreH13 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH14 : (PairSavingsPrefix values n two )) (PreH15 : (CanonicalInteriorOneRunPrefix values n blocks )) (PreH16 : (JointPairBlockPrefix values n sad two blocks )) (PreH17 : (CanonicalExamBlockCollectionCertificate values sad two blocks )) (PreH18 : (ExamJointOptimizationCertificate values sad two blocks )) (PreH19 : (ExamOptimizationSummary values sad two blocks )) (PreH20 : (OptimizationSafetyBounds sad two blocks )) (PreH21 : (0 <= sad)) (PreH22 : (sad < n)) (PreH23 : (0 <= two)) (PreH24 : ((2 * two ) <= n)),
  ((( &( "use" ) )) # Int  |-> k)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "allone" ) )) # Int  |-> allone)
  **  ((( &( "ones" ) )) # Ptr  |-> ones)
  **  ((( &( "oc" ) )) # Int  |-> oc)
  **  ((( &( "sad" ) )) # Int  |-> (sad - (2 * k ) ))
  **  ((( &( "two" ) )) # Int  |-> two)
  **  (Int64Array.full a n values )
  **  (IntArray.seg ones 0 oc blocks )
  **  (IntArray.undef_seg ones oc n )
|--
  “ ((k - k ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k - k )) ”
.

Definition solver_safety_wit_106 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (blocks: (@list Z)) (allone: Z) (ones: Z) (oc: Z) (sad: Z) (two: Z)  (PreH1 : (k >= two)) (PreH2 : (n = ((@Zlength Z) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH7 : (allone = 0)) (PreH8 : (AllOnePrefix values n allone )) (PreH9 : (ones <> 0)) (PreH10 : (0 <= oc)) (PreH11 : (oc <= n)) (PreH12 : (((@Zlength Z) (blocks)) = oc)) (PreH13 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH14 : (PairSavingsPrefix values n two )) (PreH15 : (CanonicalInteriorOneRunPrefix values n blocks )) (PreH16 : (JointPairBlockPrefix values n sad two blocks )) (PreH17 : (CanonicalExamBlockCollectionCertificate values sad two blocks )) (PreH18 : (ExamJointOptimizationCertificate values sad two blocks )) (PreH19 : (ExamOptimizationSummary values sad two blocks )) (PreH20 : (OptimizationSafetyBounds sad two blocks )) (PreH21 : (0 <= sad)) (PreH22 : (sad < n)) (PreH23 : (0 <= two)) (PreH24 : ((2 * two ) <= n)),
  ((( &( "use" ) )) # Int  |-> two)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "allone" ) )) # Int  |-> allone)
  **  ((( &( "ones" ) )) # Ptr  |-> ones)
  **  ((( &( "oc" ) )) # Int  |-> oc)
  **  ((( &( "sad" ) )) # Int  |-> (sad - (2 * two ) ))
  **  ((( &( "two" ) )) # Int  |-> two)
  **  (Int64Array.full a n values )
  **  (IntArray.seg ones 0 oc blocks )
  **  (IntArray.undef_seg ones oc n )
|--
  “ ((k - two ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k - two )) ”
.

Definition solver_safety_wit_107 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (blocks: (@list Z)) (sorted: (@list Z)) (allone: Z) (ones: Z) (oc: Z) (two: Z) (sad: Z) (use: Z) (k_2: Z)  (PreH1 : (n = ((@Zlength Z) (values)))) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 100000)) (PreH5 : (allone = 0)) (PreH6 : (ones <> 0)) (PreH7 : (0 <= oc)) (PreH8 : (oc <= n)) (PreH9 : (((@Zlength Z) (blocks)) = oc)) (PreH10 : (((@Zlength Z) (sorted)) = oc)) (PreH11 : (Permutation blocks sorted )) (PreH12 : (increasing sorted )) (PreH13 : (ExamOptimizationSummary values (sad + (2 * use ) ) two blocks )) (PreH14 : (OptimizationSafetyBounds (sad + (2 * use ) ) two blocks )) (PreH15 : (MinValue k two use )) (PreH16 : (k_2 = (k - use ))) (PreH17 : (sad = ((sad + (2 * use ) ) - (2 * use ) ))) (PreH18 : (0 <= use)) (PreH19 : (use <= k)) (PreH20 : (0 <= k_2)) (PreH21 : (k_2 <= n)),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "allone" ) )) # Int  |-> allone)
  **  ((( &( "ones" ) )) # Ptr  |-> ones)
  **  ((( &( "oc" ) )) # Int  |-> oc)
  **  ((( &( "two" ) )) # Int  |-> two)
  **  ((( &( "sad" ) )) # Int  |-> sad)
  **  ((( &( "use" ) )) # Int  |-> use)
  **  ((( &( "k" ) )) # Int  |-> k_2)
  **  (Int64Array.full a n values )
  **  (IntArray.seg ones 0 oc sorted )
  **  (IntArray.undef_seg ones oc n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_108 :=
(
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (blocks: (@list Z)) (sorted: (@list Z)) (base_sad: Z) (allone: Z) (ones: Z) (oc: Z) (two: Z) (use: Z) (i: Z) (sad: Z) (k_2: Z)  (PreH1 : ((Znth (i - 0 ) sorted 0) <= k_2)) (PreH2 : (i < oc)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : (allone = 0)) (PreH8 : (ones <> 0)) (PreH9 : (0 <= oc)) (PreH10 : (oc <= n)) (PreH11 : (((@Zlength Z) (blocks)) = oc)) (PreH12 : (((@Zlength Z) (sorted)) = oc)) (PreH13 : (Permutation blocks sorted )) (PreH14 : (increasing sorted )) (PreH15 : (ExamOptimizationSummary values base_sad two blocks )) (PreH16 : (OptimizationSafetyBounds base_sad two blocks )) (PreH17 : (MinValue k two use )) (PreH18 : (0 <= use)) (PreH19 : (use <= k)) (PreH20 : (0 <= i)) (PreH21 : (i <= oc)) (PreH22 : (0 <= sad)) (PreH23 : (sad <= n)) (PreH24 : (0 <= k_2)) (PreH25 : (k_2 <= n)) (PreH26 : (GreedyBlockState sorted i (k - use ) (base_sad - (2 * use ) ) k_2 sad )),
  (IntArray.seg ones 0 oc sorted )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "allone" ) )) # Int  |-> allone)
  **  ((( &( "ones" ) )) # Ptr  |-> ones)
  **  ((( &( "oc" ) )) # Int  |-> oc)
  **  ((( &( "two" ) )) # Int  |-> two)
  **  ((( &( "use" ) )) # Int  |-> use)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sad" ) )) # Int  |-> sad)
  **  ((( &( "k" ) )) # Int  |-> k_2)
  **  (Int64Array.full a n values )
  **  (IntArray.undef_seg ones oc n )
|--
  “ ((k_2 - (Znth (i - 0 ) sorted 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k_2 - (Znth (i - 0 ) sorted 0) )) ”
) \/
(
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (blocks: (@list Z)) (sorted: (@list Z)) (base_sad: Z) (allone: Z) (ones: Z) (oc: Z) (two: Z) (use: Z) (i: Z) (sad: Z) (k_2: Z)  (PreH1 : ((Znth (i - 0 ) sorted 0) <= k_2)) (PreH2 : (i < oc)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : (allone = 0)) (PreH8 : (ones <> 0)) (PreH9 : (0 <= oc)) (PreH10 : (oc <= n)) (PreH11 : (((@Zlength Z) (blocks)) = oc)) (PreH12 : (((@Zlength Z) (sorted)) = oc)) (PreH13 : (Permutation blocks sorted )) (PreH14 : (increasing sorted )) (PreH15 : (ExamOptimizationSummary values base_sad two blocks )) (PreH16 : (OptimizationSafetyBounds base_sad two blocks )) (PreH17 : (MinValue k two use )) (PreH18 : (0 <= use)) (PreH19 : (use <= k)) (PreH20 : (0 <= i)) (PreH21 : (i <= oc)) (PreH22 : (0 <= sad)) (PreH23 : (sad <= n)) (PreH24 : (0 <= k_2)) (PreH25 : (k_2 <= n)) (PreH26 : (GreedyBlockState sorted i (k - use ) (base_sad - (2 * use ) ) k_2 sad )),
  (IntArray.seg ones 0 oc sorted )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "allone" ) )) # Int  |-> allone)
  **  ((( &( "ones" ) )) # Ptr  |-> ones)
  **  ((( &( "oc" ) )) # Int  |-> oc)
  **  ((( &( "two" ) )) # Int  |-> two)
  **  ((( &( "use" ) )) # Int  |-> use)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sad" ) )) # Int  |-> sad)
  **  ((( &( "k" ) )) # Int  |-> k_2)
  **  (Int64Array.full a n values )
  **  (IntArray.undef_seg ones oc n )
|--
  “ ((k_2 - (Znth (i - 0 ) sorted 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k_2 - (Znth (i - 0 ) sorted 0) )) ”
).

Definition solver_safety_wit_108_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (blocks: (@list Z)) (sorted: (@list Z)) (base_sad: Z) (allone: Z) (ones: Z) (oc: Z) (two: Z) (use: Z) (i: Z) (sad: Z) (k_2: Z)  (PreH1 : ((Znth (i - 0 ) sorted 0) <= k_2)) (PreH2 : (i < oc)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : (allone = 0)) (PreH8 : (ones <> 0)) (PreH9 : (0 <= oc)) (PreH10 : (oc <= n)) (PreH11 : (((@Zlength Z) (blocks)) = oc)) (PreH12 : (((@Zlength Z) (sorted)) = oc)) (PreH13 : (Permutation blocks sorted )) (PreH14 : (increasing sorted )) (PreH15 : (ExamOptimizationSummary values base_sad two blocks )) (PreH16 : (OptimizationSafetyBounds base_sad two blocks )) (PreH17 : (MinValue k two use )) (PreH18 : (0 <= use)) (PreH19 : (use <= k)) (PreH20 : (0 <= i)) (PreH21 : (i <= oc)) (PreH22 : (0 <= sad)) (PreH23 : (sad <= n)) (PreH24 : (0 <= k_2)) (PreH25 : (k_2 <= n)) (PreH26 : (GreedyBlockState sorted i (k - use ) (base_sad - (2 * use ) ) k_2 sad )),
  (IntArray.seg ones 0 oc sorted )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "allone" ) )) # Int  |-> allone)
  **  ((( &( "ones" ) )) # Ptr  |-> ones)
  **  ((( &( "oc" ) )) # Int  |-> oc)
  **  ((( &( "two" ) )) # Int  |-> two)
  **  ((( &( "use" ) )) # Int  |-> use)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sad" ) )) # Int  |-> sad)
  **  ((( &( "k" ) )) # Int  |-> k_2)
  **  (Int64Array.full a n values )
  **  (IntArray.undef_seg ones oc n )
|--
  “ ((k_2 - (Znth (i - 0 ) sorted 0) ) <= INT_MAX) ”
.

Definition solver_safety_wit_108_split_goal_2 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (blocks: (@list Z)) (sorted: (@list Z)) (base_sad: Z) (allone: Z) (ones: Z) (oc: Z) (two: Z) (use: Z) (i: Z) (sad: Z) (k_2: Z)  (PreH1 : ((Znth (i - 0 ) sorted 0) <= k_2)) (PreH2 : (i < oc)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : (allone = 0)) (PreH8 : (ones <> 0)) (PreH9 : (0 <= oc)) (PreH10 : (oc <= n)) (PreH11 : (((@Zlength Z) (blocks)) = oc)) (PreH12 : (((@Zlength Z) (sorted)) = oc)) (PreH13 : (Permutation blocks sorted )) (PreH14 : (increasing sorted )) (PreH15 : (ExamOptimizationSummary values base_sad two blocks )) (PreH16 : (OptimizationSafetyBounds base_sad two blocks )) (PreH17 : (MinValue k two use )) (PreH18 : (0 <= use)) (PreH19 : (use <= k)) (PreH20 : (0 <= i)) (PreH21 : (i <= oc)) (PreH22 : (0 <= sad)) (PreH23 : (sad <= n)) (PreH24 : (0 <= k_2)) (PreH25 : (k_2 <= n)) (PreH26 : (GreedyBlockState sorted i (k - use ) (base_sad - (2 * use ) ) k_2 sad )),
  (IntArray.seg ones 0 oc sorted )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "allone" ) )) # Int  |-> allone)
  **  ((( &( "ones" ) )) # Ptr  |-> ones)
  **  ((( &( "oc" ) )) # Int  |-> oc)
  **  ((( &( "two" ) )) # Int  |-> two)
  **  ((( &( "use" ) )) # Int  |-> use)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sad" ) )) # Int  |-> sad)
  **  ((( &( "k" ) )) # Int  |-> k_2)
  **  (Int64Array.full a n values )
  **  (IntArray.undef_seg ones oc n )
|--
  “ ((INT_MIN) <= (k_2 - (Znth (i - 0 ) sorted 0) )) ”
.

Definition solver_safety_wit_109 :=
(
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (blocks: (@list Z)) (sorted: (@list Z)) (base_sad: Z) (allone: Z) (ones: Z) (oc: Z) (two: Z) (use: Z) (i: Z) (sad: Z) (k_2: Z)  (PreH1 : ((Znth (i - 0 ) sorted 0) <= k_2)) (PreH2 : (i < oc)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : (allone = 0)) (PreH8 : (ones <> 0)) (PreH9 : (0 <= oc)) (PreH10 : (oc <= n)) (PreH11 : (((@Zlength Z) (blocks)) = oc)) (PreH12 : (((@Zlength Z) (sorted)) = oc)) (PreH13 : (Permutation blocks sorted )) (PreH14 : (increasing sorted )) (PreH15 : (ExamOptimizationSummary values base_sad two blocks )) (PreH16 : (OptimizationSafetyBounds base_sad two blocks )) (PreH17 : (MinValue k two use )) (PreH18 : (0 <= use)) (PreH19 : (use <= k)) (PreH20 : (0 <= i)) (PreH21 : (i <= oc)) (PreH22 : (0 <= sad)) (PreH23 : (sad <= n)) (PreH24 : (0 <= k_2)) (PreH25 : (k_2 <= n)) (PreH26 : (GreedyBlockState sorted i (k - use ) (base_sad - (2 * use ) ) k_2 sad )),
  (IntArray.seg ones 0 oc sorted )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "allone" ) )) # Int  |-> allone)
  **  ((( &( "ones" ) )) # Ptr  |-> ones)
  **  ((( &( "oc" ) )) # Int  |-> oc)
  **  ((( &( "two" ) )) # Int  |-> two)
  **  ((( &( "use" ) )) # Int  |-> use)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sad" ) )) # Int  |-> sad)
  **  ((( &( "k" ) )) # Int  |-> (k_2 - (Znth (i - 0 ) sorted 0) ))
  **  (Int64Array.full a n values )
  **  (IntArray.undef_seg ones oc n )
|--
  “ ((sad - ((Znth (i - 0 ) sorted 0) + 1 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (sad - ((Znth (i - 0 ) sorted 0) + 1 ) )) ”
) \/
(
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (blocks: (@list Z)) (sorted: (@list Z)) (base_sad: Z) (allone: Z) (ones: Z) (oc: Z) (two: Z) (use: Z) (i: Z) (sad: Z) (k_2: Z)  (PreH1 : ((Znth (i - 0 ) sorted 0) <= k_2)) (PreH2 : (i < oc)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : (allone = 0)) (PreH8 : (ones <> 0)) (PreH9 : (0 <= oc)) (PreH10 : (oc <= n)) (PreH11 : (((@Zlength Z) (blocks)) = oc)) (PreH12 : (((@Zlength Z) (sorted)) = oc)) (PreH13 : (Permutation blocks sorted )) (PreH14 : (increasing sorted )) (PreH15 : (ExamOptimizationSummary values base_sad two blocks )) (PreH16 : (OptimizationSafetyBounds base_sad two blocks )) (PreH17 : (MinValue k two use )) (PreH18 : (0 <= use)) (PreH19 : (use <= k)) (PreH20 : (0 <= i)) (PreH21 : (i <= oc)) (PreH22 : (0 <= sad)) (PreH23 : (sad <= n)) (PreH24 : (0 <= k_2)) (PreH25 : (k_2 <= n)) (PreH26 : (GreedyBlockState sorted i (k - use ) (base_sad - (2 * use ) ) k_2 sad )),
  (IntArray.seg ones 0 oc sorted )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "allone" ) )) # Int  |-> allone)
  **  ((( &( "ones" ) )) # Ptr  |-> ones)
  **  ((( &( "oc" ) )) # Int  |-> oc)
  **  ((( &( "two" ) )) # Int  |-> two)
  **  ((( &( "use" ) )) # Int  |-> use)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sad" ) )) # Int  |-> sad)
  **  ((( &( "k" ) )) # Int  |-> (k_2 - (Znth (i - 0 ) sorted 0) ))
  **  (Int64Array.full a n values )
  **  (IntArray.undef_seg ones oc n )
|--
  “ ((sad - ((Znth (i - 0 ) sorted 0) + 1 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (sad - ((Znth (i - 0 ) sorted 0) + 1 ) )) ”
).

Definition solver_safety_wit_109_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (blocks: (@list Z)) (sorted: (@list Z)) (base_sad: Z) (allone: Z) (ones: Z) (oc: Z) (two: Z) (use: Z) (i: Z) (sad: Z) (k_2: Z)  (PreH1 : ((Znth (i - 0 ) sorted 0) <= k_2)) (PreH2 : (i < oc)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : (allone = 0)) (PreH8 : (ones <> 0)) (PreH9 : (0 <= oc)) (PreH10 : (oc <= n)) (PreH11 : (((@Zlength Z) (blocks)) = oc)) (PreH12 : (((@Zlength Z) (sorted)) = oc)) (PreH13 : (Permutation blocks sorted )) (PreH14 : (increasing sorted )) (PreH15 : (ExamOptimizationSummary values base_sad two blocks )) (PreH16 : (OptimizationSafetyBounds base_sad two blocks )) (PreH17 : (MinValue k two use )) (PreH18 : (0 <= use)) (PreH19 : (use <= k)) (PreH20 : (0 <= i)) (PreH21 : (i <= oc)) (PreH22 : (0 <= sad)) (PreH23 : (sad <= n)) (PreH24 : (0 <= k_2)) (PreH25 : (k_2 <= n)) (PreH26 : (GreedyBlockState sorted i (k - use ) (base_sad - (2 * use ) ) k_2 sad )),
  (IntArray.seg ones 0 oc sorted )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "allone" ) )) # Int  |-> allone)
  **  ((( &( "ones" ) )) # Ptr  |-> ones)
  **  ((( &( "oc" ) )) # Int  |-> oc)
  **  ((( &( "two" ) )) # Int  |-> two)
  **  ((( &( "use" ) )) # Int  |-> use)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sad" ) )) # Int  |-> sad)
  **  ((( &( "k" ) )) # Int  |-> (k_2 - (Znth (i - 0 ) sorted 0) ))
  **  (Int64Array.full a n values )
  **  (IntArray.undef_seg ones oc n )
|--
  “ ((sad - ((Znth (i - 0 ) sorted 0) + 1 ) ) <= INT_MAX) ”
.

Definition solver_safety_wit_109_split_goal_2 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (blocks: (@list Z)) (sorted: (@list Z)) (base_sad: Z) (allone: Z) (ones: Z) (oc: Z) (two: Z) (use: Z) (i: Z) (sad: Z) (k_2: Z)  (PreH1 : ((Znth (i - 0 ) sorted 0) <= k_2)) (PreH2 : (i < oc)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : (allone = 0)) (PreH8 : (ones <> 0)) (PreH9 : (0 <= oc)) (PreH10 : (oc <= n)) (PreH11 : (((@Zlength Z) (blocks)) = oc)) (PreH12 : (((@Zlength Z) (sorted)) = oc)) (PreH13 : (Permutation blocks sorted )) (PreH14 : (increasing sorted )) (PreH15 : (ExamOptimizationSummary values base_sad two blocks )) (PreH16 : (OptimizationSafetyBounds base_sad two blocks )) (PreH17 : (MinValue k two use )) (PreH18 : (0 <= use)) (PreH19 : (use <= k)) (PreH20 : (0 <= i)) (PreH21 : (i <= oc)) (PreH22 : (0 <= sad)) (PreH23 : (sad <= n)) (PreH24 : (0 <= k_2)) (PreH25 : (k_2 <= n)) (PreH26 : (GreedyBlockState sorted i (k - use ) (base_sad - (2 * use ) ) k_2 sad )),
  (IntArray.seg ones 0 oc sorted )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "allone" ) )) # Int  |-> allone)
  **  ((( &( "ones" ) )) # Ptr  |-> ones)
  **  ((( &( "oc" ) )) # Int  |-> oc)
  **  ((( &( "two" ) )) # Int  |-> two)
  **  ((( &( "use" ) )) # Int  |-> use)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sad" ) )) # Int  |-> sad)
  **  ((( &( "k" ) )) # Int  |-> (k_2 - (Znth (i - 0 ) sorted 0) ))
  **  (Int64Array.full a n values )
  **  (IntArray.undef_seg ones oc n )
|--
  “ ((INT_MIN) <= (sad - ((Znth (i - 0 ) sorted 0) + 1 ) )) ”
.

Definition solver_safety_wit_110 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (blocks: (@list Z)) (sorted: (@list Z)) (base_sad: Z) (allone: Z) (ones: Z) (oc: Z) (two: Z) (use: Z) (i: Z) (sad: Z) (k_2: Z)  (PreH1 : ((Znth (i - 0 ) sorted 0) <= k_2)) (PreH2 : (i < oc)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : (allone = 0)) (PreH8 : (ones <> 0)) (PreH9 : (0 <= oc)) (PreH10 : (oc <= n)) (PreH11 : (((@Zlength Z) (blocks)) = oc)) (PreH12 : (((@Zlength Z) (sorted)) = oc)) (PreH13 : (Permutation blocks sorted )) (PreH14 : (increasing sorted )) (PreH15 : (ExamOptimizationSummary values base_sad two blocks )) (PreH16 : (OptimizationSafetyBounds base_sad two blocks )) (PreH17 : (MinValue k two use )) (PreH18 : (0 <= use)) (PreH19 : (use <= k)) (PreH20 : (0 <= i)) (PreH21 : (i <= oc)) (PreH22 : (0 <= sad)) (PreH23 : (sad <= n)) (PreH24 : (0 <= k_2)) (PreH25 : (k_2 <= n)) (PreH26 : (GreedyBlockState sorted i (k - use ) (base_sad - (2 * use ) ) k_2 sad )),
  (IntArray.seg ones 0 oc sorted )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "allone" ) )) # Int  |-> allone)
  **  ((( &( "ones" ) )) # Ptr  |-> ones)
  **  ((( &( "oc" ) )) # Int  |-> oc)
  **  ((( &( "two" ) )) # Int  |-> two)
  **  ((( &( "use" ) )) # Int  |-> use)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sad" ) )) # Int  |-> sad)
  **  ((( &( "k" ) )) # Int  |-> (k_2 - (Znth (i - 0 ) sorted 0) ))
  **  (Int64Array.full a n values )
  **  (IntArray.undef_seg ones oc n )
|--
  “ (((Znth (i - 0 ) sorted 0) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth (i - 0 ) sorted 0) + 1 )) ”
.

Definition solver_safety_wit_111 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (blocks: (@list Z)) (sorted: (@list Z)) (base_sad: Z) (allone: Z) (ones: Z) (oc: Z) (two: Z) (use: Z) (i: Z) (sad: Z) (k_2: Z)  (PreH1 : ((Znth (i - 0 ) sorted 0) <= k_2)) (PreH2 : (i < oc)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : (allone = 0)) (PreH8 : (ones <> 0)) (PreH9 : (0 <= oc)) (PreH10 : (oc <= n)) (PreH11 : (((@Zlength Z) (blocks)) = oc)) (PreH12 : (((@Zlength Z) (sorted)) = oc)) (PreH13 : (Permutation blocks sorted )) (PreH14 : (increasing sorted )) (PreH15 : (ExamOptimizationSummary values base_sad two blocks )) (PreH16 : (OptimizationSafetyBounds base_sad two blocks )) (PreH17 : (MinValue k two use )) (PreH18 : (0 <= use)) (PreH19 : (use <= k)) (PreH20 : (0 <= i)) (PreH21 : (i <= oc)) (PreH22 : (0 <= sad)) (PreH23 : (sad <= n)) (PreH24 : (0 <= k_2)) (PreH25 : (k_2 <= n)) (PreH26 : (GreedyBlockState sorted i (k - use ) (base_sad - (2 * use ) ) k_2 sad )),
  (IntArray.seg ones 0 oc sorted )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "allone" ) )) # Int  |-> allone)
  **  ((( &( "ones" ) )) # Ptr  |-> ones)
  **  ((( &( "oc" ) )) # Int  |-> oc)
  **  ((( &( "two" ) )) # Int  |-> two)
  **  ((( &( "use" ) )) # Int  |-> use)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sad" ) )) # Int  |-> sad)
  **  ((( &( "k" ) )) # Int  |-> (k_2 - (Znth (i - 0 ) sorted 0) ))
  **  (Int64Array.full a n values )
  **  (IntArray.undef_seg ones oc n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_112 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (blocks: (@list Z)) (sorted: (@list Z)) (base_sad: Z) (allone: Z) (ones: Z) (oc: Z) (two: Z) (use: Z) (i: Z) (sad: Z) (k_2: Z)  (PreH1 : ((Znth (i - 0 ) sorted 0) <= k_2)) (PreH2 : (i < oc)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : (allone = 0)) (PreH8 : (ones <> 0)) (PreH9 : (0 <= oc)) (PreH10 : (oc <= n)) (PreH11 : (((@Zlength Z) (blocks)) = oc)) (PreH12 : (((@Zlength Z) (sorted)) = oc)) (PreH13 : (Permutation blocks sorted )) (PreH14 : (increasing sorted )) (PreH15 : (ExamOptimizationSummary values base_sad two blocks )) (PreH16 : (OptimizationSafetyBounds base_sad two blocks )) (PreH17 : (MinValue k two use )) (PreH18 : (0 <= use)) (PreH19 : (use <= k)) (PreH20 : (0 <= i)) (PreH21 : (i <= oc)) (PreH22 : (0 <= sad)) (PreH23 : (sad <= n)) (PreH24 : (0 <= k_2)) (PreH25 : (k_2 <= n)) (PreH26 : (GreedyBlockState sorted i (k - use ) (base_sad - (2 * use ) ) k_2 sad )),
  (IntArray.seg ones 0 oc sorted )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "allone" ) )) # Int  |-> allone)
  **  ((( &( "ones" ) )) # Ptr  |-> ones)
  **  ((( &( "oc" ) )) # Int  |-> oc)
  **  ((( &( "two" ) )) # Int  |-> two)
  **  ((( &( "use" ) )) # Int  |-> use)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sad" ) )) # Int  |-> (sad - ((Znth (i - 0 ) sorted 0) + 1 ) ))
  **  ((( &( "k" ) )) # Int  |-> (k_2 - (Znth (i - 0 ) sorted 0) ))
  **  (Int64Array.full a n values )
  **  (IntArray.undef_seg ones oc n )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_113 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (blocks: (@list Z)) (sorted: (@list Z)) (base_sad: Z) (allone: Z) (ones: Z) (oc: Z) (two: Z) (use: Z) (i: Z) (sad: Z) (k_2: Z)  (PreH1 : ((Znth (i - 0 ) sorted 0) <= k_2)) (PreH2 : (i < oc)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : (allone = 0)) (PreH8 : (ones <> 0)) (PreH9 : (0 <= oc)) (PreH10 : (oc <= n)) (PreH11 : (((@Zlength Z) (blocks)) = oc)) (PreH12 : (((@Zlength Z) (sorted)) = oc)) (PreH13 : (Permutation blocks sorted )) (PreH14 : (increasing sorted )) (PreH15 : (ExamOptimizationSummary values base_sad two blocks )) (PreH16 : (OptimizationSafetyBounds base_sad two blocks )) (PreH17 : (MinValue k two use )) (PreH18 : (0 <= use)) (PreH19 : (use <= k)) (PreH20 : (0 <= i)) (PreH21 : (i <= oc)) (PreH22 : (0 <= sad)) (PreH23 : (sad <= n)) (PreH24 : (0 <= k_2)) (PreH25 : (k_2 <= n)) (PreH26 : (GreedyBlockState sorted i (k - use ) (base_sad - (2 * use ) ) k_2 sad )),
  (IntArray.seg ones 0 oc sorted )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "allone" ) )) # Int  |-> allone)
  **  ((( &( "ones" ) )) # Ptr  |-> ones)
  **  ((( &( "oc" ) )) # Int  |-> oc)
  **  ((( &( "two" ) )) # Int  |-> two)
  **  ((( &( "use" ) )) # Int  |-> use)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sad" ) )) # Int  |-> (sad - ((Znth (i - 0 ) sorted 0) + 1 ) ))
  **  ((( &( "k" ) )) # Int  |-> (k_2 - (Znth (i - 0 ) sorted 0) ))
  **  (Int64Array.full a n values )
  **  (IntArray.undef_seg ones oc n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_114 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (blocks: (@list Z)) (sorted: (@list Z)) (base_sad: Z) (allone: Z) (ones: Z) (oc: Z) (two: Z) (use: Z) (i: Z) (sad: Z) (k_2: Z)  (PreH1 : (k_2 > sad)) (PreH2 : (i >= oc)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : (allone = 0)) (PreH8 : (ones <> 0)) (PreH9 : (0 <= oc)) (PreH10 : (oc <= n)) (PreH11 : (((@Zlength Z) (blocks)) = oc)) (PreH12 : (((@Zlength Z) (sorted)) = oc)) (PreH13 : (Permutation blocks sorted )) (PreH14 : (increasing sorted )) (PreH15 : (ExamOptimizationSummary values base_sad two blocks )) (PreH16 : (OptimizationSafetyBounds base_sad two blocks )) (PreH17 : (MinValue k two use )) (PreH18 : (0 <= use)) (PreH19 : (use <= k)) (PreH20 : (0 <= i)) (PreH21 : (i <= oc)) (PreH22 : (0 <= sad)) (PreH23 : (sad <= n)) (PreH24 : (0 <= k_2)) (PreH25 : (k_2 <= n)) (PreH26 : (GreedyBlockState sorted i (k - use ) (base_sad - (2 * use ) ) k_2 sad )),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "allone" ) )) # Int  |-> allone)
  **  ((( &( "ones" ) )) # Ptr  |-> ones)
  **  ((( &( "oc" ) )) # Int  |-> oc)
  **  ((( &( "two" ) )) # Int  |-> two)
  **  ((( &( "use" ) )) # Int  |-> use)
  **  ((( &( "sad" ) )) # Int  |-> sad)
  **  ((( &( "k" ) )) # Int  |-> sad)
  **  (Int64Array.full a n values )
  **  (IntArray.seg ones 0 oc sorted )
  **  (IntArray.undef_seg ones oc n )
|--
  “ ((sad - sad ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (sad - sad )) ”
.

Definition solver_safety_wit_115 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (blocks: (@list Z)) (sorted: (@list Z)) (base_sad: Z) (allone: Z) (ones: Z) (oc: Z) (two: Z) (use: Z) (i: Z) (sad: Z) (k_2: Z)  (PreH1 : (k_2 > sad)) (PreH2 : ((Znth (i - 0 ) sorted 0) > k_2)) (PreH3 : (i < oc)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : (1 <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 100000)) (PreH8 : (allone = 0)) (PreH9 : (ones <> 0)) (PreH10 : (0 <= oc)) (PreH11 : (oc <= n)) (PreH12 : (((@Zlength Z) (blocks)) = oc)) (PreH13 : (((@Zlength Z) (sorted)) = oc)) (PreH14 : (Permutation blocks sorted )) (PreH15 : (increasing sorted )) (PreH16 : (ExamOptimizationSummary values base_sad two blocks )) (PreH17 : (OptimizationSafetyBounds base_sad two blocks )) (PreH18 : (MinValue k two use )) (PreH19 : (0 <= use)) (PreH20 : (use <= k)) (PreH21 : (0 <= i)) (PreH22 : (i <= oc)) (PreH23 : (0 <= sad)) (PreH24 : (sad <= n)) (PreH25 : (0 <= k_2)) (PreH26 : (k_2 <= n)) (PreH27 : (GreedyBlockState sorted i (k - use ) (base_sad - (2 * use ) ) k_2 sad )),
  (IntArray.seg ones 0 oc sorted )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "allone" ) )) # Int  |-> allone)
  **  ((( &( "ones" ) )) # Ptr  |-> ones)
  **  ((( &( "oc" ) )) # Int  |-> oc)
  **  ((( &( "two" ) )) # Int  |-> two)
  **  ((( &( "use" ) )) # Int  |-> use)
  **  ((( &( "sad" ) )) # Int  |-> sad)
  **  ((( &( "k" ) )) # Int  |-> sad)
  **  (Int64Array.full a n values )
  **  (IntArray.undef_seg ones oc n )
|--
  “ ((sad - sad ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (sad - sad )) ”
.

Definition solver_safety_wit_116 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (blocks: (@list Z)) (sorted: (@list Z)) (base_sad: Z) (allone: Z) (ones: Z) (oc: Z) (two: Z) (use: Z) (i: Z) (sad: Z) (k_2: Z)  (PreH1 : (k_2 <= sad)) (PreH2 : (i >= oc)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : (allone = 0)) (PreH8 : (ones <> 0)) (PreH9 : (0 <= oc)) (PreH10 : (oc <= n)) (PreH11 : (((@Zlength Z) (blocks)) = oc)) (PreH12 : (((@Zlength Z) (sorted)) = oc)) (PreH13 : (Permutation blocks sorted )) (PreH14 : (increasing sorted )) (PreH15 : (ExamOptimizationSummary values base_sad two blocks )) (PreH16 : (OptimizationSafetyBounds base_sad two blocks )) (PreH17 : (MinValue k two use )) (PreH18 : (0 <= use)) (PreH19 : (use <= k)) (PreH20 : (0 <= i)) (PreH21 : (i <= oc)) (PreH22 : (0 <= sad)) (PreH23 : (sad <= n)) (PreH24 : (0 <= k_2)) (PreH25 : (k_2 <= n)) (PreH26 : (GreedyBlockState sorted i (k - use ) (base_sad - (2 * use ) ) k_2 sad )),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "allone" ) )) # Int  |-> allone)
  **  ((( &( "ones" ) )) # Ptr  |-> ones)
  **  ((( &( "oc" ) )) # Int  |-> oc)
  **  ((( &( "two" ) )) # Int  |-> two)
  **  ((( &( "use" ) )) # Int  |-> use)
  **  ((( &( "sad" ) )) # Int  |-> sad)
  **  ((( &( "k" ) )) # Int  |-> k_2)
  **  (Int64Array.full a n values )
  **  (IntArray.seg ones 0 oc sorted )
  **  (IntArray.undef_seg ones oc n )
|--
  “ ((sad - k_2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (sad - k_2 )) ”
.

Definition solver_safety_wit_117 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (blocks: (@list Z)) (sorted: (@list Z)) (base_sad: Z) (allone: Z) (ones: Z) (oc: Z) (two: Z) (use: Z) (i: Z) (sad: Z) (k_2: Z)  (PreH1 : (k_2 <= sad)) (PreH2 : ((Znth (i - 0 ) sorted 0) > k_2)) (PreH3 : (i < oc)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : (1 <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 100000)) (PreH8 : (allone = 0)) (PreH9 : (ones <> 0)) (PreH10 : (0 <= oc)) (PreH11 : (oc <= n)) (PreH12 : (((@Zlength Z) (blocks)) = oc)) (PreH13 : (((@Zlength Z) (sorted)) = oc)) (PreH14 : (Permutation blocks sorted )) (PreH15 : (increasing sorted )) (PreH16 : (ExamOptimizationSummary values base_sad two blocks )) (PreH17 : (OptimizationSafetyBounds base_sad two blocks )) (PreH18 : (MinValue k two use )) (PreH19 : (0 <= use)) (PreH20 : (use <= k)) (PreH21 : (0 <= i)) (PreH22 : (i <= oc)) (PreH23 : (0 <= sad)) (PreH24 : (sad <= n)) (PreH25 : (0 <= k_2)) (PreH26 : (k_2 <= n)) (PreH27 : (GreedyBlockState sorted i (k - use ) (base_sad - (2 * use ) ) k_2 sad )),
  (IntArray.seg ones 0 oc sorted )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "allone" ) )) # Int  |-> allone)
  **  ((( &( "ones" ) )) # Ptr  |-> ones)
  **  ((( &( "oc" ) )) # Int  |-> oc)
  **  ((( &( "two" ) )) # Int  |-> two)
  **  ((( &( "use" ) )) # Int  |-> use)
  **  ((( &( "sad" ) )) # Int  |-> sad)
  **  ((( &( "k" ) )) # Int  |-> k_2)
  **  (Int64Array.full a n values )
  **  (IntArray.undef_seg ones oc n )
|--
  “ ((sad - k_2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (sad - k_2 )) ”
.

Definition solver_safety_wit_118 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (blocks: (@list Z)) (sorted: (@list Z)) (base_sad: Z) (allone: Z) (ones: Z) (oc: Z) (two: Z) (use: Z) (i: Z) (sad: Z) (k_2: Z)  (PreH1 : (k_2 > sad)) (PreH2 : (i >= oc)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : (allone = 0)) (PreH8 : (ones <> 0)) (PreH9 : (0 <= oc)) (PreH10 : (oc <= n)) (PreH11 : (((@Zlength Z) (blocks)) = oc)) (PreH12 : (((@Zlength Z) (sorted)) = oc)) (PreH13 : (Permutation blocks sorted )) (PreH14 : (increasing sorted )) (PreH15 : (ExamOptimizationSummary values base_sad two blocks )) (PreH16 : (OptimizationSafetyBounds base_sad two blocks )) (PreH17 : (MinValue k two use )) (PreH18 : (0 <= use)) (PreH19 : (use <= k)) (PreH20 : (0 <= i)) (PreH21 : (i <= oc)) (PreH22 : (0 <= sad)) (PreH23 : (sad <= n)) (PreH24 : (0 <= k_2)) (PreH25 : (k_2 <= n)) (PreH26 : (GreedyBlockState sorted i (k - use ) (base_sad - (2 * use ) ) k_2 sad )),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "allone" ) )) # Int  |-> allone)
  **  ((( &( "ones" ) )) # Ptr  |-> ones)
  **  ((( &( "oc" ) )) # Int  |-> oc)
  **  ((( &( "two" ) )) # Int  |-> two)
  **  ((( &( "use" ) )) # Int  |-> use)
  **  ((( &( "sad" ) )) # Int  |-> (sad - sad ))
  **  ((( &( "k" ) )) # Int  |-> sad)
  **  (Int64Array.full a n values )
  **  (IntArray.seg ones 0 oc sorted )
  **  (IntArray.undef_seg ones oc n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_119 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (blocks: (@list Z)) (sorted: (@list Z)) (base_sad: Z) (allone: Z) (ones: Z) (oc: Z) (two: Z) (use: Z) (i: Z) (sad: Z) (k_2: Z)  (PreH1 : (k_2 > sad)) (PreH2 : ((Znth (i - 0 ) sorted 0) > k_2)) (PreH3 : (i < oc)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : (1 <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 100000)) (PreH8 : (allone = 0)) (PreH9 : (ones <> 0)) (PreH10 : (0 <= oc)) (PreH11 : (oc <= n)) (PreH12 : (((@Zlength Z) (blocks)) = oc)) (PreH13 : (((@Zlength Z) (sorted)) = oc)) (PreH14 : (Permutation blocks sorted )) (PreH15 : (increasing sorted )) (PreH16 : (ExamOptimizationSummary values base_sad two blocks )) (PreH17 : (OptimizationSafetyBounds base_sad two blocks )) (PreH18 : (MinValue k two use )) (PreH19 : (0 <= use)) (PreH20 : (use <= k)) (PreH21 : (0 <= i)) (PreH22 : (i <= oc)) (PreH23 : (0 <= sad)) (PreH24 : (sad <= n)) (PreH25 : (0 <= k_2)) (PreH26 : (k_2 <= n)) (PreH27 : (GreedyBlockState sorted i (k - use ) (base_sad - (2 * use ) ) k_2 sad )),
  (IntArray.seg ones 0 oc sorted )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "allone" ) )) # Int  |-> allone)
  **  ((( &( "ones" ) )) # Ptr  |-> ones)
  **  ((( &( "oc" ) )) # Int  |-> oc)
  **  ((( &( "two" ) )) # Int  |-> two)
  **  ((( &( "use" ) )) # Int  |-> use)
  **  ((( &( "sad" ) )) # Int  |-> (sad - sad ))
  **  ((( &( "k" ) )) # Int  |-> sad)
  **  (Int64Array.full a n values )
  **  (IntArray.undef_seg ones oc n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_120 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (blocks: (@list Z)) (sorted: (@list Z)) (base_sad: Z) (allone: Z) (ones: Z) (oc: Z) (two: Z) (use: Z) (i: Z) (sad: Z) (k_2: Z)  (PreH1 : (k_2 <= sad)) (PreH2 : (i >= oc)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : (allone = 0)) (PreH8 : (ones <> 0)) (PreH9 : (0 <= oc)) (PreH10 : (oc <= n)) (PreH11 : (((@Zlength Z) (blocks)) = oc)) (PreH12 : (((@Zlength Z) (sorted)) = oc)) (PreH13 : (Permutation blocks sorted )) (PreH14 : (increasing sorted )) (PreH15 : (ExamOptimizationSummary values base_sad two blocks )) (PreH16 : (OptimizationSafetyBounds base_sad two blocks )) (PreH17 : (MinValue k two use )) (PreH18 : (0 <= use)) (PreH19 : (use <= k)) (PreH20 : (0 <= i)) (PreH21 : (i <= oc)) (PreH22 : (0 <= sad)) (PreH23 : (sad <= n)) (PreH24 : (0 <= k_2)) (PreH25 : (k_2 <= n)) (PreH26 : (GreedyBlockState sorted i (k - use ) (base_sad - (2 * use ) ) k_2 sad )),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "allone" ) )) # Int  |-> allone)
  **  ((( &( "ones" ) )) # Ptr  |-> ones)
  **  ((( &( "oc" ) )) # Int  |-> oc)
  **  ((( &( "two" ) )) # Int  |-> two)
  **  ((( &( "use" ) )) # Int  |-> use)
  **  ((( &( "sad" ) )) # Int  |-> (sad - k_2 ))
  **  ((( &( "k" ) )) # Int  |-> k_2)
  **  (Int64Array.full a n values )
  **  (IntArray.seg ones 0 oc sorted )
  **  (IntArray.undef_seg ones oc n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_121 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (blocks: (@list Z)) (sorted: (@list Z)) (base_sad: Z) (allone: Z) (ones: Z) (oc: Z) (two: Z) (use: Z) (i: Z) (sad: Z) (k_2: Z)  (PreH1 : (k_2 <= sad)) (PreH2 : ((Znth (i - 0 ) sorted 0) > k_2)) (PreH3 : (i < oc)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : (1 <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 100000)) (PreH8 : (allone = 0)) (PreH9 : (ones <> 0)) (PreH10 : (0 <= oc)) (PreH11 : (oc <= n)) (PreH12 : (((@Zlength Z) (blocks)) = oc)) (PreH13 : (((@Zlength Z) (sorted)) = oc)) (PreH14 : (Permutation blocks sorted )) (PreH15 : (increasing sorted )) (PreH16 : (ExamOptimizationSummary values base_sad two blocks )) (PreH17 : (OptimizationSafetyBounds base_sad two blocks )) (PreH18 : (MinValue k two use )) (PreH19 : (0 <= use)) (PreH20 : (use <= k)) (PreH21 : (0 <= i)) (PreH22 : (i <= oc)) (PreH23 : (0 <= sad)) (PreH24 : (sad <= n)) (PreH25 : (0 <= k_2)) (PreH26 : (k_2 <= n)) (PreH27 : (GreedyBlockState sorted i (k - use ) (base_sad - (2 * use ) ) k_2 sad )),
  (IntArray.seg ones 0 oc sorted )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "allone" ) )) # Int  |-> allone)
  **  ((( &( "ones" ) )) # Ptr  |-> ones)
  **  ((( &( "oc" ) )) # Int  |-> oc)
  **  ((( &( "two" ) )) # Int  |-> two)
  **  ((( &( "use" ) )) # Int  |-> use)
  **  ((( &( "sad" ) )) # Int  |-> (sad - k_2 ))
  **  ((( &( "k" ) )) # Int  |-> k_2)
  **  (Int64Array.full a n values )
  **  (IntArray.undef_seg ones oc n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_122 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (blocks: (@list Z)) (sorted: (@list Z)) (base_sad: Z) (allone: Z) (ones: Z) (oc: Z) (two: Z) (use: Z) (i: Z) (sad: Z) (k_2: Z)  (PreH1 : ((sad - sad ) < 0)) (PreH2 : (k_2 > sad)) (PreH3 : (i >= oc)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : (1 <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 100000)) (PreH8 : (allone = 0)) (PreH9 : (ones <> 0)) (PreH10 : (0 <= oc)) (PreH11 : (oc <= n)) (PreH12 : (((@Zlength Z) (blocks)) = oc)) (PreH13 : (((@Zlength Z) (sorted)) = oc)) (PreH14 : (Permutation blocks sorted )) (PreH15 : (increasing sorted )) (PreH16 : (ExamOptimizationSummary values base_sad two blocks )) (PreH17 : (OptimizationSafetyBounds base_sad two blocks )) (PreH18 : (MinValue k two use )) (PreH19 : (0 <= use)) (PreH20 : (use <= k)) (PreH21 : (0 <= i)) (PreH22 : (i <= oc)) (PreH23 : (0 <= sad)) (PreH24 : (sad <= n)) (PreH25 : (0 <= k_2)) (PreH26 : (k_2 <= n)) (PreH27 : (GreedyBlockState sorted i (k - use ) (base_sad - (2 * use ) ) k_2 sad )),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "allone" ) )) # Int  |-> allone)
  **  ((( &( "ones" ) )) # Ptr  |-> ones)
  **  ((( &( "oc" ) )) # Int  |-> oc)
  **  ((( &( "two" ) )) # Int  |-> two)
  **  ((( &( "use" ) )) # Int  |-> use)
  **  ((( &( "sad" ) )) # Int  |-> (sad - sad ))
  **  ((( &( "k" ) )) # Int  |-> sad)
  **  (Int64Array.full a n values )
  **  (IntArray.seg ones 0 oc sorted )
  **  (IntArray.undef_seg ones oc n )
|--
  “ False ”
.

Definition solver_safety_wit_123 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (blocks: (@list Z)) (sorted: (@list Z)) (base_sad: Z) (allone: Z) (ones: Z) (oc: Z) (two: Z) (use: Z) (i: Z) (sad: Z) (k_2: Z)  (PreH1 : ((sad - sad ) < 0)) (PreH2 : (k_2 > sad)) (PreH3 : ((Znth (i - 0 ) sorted 0) > k_2)) (PreH4 : (i < oc)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 100000)) (PreH9 : (allone = 0)) (PreH10 : (ones <> 0)) (PreH11 : (0 <= oc)) (PreH12 : (oc <= n)) (PreH13 : (((@Zlength Z) (blocks)) = oc)) (PreH14 : (((@Zlength Z) (sorted)) = oc)) (PreH15 : (Permutation blocks sorted )) (PreH16 : (increasing sorted )) (PreH17 : (ExamOptimizationSummary values base_sad two blocks )) (PreH18 : (OptimizationSafetyBounds base_sad two blocks )) (PreH19 : (MinValue k two use )) (PreH20 : (0 <= use)) (PreH21 : (use <= k)) (PreH22 : (0 <= i)) (PreH23 : (i <= oc)) (PreH24 : (0 <= sad)) (PreH25 : (sad <= n)) (PreH26 : (0 <= k_2)) (PreH27 : (k_2 <= n)) (PreH28 : (GreedyBlockState sorted i (k - use ) (base_sad - (2 * use ) ) k_2 sad )),
  (IntArray.seg ones 0 oc sorted )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "allone" ) )) # Int  |-> allone)
  **  ((( &( "ones" ) )) # Ptr  |-> ones)
  **  ((( &( "oc" ) )) # Int  |-> oc)
  **  ((( &( "two" ) )) # Int  |-> two)
  **  ((( &( "use" ) )) # Int  |-> use)
  **  ((( &( "sad" ) )) # Int  |-> (sad - sad ))
  **  ((( &( "k" ) )) # Int  |-> sad)
  **  (Int64Array.full a n values )
  **  (IntArray.undef_seg ones oc n )
|--
  “ False ”
.

Definition solver_safety_wit_124 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (blocks: (@list Z)) (sorted: (@list Z)) (base_sad: Z) (allone: Z) (ones: Z) (oc: Z) (two: Z) (use: Z) (i: Z) (sad: Z) (k_2: Z)  (PreH1 : ((sad - k_2 ) < 0)) (PreH2 : (k_2 <= sad)) (PreH3 : (i >= oc)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : (1 <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 100000)) (PreH8 : (allone = 0)) (PreH9 : (ones <> 0)) (PreH10 : (0 <= oc)) (PreH11 : (oc <= n)) (PreH12 : (((@Zlength Z) (blocks)) = oc)) (PreH13 : (((@Zlength Z) (sorted)) = oc)) (PreH14 : (Permutation blocks sorted )) (PreH15 : (increasing sorted )) (PreH16 : (ExamOptimizationSummary values base_sad two blocks )) (PreH17 : (OptimizationSafetyBounds base_sad two blocks )) (PreH18 : (MinValue k two use )) (PreH19 : (0 <= use)) (PreH20 : (use <= k)) (PreH21 : (0 <= i)) (PreH22 : (i <= oc)) (PreH23 : (0 <= sad)) (PreH24 : (sad <= n)) (PreH25 : (0 <= k_2)) (PreH26 : (k_2 <= n)) (PreH27 : (GreedyBlockState sorted i (k - use ) (base_sad - (2 * use ) ) k_2 sad )),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "allone" ) )) # Int  |-> allone)
  **  ((( &( "ones" ) )) # Ptr  |-> ones)
  **  ((( &( "oc" ) )) # Int  |-> oc)
  **  ((( &( "two" ) )) # Int  |-> two)
  **  ((( &( "use" ) )) # Int  |-> use)
  **  ((( &( "sad" ) )) # Int  |-> (sad - k_2 ))
  **  ((( &( "k" ) )) # Int  |-> k_2)
  **  (Int64Array.full a n values )
  **  (IntArray.seg ones 0 oc sorted )
  **  (IntArray.undef_seg ones oc n )
|--
  “ False ”
.

Definition solver_safety_wit_125 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (blocks: (@list Z)) (sorted: (@list Z)) (base_sad: Z) (allone: Z) (ones: Z) (oc: Z) (two: Z) (use: Z) (i: Z) (sad: Z) (k_2: Z)  (PreH1 : ((sad - k_2 ) < 0)) (PreH2 : (k_2 <= sad)) (PreH3 : ((Znth (i - 0 ) sorted 0) > k_2)) (PreH4 : (i < oc)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 100000)) (PreH9 : (allone = 0)) (PreH10 : (ones <> 0)) (PreH11 : (0 <= oc)) (PreH12 : (oc <= n)) (PreH13 : (((@Zlength Z) (blocks)) = oc)) (PreH14 : (((@Zlength Z) (sorted)) = oc)) (PreH15 : (Permutation blocks sorted )) (PreH16 : (increasing sorted )) (PreH17 : (ExamOptimizationSummary values base_sad two blocks )) (PreH18 : (OptimizationSafetyBounds base_sad two blocks )) (PreH19 : (MinValue k two use )) (PreH20 : (0 <= use)) (PreH21 : (use <= k)) (PreH22 : (0 <= i)) (PreH23 : (i <= oc)) (PreH24 : (0 <= sad)) (PreH25 : (sad <= n)) (PreH26 : (0 <= k_2)) (PreH27 : (k_2 <= n)) (PreH28 : (GreedyBlockState sorted i (k - use ) (base_sad - (2 * use ) ) k_2 sad )),
  (IntArray.seg ones 0 oc sorted )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "allone" ) )) # Int  |-> allone)
  **  ((( &( "ones" ) )) # Ptr  |-> ones)
  **  ((( &( "oc" ) )) # Int  |-> oc)
  **  ((( &( "two" ) )) # Int  |-> two)
  **  ((( &( "use" ) )) # Int  |-> use)
  **  ((( &( "sad" ) )) # Int  |-> (sad - k_2 ))
  **  ((( &( "k" ) )) # Int  |-> k_2)
  **  (Int64Array.full a n values )
  **  (IntArray.undef_seg ones oc n )
|--
  “ False ”
.

Definition solver_entail_wit_1 :=
(
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z)  (PreH1 : (1 <= k)) (PreH2 : (k <= ((@Zlength Z) (values)))) (PreH3 : (((@Zlength Z) (values)) <= 100000)) (PreH4 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (values)))) -> ((0 <= (Znth i values 0)) /\ ((Znth i values 0) <= 1000000000)))) (PreH5 : (n = ((@Zlength Z) (values)))),
  (Int64Array.full a n values )
|--
  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (0 <= 1) ”
  &&  “ (1 <= 1) ”
  &&  “ (AllOnePrefix values 0 1 ) ”
  &&  (Int64Array.full a n values )
) \/
(
forall (values: (@list Z)) (n: Z) (k: Z)  (PreH1 : (1 <= k)) (PreH2 : (k <= ((@Zlength Z) (values)))) (PreH3 : (((@Zlength Z) (values)) <= 100000)) (PreH4 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (values)))) -> ((0 <= (Znth i values 0)) /\ ((Znth i values 0) <= 1000000000)))) (PreH5 : (n = ((@Zlength Z) (values)))),
  TT && emp 
|--
  “ (AllOnePrefix values 0 1 ) ”
  &&  emp
).

Definition solver_entail_wit_1_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (k: Z)  (PreH1 : (1 <= k)) (PreH2 : (k <= ((@Zlength Z) (values)))) (PreH3 : (((@Zlength Z) (values)) <= 100000)) (PreH4 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (values)))) -> ((0 <= (Znth i values 0)) /\ ((Znth i values 0) <= 1000000000)))) (PreH5 : (n = ((@Zlength Z) (values)))),
  (AllOnePrefix values 0 1 )
.

Definition solver_entail_wit_2_1 :=
(
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (i: Z) (allone: Z)  (PreH1 : ((Znth i values 0) <> 1)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= allone)) (PreH11 : (allone <= 1)) (PreH12 : (AllOnePrefix values i allone )),
  (Int64Array.full a n values )
|--
  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 1) ”
  &&  “ (AllOnePrefix values (i + 1 ) 0 ) ”
  &&  (Int64Array.full a n values )
) \/
(
forall (values: (@list Z)) (n: Z) (k: Z) (i: Z) (allone: Z)  (PreH1 : ((Znth i values 0) <> 1)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= allone)) (PreH11 : (allone <= 1)) (PreH12 : (AllOnePrefix values i allone )),
  TT && emp 
|--
  “ (AllOnePrefix values (i + 1 ) 0 ) ”
  &&  emp
).

Definition solver_entail_wit_2_1_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (k: Z) (i: Z) (allone: Z)  (PreH1 : ((Znth i values 0) <> 1)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= allone)) (PreH11 : (allone <= 1)) (PreH12 : (AllOnePrefix values i allone )),
  (AllOnePrefix values (i + 1 ) 0 )
.

Definition solver_entail_wit_2_2 :=
(
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (i: Z) (allone: Z)  (PreH1 : ((Znth i values 0) = 1)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= allone)) (PreH11 : (allone <= 1)) (PreH12 : (AllOnePrefix values i allone )),
  (Int64Array.full a n values )
|--
  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= allone) ”
  &&  “ (allone <= 1) ”
  &&  “ (AllOnePrefix values (i + 1 ) allone ) ”
  &&  (Int64Array.full a n values )
) \/
(
forall (values: (@list Z)) (n: Z) (k: Z) (i: Z) (allone: Z)  (PreH1 : ((Znth i values 0) = 1)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= allone)) (PreH11 : (allone <= 1)) (PreH12 : (AllOnePrefix values i allone )),
  TT && emp 
|--
  “ (AllOnePrefix values (i + 1 ) allone ) ”
  &&  emp
).

Definition solver_entail_wit_2_2_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (k: Z) (i: Z) (allone: Z)  (PreH1 : ((Znth i values 0) = 1)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= allone)) (PreH11 : (allone <= 1)) (PreH12 : (AllOnePrefix values i allone )),
  (AllOnePrefix values (i + 1 ) allone )
.

Definition solver_entail_wit_3 :=
(
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (i: Z) (allone: Z)  (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Z) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= allone)) (PreH10 : (allone <= 1)) (PreH11 : (AllOnePrefix values i allone )) (PreH12 : (allone = 0)),
  (Int64Array.full a n values )
|--
  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (allone = 0) ”
  &&  “ (0 = 0) ”
  &&  “ (AllOnePrefix values n allone ) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (n - 1 )) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 0) ”
  &&  “ (CoprimeEdgePrefixCount values 0 0 ) ”
  &&  (Int64Array.full a n values )
) \/
(
forall (values: (@list Z)) (n: Z) (k: Z) (i: Z) (allone: Z)  (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Z) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= allone)) (PreH10 : (allone <= 1)) (PreH11 : (AllOnePrefix values i allone )) (PreH12 : (allone = 0)),
  TT && emp 
|--
  “ (CoprimeEdgePrefixCount values 0 0 ) ”
  &&  “ (AllOnePrefix values n 0 ) ”
  &&  emp
).

Definition solver_entail_wit_3_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (k: Z) (i: Z) (allone: Z)  (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Z) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= allone)) (PreH10 : (allone <= 1)) (PreH11 : (AllOnePrefix values i allone )) (PreH12 : (allone = 0)),
  (CoprimeEdgePrefixCount values 0 0 )
.

Definition solver_entail_wit_3_split_goal_2 :=
forall (values: (@list Z)) (n: Z) (k: Z) (i: Z) (allone: Z)  (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Z) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= allone)) (PreH10 : (allone <= 1)) (PreH11 : (AllOnePrefix values i allone )) (PreH12 : (allone = 0)),
  (AllOnePrefix values n 0 )
.

Definition solver_entail_wit_4_1 :=
(
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (allone: Z) (two: Z) (i: Z) (sad: Z) (retval: Z)  (PreH1 : (retval = 1)) (PreH2 : (GcdResult (Znth i values 0) (Znth (i + 1 ) values 0) retval )) (PreH3 : ((i + 1 ) < n)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : (1 <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 100000)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH9 : (allone = 0)) (PreH10 : (two = 0)) (PreH11 : (AllOnePrefix values n allone )) (PreH12 : (0 <= i)) (PreH13 : (i <= (n - 1 ))) (PreH14 : (0 <= sad)) (PreH15 : (sad <= i)) (PreH16 : (CoprimeEdgePrefixCount values i sad )),
  (Int64Array.full a n values )
|--
  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (allone = 0) ”
  &&  “ (two = 0) ”
  &&  “ (AllOnePrefix values n allone ) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= (n - 1 )) ”
  &&  “ (0 <= (sad + 1 )) ”
  &&  “ ((sad + 1 ) <= (i + 1 )) ”
  &&  “ (CoprimeEdgePrefixCount values (i + 1 ) (sad + 1 ) ) ”
  &&  (Int64Array.full a n values )
) \/
(
forall (values: (@list Z)) (n: Z) (k: Z) (allone: Z) (two: Z) (i: Z) (sad: Z) (retval: Z)  (PreH1 : (retval = 1)) (PreH2 : (GcdResult (Znth i values 0) (Znth (i + 1 ) values 0) retval )) (PreH3 : ((i + 1 ) < n)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : (1 <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 100000)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH9 : (allone = 0)) (PreH10 : (two = 0)) (PreH11 : (AllOnePrefix values n allone )) (PreH12 : (0 <= i)) (PreH13 : (i <= (n - 1 ))) (PreH14 : (0 <= sad)) (PreH15 : (sad <= i)) (PreH16 : (CoprimeEdgePrefixCount values i sad )),
  TT && emp 
|--
  “ (CoprimeEdgePrefixCount values (i + 1 ) (sad + 1 ) ) ”
  &&  emp
).

Definition solver_entail_wit_4_1_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (k: Z) (allone: Z) (two: Z) (i: Z) (sad: Z) (retval: Z)  (PreH1 : (retval = 1)) (PreH2 : (GcdResult (Znth i values 0) (Znth (i + 1 ) values 0) retval )) (PreH3 : ((i + 1 ) < n)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : (1 <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 100000)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH9 : (allone = 0)) (PreH10 : (two = 0)) (PreH11 : (AllOnePrefix values n allone )) (PreH12 : (0 <= i)) (PreH13 : (i <= (n - 1 ))) (PreH14 : (0 <= sad)) (PreH15 : (sad <= i)) (PreH16 : (CoprimeEdgePrefixCount values i sad )),
  (CoprimeEdgePrefixCount values (i + 1 ) (sad + 1 ) )
.

Definition solver_entail_wit_4_2 :=
(
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (allone: Z) (two: Z) (i: Z) (sad: Z) (retval: Z)  (PreH1 : (retval <> 1)) (PreH2 : (GcdResult (Znth i values 0) (Znth (i + 1 ) values 0) retval )) (PreH3 : ((i + 1 ) < n)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : (1 <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 100000)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH9 : (allone = 0)) (PreH10 : (two = 0)) (PreH11 : (AllOnePrefix values n allone )) (PreH12 : (0 <= i)) (PreH13 : (i <= (n - 1 ))) (PreH14 : (0 <= sad)) (PreH15 : (sad <= i)) (PreH16 : (CoprimeEdgePrefixCount values i sad )),
  (Int64Array.full a n values )
|--
  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (allone = 0) ”
  &&  “ (two = 0) ”
  &&  “ (AllOnePrefix values n allone ) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= (n - 1 )) ”
  &&  “ (0 <= sad) ”
  &&  “ (sad <= (i + 1 )) ”
  &&  “ (CoprimeEdgePrefixCount values (i + 1 ) sad ) ”
  &&  (Int64Array.full a n values )
) \/
(
forall (values: (@list Z)) (n: Z) (k: Z) (allone: Z) (two: Z) (i: Z) (sad: Z) (retval: Z)  (PreH1 : (retval <> 1)) (PreH2 : (GcdResult (Znth i values 0) (Znth (i + 1 ) values 0) retval )) (PreH3 : ((i + 1 ) < n)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : (1 <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 100000)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH9 : (allone = 0)) (PreH10 : (two = 0)) (PreH11 : (AllOnePrefix values n allone )) (PreH12 : (0 <= i)) (PreH13 : (i <= (n - 1 ))) (PreH14 : (0 <= sad)) (PreH15 : (sad <= i)) (PreH16 : (CoprimeEdgePrefixCount values i sad )),
  TT && emp 
|--
  “ (CoprimeEdgePrefixCount values (i + 1 ) sad ) ”
  &&  emp
).

Definition solver_entail_wit_4_2_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (k: Z) (allone: Z) (two: Z) (i: Z) (sad: Z) (retval: Z)  (PreH1 : (retval <> 1)) (PreH2 : (GcdResult (Znth i values 0) (Znth (i + 1 ) values 0) retval )) (PreH3 : ((i + 1 ) < n)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : (1 <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 100000)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH9 : (allone = 0)) (PreH10 : (two = 0)) (PreH11 : (AllOnePrefix values n allone )) (PreH12 : (0 <= i)) (PreH13 : (i <= (n - 1 ))) (PreH14 : (0 <= sad)) (PreH15 : (sad <= i)) (PreH16 : (CoprimeEdgePrefixCount values i sad )),
  (CoprimeEdgePrefixCount values (i + 1 ) sad )
.

Definition solver_entail_wit_5 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (allone: Z) (two: Z) (i: Z) (sad: Z)  (PreH1 : ((i + 1 ) >= n)) (PreH2 : (n = ((@Zlength Z) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH7 : (allone = 0)) (PreH8 : (two = 0)) (PreH9 : (AllOnePrefix values n allone )) (PreH10 : (0 <= i)) (PreH11 : (i <= (n - 1 ))) (PreH12 : (0 <= sad)) (PreH13 : (sad <= i)) (PreH14 : (CoprimeEdgePrefixCount values i sad )),
  ((( &( "i" ) )) # Int  |-> 0)
  **  (Int64Array.full a n values )
|--
  (EX (i_2: Z) ,
  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (allone = 0) ”
  &&  “ (AllOnePrefix values n allone ) ”
  &&  “ (CoprimeEdgePrefixCount values (n - 1 ) sad ) ”
  &&  “ (0 <= sad) ”
  &&  “ (sad < n) ”
  &&  “ (0 <= i_2) ”
  &&  “ (i_2 <= n) ”
  &&  “ (0 <= two) ”
  &&  “ ((2 * two ) <= i_2) ”
  &&  “ ((Znth (i_2 - 1 ) values 0) = 1) ”
  &&  “ (PairSavingsPrefix values i_2 two ) ”
  &&  ((( &( "i" ) )) # Int  |-> i_2)
  **  (Int64Array.full a n values ))
  ||
  (EX (i_3: Z) ,
  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (allone = 0) ”
  &&  “ (AllOnePrefix values n allone ) ”
  &&  “ (CoprimeEdgePrefixCount values (n - 1 ) sad ) ”
  &&  “ (0 <= sad) ”
  &&  “ (sad < n) ”
  &&  “ (0 <= i_3) ”
  &&  “ (i_3 <= n) ”
  &&  “ (0 <= two) ”
  &&  “ ((2 * two ) <= i_3) ”
  &&  “ ((Znth i_3 values 0) = 1) ”
  &&  “ (PairSavingsPrefix values i_3 two ) ”
  &&  ((( &( "i" ) )) # Int  |-> i_3)
  **  (Int64Array.full a n values ))
  ||
  (“ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (allone = 0) ”
  &&  “ (AllOnePrefix values n allone ) ”
  &&  “ (CoprimeEdgePrefixCount values (n - 1 ) sad ) ”
  &&  “ (0 <= sad) ”
  &&  “ (sad < n) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= n) ”
  &&  “ (0 <= two) ”
  &&  “ ((2 * two ) <= n) ”
  &&  “ (PairSavingsPrefix values n two ) ”
  &&  ((( &( "i" ) )) # Int  |-> n)
  **  (Int64Array.full a n values ))
  ||
  (EX (i_4: Z) ,
  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (allone = 0) ”
  &&  “ (AllOnePrefix values n allone ) ”
  &&  “ (CoprimeEdgePrefixCount values (n - 1 ) sad ) ”
  &&  “ (0 <= sad) ”
  &&  “ (sad < n) ”
  &&  “ (0 <= i_4) ”
  &&  “ (i_4 <= n) ”
  &&  “ (0 <= two) ”
  &&  “ ((2 * two ) <= i_4) ”
  &&  “ (i_4 = 0) ”
  &&  “ (PairSavingsPrefix values i_4 two ) ”
  &&  ((( &( "i" ) )) # Int  |-> i_4)
  **  (Int64Array.full a n values ))
.

Definition solver_entail_wit_6_1 :=
(
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (allone: Z) (sad: Z) (i: Z) (two: Z)  (PreH1 : ((Znth i values 0) <> 1)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH8 : (allone = 0)) (PreH9 : (AllOnePrefix values n allone )) (PreH10 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH11 : (0 <= sad)) (PreH12 : (sad < n)) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : (0 <= two)) (PreH16 : ((2 * two ) <= i)) (PreH17 : ((Znth (i - 1 ) values 0) = 1)) (PreH18 : (PairSavingsPrefix values i two )),
  (Int64Array.full a n values )
|--
  EX (scan_savings: Z) ,
  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (allone = 0) ”
  &&  “ (AllOnePrefix values n allone ) ”
  &&  “ (CoprimeEdgePrefixCount values (n - 1 ) sad ) ”
  &&  “ (0 <= sad) ”
  &&  “ (sad < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= two) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ (PairRunSuffix values (i + 1 ) 0 ) ”
  &&  “ (scan_savings = (two + (0 ÷ 2 ) )) ”
  &&  “ (PairSavingsScan values (i + 1 ) two 0 scan_savings ) ”
  &&  (Int64Array.full a n values )
) \/
(
forall (values: (@list Z)) (n: Z) (k: Z) (allone: Z) (sad: Z) (i: Z) (two: Z)  (PreH1 : ((Znth i values 0) <> 1)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH8 : (allone = 0)) (PreH9 : (AllOnePrefix values n allone )) (PreH10 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH11 : (0 <= sad)) (PreH12 : (sad < n)) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : (0 <= two)) (PreH16 : ((2 * two ) <= i)) (PreH17 : ((Znth (i - 1 ) values 0) = 1)) (PreH18 : (PairSavingsPrefix values i two )),
  TT && emp 
|--
  “ (PairSavingsScan values (i + 1 ) two 0 (two + (0 ÷ 2 ) ) ) ”
  &&  “ (PairRunSuffix values (i + 1 ) 0 ) ”
  &&  emp
).

Definition solver_entail_wit_6_1_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (k: Z) (allone: Z) (sad: Z) (i: Z) (two: Z)  (PreH1 : ((Znth i values 0) <> 1)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH8 : (allone = 0)) (PreH9 : (AllOnePrefix values n allone )) (PreH10 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH11 : (0 <= sad)) (PreH12 : (sad < n)) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : (0 <= two)) (PreH16 : ((2 * two ) <= i)) (PreH17 : ((Znth (i - 1 ) values 0) = 1)) (PreH18 : (PairSavingsPrefix values i two )),
  (PairSavingsScan values (i + 1 ) two 0 (two + (0 ÷ 2 ) ) )
.

Definition solver_entail_wit_6_1_split_goal_2 :=
forall (values: (@list Z)) (n: Z) (k: Z) (allone: Z) (sad: Z) (i: Z) (two: Z)  (PreH1 : ((Znth i values 0) <> 1)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH8 : (allone = 0)) (PreH9 : (AllOnePrefix values n allone )) (PreH10 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH11 : (0 <= sad)) (PreH12 : (sad < n)) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : (0 <= two)) (PreH16 : ((2 * two ) <= i)) (PreH17 : ((Znth (i - 1 ) values 0) = 1)) (PreH18 : (PairSavingsPrefix values i two )),
  (PairRunSuffix values (i + 1 ) 0 )
.

Definition solver_entail_wit_6_2 :=
(
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (allone: Z) (sad: Z) (i: Z) (two: Z)  (PreH1 : ((Znth i values 0) <> 1)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH8 : (allone = 0)) (PreH9 : (AllOnePrefix values n allone )) (PreH10 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH11 : (0 <= sad)) (PreH12 : (sad < n)) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : (0 <= two)) (PreH16 : ((2 * two ) <= i)) (PreH17 : (i = 0)) (PreH18 : (PairSavingsPrefix values i two )),
  (Int64Array.full a n values )
|--
  EX (scan_savings: Z) ,
  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (allone = 0) ”
  &&  “ (AllOnePrefix values n allone ) ”
  &&  “ (CoprimeEdgePrefixCount values (n - 1 ) sad ) ”
  &&  “ (0 <= sad) ”
  &&  “ (sad < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= two) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ (PairRunSuffix values (i + 1 ) 0 ) ”
  &&  “ (scan_savings = (two + (0 ÷ 2 ) )) ”
  &&  “ (PairSavingsScan values (i + 1 ) two 0 scan_savings ) ”
  &&  (Int64Array.full a n values )
) \/
(
forall (values: (@list Z)) (n: Z) (k: Z) (allone: Z) (sad: Z) (i: Z) (two: Z)  (PreH1 : ((Znth i values 0) <> 1)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH8 : (allone = 0)) (PreH9 : (AllOnePrefix values n allone )) (PreH10 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH11 : (0 <= sad)) (PreH12 : (sad < n)) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : (0 <= two)) (PreH16 : ((2 * two ) <= i)) (PreH17 : (i = 0)) (PreH18 : (PairSavingsPrefix values i two )),
  TT && emp 
|--
  “ (PairSavingsScan values (0 + 1 ) two 0 (two + (0 ÷ 2 ) ) ) ”
  &&  “ (PairRunSuffix values (0 + 1 ) 0 ) ”
  &&  emp
).

Definition solver_entail_wit_6_2_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (k: Z) (allone: Z) (sad: Z) (i: Z) (two: Z)  (PreH1 : ((Znth i values 0) <> 1)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH8 : (allone = 0)) (PreH9 : (AllOnePrefix values n allone )) (PreH10 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH11 : (0 <= sad)) (PreH12 : (sad < n)) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : (0 <= two)) (PreH16 : ((2 * two ) <= i)) (PreH17 : (i = 0)) (PreH18 : (PairSavingsPrefix values i two )),
  (PairSavingsScan values (0 + 1 ) two 0 (two + (0 ÷ 2 ) ) )
.

Definition solver_entail_wit_6_2_split_goal_2 :=
forall (values: (@list Z)) (n: Z) (k: Z) (allone: Z) (sad: Z) (i: Z) (two: Z)  (PreH1 : ((Znth i values 0) <> 1)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH8 : (allone = 0)) (PreH9 : (AllOnePrefix values n allone )) (PreH10 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH11 : (0 <= sad)) (PreH12 : (sad < n)) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : (0 <= two)) (PreH16 : ((2 * two ) <= i)) (PreH17 : (i = 0)) (PreH18 : (PairSavingsPrefix values i two )),
  (PairRunSuffix values (0 + 1 ) 0 )
.

Definition solver_entail_wit_7_1 :=
(
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (allone: Z) (sad: Z) (i: Z) (two: Z) (run: Z) (scan_savings: Z) (retval: Z)  (PreH1 : (retval = 1)) (PreH2 : (GcdResult (Znth i values 0) (Znth (i + 1 ) values 0) retval )) (PreH3 : ((Znth (i + 1 ) values 0) <> 1)) (PreH4 : ((i + 1 ) < n)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 100000)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH10 : (allone = 0)) (PreH11 : (AllOnePrefix values n allone )) (PreH12 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH13 : (0 <= sad)) (PreH14 : (sad < n)) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (0 <= two)) (PreH18 : (0 <= run)) (PreH19 : (run <= (i + 1 ))) (PreH20 : (PairRunSuffix values (i + 1 ) run )) (PreH21 : (scan_savings = (two + (run ÷ 2 ) ))) (PreH22 : (PairSavingsScan values (i + 1 ) two run scan_savings )),
  (Int64Array.full a n values )
|--
  EX (scan_savings_2: Z) ,
  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (allone = 0) ”
  &&  “ (AllOnePrefix values n allone ) ”
  &&  “ (CoprimeEdgePrefixCount values (n - 1 ) sad ) ”
  &&  “ (0 <= sad) ”
  &&  “ (sad < n) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) < n) ”
  &&  “ (0 <= two) ”
  &&  “ (0 <= (run + 1 )) ”
  &&  “ ((run + 1 ) <= ((i + 1 ) + 1 )) ”
  &&  “ (PairRunSuffix values ((i + 1 ) + 1 ) (run + 1 ) ) ”
  &&  “ (scan_savings_2 = (two + ((run + 1 ) ÷ 2 ) )) ”
  &&  “ (PairSavingsScan values ((i + 1 ) + 1 ) two (run + 1 ) scan_savings_2 ) ”
  &&  (Int64Array.full a n values )
) \/
(
forall (values: (@list Z)) (n: Z) (k: Z) (allone: Z) (sad: Z) (i: Z) (two: Z) (run: Z) (scan_savings: Z) (retval: Z)  (PreH1 : (retval = 1)) (PreH2 : (GcdResult (Znth i values 0) (Znth (i + 1 ) values 0) retval )) (PreH3 : ((Znth (i + 1 ) values 0) <> 1)) (PreH4 : ((i + 1 ) < n)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 100000)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH10 : (allone = 0)) (PreH11 : (AllOnePrefix values n allone )) (PreH12 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH13 : (0 <= sad)) (PreH14 : (sad < n)) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (0 <= two)) (PreH18 : (0 <= run)) (PreH19 : (run <= (i + 1 ))) (PreH20 : (PairRunSuffix values (i + 1 ) run )) (PreH21 : (scan_savings = (two + (run ÷ 2 ) ))) (PreH22 : (PairSavingsScan values (i + 1 ) two run scan_savings )),
  TT && emp 
|--
  “ (PairSavingsScan values ((i + 1 ) + 1 ) two (run + 1 ) (two + ((run + 1 ) ÷ 2 ) ) ) ”
  &&  “ (PairRunSuffix values ((i + 1 ) + 1 ) (run + 1 ) ) ”
  &&  emp
).

Definition solver_entail_wit_7_1_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (k: Z) (allone: Z) (sad: Z) (i: Z) (two: Z) (run: Z) (scan_savings: Z) (retval: Z)  (PreH1 : (retval = 1)) (PreH2 : (GcdResult (Znth i values 0) (Znth (i + 1 ) values 0) retval )) (PreH3 : ((Znth (i + 1 ) values 0) <> 1)) (PreH4 : ((i + 1 ) < n)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 100000)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH10 : (allone = 0)) (PreH11 : (AllOnePrefix values n allone )) (PreH12 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH13 : (0 <= sad)) (PreH14 : (sad < n)) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (0 <= two)) (PreH18 : (0 <= run)) (PreH19 : (run <= (i + 1 ))) (PreH20 : (PairRunSuffix values (i + 1 ) run )) (PreH21 : (scan_savings = (two + (run ÷ 2 ) ))) (PreH22 : (PairSavingsScan values (i + 1 ) two run scan_savings )),
  (PairSavingsScan values ((i + 1 ) + 1 ) two (run + 1 ) (two + ((run + 1 ) ÷ 2 ) ) )
.

Definition solver_entail_wit_7_1_split_goal_2 :=
forall (values: (@list Z)) (n: Z) (k: Z) (allone: Z) (sad: Z) (i: Z) (two: Z) (run: Z) (scan_savings: Z) (retval: Z)  (PreH1 : (retval = 1)) (PreH2 : (GcdResult (Znth i values 0) (Znth (i + 1 ) values 0) retval )) (PreH3 : ((Znth (i + 1 ) values 0) <> 1)) (PreH4 : ((i + 1 ) < n)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 100000)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH10 : (allone = 0)) (PreH11 : (AllOnePrefix values n allone )) (PreH12 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH13 : (0 <= sad)) (PreH14 : (sad < n)) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (0 <= two)) (PreH18 : (0 <= run)) (PreH19 : (run <= (i + 1 ))) (PreH20 : (PairRunSuffix values (i + 1 ) run )) (PreH21 : (scan_savings = (two + (run ÷ 2 ) ))) (PreH22 : (PairSavingsScan values (i + 1 ) two run scan_savings )),
  (PairRunSuffix values ((i + 1 ) + 1 ) (run + 1 ) )
.

Definition solver_entail_wit_7_2 :=
(
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (allone: Z) (sad: Z) (i: Z) (two: Z) (run: Z) (scan_savings: Z) (retval: Z)  (PreH1 : (retval <> 1)) (PreH2 : (GcdResult (Znth i values 0) (Znth (i + 1 ) values 0) retval )) (PreH3 : ((Znth (i + 1 ) values 0) <> 1)) (PreH4 : ((i + 1 ) < n)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 100000)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH10 : (allone = 0)) (PreH11 : (AllOnePrefix values n allone )) (PreH12 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH13 : (0 <= sad)) (PreH14 : (sad < n)) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (0 <= two)) (PreH18 : (0 <= run)) (PreH19 : (run <= (i + 1 ))) (PreH20 : (PairRunSuffix values (i + 1 ) run )) (PreH21 : (scan_savings = (two + (run ÷ 2 ) ))) (PreH22 : (PairSavingsScan values (i + 1 ) two run scan_savings )),
  (Int64Array.full a n values )
|--
  EX (scan_savings_2: Z) ,
  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (allone = 0) ”
  &&  “ (AllOnePrefix values n allone ) ”
  &&  “ (CoprimeEdgePrefixCount values (n - 1 ) sad ) ”
  &&  “ (0 <= sad) ”
  &&  “ (sad < n) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) < n) ”
  &&  “ (0 <= (two + (run ÷ 2 ) )) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= ((i + 1 ) + 1 )) ”
  &&  “ (PairRunSuffix values ((i + 1 ) + 1 ) 0 ) ”
  &&  “ (scan_savings_2 = ((two + (run ÷ 2 ) ) + (0 ÷ 2 ) )) ”
  &&  “ (PairSavingsScan values ((i + 1 ) + 1 ) (two + (run ÷ 2 ) ) 0 scan_savings_2 ) ”
  &&  (Int64Array.full a n values )
) \/
(
forall (values: (@list Z)) (n: Z) (k: Z) (allone: Z) (sad: Z) (i: Z) (two: Z) (run: Z) (scan_savings: Z) (retval: Z)  (PreH1 : (retval <> 1)) (PreH2 : (GcdResult (Znth i values 0) (Znth (i + 1 ) values 0) retval )) (PreH3 : ((Znth (i + 1 ) values 0) <> 1)) (PreH4 : ((i + 1 ) < n)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 100000)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH10 : (allone = 0)) (PreH11 : (AllOnePrefix values n allone )) (PreH12 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH13 : (0 <= sad)) (PreH14 : (sad < n)) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (0 <= two)) (PreH18 : (0 <= run)) (PreH19 : (run <= (i + 1 ))) (PreH20 : (PairRunSuffix values (i + 1 ) run )) (PreH21 : (scan_savings = (two + (run ÷ 2 ) ))) (PreH22 : (PairSavingsScan values (i + 1 ) two run scan_savings )),
  TT && emp 
|--
  “ (PairSavingsScan values ((i + 1 ) + 1 ) (two + (run ÷ 2 ) ) 0 ((two + (run ÷ 2 ) ) + (0 ÷ 2 ) ) ) ”
  &&  “ (PairRunSuffix values ((i + 1 ) + 1 ) 0 ) ”
  &&  “ (0 <= (two + (run ÷ 2 ) )) ”
  &&  emp
).

Definition solver_entail_wit_7_2_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (k: Z) (allone: Z) (sad: Z) (i: Z) (two: Z) (run: Z) (scan_savings: Z) (retval: Z)  (PreH1 : (retval <> 1)) (PreH2 : (GcdResult (Znth i values 0) (Znth (i + 1 ) values 0) retval )) (PreH3 : ((Znth (i + 1 ) values 0) <> 1)) (PreH4 : ((i + 1 ) < n)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 100000)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH10 : (allone = 0)) (PreH11 : (AllOnePrefix values n allone )) (PreH12 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH13 : (0 <= sad)) (PreH14 : (sad < n)) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (0 <= two)) (PreH18 : (0 <= run)) (PreH19 : (run <= (i + 1 ))) (PreH20 : (PairRunSuffix values (i + 1 ) run )) (PreH21 : (scan_savings = (two + (run ÷ 2 ) ))) (PreH22 : (PairSavingsScan values (i + 1 ) two run scan_savings )),
  (PairSavingsScan values ((i + 1 ) + 1 ) (two + (run ÷ 2 ) ) 0 ((two + (run ÷ 2 ) ) + (0 ÷ 2 ) ) )
.

Definition solver_entail_wit_7_2_split_goal_2 :=
forall (values: (@list Z)) (n: Z) (k: Z) (allone: Z) (sad: Z) (i: Z) (two: Z) (run: Z) (scan_savings: Z) (retval: Z)  (PreH1 : (retval <> 1)) (PreH2 : (GcdResult (Znth i values 0) (Znth (i + 1 ) values 0) retval )) (PreH3 : ((Znth (i + 1 ) values 0) <> 1)) (PreH4 : ((i + 1 ) < n)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 100000)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH10 : (allone = 0)) (PreH11 : (AllOnePrefix values n allone )) (PreH12 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH13 : (0 <= sad)) (PreH14 : (sad < n)) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (0 <= two)) (PreH18 : (0 <= run)) (PreH19 : (run <= (i + 1 ))) (PreH20 : (PairRunSuffix values (i + 1 ) run )) (PreH21 : (scan_savings = (two + (run ÷ 2 ) ))) (PreH22 : (PairSavingsScan values (i + 1 ) two run scan_savings )),
  (PairRunSuffix values ((i + 1 ) + 1 ) 0 )
.

Definition solver_entail_wit_7_2_split_goal_3 :=
forall (values: (@list Z)) (n: Z) (k: Z) (allone: Z) (sad: Z) (i: Z) (two: Z) (run: Z) (scan_savings: Z) (retval: Z)  (PreH1 : (retval <> 1)) (PreH2 : (GcdResult (Znth i values 0) (Znth (i + 1 ) values 0) retval )) (PreH3 : ((Znth (i + 1 ) values 0) <> 1)) (PreH4 : ((i + 1 ) < n)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 100000)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH10 : (allone = 0)) (PreH11 : (AllOnePrefix values n allone )) (PreH12 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH13 : (0 <= sad)) (PreH14 : (sad < n)) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (0 <= two)) (PreH18 : (0 <= run)) (PreH19 : (run <= (i + 1 ))) (PreH20 : (PairRunSuffix values (i + 1 ) run )) (PreH21 : (scan_savings = (two + (run ÷ 2 ) ))) (PreH22 : (PairSavingsScan values (i + 1 ) two run scan_savings )),
  (0 <= (two + (run ÷ 2 ) ))
.

Definition solver_entail_wit_8_1 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (allone: Z) (sad: Z) (i: Z) (two: Z) (run: Z) (scan_savings: Z)  (PreH1 : ((i + 1 ) >= n)) (PreH2 : (n = ((@Zlength Z) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH7 : (allone = 0)) (PreH8 : (AllOnePrefix values n allone )) (PreH9 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH10 : (0 <= sad)) (PreH11 : (sad < n)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (0 <= two)) (PreH15 : (0 <= run)) (PreH16 : (run <= (i + 1 ))) (PreH17 : (PairRunSuffix values (i + 1 ) run )) (PreH18 : (scan_savings = (two + (run ÷ 2 ) ))) (PreH19 : (PairSavingsScan values (i + 1 ) two run scan_savings )),
  ((( &( "i" ) )) # Int  |-> (i + 1 ))
  **  (Int64Array.full a n values )
|--
  (EX (i_2: Z) ,
  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (allone = 0) ”
  &&  “ (AllOnePrefix values n allone ) ”
  &&  “ (CoprimeEdgePrefixCount values (n - 1 ) sad ) ”
  &&  “ (0 <= sad) ”
  &&  “ (sad < n) ”
  &&  “ (0 <= i_2) ”
  &&  “ (i_2 <= n) ”
  &&  “ (0 <= (two + (run ÷ 2 ) )) ”
  &&  “ ((2 * (two + (run ÷ 2 ) ) ) <= i_2) ”
  &&  “ ((Znth (i_2 - 1 ) values 0) = 1) ”
  &&  “ (PairSavingsPrefix values i_2 (two + (run ÷ 2 ) ) ) ”
  &&  ((( &( "i" ) )) # Int  |-> i_2)
  **  (Int64Array.full a n values ))
  ||
  (EX (i_3: Z) ,
  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (allone = 0) ”
  &&  “ (AllOnePrefix values n allone ) ”
  &&  “ (CoprimeEdgePrefixCount values (n - 1 ) sad ) ”
  &&  “ (0 <= sad) ”
  &&  “ (sad < n) ”
  &&  “ (0 <= i_3) ”
  &&  “ (i_3 <= n) ”
  &&  “ (0 <= (two + (run ÷ 2 ) )) ”
  &&  “ ((2 * (two + (run ÷ 2 ) ) ) <= i_3) ”
  &&  “ ((Znth i_3 values 0) = 1) ”
  &&  “ (PairSavingsPrefix values i_3 (two + (run ÷ 2 ) ) ) ”
  &&  ((( &( "i" ) )) # Int  |-> i_3)
  **  (Int64Array.full a n values ))
  ||
  (“ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (allone = 0) ”
  &&  “ (AllOnePrefix values n allone ) ”
  &&  “ (CoprimeEdgePrefixCount values (n - 1 ) sad ) ”
  &&  “ (0 <= sad) ”
  &&  “ (sad < n) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= n) ”
  &&  “ (0 <= (two + (run ÷ 2 ) )) ”
  &&  “ ((2 * (two + (run ÷ 2 ) ) ) <= n) ”
  &&  “ (PairSavingsPrefix values n (two + (run ÷ 2 ) ) ) ”
  &&  ((( &( "i" ) )) # Int  |-> n)
  **  (Int64Array.full a n values ))
  ||
  (EX (i_4: Z) ,
  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (allone = 0) ”
  &&  “ (AllOnePrefix values n allone ) ”
  &&  “ (CoprimeEdgePrefixCount values (n - 1 ) sad ) ”
  &&  “ (0 <= sad) ”
  &&  “ (sad < n) ”
  &&  “ (0 <= i_4) ”
  &&  “ (i_4 <= n) ”
  &&  “ (0 <= (two + (run ÷ 2 ) )) ”
  &&  “ ((2 * (two + (run ÷ 2 ) ) ) <= i_4) ”
  &&  “ (i_4 = 0) ”
  &&  “ (PairSavingsPrefix values i_4 (two + (run ÷ 2 ) ) ) ”
  &&  ((( &( "i" ) )) # Int  |-> i_4)
  **  (Int64Array.full a n values ))
.

Definition solver_entail_wit_8_2 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (allone: Z) (sad: Z) (i: Z) (two: Z) (run: Z) (scan_savings: Z)  (PreH1 : ((Znth (i + 1 ) values 0) = 1)) (PreH2 : ((i + 1 ) < n)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH8 : (allone = 0)) (PreH9 : (AllOnePrefix values n allone )) (PreH10 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH11 : (0 <= sad)) (PreH12 : (sad < n)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (0 <= two)) (PreH16 : (0 <= run)) (PreH17 : (run <= (i + 1 ))) (PreH18 : (PairRunSuffix values (i + 1 ) run )) (PreH19 : (scan_savings = (two + (run ÷ 2 ) ))) (PreH20 : (PairSavingsScan values (i + 1 ) two run scan_savings )),
  (Int64Array.full a n values )
  **  ((( &( "i" ) )) # Int  |-> (i + 1 ))
|--
  (EX (i_2: Z) ,
  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (allone = 0) ”
  &&  “ (AllOnePrefix values n allone ) ”
  &&  “ (CoprimeEdgePrefixCount values (n - 1 ) sad ) ”
  &&  “ (0 <= sad) ”
  &&  “ (sad < n) ”
  &&  “ (0 <= i_2) ”
  &&  “ (i_2 <= n) ”
  &&  “ (0 <= (two + (run ÷ 2 ) )) ”
  &&  “ ((2 * (two + (run ÷ 2 ) ) ) <= i_2) ”
  &&  “ ((Znth (i_2 - 1 ) values 0) = 1) ”
  &&  “ (PairSavingsPrefix values i_2 (two + (run ÷ 2 ) ) ) ”
  &&  ((( &( "i" ) )) # Int  |-> i_2)
  **  (Int64Array.full a n values ))
  ||
  (EX (i_3: Z) ,
  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (allone = 0) ”
  &&  “ (AllOnePrefix values n allone ) ”
  &&  “ (CoprimeEdgePrefixCount values (n - 1 ) sad ) ”
  &&  “ (0 <= sad) ”
  &&  “ (sad < n) ”
  &&  “ (0 <= i_3) ”
  &&  “ (i_3 <= n) ”
  &&  “ (0 <= (two + (run ÷ 2 ) )) ”
  &&  “ ((2 * (two + (run ÷ 2 ) ) ) <= i_3) ”
  &&  “ ((Znth i_3 values 0) = 1) ”
  &&  “ (PairSavingsPrefix values i_3 (two + (run ÷ 2 ) ) ) ”
  &&  ((( &( "i" ) )) # Int  |-> i_3)
  **  (Int64Array.full a n values ))
  ||
  (“ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (allone = 0) ”
  &&  “ (AllOnePrefix values n allone ) ”
  &&  “ (CoprimeEdgePrefixCount values (n - 1 ) sad ) ”
  &&  “ (0 <= sad) ”
  &&  “ (sad < n) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= n) ”
  &&  “ (0 <= (two + (run ÷ 2 ) )) ”
  &&  “ ((2 * (two + (run ÷ 2 ) ) ) <= n) ”
  &&  “ (PairSavingsPrefix values n (two + (run ÷ 2 ) ) ) ”
  &&  ((( &( "i" ) )) # Int  |-> n)
  **  (Int64Array.full a n values ))
  ||
  (EX (i_4: Z) ,
  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (allone = 0) ”
  &&  “ (AllOnePrefix values n allone ) ”
  &&  “ (CoprimeEdgePrefixCount values (n - 1 ) sad ) ”
  &&  “ (0 <= sad) ”
  &&  “ (sad < n) ”
  &&  “ (0 <= i_4) ”
  &&  “ (i_4 <= n) ”
  &&  “ (0 <= (two + (run ÷ 2 ) )) ”
  &&  “ ((2 * (two + (run ÷ 2 ) ) ) <= i_4) ”
  &&  “ (i_4 = 0) ”
  &&  “ (PairSavingsPrefix values i_4 (two + (run ÷ 2 ) ) ) ”
  &&  ((( &( "i" ) )) # Int  |-> i_4)
  **  (Int64Array.full a n values ))
.

Definition solver_entail_wit_8_3 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (allone: Z) (sad: Z) (i: Z) (two: Z)  (PreH1 : ((Znth i values 0) = 1)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH8 : (allone = 0)) (PreH9 : (AllOnePrefix values n allone )) (PreH10 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH11 : (0 <= sad)) (PreH12 : (sad < n)) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : (0 <= two)) (PreH16 : ((2 * two ) <= i)) (PreH17 : ((Znth (i - 1 ) values 0) = 1)) (PreH18 : (PairSavingsPrefix values i two )),
  (Int64Array.full a n values )
  **  ((( &( "i" ) )) # Int  |-> (i + 1 ))
|--
  (EX (i_2: Z) ,
  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (allone = 0) ”
  &&  “ (AllOnePrefix values n allone ) ”
  &&  “ (CoprimeEdgePrefixCount values (n - 1 ) sad ) ”
  &&  “ (0 <= sad) ”
  &&  “ (sad < n) ”
  &&  “ (0 <= i_2) ”
  &&  “ (i_2 <= n) ”
  &&  “ (0 <= two) ”
  &&  “ ((2 * two ) <= i_2) ”
  &&  “ ((Znth (i_2 - 1 ) values 0) = 1) ”
  &&  “ (PairSavingsPrefix values i_2 two ) ”
  &&  ((( &( "i" ) )) # Int  |-> i_2)
  **  (Int64Array.full a n values ))
  ||
  (EX (i_3: Z) ,
  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (allone = 0) ”
  &&  “ (AllOnePrefix values n allone ) ”
  &&  “ (CoprimeEdgePrefixCount values (n - 1 ) sad ) ”
  &&  “ (0 <= sad) ”
  &&  “ (sad < n) ”
  &&  “ (0 <= i_3) ”
  &&  “ (i_3 <= n) ”
  &&  “ (0 <= two) ”
  &&  “ ((2 * two ) <= i_3) ”
  &&  “ ((Znth i_3 values 0) = 1) ”
  &&  “ (PairSavingsPrefix values i_3 two ) ”
  &&  ((( &( "i" ) )) # Int  |-> i_3)
  **  (Int64Array.full a n values ))
  ||
  (“ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (allone = 0) ”
  &&  “ (AllOnePrefix values n allone ) ”
  &&  “ (CoprimeEdgePrefixCount values (n - 1 ) sad ) ”
  &&  “ (0 <= sad) ”
  &&  “ (sad < n) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= n) ”
  &&  “ (0 <= two) ”
  &&  “ ((2 * two ) <= n) ”
  &&  “ (PairSavingsPrefix values n two ) ”
  &&  ((( &( "i" ) )) # Int  |-> n)
  **  (Int64Array.full a n values ))
  ||
  (EX (i_4: Z) ,
  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (allone = 0) ”
  &&  “ (AllOnePrefix values n allone ) ”
  &&  “ (CoprimeEdgePrefixCount values (n - 1 ) sad ) ”
  &&  “ (0 <= sad) ”
  &&  “ (sad < n) ”
  &&  “ (0 <= i_4) ”
  &&  “ (i_4 <= n) ”
  &&  “ (0 <= two) ”
  &&  “ ((2 * two ) <= i_4) ”
  &&  “ (i_4 = 0) ”
  &&  “ (PairSavingsPrefix values i_4 two ) ”
  &&  ((( &( "i" ) )) # Int  |-> i_4)
  **  (Int64Array.full a n values ))
.

Definition solver_entail_wit_8_4 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (allone: Z) (sad: Z) (i: Z) (two: Z)  (PreH1 : ((Znth i values 0) = 1)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH8 : (allone = 0)) (PreH9 : (AllOnePrefix values n allone )) (PreH10 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH11 : (0 <= sad)) (PreH12 : (sad < n)) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : (0 <= two)) (PreH16 : ((2 * two ) <= i)) (PreH17 : ((Znth i values 0) = 1)) (PreH18 : (PairSavingsPrefix values i two )),
  (Int64Array.full a n values )
  **  ((( &( "i" ) )) # Int  |-> (i + 1 ))
|--
  (EX (i_2: Z) ,
  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (allone = 0) ”
  &&  “ (AllOnePrefix values n allone ) ”
  &&  “ (CoprimeEdgePrefixCount values (n - 1 ) sad ) ”
  &&  “ (0 <= sad) ”
  &&  “ (sad < n) ”
  &&  “ (0 <= i_2) ”
  &&  “ (i_2 <= n) ”
  &&  “ (0 <= two) ”
  &&  “ ((2 * two ) <= i_2) ”
  &&  “ ((Znth (i_2 - 1 ) values 0) = 1) ”
  &&  “ (PairSavingsPrefix values i_2 two ) ”
  &&  ((( &( "i" ) )) # Int  |-> i_2)
  **  (Int64Array.full a n values ))
  ||
  (EX (i_3: Z) ,
  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (allone = 0) ”
  &&  “ (AllOnePrefix values n allone ) ”
  &&  “ (CoprimeEdgePrefixCount values (n - 1 ) sad ) ”
  &&  “ (0 <= sad) ”
  &&  “ (sad < n) ”
  &&  “ (0 <= i_3) ”
  &&  “ (i_3 <= n) ”
  &&  “ (0 <= two) ”
  &&  “ ((2 * two ) <= i_3) ”
  &&  “ ((Znth i_3 values 0) = 1) ”
  &&  “ (PairSavingsPrefix values i_3 two ) ”
  &&  ((( &( "i" ) )) # Int  |-> i_3)
  **  (Int64Array.full a n values ))
  ||
  (“ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (allone = 0) ”
  &&  “ (AllOnePrefix values n allone ) ”
  &&  “ (CoprimeEdgePrefixCount values (n - 1 ) sad ) ”
  &&  “ (0 <= sad) ”
  &&  “ (sad < n) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= n) ”
  &&  “ (0 <= two) ”
  &&  “ ((2 * two ) <= n) ”
  &&  “ (PairSavingsPrefix values n two ) ”
  &&  ((( &( "i" ) )) # Int  |-> n)
  **  (Int64Array.full a n values ))
  ||
  (EX (i_4: Z) ,
  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (allone = 0) ”
  &&  “ (AllOnePrefix values n allone ) ”
  &&  “ (CoprimeEdgePrefixCount values (n - 1 ) sad ) ”
  &&  “ (0 <= sad) ”
  &&  “ (sad < n) ”
  &&  “ (0 <= i_4) ”
  &&  “ (i_4 <= n) ”
  &&  “ (0 <= two) ”
  &&  “ ((2 * two ) <= i_4) ”
  &&  “ (i_4 = 0) ”
  &&  “ (PairSavingsPrefix values i_4 two ) ”
  &&  ((( &( "i" ) )) # Int  |-> i_4)
  **  (Int64Array.full a n values ))
.

Definition solver_entail_wit_8_5 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (allone: Z) (sad: Z) (i: Z) (two: Z)  (PreH1 : ((Znth i values 0) = 1)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH8 : (allone = 0)) (PreH9 : (AllOnePrefix values n allone )) (PreH10 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH11 : (0 <= sad)) (PreH12 : (sad < n)) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : (0 <= two)) (PreH16 : ((2 * two ) <= i)) (PreH17 : (i = 0)) (PreH18 : (PairSavingsPrefix values i two )),
  (Int64Array.full a n values )
  **  ((( &( "i" ) )) # Int  |-> (i + 1 ))
|--
  (EX (i_2: Z) ,
  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (allone = 0) ”
  &&  “ (AllOnePrefix values n allone ) ”
  &&  “ (CoprimeEdgePrefixCount values (n - 1 ) sad ) ”
  &&  “ (0 <= sad) ”
  &&  “ (sad < n) ”
  &&  “ (0 <= i_2) ”
  &&  “ (i_2 <= n) ”
  &&  “ (0 <= two) ”
  &&  “ ((2 * two ) <= i_2) ”
  &&  “ ((Znth (i_2 - 1 ) values 0) = 1) ”
  &&  “ (PairSavingsPrefix values i_2 two ) ”
  &&  ((( &( "i" ) )) # Int  |-> i_2)
  **  (Int64Array.full a n values ))
  ||
  (EX (i_3: Z) ,
  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (allone = 0) ”
  &&  “ (AllOnePrefix values n allone ) ”
  &&  “ (CoprimeEdgePrefixCount values (n - 1 ) sad ) ”
  &&  “ (0 <= sad) ”
  &&  “ (sad < n) ”
  &&  “ (0 <= i_3) ”
  &&  “ (i_3 <= n) ”
  &&  “ (0 <= two) ”
  &&  “ ((2 * two ) <= i_3) ”
  &&  “ ((Znth i_3 values 0) = 1) ”
  &&  “ (PairSavingsPrefix values i_3 two ) ”
  &&  ((( &( "i" ) )) # Int  |-> i_3)
  **  (Int64Array.full a n values ))
  ||
  (“ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (allone = 0) ”
  &&  “ (AllOnePrefix values n allone ) ”
  &&  “ (CoprimeEdgePrefixCount values (n - 1 ) sad ) ”
  &&  “ (0 <= sad) ”
  &&  “ (sad < n) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= n) ”
  &&  “ (0 <= two) ”
  &&  “ ((2 * two ) <= n) ”
  &&  “ (PairSavingsPrefix values n two ) ”
  &&  ((( &( "i" ) )) # Int  |-> n)
  **  (Int64Array.full a n values ))
  ||
  (EX (i_4: Z) ,
  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (allone = 0) ”
  &&  “ (AllOnePrefix values n allone ) ”
  &&  “ (CoprimeEdgePrefixCount values (n - 1 ) sad ) ”
  &&  “ (0 <= sad) ”
  &&  “ (sad < n) ”
  &&  “ (0 <= i_4) ”
  &&  “ (i_4 <= n) ”
  &&  “ (0 <= two) ”
  &&  “ ((2 * two ) <= i_4) ”
  &&  “ (i_4 = 0) ”
  &&  “ (PairSavingsPrefix values i_4 two ) ”
  &&  ((( &( "i" ) )) # Int  |-> i_4)
  **  (Int64Array.full a n values ))
.

Definition solver_entail_wit_9_1 :=
(
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (allone: Z) (sad: Z) (i: Z) (two: Z)  (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Z) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH7 : (allone = 0)) (PreH8 : (AllOnePrefix values n allone )) (PreH9 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH10 : (0 <= sad)) (PreH11 : (sad < n)) (PreH12 : (0 <= i)) (PreH13 : (i <= n)) (PreH14 : (0 <= two)) (PreH15 : ((2 * two ) <= i)) (PreH16 : ((Znth (i - 1 ) values 0) = 1)) (PreH17 : (PairSavingsPrefix values i two )),
  (Int64Array.full a n values )
|--
  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (allone = 0) ”
  &&  “ (AllOnePrefix values n allone ) ”
  &&  “ (CoprimeEdgePrefixCount values (n - 1 ) sad ) ”
  &&  “ (PairSavingsPrefix values n two ) ”
  &&  “ (CanonicalExamBlockCollectionCertificate values sad two (@nil Z) ) ”
  &&  “ (0 <= sad) ”
  &&  “ (sad < n) ”
  &&  “ (0 <= two) ”
  &&  “ ((2 * two ) <= n) ”
  &&  (Int64Array.full a n values )
) \/
(
forall (values: (@list Z)) (n: Z) (k: Z) (allone: Z) (sad: Z) (i: Z) (two: Z)  (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Z) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH7 : (allone = 0)) (PreH8 : (AllOnePrefix values n allone )) (PreH9 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH10 : (0 <= sad)) (PreH11 : (sad < n)) (PreH12 : (0 <= i)) (PreH13 : (i <= n)) (PreH14 : (0 <= two)) (PreH15 : ((2 * two ) <= i)) (PreH16 : ((Znth (i - 1 ) values 0) = 1)) (PreH17 : (PairSavingsPrefix values i two )),
  TT && emp 
|--
  “ (CanonicalExamBlockCollectionCertificate values sad two (@nil Z) ) ”
  &&  “ (PairSavingsPrefix values n two ) ”
  &&  emp
).

Definition solver_entail_wit_9_1_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (k: Z) (allone: Z) (sad: Z) (i: Z) (two: Z)  (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Z) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH7 : (allone = 0)) (PreH8 : (AllOnePrefix values n allone )) (PreH9 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH10 : (0 <= sad)) (PreH11 : (sad < n)) (PreH12 : (0 <= i)) (PreH13 : (i <= n)) (PreH14 : (0 <= two)) (PreH15 : ((2 * two ) <= i)) (PreH16 : ((Znth (i - 1 ) values 0) = 1)) (PreH17 : (PairSavingsPrefix values i two )),
  (CanonicalExamBlockCollectionCertificate values sad two (@nil Z) )
.

Definition solver_entail_wit_9_1_split_goal_2 :=
forall (values: (@list Z)) (n: Z) (k: Z) (allone: Z) (sad: Z) (i: Z) (two: Z)  (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Z) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH7 : (allone = 0)) (PreH8 : (AllOnePrefix values n allone )) (PreH9 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH10 : (0 <= sad)) (PreH11 : (sad < n)) (PreH12 : (0 <= i)) (PreH13 : (i <= n)) (PreH14 : (0 <= two)) (PreH15 : ((2 * two ) <= i)) (PreH16 : ((Znth (i - 1 ) values 0) = 1)) (PreH17 : (PairSavingsPrefix values i two )),
  (PairSavingsPrefix values n two )
.

Definition solver_entail_wit_9_2 :=
(
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (allone: Z) (sad: Z) (i: Z) (two: Z)  (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Z) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH7 : (allone = 0)) (PreH8 : (AllOnePrefix values n allone )) (PreH9 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH10 : (0 <= sad)) (PreH11 : (sad < n)) (PreH12 : (0 <= i)) (PreH13 : (i <= n)) (PreH14 : (0 <= two)) (PreH15 : ((2 * two ) <= i)) (PreH16 : ((Znth i values 0) = 1)) (PreH17 : (PairSavingsPrefix values i two )),
  (Int64Array.full a n values )
|--
  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (allone = 0) ”
  &&  “ (AllOnePrefix values n allone ) ”
  &&  “ (CoprimeEdgePrefixCount values (n - 1 ) sad ) ”
  &&  “ (PairSavingsPrefix values n two ) ”
  &&  “ (CanonicalExamBlockCollectionCertificate values sad two (@nil Z) ) ”
  &&  “ (0 <= sad) ”
  &&  “ (sad < n) ”
  &&  “ (0 <= two) ”
  &&  “ ((2 * two ) <= n) ”
  &&  (Int64Array.full a n values )
) \/
(
forall (values: (@list Z)) (n: Z) (k: Z) (allone: Z) (sad: Z) (i: Z) (two: Z)  (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Z) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH7 : (allone = 0)) (PreH8 : (AllOnePrefix values n allone )) (PreH9 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH10 : (0 <= sad)) (PreH11 : (sad < n)) (PreH12 : (0 <= i)) (PreH13 : (i <= n)) (PreH14 : (0 <= two)) (PreH15 : ((2 * two ) <= i)) (PreH16 : ((Znth i values 0) = 1)) (PreH17 : (PairSavingsPrefix values i two )),
  TT && emp 
|--
  “ (CanonicalExamBlockCollectionCertificate values sad two (@nil Z) ) ”
  &&  “ (PairSavingsPrefix values n two ) ”
  &&  emp
).

Definition solver_entail_wit_9_2_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (k: Z) (allone: Z) (sad: Z) (i: Z) (two: Z)  (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Z) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH7 : (allone = 0)) (PreH8 : (AllOnePrefix values n allone )) (PreH9 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH10 : (0 <= sad)) (PreH11 : (sad < n)) (PreH12 : (0 <= i)) (PreH13 : (i <= n)) (PreH14 : (0 <= two)) (PreH15 : ((2 * two ) <= i)) (PreH16 : ((Znth i values 0) = 1)) (PreH17 : (PairSavingsPrefix values i two )),
  (CanonicalExamBlockCollectionCertificate values sad two (@nil Z) )
.

Definition solver_entail_wit_9_2_split_goal_2 :=
forall (values: (@list Z)) (n: Z) (k: Z) (allone: Z) (sad: Z) (i: Z) (two: Z)  (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Z) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH7 : (allone = 0)) (PreH8 : (AllOnePrefix values n allone )) (PreH9 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH10 : (0 <= sad)) (PreH11 : (sad < n)) (PreH12 : (0 <= i)) (PreH13 : (i <= n)) (PreH14 : (0 <= two)) (PreH15 : ((2 * two ) <= i)) (PreH16 : ((Znth i values 0) = 1)) (PreH17 : (PairSavingsPrefix values i two )),
  (PairSavingsPrefix values n two )
.

Definition solver_entail_wit_9_3 :=
(
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (allone: Z) (sad: Z) (two: Z)  (PreH1 : (n >= n)) (PreH2 : (n = ((@Zlength Z) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH7 : (allone = 0)) (PreH8 : (AllOnePrefix values n allone )) (PreH9 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH10 : (0 <= sad)) (PreH11 : (sad < n)) (PreH12 : (0 <= n)) (PreH13 : (n <= n)) (PreH14 : (0 <= two)) (PreH15 : ((2 * two ) <= n)) (PreH16 : (PairSavingsPrefix values n two )),
  (Int64Array.full a n values )
|--
  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (allone = 0) ”
  &&  “ (AllOnePrefix values n allone ) ”
  &&  “ (CoprimeEdgePrefixCount values (n - 1 ) sad ) ”
  &&  “ (PairSavingsPrefix values n two ) ”
  &&  “ (CanonicalExamBlockCollectionCertificate values sad two (@nil Z) ) ”
  &&  “ (0 <= sad) ”
  &&  “ (sad < n) ”
  &&  “ (0 <= two) ”
  &&  “ ((2 * two ) <= n) ”
  &&  (Int64Array.full a n values )
) \/
(
forall (values: (@list Z)) (n: Z) (k: Z) (allone: Z) (sad: Z) (two: Z)  (PreH1 : (n >= n)) (PreH2 : (n = ((@Zlength Z) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH7 : (allone = 0)) (PreH8 : (AllOnePrefix values n allone )) (PreH9 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH10 : (0 <= sad)) (PreH11 : (sad < n)) (PreH12 : (0 <= n)) (PreH13 : (n <= n)) (PreH14 : (0 <= two)) (PreH15 : ((2 * two ) <= n)) (PreH16 : (PairSavingsPrefix values n two )),
  TT && emp 
|--
  “ (CanonicalExamBlockCollectionCertificate values sad two (@nil Z) ) ”
  &&  emp
).

Definition solver_entail_wit_9_3_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (k: Z) (allone: Z) (sad: Z) (two: Z)  (PreH1 : (n >= n)) (PreH2 : (n = ((@Zlength Z) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH7 : (allone = 0)) (PreH8 : (AllOnePrefix values n allone )) (PreH9 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH10 : (0 <= sad)) (PreH11 : (sad < n)) (PreH12 : (0 <= n)) (PreH13 : (n <= n)) (PreH14 : (0 <= two)) (PreH15 : ((2 * two ) <= n)) (PreH16 : (PairSavingsPrefix values n two )),
  (CanonicalExamBlockCollectionCertificate values sad two (@nil Z) )
.

Definition solver_entail_wit_10 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (allone: Z) (sad: Z) (two: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (n = ((@Zlength Z) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH7 : (allone = 0)) (PreH8 : (AllOnePrefix values n allone )) (PreH9 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH10 : (PairSavingsPrefix values n two )) (PreH11 : (CanonicalExamBlockCollectionCertificate values sad two (@nil Z) )) (PreH12 : (0 <= sad)) (PreH13 : (sad < n)) (PreH14 : (0 <= two)) (PreH15 : ((2 * two ) <= n)),
  ((( &( "i" ) )) # Int  |-> 0)
  **  (IntArray.undef_full retval n )
  **  (Int64Array.full a n values )
|--
  (EX (blocks: (@list Z))  (i: Z) ,
  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (allone = 0) ”
  &&  “ (AllOnePrefix values n allone ) ”
  &&  “ (retval <> 0) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= i) ”
  &&  “ (((@Zlength Z) (blocks)) = 0) ”
  &&  “ ((Znth (i - 1 ) values 0) <> 1) ”
  &&  “ (CoprimeEdgePrefixCount values (n - 1 ) sad ) ”
  &&  “ (PairSavingsPrefix values n two ) ”
  &&  “ (CanonicalInteriorOneRunPrefix values i blocks ) ”
  &&  “ (JointPairBlockPrefix values i sad two blocks ) ”
  &&  “ (CanonicalExamBlockCollectionCertificate values sad two blocks ) ”
  &&  “ (0 <= sad) ”
  &&  “ (sad < n) ”
  &&  “ (0 <= two) ”
  &&  “ ((2 * two ) <= n) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full a n values )
  **  (IntArray.seg retval 0 0 blocks )
  **  (IntArray.undef_seg retval 0 n ))
  ||
  (EX (blocks: (@list Z))  (i_2: Z) ,
  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (allone = 0) ”
  &&  “ (AllOnePrefix values n allone ) ”
  &&  “ (retval <> 0) ”
  &&  “ (0 <= i_2) ”
  &&  “ (i_2 <= n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= i_2) ”
  &&  “ (((@Zlength Z) (blocks)) = 0) ”
  &&  “ ((Znth i_2 values 0) <> 1) ”
  &&  “ (CoprimeEdgePrefixCount values (n - 1 ) sad ) ”
  &&  “ (PairSavingsPrefix values n two ) ”
  &&  “ (CanonicalInteriorOneRunPrefix values i_2 blocks ) ”
  &&  “ (JointPairBlockPrefix values i_2 sad two blocks ) ”
  &&  “ (CanonicalExamBlockCollectionCertificate values sad two blocks ) ”
  &&  “ (0 <= sad) ”
  &&  “ (sad < n) ”
  &&  “ (0 <= two) ”
  &&  “ ((2 * two ) <= n) ”
  &&  ((( &( "i" ) )) # Int  |-> i_2)
  **  (Int64Array.full a n values )
  **  (IntArray.seg retval 0 0 blocks )
  **  (IntArray.undef_seg retval 0 n ))
  ||
  (EX (blocks: (@list Z)) ,
  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (allone = 0) ”
  &&  “ (AllOnePrefix values n allone ) ”
  &&  “ (retval <> 0) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (((@Zlength Z) (blocks)) = 0) ”
  &&  “ (CoprimeEdgePrefixCount values (n - 1 ) sad ) ”
  &&  “ (PairSavingsPrefix values n two ) ”
  &&  “ (CanonicalInteriorOneRunPrefix values n blocks ) ”
  &&  “ (JointPairBlockPrefix values n sad two blocks ) ”
  &&  “ (CanonicalExamBlockCollectionCertificate values sad two blocks ) ”
  &&  “ (0 <= sad) ”
  &&  “ (sad < n) ”
  &&  “ (0 <= two) ”
  &&  “ ((2 * two ) <= n) ”
  &&  ((( &( "i" ) )) # Int  |-> n)
  **  (Int64Array.full a n values )
  **  (IntArray.seg retval 0 0 blocks )
  **  (IntArray.undef_seg retval 0 n ))
  ||
  (EX (blocks: (@list Z))  (i_3: Z) ,
  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (allone = 0) ”
  &&  “ (AllOnePrefix values n allone ) ”
  &&  “ (retval <> 0) ”
  &&  “ (0 <= i_3) ”
  &&  “ (i_3 <= n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= i_3) ”
  &&  “ (((@Zlength Z) (blocks)) = 0) ”
  &&  “ (i_3 = 0) ”
  &&  “ (CoprimeEdgePrefixCount values (n - 1 ) sad ) ”
  &&  “ (PairSavingsPrefix values n two ) ”
  &&  “ (CanonicalInteriorOneRunPrefix values i_3 blocks ) ”
  &&  “ (JointPairBlockPrefix values i_3 sad two blocks ) ”
  &&  “ (CanonicalExamBlockCollectionCertificate values sad two blocks ) ”
  &&  “ (0 <= sad) ”
  &&  “ (sad < n) ”
  &&  “ (0 <= two) ”
  &&  “ ((2 * two ) <= n) ”
  &&  ((( &( "i" ) )) # Int  |-> i_3)
  **  (Int64Array.full a n values )
  **  (IntArray.seg retval 0 0 blocks )
  **  (IntArray.undef_seg retval 0 n ))
.

Definition solver_entail_wit_11_1 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (blocks: (@list Z)) (allone: Z) (ones: Z) (i: Z) (oc: Z) (sad: Z) (two: Z)  (PreH1 : ((Znth i values 0) = 1)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH8 : (allone = 0)) (PreH9 : (AllOnePrefix values n allone )) (PreH10 : (ones <> 0)) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (0 <= oc)) (PreH14 : (oc <= i)) (PreH15 : (((@Zlength Z) (blocks)) = oc)) (PreH16 : ((Znth (i - 1 ) values 0) <> 1)) (PreH17 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH18 : (PairSavingsPrefix values n two )) (PreH19 : (CanonicalInteriorOneRunPrefix values i blocks )) (PreH20 : (JointPairBlockPrefix values i sad two blocks )) (PreH21 : (CanonicalExamBlockCollectionCertificate values sad two blocks )) (PreH22 : (0 <= sad)) (PreH23 : (sad < n)) (PreH24 : (0 <= two)) (PreH25 : ((2 * two ) <= n)),
  (Int64Array.full a n values )
  **  (IntArray.seg ones 0 oc blocks )
  **  (IntArray.undef_seg ones oc n )
|--
  (EX (blocks_2: (@list Z)) ,
  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (allone = 0) ”
  &&  “ (AllOnePrefix values n allone ) ”
  &&  “ (ones <> 0) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= oc) ”
  &&  “ (oc <= i) ”
  &&  “ (((@Zlength Z) (blocks_2)) = oc) ”
  &&  “ (i = 0) ”
  &&  “ ((Znth i values 0) = 1) ”
  &&  “ (CoprimeEdgePrefixCount values (n - 1 ) sad ) ”
  &&  “ (PairSavingsPrefix values n two ) ”
  &&  “ (CanonicalOneRunScanState values i i blocks_2 ) ”
  &&  “ (JointPairBlockPrefix values i sad two blocks_2 ) ”
  &&  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2 ) ”
  &&  “ (0 <= sad) ”
  &&  “ (sad < n) ”
  &&  “ (0 <= two) ”
  &&  “ ((2 * two ) <= n) ”
  &&  (Int64Array.full a n values )
  **  (IntArray.seg ones 0 oc blocks_2 )
  **  (IntArray.undef_seg ones oc n ))
  ||
  (EX (blocks_2: (@list Z)) ,
  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (allone = 0) ”
  &&  “ (AllOnePrefix values n allone ) ”
  &&  “ (ones <> 0) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= oc) ”
  &&  “ (oc <= i) ”
  &&  “ (((@Zlength Z) (blocks_2)) = oc) ”
  &&  “ ((Znth (i - 1 ) values 0) <> 1) ”
  &&  “ ((Znth i values 0) = 1) ”
  &&  “ (CoprimeEdgePrefixCount values (n - 1 ) sad ) ”
  &&  “ (PairSavingsPrefix values n two ) ”
  &&  “ (CanonicalOneRunScanState values i i blocks_2 ) ”
  &&  “ (JointPairBlockPrefix values i sad two blocks_2 ) ”
  &&  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2 ) ”
  &&  “ (0 <= sad) ”
  &&  “ (sad < n) ”
  &&  “ (0 <= two) ”
  &&  “ ((2 * two ) <= n) ”
  &&  (Int64Array.full a n values )
  **  (IntArray.seg ones 0 oc blocks_2 )
  **  (IntArray.undef_seg ones oc n ))
.

Definition solver_entail_wit_11_2 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (blocks: (@list Z)) (allone: Z) (ones: Z) (i: Z) (oc: Z) (sad: Z) (two: Z)  (PreH1 : ((Znth i values 0) = 1)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH8 : (allone = 0)) (PreH9 : (AllOnePrefix values n allone )) (PreH10 : (ones <> 0)) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (0 <= oc)) (PreH14 : (oc <= i)) (PreH15 : (((@Zlength Z) (blocks)) = oc)) (PreH16 : (i = 0)) (PreH17 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH18 : (PairSavingsPrefix values n two )) (PreH19 : (CanonicalInteriorOneRunPrefix values i blocks )) (PreH20 : (JointPairBlockPrefix values i sad two blocks )) (PreH21 : (CanonicalExamBlockCollectionCertificate values sad two blocks )) (PreH22 : (0 <= sad)) (PreH23 : (sad < n)) (PreH24 : (0 <= two)) (PreH25 : ((2 * two ) <= n)),
  (Int64Array.full a n values )
  **  (IntArray.seg ones 0 oc blocks )
  **  (IntArray.undef_seg ones oc n )
|--
  (EX (blocks_2: (@list Z)) ,
  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (allone = 0) ”
  &&  “ (AllOnePrefix values n allone ) ”
  &&  “ (ones <> 0) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= oc) ”
  &&  “ (oc <= i) ”
  &&  “ (((@Zlength Z) (blocks_2)) = oc) ”
  &&  “ (i = 0) ”
  &&  “ ((Znth i values 0) = 1) ”
  &&  “ (CoprimeEdgePrefixCount values (n - 1 ) sad ) ”
  &&  “ (PairSavingsPrefix values n two ) ”
  &&  “ (CanonicalOneRunScanState values i i blocks_2 ) ”
  &&  “ (JointPairBlockPrefix values i sad two blocks_2 ) ”
  &&  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2 ) ”
  &&  “ (0 <= sad) ”
  &&  “ (sad < n) ”
  &&  “ (0 <= two) ”
  &&  “ ((2 * two ) <= n) ”
  &&  (Int64Array.full a n values )
  **  (IntArray.seg ones 0 oc blocks_2 )
  **  (IntArray.undef_seg ones oc n ))
  ||
  (EX (blocks_2: (@list Z)) ,
  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (allone = 0) ”
  &&  “ (AllOnePrefix values n allone ) ”
  &&  “ (ones <> 0) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= oc) ”
  &&  “ (oc <= i) ”
  &&  “ (((@Zlength Z) (blocks_2)) = oc) ”
  &&  “ ((Znth (i - 1 ) values 0) <> 1) ”
  &&  “ ((Znth i values 0) = 1) ”
  &&  “ (CoprimeEdgePrefixCount values (n - 1 ) sad ) ”
  &&  “ (PairSavingsPrefix values n two ) ”
  &&  “ (CanonicalOneRunScanState values i i blocks_2 ) ”
  &&  “ (JointPairBlockPrefix values i sad two blocks_2 ) ”
  &&  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2 ) ”
  &&  “ (0 <= sad) ”
  &&  “ (sad < n) ”
  &&  “ (0 <= two) ”
  &&  “ ((2 * two ) <= n) ”
  &&  (Int64Array.full a n values )
  **  (IntArray.seg ones 0 oc blocks_2 )
  **  (IntArray.undef_seg ones oc n ))
.

Definition solver_entail_wit_12_1 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (blocks: (@list Z)) (allone: Z) (ones: Z) (l: Z) (i: Z) (oc: Z) (sad: Z) (two: Z)  (PreH1 : ((Znth i values 0) = 1)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH8 : (allone = 0)) (PreH9 : (AllOnePrefix values n allone )) (PreH10 : (ones <> 0)) (PreH11 : (0 <= l)) (PreH12 : (l <= i)) (PreH13 : (i <= n)) (PreH14 : (0 <= oc)) (PreH15 : (oc <= l)) (PreH16 : (((@Zlength Z) (blocks)) = oc)) (PreH17 : (l = 0)) (PreH18 : ((Znth l values 0) = 1)) (PreH19 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH20 : (PairSavingsPrefix values n two )) (PreH21 : (CanonicalOneRunScanState values l i blocks )) (PreH22 : (JointPairBlockPrefix values l sad two blocks )) (PreH23 : (CanonicalExamBlockCollectionCertificate values sad two blocks )) (PreH24 : (0 <= sad)) (PreH25 : (sad < n)) (PreH26 : (0 <= two)) (PreH27 : ((2 * two ) <= n)),
  (Int64Array.full a n values )
  **  (IntArray.seg ones 0 oc blocks )
  **  (IntArray.undef_seg ones oc n )
|--
  (EX (blocks_2: (@list Z)) ,
  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (allone = 0) ”
  &&  “ (AllOnePrefix values n allone ) ”
  &&  “ (ones <> 0) ”
  &&  “ (0 <= l) ”
  &&  “ (l <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= oc) ”
  &&  “ (oc <= l) ”
  &&  “ (((@Zlength Z) (blocks_2)) = oc) ”
  &&  “ (l = 0) ”
  &&  “ ((Znth l values 0) = 1) ”
  &&  “ (CoprimeEdgePrefixCount values (n - 1 ) sad ) ”
  &&  “ (PairSavingsPrefix values n two ) ”
  &&  “ (CanonicalOneRunScanState values l (i + 1 ) blocks_2 ) ”
  &&  “ (JointPairBlockPrefix values l sad two blocks_2 ) ”
  &&  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2 ) ”
  &&  “ (0 <= sad) ”
  &&  “ (sad < n) ”
  &&  “ (0 <= two) ”
  &&  “ ((2 * two ) <= n) ”
  &&  (Int64Array.full a n values )
  **  (IntArray.seg ones 0 oc blocks_2 )
  **  (IntArray.undef_seg ones oc n ))
  ||
  (EX (blocks_2: (@list Z)) ,
  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (allone = 0) ”
  &&  “ (AllOnePrefix values n allone ) ”
  &&  “ (ones <> 0) ”
  &&  “ (0 <= l) ”
  &&  “ (l <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= oc) ”
  &&  “ (oc <= l) ”
  &&  “ (((@Zlength Z) (blocks_2)) = oc) ”
  &&  “ ((Znth (l - 1 ) values 0) <> 1) ”
  &&  “ ((Znth l values 0) = 1) ”
  &&  “ (CoprimeEdgePrefixCount values (n - 1 ) sad ) ”
  &&  “ (PairSavingsPrefix values n two ) ”
  &&  “ (CanonicalOneRunScanState values l (i + 1 ) blocks_2 ) ”
  &&  “ (JointPairBlockPrefix values l sad two blocks_2 ) ”
  &&  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2 ) ”
  &&  “ (0 <= sad) ”
  &&  “ (sad < n) ”
  &&  “ (0 <= two) ”
  &&  “ ((2 * two ) <= n) ”
  &&  (Int64Array.full a n values )
  **  (IntArray.seg ones 0 oc blocks_2 )
  **  (IntArray.undef_seg ones oc n ))
.

Definition solver_entail_wit_12_2 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (blocks: (@list Z)) (allone: Z) (ones: Z) (l: Z) (i: Z) (oc: Z) (sad: Z) (two: Z)  (PreH1 : ((Znth i values 0) = 1)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH8 : (allone = 0)) (PreH9 : (AllOnePrefix values n allone )) (PreH10 : (ones <> 0)) (PreH11 : (0 <= l)) (PreH12 : (l <= i)) (PreH13 : (i <= n)) (PreH14 : (0 <= oc)) (PreH15 : (oc <= l)) (PreH16 : (((@Zlength Z) (blocks)) = oc)) (PreH17 : ((Znth (l - 1 ) values 0) <> 1)) (PreH18 : ((Znth l values 0) = 1)) (PreH19 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH20 : (PairSavingsPrefix values n two )) (PreH21 : (CanonicalOneRunScanState values l i blocks )) (PreH22 : (JointPairBlockPrefix values l sad two blocks )) (PreH23 : (CanonicalExamBlockCollectionCertificate values sad two blocks )) (PreH24 : (0 <= sad)) (PreH25 : (sad < n)) (PreH26 : (0 <= two)) (PreH27 : ((2 * two ) <= n)),
  (Int64Array.full a n values )
  **  (IntArray.seg ones 0 oc blocks )
  **  (IntArray.undef_seg ones oc n )
|--
  (EX (blocks_2: (@list Z)) ,
  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (allone = 0) ”
  &&  “ (AllOnePrefix values n allone ) ”
  &&  “ (ones <> 0) ”
  &&  “ (0 <= l) ”
  &&  “ (l <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= oc) ”
  &&  “ (oc <= l) ”
  &&  “ (((@Zlength Z) (blocks_2)) = oc) ”
  &&  “ (l = 0) ”
  &&  “ ((Znth l values 0) = 1) ”
  &&  “ (CoprimeEdgePrefixCount values (n - 1 ) sad ) ”
  &&  “ (PairSavingsPrefix values n two ) ”
  &&  “ (CanonicalOneRunScanState values l (i + 1 ) blocks_2 ) ”
  &&  “ (JointPairBlockPrefix values l sad two blocks_2 ) ”
  &&  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2 ) ”
  &&  “ (0 <= sad) ”
  &&  “ (sad < n) ”
  &&  “ (0 <= two) ”
  &&  “ ((2 * two ) <= n) ”
  &&  (Int64Array.full a n values )
  **  (IntArray.seg ones 0 oc blocks_2 )
  **  (IntArray.undef_seg ones oc n ))
  ||
  (EX (blocks_2: (@list Z)) ,
  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (allone = 0) ”
  &&  “ (AllOnePrefix values n allone ) ”
  &&  “ (ones <> 0) ”
  &&  “ (0 <= l) ”
  &&  “ (l <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= oc) ”
  &&  “ (oc <= l) ”
  &&  “ (((@Zlength Z) (blocks_2)) = oc) ”
  &&  “ ((Znth (l - 1 ) values 0) <> 1) ”
  &&  “ ((Znth l values 0) = 1) ”
  &&  “ (CoprimeEdgePrefixCount values (n - 1 ) sad ) ”
  &&  “ (PairSavingsPrefix values n two ) ”
  &&  “ (CanonicalOneRunScanState values l (i + 1 ) blocks_2 ) ”
  &&  “ (JointPairBlockPrefix values l sad two blocks_2 ) ”
  &&  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2 ) ”
  &&  “ (0 <= sad) ”
  &&  “ (sad < n) ”
  &&  “ (0 <= two) ”
  &&  “ ((2 * two ) <= n) ”
  &&  (Int64Array.full a n values )
  **  (IntArray.seg ones 0 oc blocks_2 )
  **  (IntArray.undef_seg ones oc n ))
.

Definition solver_entail_wit_13_1 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (blocks: (@list Z)) (allone: Z) (ones: Z) (l: Z) (i: Z) (oc: Z) (sad: Z) (two: Z)  (PreH1 : (i < n)) (PreH2 : (l > 0)) (PreH3 : ((Znth i values 0) <> 1)) (PreH4 : (i < n)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 100000)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH10 : (allone = 0)) (PreH11 : (AllOnePrefix values n allone )) (PreH12 : (ones <> 0)) (PreH13 : (0 <= l)) (PreH14 : (l <= i)) (PreH15 : (i <= n)) (PreH16 : (0 <= oc)) (PreH17 : (oc <= l)) (PreH18 : (((@Zlength Z) (blocks)) = oc)) (PreH19 : ((Znth (l - 1 ) values 0) <> 1)) (PreH20 : ((Znth l values 0) = 1)) (PreH21 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH22 : (PairSavingsPrefix values n two )) (PreH23 : (CanonicalOneRunScanState values l i blocks )) (PreH24 : (JointPairBlockPrefix values l sad two blocks )) (PreH25 : (CanonicalExamBlockCollectionCertificate values sad two blocks )) (PreH26 : (0 <= sad)) (PreH27 : (sad < n)) (PreH28 : (0 <= two)) (PreH29 : ((2 * two ) <= n)),
  (IntArray.seg ones 0 (oc + 1 ) ((@app Z) (blocks) (((@cons Z) ((i - l )) ((@nil Z))))) )
  **  (IntArray.undef_seg ones (oc + 1 ) n )
  **  (Int64Array.full a n values )
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  (EX (blocks_2: (@list Z))  (i_2: Z) ,
  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (allone = 0) ”
  &&  “ (AllOnePrefix values n allone ) ”
  &&  “ (ones <> 0) ”
  &&  “ (0 <= i_2) ”
  &&  “ (i_2 <= n) ”
  &&  “ (0 <= (oc + 1 )) ”
  &&  “ ((oc + 1 ) <= i_2) ”
  &&  “ (((@Zlength Z) (blocks_2)) = (oc + 1 )) ”
  &&  “ ((Znth (i_2 - 1 ) values 0) <> 1) ”
  &&  “ (CoprimeEdgePrefixCount values (n - 1 ) sad ) ”
  &&  “ (PairSavingsPrefix values n two ) ”
  &&  “ (CanonicalInteriorOneRunPrefix values i_2 blocks_2 ) ”
  &&  “ (JointPairBlockPrefix values i_2 sad two blocks_2 ) ”
  &&  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2 ) ”
  &&  “ (0 <= sad) ”
  &&  “ (sad < n) ”
  &&  “ (0 <= two) ”
  &&  “ ((2 * two ) <= n) ”
  &&  ((( &( "i" ) )) # Int  |-> i_2)
  **  (Int64Array.full a n values )
  **  (IntArray.seg ones 0 (oc + 1 ) blocks_2 )
  **  (IntArray.undef_seg ones (oc + 1 ) n ))
  ||
  (EX (blocks_2: (@list Z))  (i_3: Z) ,
  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (allone = 0) ”
  &&  “ (AllOnePrefix values n allone ) ”
  &&  “ (ones <> 0) ”
  &&  “ (0 <= i_3) ”
  &&  “ (i_3 <= n) ”
  &&  “ (0 <= (oc + 1 )) ”
  &&  “ ((oc + 1 ) <= i_3) ”
  &&  “ (((@Zlength Z) (blocks_2)) = (oc + 1 )) ”
  &&  “ ((Znth i_3 values 0) <> 1) ”
  &&  “ (CoprimeEdgePrefixCount values (n - 1 ) sad ) ”
  &&  “ (PairSavingsPrefix values n two ) ”
  &&  “ (CanonicalInteriorOneRunPrefix values i_3 blocks_2 ) ”
  &&  “ (JointPairBlockPrefix values i_3 sad two blocks_2 ) ”
  &&  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2 ) ”
  &&  “ (0 <= sad) ”
  &&  “ (sad < n) ”
  &&  “ (0 <= two) ”
  &&  “ ((2 * two ) <= n) ”
  &&  ((( &( "i" ) )) # Int  |-> i_3)
  **  (Int64Array.full a n values )
  **  (IntArray.seg ones 0 (oc + 1 ) blocks_2 )
  **  (IntArray.undef_seg ones (oc + 1 ) n ))
  ||
  (EX (blocks_2: (@list Z)) ,
  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (allone = 0) ”
  &&  “ (AllOnePrefix values n allone ) ”
  &&  “ (ones <> 0) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= n) ”
  &&  “ (0 <= (oc + 1 )) ”
  &&  “ ((oc + 1 ) <= n) ”
  &&  “ (((@Zlength Z) (blocks_2)) = (oc + 1 )) ”
  &&  “ (CoprimeEdgePrefixCount values (n - 1 ) sad ) ”
  &&  “ (PairSavingsPrefix values n two ) ”
  &&  “ (CanonicalInteriorOneRunPrefix values n blocks_2 ) ”
  &&  “ (JointPairBlockPrefix values n sad two blocks_2 ) ”
  &&  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2 ) ”
  &&  “ (0 <= sad) ”
  &&  “ (sad < n) ”
  &&  “ (0 <= two) ”
  &&  “ ((2 * two ) <= n) ”
  &&  ((( &( "i" ) )) # Int  |-> n)
  **  (Int64Array.full a n values )
  **  (IntArray.seg ones 0 (oc + 1 ) blocks_2 )
  **  (IntArray.undef_seg ones (oc + 1 ) n ))
.

Definition solver_entail_wit_13_2 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (blocks: (@list Z)) (allone: Z) (ones: Z) (l: Z) (i: Z) (oc: Z) (sad: Z) (two: Z)  (PreH1 : (l <= 0)) (PreH2 : ((Znth i values 0) <> 1)) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : (1 <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 100000)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH9 : (allone = 0)) (PreH10 : (AllOnePrefix values n allone )) (PreH11 : (ones <> 0)) (PreH12 : (0 <= l)) (PreH13 : (l <= i)) (PreH14 : (i <= n)) (PreH15 : (0 <= oc)) (PreH16 : (oc <= l)) (PreH17 : (((@Zlength Z) (blocks)) = oc)) (PreH18 : ((Znth (l - 1 ) values 0) <> 1)) (PreH19 : ((Znth l values 0) = 1)) (PreH20 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH21 : (PairSavingsPrefix values n two )) (PreH22 : (CanonicalOneRunScanState values l i blocks )) (PreH23 : (JointPairBlockPrefix values l sad two blocks )) (PreH24 : (CanonicalExamBlockCollectionCertificate values sad two blocks )) (PreH25 : (0 <= sad)) (PreH26 : (sad < n)) (PreH27 : (0 <= two)) (PreH28 : ((2 * two ) <= n)),
  (Int64Array.full a n values )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg ones 0 oc blocks )
  **  (IntArray.undef_seg ones oc n )
|--
  (EX (blocks_2: (@list Z))  (i_2: Z) ,
  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (allone = 0) ”
  &&  “ (AllOnePrefix values n allone ) ”
  &&  “ (ones <> 0) ”
  &&  “ (0 <= i_2) ”
  &&  “ (i_2 <= n) ”
  &&  “ (0 <= oc) ”
  &&  “ (oc <= i_2) ”
  &&  “ (((@Zlength Z) (blocks_2)) = oc) ”
  &&  “ ((Znth (i_2 - 1 ) values 0) <> 1) ”
  &&  “ (CoprimeEdgePrefixCount values (n - 1 ) sad ) ”
  &&  “ (PairSavingsPrefix values n two ) ”
  &&  “ (CanonicalInteriorOneRunPrefix values i_2 blocks_2 ) ”
  &&  “ (JointPairBlockPrefix values i_2 sad two blocks_2 ) ”
  &&  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2 ) ”
  &&  “ (0 <= sad) ”
  &&  “ (sad < n) ”
  &&  “ (0 <= two) ”
  &&  “ ((2 * two ) <= n) ”
  &&  ((( &( "i" ) )) # Int  |-> i_2)
  **  (Int64Array.full a n values )
  **  (IntArray.seg ones 0 oc blocks_2 )
  **  (IntArray.undef_seg ones oc n ))
  ||
  (EX (blocks_2: (@list Z))  (i_3: Z) ,
  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (allone = 0) ”
  &&  “ (AllOnePrefix values n allone ) ”
  &&  “ (ones <> 0) ”
  &&  “ (0 <= i_3) ”
  &&  “ (i_3 <= n) ”
  &&  “ (0 <= oc) ”
  &&  “ (oc <= i_3) ”
  &&  “ (((@Zlength Z) (blocks_2)) = oc) ”
  &&  “ ((Znth i_3 values 0) <> 1) ”
  &&  “ (CoprimeEdgePrefixCount values (n - 1 ) sad ) ”
  &&  “ (PairSavingsPrefix values n two ) ”
  &&  “ (CanonicalInteriorOneRunPrefix values i_3 blocks_2 ) ”
  &&  “ (JointPairBlockPrefix values i_3 sad two blocks_2 ) ”
  &&  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2 ) ”
  &&  “ (0 <= sad) ”
  &&  “ (sad < n) ”
  &&  “ (0 <= two) ”
  &&  “ ((2 * two ) <= n) ”
  &&  ((( &( "i" ) )) # Int  |-> i_3)
  **  (Int64Array.full a n values )
  **  (IntArray.seg ones 0 oc blocks_2 )
  **  (IntArray.undef_seg ones oc n ))
  ||
  (EX (blocks_2: (@list Z)) ,
  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (allone = 0) ”
  &&  “ (AllOnePrefix values n allone ) ”
  &&  “ (ones <> 0) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= n) ”
  &&  “ (0 <= oc) ”
  &&  “ (oc <= n) ”
  &&  “ (((@Zlength Z) (blocks_2)) = oc) ”
  &&  “ (CoprimeEdgePrefixCount values (n - 1 ) sad ) ”
  &&  “ (PairSavingsPrefix values n two ) ”
  &&  “ (CanonicalInteriorOneRunPrefix values n blocks_2 ) ”
  &&  “ (JointPairBlockPrefix values n sad two blocks_2 ) ”
  &&  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2 ) ”
  &&  “ (0 <= sad) ”
  &&  “ (sad < n) ”
  &&  “ (0 <= two) ”
  &&  “ ((2 * two ) <= n) ”
  &&  ((( &( "i" ) )) # Int  |-> n)
  **  (Int64Array.full a n values )
  **  (IntArray.seg ones 0 oc blocks_2 )
  **  (IntArray.undef_seg ones oc n ))
  ||
  (EX (blocks_2: (@list Z))  (i_4: Z) ,
  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (allone = 0) ”
  &&  “ (AllOnePrefix values n allone ) ”
  &&  “ (ones <> 0) ”
  &&  “ (0 <= i_4) ”
  &&  “ (i_4 <= n) ”
  &&  “ (0 <= oc) ”
  &&  “ (oc <= i_4) ”
  &&  “ (((@Zlength Z) (blocks_2)) = oc) ”
  &&  “ (i_4 = 0) ”
  &&  “ (CoprimeEdgePrefixCount values (n - 1 ) sad ) ”
  &&  “ (PairSavingsPrefix values n two ) ”
  &&  “ (CanonicalInteriorOneRunPrefix values i_4 blocks_2 ) ”
  &&  “ (JointPairBlockPrefix values i_4 sad two blocks_2 ) ”
  &&  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2 ) ”
  &&  “ (0 <= sad) ”
  &&  “ (sad < n) ”
  &&  “ (0 <= two) ”
  &&  “ ((2 * two ) <= n) ”
  &&  ((( &( "i" ) )) # Int  |-> i_4)
  **  (Int64Array.full a n values )
  **  (IntArray.seg ones 0 oc blocks_2 )
  **  (IntArray.undef_seg ones oc n ))
.

Definition solver_entail_wit_13_3 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (blocks: (@list Z)) (allone: Z) (ones: Z) (l: Z) (i: Z) (oc: Z) (sad: Z) (two: Z)  (PreH1 : (l <= 0)) (PreH2 : ((Znth i values 0) <> 1)) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : (1 <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 100000)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH9 : (allone = 0)) (PreH10 : (AllOnePrefix values n allone )) (PreH11 : (ones <> 0)) (PreH12 : (0 <= l)) (PreH13 : (l <= i)) (PreH14 : (i <= n)) (PreH15 : (0 <= oc)) (PreH16 : (oc <= l)) (PreH17 : (((@Zlength Z) (blocks)) = oc)) (PreH18 : (l = 0)) (PreH19 : ((Znth l values 0) = 1)) (PreH20 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH21 : (PairSavingsPrefix values n two )) (PreH22 : (CanonicalOneRunScanState values l i blocks )) (PreH23 : (JointPairBlockPrefix values l sad two blocks )) (PreH24 : (CanonicalExamBlockCollectionCertificate values sad two blocks )) (PreH25 : (0 <= sad)) (PreH26 : (sad < n)) (PreH27 : (0 <= two)) (PreH28 : ((2 * two ) <= n)),
  (Int64Array.full a n values )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg ones 0 oc blocks )
  **  (IntArray.undef_seg ones oc n )
|--
  (EX (blocks_2: (@list Z))  (i_2: Z) ,
  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (allone = 0) ”
  &&  “ (AllOnePrefix values n allone ) ”
  &&  “ (ones <> 0) ”
  &&  “ (0 <= i_2) ”
  &&  “ (i_2 <= n) ”
  &&  “ (0 <= oc) ”
  &&  “ (oc <= i_2) ”
  &&  “ (((@Zlength Z) (blocks_2)) = oc) ”
  &&  “ ((Znth (i_2 - 1 ) values 0) <> 1) ”
  &&  “ (CoprimeEdgePrefixCount values (n - 1 ) sad ) ”
  &&  “ (PairSavingsPrefix values n two ) ”
  &&  “ (CanonicalInteriorOneRunPrefix values i_2 blocks_2 ) ”
  &&  “ (JointPairBlockPrefix values i_2 sad two blocks_2 ) ”
  &&  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2 ) ”
  &&  “ (0 <= sad) ”
  &&  “ (sad < n) ”
  &&  “ (0 <= two) ”
  &&  “ ((2 * two ) <= n) ”
  &&  ((( &( "i" ) )) # Int  |-> i_2)
  **  (Int64Array.full a n values )
  **  (IntArray.seg ones 0 oc blocks_2 )
  **  (IntArray.undef_seg ones oc n ))
  ||
  (EX (blocks_2: (@list Z))  (i_3: Z) ,
  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (allone = 0) ”
  &&  “ (AllOnePrefix values n allone ) ”
  &&  “ (ones <> 0) ”
  &&  “ (0 <= i_3) ”
  &&  “ (i_3 <= n) ”
  &&  “ (0 <= oc) ”
  &&  “ (oc <= i_3) ”
  &&  “ (((@Zlength Z) (blocks_2)) = oc) ”
  &&  “ ((Znth i_3 values 0) <> 1) ”
  &&  “ (CoprimeEdgePrefixCount values (n - 1 ) sad ) ”
  &&  “ (PairSavingsPrefix values n two ) ”
  &&  “ (CanonicalInteriorOneRunPrefix values i_3 blocks_2 ) ”
  &&  “ (JointPairBlockPrefix values i_3 sad two blocks_2 ) ”
  &&  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2 ) ”
  &&  “ (0 <= sad) ”
  &&  “ (sad < n) ”
  &&  “ (0 <= two) ”
  &&  “ ((2 * two ) <= n) ”
  &&  ((( &( "i" ) )) # Int  |-> i_3)
  **  (Int64Array.full a n values )
  **  (IntArray.seg ones 0 oc blocks_2 )
  **  (IntArray.undef_seg ones oc n ))
  ||
  (EX (blocks_2: (@list Z)) ,
  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (allone = 0) ”
  &&  “ (AllOnePrefix values n allone ) ”
  &&  “ (ones <> 0) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= n) ”
  &&  “ (0 <= oc) ”
  &&  “ (oc <= n) ”
  &&  “ (((@Zlength Z) (blocks_2)) = oc) ”
  &&  “ (CoprimeEdgePrefixCount values (n - 1 ) sad ) ”
  &&  “ (PairSavingsPrefix values n two ) ”
  &&  “ (CanonicalInteriorOneRunPrefix values n blocks_2 ) ”
  &&  “ (JointPairBlockPrefix values n sad two blocks_2 ) ”
  &&  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2 ) ”
  &&  “ (0 <= sad) ”
  &&  “ (sad < n) ”
  &&  “ (0 <= two) ”
  &&  “ ((2 * two ) <= n) ”
  &&  ((( &( "i" ) )) # Int  |-> n)
  **  (Int64Array.full a n values )
  **  (IntArray.seg ones 0 oc blocks_2 )
  **  (IntArray.undef_seg ones oc n ))
.

Definition solver_entail_wit_13_4 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (blocks: (@list Z)) (allone: Z) (ones: Z) (l: Z) (i: Z) (oc: Z) (sad: Z) (two: Z)  (PreH1 : (l <= 0)) (PreH2 : (i >= n)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH8 : (allone = 0)) (PreH9 : (AllOnePrefix values n allone )) (PreH10 : (ones <> 0)) (PreH11 : (0 <= l)) (PreH12 : (l <= i)) (PreH13 : (i <= n)) (PreH14 : (0 <= oc)) (PreH15 : (oc <= l)) (PreH16 : (((@Zlength Z) (blocks)) = oc)) (PreH17 : (l = 0)) (PreH18 : ((Znth l values 0) = 1)) (PreH19 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH20 : (PairSavingsPrefix values n two )) (PreH21 : (CanonicalOneRunScanState values l i blocks )) (PreH22 : (JointPairBlockPrefix values l sad two blocks )) (PreH23 : (CanonicalExamBlockCollectionCertificate values sad two blocks )) (PreH24 : (0 <= sad)) (PreH25 : (sad < n)) (PreH26 : (0 <= two)) (PreH27 : ((2 * two ) <= n)),
  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full a n values )
  **  (IntArray.seg ones 0 oc blocks )
  **  (IntArray.undef_seg ones oc n )
|--
  (EX (blocks_2: (@list Z))  (i_2: Z) ,
  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (allone = 0) ”
  &&  “ (AllOnePrefix values n allone ) ”
  &&  “ (ones <> 0) ”
  &&  “ (0 <= i_2) ”
  &&  “ (i_2 <= n) ”
  &&  “ (0 <= oc) ”
  &&  “ (oc <= i_2) ”
  &&  “ (((@Zlength Z) (blocks_2)) = oc) ”
  &&  “ ((Znth (i_2 - 1 ) values 0) <> 1) ”
  &&  “ (CoprimeEdgePrefixCount values (n - 1 ) sad ) ”
  &&  “ (PairSavingsPrefix values n two ) ”
  &&  “ (CanonicalInteriorOneRunPrefix values i_2 blocks_2 ) ”
  &&  “ (JointPairBlockPrefix values i_2 sad two blocks_2 ) ”
  &&  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2 ) ”
  &&  “ (0 <= sad) ”
  &&  “ (sad < n) ”
  &&  “ (0 <= two) ”
  &&  “ ((2 * two ) <= n) ”
  &&  ((( &( "i" ) )) # Int  |-> i_2)
  **  (Int64Array.full a n values )
  **  (IntArray.seg ones 0 oc blocks_2 )
  **  (IntArray.undef_seg ones oc n ))
  ||
  (EX (blocks_2: (@list Z))  (i_3: Z) ,
  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (allone = 0) ”
  &&  “ (AllOnePrefix values n allone ) ”
  &&  “ (ones <> 0) ”
  &&  “ (0 <= i_3) ”
  &&  “ (i_3 <= n) ”
  &&  “ (0 <= oc) ”
  &&  “ (oc <= i_3) ”
  &&  “ (((@Zlength Z) (blocks_2)) = oc) ”
  &&  “ ((Znth i_3 values 0) <> 1) ”
  &&  “ (CoprimeEdgePrefixCount values (n - 1 ) sad ) ”
  &&  “ (PairSavingsPrefix values n two ) ”
  &&  “ (CanonicalInteriorOneRunPrefix values i_3 blocks_2 ) ”
  &&  “ (JointPairBlockPrefix values i_3 sad two blocks_2 ) ”
  &&  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2 ) ”
  &&  “ (0 <= sad) ”
  &&  “ (sad < n) ”
  &&  “ (0 <= two) ”
  &&  “ ((2 * two ) <= n) ”
  &&  ((( &( "i" ) )) # Int  |-> i_3)
  **  (Int64Array.full a n values )
  **  (IntArray.seg ones 0 oc blocks_2 )
  **  (IntArray.undef_seg ones oc n ))
  ||
  (EX (blocks_2: (@list Z)) ,
  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (allone = 0) ”
  &&  “ (AllOnePrefix values n allone ) ”
  &&  “ (ones <> 0) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= n) ”
  &&  “ (0 <= oc) ”
  &&  “ (oc <= n) ”
  &&  “ (((@Zlength Z) (blocks_2)) = oc) ”
  &&  “ (CoprimeEdgePrefixCount values (n - 1 ) sad ) ”
  &&  “ (PairSavingsPrefix values n two ) ”
  &&  “ (CanonicalInteriorOneRunPrefix values n blocks_2 ) ”
  &&  “ (JointPairBlockPrefix values n sad two blocks_2 ) ”
  &&  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2 ) ”
  &&  “ (0 <= sad) ”
  &&  “ (sad < n) ”
  &&  “ (0 <= two) ”
  &&  “ ((2 * two ) <= n) ”
  &&  ((( &( "i" ) )) # Int  |-> n)
  **  (Int64Array.full a n values )
  **  (IntArray.seg ones 0 oc blocks_2 )
  **  (IntArray.undef_seg ones oc n ))
  ||
  (EX (blocks_2: (@list Z))  (i_4: Z) ,
  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (allone = 0) ”
  &&  “ (AllOnePrefix values n allone ) ”
  &&  “ (ones <> 0) ”
  &&  “ (0 <= i_4) ”
  &&  “ (i_4 <= n) ”
  &&  “ (0 <= oc) ”
  &&  “ (oc <= i_4) ”
  &&  “ (((@Zlength Z) (blocks_2)) = oc) ”
  &&  “ (i_4 = 0) ”
  &&  “ (CoprimeEdgePrefixCount values (n - 1 ) sad ) ”
  &&  “ (PairSavingsPrefix values n two ) ”
  &&  “ (CanonicalInteriorOneRunPrefix values i_4 blocks_2 ) ”
  &&  “ (JointPairBlockPrefix values i_4 sad two blocks_2 ) ”
  &&  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2 ) ”
  &&  “ (0 <= sad) ”
  &&  “ (sad < n) ”
  &&  “ (0 <= two) ”
  &&  “ ((2 * two ) <= n) ”
  &&  ((( &( "i" ) )) # Int  |-> i_4)
  **  (Int64Array.full a n values )
  **  (IntArray.seg ones 0 oc blocks_2 )
  **  (IntArray.undef_seg ones oc n ))
.

Definition solver_entail_wit_13_5 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (blocks: (@list Z)) (allone: Z) (ones: Z) (l: Z) (i: Z) (oc: Z) (sad: Z) (two: Z)  (PreH1 : (l <= 0)) (PreH2 : (i >= n)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH8 : (allone = 0)) (PreH9 : (AllOnePrefix values n allone )) (PreH10 : (ones <> 0)) (PreH11 : (0 <= l)) (PreH12 : (l <= i)) (PreH13 : (i <= n)) (PreH14 : (0 <= oc)) (PreH15 : (oc <= l)) (PreH16 : (((@Zlength Z) (blocks)) = oc)) (PreH17 : ((Znth (l - 1 ) values 0) <> 1)) (PreH18 : ((Znth l values 0) = 1)) (PreH19 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH20 : (PairSavingsPrefix values n two )) (PreH21 : (CanonicalOneRunScanState values l i blocks )) (PreH22 : (JointPairBlockPrefix values l sad two blocks )) (PreH23 : (CanonicalExamBlockCollectionCertificate values sad two blocks )) (PreH24 : (0 <= sad)) (PreH25 : (sad < n)) (PreH26 : (0 <= two)) (PreH27 : ((2 * two ) <= n)),
  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full a n values )
  **  (IntArray.seg ones 0 oc blocks )
  **  (IntArray.undef_seg ones oc n )
|--
  (EX (blocks_2: (@list Z))  (i_2: Z) ,
  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (allone = 0) ”
  &&  “ (AllOnePrefix values n allone ) ”
  &&  “ (ones <> 0) ”
  &&  “ (0 <= i_2) ”
  &&  “ (i_2 <= n) ”
  &&  “ (0 <= oc) ”
  &&  “ (oc <= i_2) ”
  &&  “ (((@Zlength Z) (blocks_2)) = oc) ”
  &&  “ ((Znth (i_2 - 1 ) values 0) <> 1) ”
  &&  “ (CoprimeEdgePrefixCount values (n - 1 ) sad ) ”
  &&  “ (PairSavingsPrefix values n two ) ”
  &&  “ (CanonicalInteriorOneRunPrefix values i_2 blocks_2 ) ”
  &&  “ (JointPairBlockPrefix values i_2 sad two blocks_2 ) ”
  &&  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2 ) ”
  &&  “ (0 <= sad) ”
  &&  “ (sad < n) ”
  &&  “ (0 <= two) ”
  &&  “ ((2 * two ) <= n) ”
  &&  ((( &( "i" ) )) # Int  |-> i_2)
  **  (Int64Array.full a n values )
  **  (IntArray.seg ones 0 oc blocks_2 )
  **  (IntArray.undef_seg ones oc n ))
  ||
  (EX (blocks_2: (@list Z))  (i_3: Z) ,
  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (allone = 0) ”
  &&  “ (AllOnePrefix values n allone ) ”
  &&  “ (ones <> 0) ”
  &&  “ (0 <= i_3) ”
  &&  “ (i_3 <= n) ”
  &&  “ (0 <= oc) ”
  &&  “ (oc <= i_3) ”
  &&  “ (((@Zlength Z) (blocks_2)) = oc) ”
  &&  “ ((Znth i_3 values 0) <> 1) ”
  &&  “ (CoprimeEdgePrefixCount values (n - 1 ) sad ) ”
  &&  “ (PairSavingsPrefix values n two ) ”
  &&  “ (CanonicalInteriorOneRunPrefix values i_3 blocks_2 ) ”
  &&  “ (JointPairBlockPrefix values i_3 sad two blocks_2 ) ”
  &&  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2 ) ”
  &&  “ (0 <= sad) ”
  &&  “ (sad < n) ”
  &&  “ (0 <= two) ”
  &&  “ ((2 * two ) <= n) ”
  &&  ((( &( "i" ) )) # Int  |-> i_3)
  **  (Int64Array.full a n values )
  **  (IntArray.seg ones 0 oc blocks_2 )
  **  (IntArray.undef_seg ones oc n ))
  ||
  (EX (blocks_2: (@list Z)) ,
  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (allone = 0) ”
  &&  “ (AllOnePrefix values n allone ) ”
  &&  “ (ones <> 0) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= n) ”
  &&  “ (0 <= oc) ”
  &&  “ (oc <= n) ”
  &&  “ (((@Zlength Z) (blocks_2)) = oc) ”
  &&  “ (CoprimeEdgePrefixCount values (n - 1 ) sad ) ”
  &&  “ (PairSavingsPrefix values n two ) ”
  &&  “ (CanonicalInteriorOneRunPrefix values n blocks_2 ) ”
  &&  “ (JointPairBlockPrefix values n sad two blocks_2 ) ”
  &&  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2 ) ”
  &&  “ (0 <= sad) ”
  &&  “ (sad < n) ”
  &&  “ (0 <= two) ”
  &&  “ ((2 * two ) <= n) ”
  &&  ((( &( "i" ) )) # Int  |-> n)
  **  (Int64Array.full a n values )
  **  (IntArray.seg ones 0 oc blocks_2 )
  **  (IntArray.undef_seg ones oc n ))
  ||
  (EX (blocks_2: (@list Z))  (i_4: Z) ,
  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (allone = 0) ”
  &&  “ (AllOnePrefix values n allone ) ”
  &&  “ (ones <> 0) ”
  &&  “ (0 <= i_4) ”
  &&  “ (i_4 <= n) ”
  &&  “ (0 <= oc) ”
  &&  “ (oc <= i_4) ”
  &&  “ (((@Zlength Z) (blocks_2)) = oc) ”
  &&  “ (i_4 = 0) ”
  &&  “ (CoprimeEdgePrefixCount values (n - 1 ) sad ) ”
  &&  “ (PairSavingsPrefix values n two ) ”
  &&  “ (CanonicalInteriorOneRunPrefix values i_4 blocks_2 ) ”
  &&  “ (JointPairBlockPrefix values i_4 sad two blocks_2 ) ”
  &&  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2 ) ”
  &&  “ (0 <= sad) ”
  &&  “ (sad < n) ”
  &&  “ (0 <= two) ”
  &&  “ ((2 * two ) <= n) ”
  &&  ((( &( "i" ) )) # Int  |-> i_4)
  **  (Int64Array.full a n values )
  **  (IntArray.seg ones 0 oc blocks_2 )
  **  (IntArray.undef_seg ones oc n ))
.

Definition solver_entail_wit_13_6 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (blocks: (@list Z)) (allone: Z) (ones: Z) (l: Z) (i: Z) (oc: Z) (sad: Z) (two: Z)  (PreH1 : (i >= n)) (PreH2 : (l > 0)) (PreH3 : (i >= n)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : (1 <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 100000)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH9 : (allone = 0)) (PreH10 : (AllOnePrefix values n allone )) (PreH11 : (ones <> 0)) (PreH12 : (0 <= l)) (PreH13 : (l <= i)) (PreH14 : (i <= n)) (PreH15 : (0 <= oc)) (PreH16 : (oc <= l)) (PreH17 : (((@Zlength Z) (blocks)) = oc)) (PreH18 : ((Znth (l - 1 ) values 0) <> 1)) (PreH19 : ((Znth l values 0) = 1)) (PreH20 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH21 : (PairSavingsPrefix values n two )) (PreH22 : (CanonicalOneRunScanState values l i blocks )) (PreH23 : (JointPairBlockPrefix values l sad two blocks )) (PreH24 : (CanonicalExamBlockCollectionCertificate values sad two blocks )) (PreH25 : (0 <= sad)) (PreH26 : (sad < n)) (PreH27 : (0 <= two)) (PreH28 : ((2 * two ) <= n)),
  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full a n values )
  **  (IntArray.seg ones 0 oc blocks )
  **  (IntArray.undef_seg ones oc n )
|--
  (EX (blocks_2: (@list Z))  (i_2: Z) ,
  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (allone = 0) ”
  &&  “ (AllOnePrefix values n allone ) ”
  &&  “ (ones <> 0) ”
  &&  “ (0 <= i_2) ”
  &&  “ (i_2 <= n) ”
  &&  “ (0 <= oc) ”
  &&  “ (oc <= i_2) ”
  &&  “ (((@Zlength Z) (blocks_2)) = oc) ”
  &&  “ ((Znth (i_2 - 1 ) values 0) <> 1) ”
  &&  “ (CoprimeEdgePrefixCount values (n - 1 ) sad ) ”
  &&  “ (PairSavingsPrefix values n two ) ”
  &&  “ (CanonicalInteriorOneRunPrefix values i_2 blocks_2 ) ”
  &&  “ (JointPairBlockPrefix values i_2 sad two blocks_2 ) ”
  &&  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2 ) ”
  &&  “ (0 <= sad) ”
  &&  “ (sad < n) ”
  &&  “ (0 <= two) ”
  &&  “ ((2 * two ) <= n) ”
  &&  ((( &( "i" ) )) # Int  |-> i_2)
  **  (Int64Array.full a n values )
  **  (IntArray.seg ones 0 oc blocks_2 )
  **  (IntArray.undef_seg ones oc n ))
  ||
  (EX (blocks_2: (@list Z))  (i_3: Z) ,
  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (allone = 0) ”
  &&  “ (AllOnePrefix values n allone ) ”
  &&  “ (ones <> 0) ”
  &&  “ (0 <= i_3) ”
  &&  “ (i_3 <= n) ”
  &&  “ (0 <= oc) ”
  &&  “ (oc <= i_3) ”
  &&  “ (((@Zlength Z) (blocks_2)) = oc) ”
  &&  “ ((Znth i_3 values 0) <> 1) ”
  &&  “ (CoprimeEdgePrefixCount values (n - 1 ) sad ) ”
  &&  “ (PairSavingsPrefix values n two ) ”
  &&  “ (CanonicalInteriorOneRunPrefix values i_3 blocks_2 ) ”
  &&  “ (JointPairBlockPrefix values i_3 sad two blocks_2 ) ”
  &&  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2 ) ”
  &&  “ (0 <= sad) ”
  &&  “ (sad < n) ”
  &&  “ (0 <= two) ”
  &&  “ ((2 * two ) <= n) ”
  &&  ((( &( "i" ) )) # Int  |-> i_3)
  **  (Int64Array.full a n values )
  **  (IntArray.seg ones 0 oc blocks_2 )
  **  (IntArray.undef_seg ones oc n ))
  ||
  (EX (blocks_2: (@list Z)) ,
  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (allone = 0) ”
  &&  “ (AllOnePrefix values n allone ) ”
  &&  “ (ones <> 0) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= n) ”
  &&  “ (0 <= oc) ”
  &&  “ (oc <= n) ”
  &&  “ (((@Zlength Z) (blocks_2)) = oc) ”
  &&  “ (CoprimeEdgePrefixCount values (n - 1 ) sad ) ”
  &&  “ (PairSavingsPrefix values n two ) ”
  &&  “ (CanonicalInteriorOneRunPrefix values n blocks_2 ) ”
  &&  “ (JointPairBlockPrefix values n sad two blocks_2 ) ”
  &&  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2 ) ”
  &&  “ (0 <= sad) ”
  &&  “ (sad < n) ”
  &&  “ (0 <= two) ”
  &&  “ ((2 * two ) <= n) ”
  &&  ((( &( "i" ) )) # Int  |-> n)
  **  (Int64Array.full a n values )
  **  (IntArray.seg ones 0 oc blocks_2 )
  **  (IntArray.undef_seg ones oc n ))
  ||
  (EX (blocks_2: (@list Z))  (i_4: Z) ,
  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (allone = 0) ”
  &&  “ (AllOnePrefix values n allone ) ”
  &&  “ (ones <> 0) ”
  &&  “ (0 <= i_4) ”
  &&  “ (i_4 <= n) ”
  &&  “ (0 <= oc) ”
  &&  “ (oc <= i_4) ”
  &&  “ (((@Zlength Z) (blocks_2)) = oc) ”
  &&  “ (i_4 = 0) ”
  &&  “ (CoprimeEdgePrefixCount values (n - 1 ) sad ) ”
  &&  “ (PairSavingsPrefix values n two ) ”
  &&  “ (CanonicalInteriorOneRunPrefix values i_4 blocks_2 ) ”
  &&  “ (JointPairBlockPrefix values i_4 sad two blocks_2 ) ”
  &&  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2 ) ”
  &&  “ (0 <= sad) ”
  &&  “ (sad < n) ”
  &&  “ (0 <= two) ”
  &&  “ ((2 * two ) <= n) ”
  &&  ((( &( "i" ) )) # Int  |-> i_4)
  **  (Int64Array.full a n values )
  **  (IntArray.seg ones 0 oc blocks_2 )
  **  (IntArray.undef_seg ones oc n ))
.

Definition solver_entail_wit_13_7 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (blocks: (@list Z)) (allone: Z) (ones: Z) (i: Z) (oc: Z) (sad: Z) (two: Z)  (PreH1 : ((Znth i values 0) <> 1)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH8 : (allone = 0)) (PreH9 : (AllOnePrefix values n allone )) (PreH10 : (ones <> 0)) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (0 <= oc)) (PreH14 : (oc <= i)) (PreH15 : (((@Zlength Z) (blocks)) = oc)) (PreH16 : ((Znth (i - 1 ) values 0) <> 1)) (PreH17 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH18 : (PairSavingsPrefix values n two )) (PreH19 : (CanonicalInteriorOneRunPrefix values i blocks )) (PreH20 : (JointPairBlockPrefix values i sad two blocks )) (PreH21 : (CanonicalExamBlockCollectionCertificate values sad two blocks )) (PreH22 : (0 <= sad)) (PreH23 : (sad < n)) (PreH24 : (0 <= two)) (PreH25 : ((2 * two ) <= n)),
  (Int64Array.full a n values )
  **  ((( &( "i" ) )) # Int  |-> (i + 1 ))
  **  (IntArray.seg ones 0 oc blocks )
  **  (IntArray.undef_seg ones oc n )
|--
  (EX (blocks_2: (@list Z))  (i_2: Z) ,
  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (allone = 0) ”
  &&  “ (AllOnePrefix values n allone ) ”
  &&  “ (ones <> 0) ”
  &&  “ (0 <= i_2) ”
  &&  “ (i_2 <= n) ”
  &&  “ (0 <= oc) ”
  &&  “ (oc <= i_2) ”
  &&  “ (((@Zlength Z) (blocks_2)) = oc) ”
  &&  “ ((Znth (i_2 - 1 ) values 0) <> 1) ”
  &&  “ (CoprimeEdgePrefixCount values (n - 1 ) sad ) ”
  &&  “ (PairSavingsPrefix values n two ) ”
  &&  “ (CanonicalInteriorOneRunPrefix values i_2 blocks_2 ) ”
  &&  “ (JointPairBlockPrefix values i_2 sad two blocks_2 ) ”
  &&  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2 ) ”
  &&  “ (0 <= sad) ”
  &&  “ (sad < n) ”
  &&  “ (0 <= two) ”
  &&  “ ((2 * two ) <= n) ”
  &&  ((( &( "i" ) )) # Int  |-> i_2)
  **  (Int64Array.full a n values )
  **  (IntArray.seg ones 0 oc blocks_2 )
  **  (IntArray.undef_seg ones oc n ))
  ||
  (EX (blocks_2: (@list Z))  (i_3: Z) ,
  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (allone = 0) ”
  &&  “ (AllOnePrefix values n allone ) ”
  &&  “ (ones <> 0) ”
  &&  “ (0 <= i_3) ”
  &&  “ (i_3 <= n) ”
  &&  “ (0 <= oc) ”
  &&  “ (oc <= i_3) ”
  &&  “ (((@Zlength Z) (blocks_2)) = oc) ”
  &&  “ ((Znth i_3 values 0) <> 1) ”
  &&  “ (CoprimeEdgePrefixCount values (n - 1 ) sad ) ”
  &&  “ (PairSavingsPrefix values n two ) ”
  &&  “ (CanonicalInteriorOneRunPrefix values i_3 blocks_2 ) ”
  &&  “ (JointPairBlockPrefix values i_3 sad two blocks_2 ) ”
  &&  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2 ) ”
  &&  “ (0 <= sad) ”
  &&  “ (sad < n) ”
  &&  “ (0 <= two) ”
  &&  “ ((2 * two ) <= n) ”
  &&  ((( &( "i" ) )) # Int  |-> i_3)
  **  (Int64Array.full a n values )
  **  (IntArray.seg ones 0 oc blocks_2 )
  **  (IntArray.undef_seg ones oc n ))
  ||
  (EX (blocks_2: (@list Z)) ,
  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (allone = 0) ”
  &&  “ (AllOnePrefix values n allone ) ”
  &&  “ (ones <> 0) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= n) ”
  &&  “ (0 <= oc) ”
  &&  “ (oc <= n) ”
  &&  “ (((@Zlength Z) (blocks_2)) = oc) ”
  &&  “ (CoprimeEdgePrefixCount values (n - 1 ) sad ) ”
  &&  “ (PairSavingsPrefix values n two ) ”
  &&  “ (CanonicalInteriorOneRunPrefix values n blocks_2 ) ”
  &&  “ (JointPairBlockPrefix values n sad two blocks_2 ) ”
  &&  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2 ) ”
  &&  “ (0 <= sad) ”
  &&  “ (sad < n) ”
  &&  “ (0 <= two) ”
  &&  “ ((2 * two ) <= n) ”
  &&  ((( &( "i" ) )) # Int  |-> n)
  **  (Int64Array.full a n values )
  **  (IntArray.seg ones 0 oc blocks_2 )
  **  (IntArray.undef_seg ones oc n ))
  ||
  (EX (blocks_2: (@list Z))  (i_4: Z) ,
  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (allone = 0) ”
  &&  “ (AllOnePrefix values n allone ) ”
  &&  “ (ones <> 0) ”
  &&  “ (0 <= i_4) ”
  &&  “ (i_4 <= n) ”
  &&  “ (0 <= oc) ”
  &&  “ (oc <= i_4) ”
  &&  “ (((@Zlength Z) (blocks_2)) = oc) ”
  &&  “ (i_4 = 0) ”
  &&  “ (CoprimeEdgePrefixCount values (n - 1 ) sad ) ”
  &&  “ (PairSavingsPrefix values n two ) ”
  &&  “ (CanonicalInteriorOneRunPrefix values i_4 blocks_2 ) ”
  &&  “ (JointPairBlockPrefix values i_4 sad two blocks_2 ) ”
  &&  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2 ) ”
  &&  “ (0 <= sad) ”
  &&  “ (sad < n) ”
  &&  “ (0 <= two) ”
  &&  “ ((2 * two ) <= n) ”
  &&  ((( &( "i" ) )) # Int  |-> i_4)
  **  (Int64Array.full a n values )
  **  (IntArray.seg ones 0 oc blocks_2 )
  **  (IntArray.undef_seg ones oc n ))
.

Definition solver_entail_wit_13_8 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (blocks: (@list Z)) (allone: Z) (ones: Z) (i: Z) (oc: Z) (sad: Z) (two: Z)  (PreH1 : ((Znth i values 0) <> 1)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH8 : (allone = 0)) (PreH9 : (AllOnePrefix values n allone )) (PreH10 : (ones <> 0)) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (0 <= oc)) (PreH14 : (oc <= i)) (PreH15 : (((@Zlength Z) (blocks)) = oc)) (PreH16 : ((Znth i values 0) <> 1)) (PreH17 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH18 : (PairSavingsPrefix values n two )) (PreH19 : (CanonicalInteriorOneRunPrefix values i blocks )) (PreH20 : (JointPairBlockPrefix values i sad two blocks )) (PreH21 : (CanonicalExamBlockCollectionCertificate values sad two blocks )) (PreH22 : (0 <= sad)) (PreH23 : (sad < n)) (PreH24 : (0 <= two)) (PreH25 : ((2 * two ) <= n)),
  (Int64Array.full a n values )
  **  ((( &( "i" ) )) # Int  |-> (i + 1 ))
  **  (IntArray.seg ones 0 oc blocks )
  **  (IntArray.undef_seg ones oc n )
|--
  (EX (blocks_2: (@list Z))  (i_2: Z) ,
  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (allone = 0) ”
  &&  “ (AllOnePrefix values n allone ) ”
  &&  “ (ones <> 0) ”
  &&  “ (0 <= i_2) ”
  &&  “ (i_2 <= n) ”
  &&  “ (0 <= oc) ”
  &&  “ (oc <= i_2) ”
  &&  “ (((@Zlength Z) (blocks_2)) = oc) ”
  &&  “ ((Znth (i_2 - 1 ) values 0) <> 1) ”
  &&  “ (CoprimeEdgePrefixCount values (n - 1 ) sad ) ”
  &&  “ (PairSavingsPrefix values n two ) ”
  &&  “ (CanonicalInteriorOneRunPrefix values i_2 blocks_2 ) ”
  &&  “ (JointPairBlockPrefix values i_2 sad two blocks_2 ) ”
  &&  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2 ) ”
  &&  “ (0 <= sad) ”
  &&  “ (sad < n) ”
  &&  “ (0 <= two) ”
  &&  “ ((2 * two ) <= n) ”
  &&  ((( &( "i" ) )) # Int  |-> i_2)
  **  (Int64Array.full a n values )
  **  (IntArray.seg ones 0 oc blocks_2 )
  **  (IntArray.undef_seg ones oc n ))
  ||
  (EX (blocks_2: (@list Z))  (i_3: Z) ,
  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (allone = 0) ”
  &&  “ (AllOnePrefix values n allone ) ”
  &&  “ (ones <> 0) ”
  &&  “ (0 <= i_3) ”
  &&  “ (i_3 <= n) ”
  &&  “ (0 <= oc) ”
  &&  “ (oc <= i_3) ”
  &&  “ (((@Zlength Z) (blocks_2)) = oc) ”
  &&  “ ((Znth i_3 values 0) <> 1) ”
  &&  “ (CoprimeEdgePrefixCount values (n - 1 ) sad ) ”
  &&  “ (PairSavingsPrefix values n two ) ”
  &&  “ (CanonicalInteriorOneRunPrefix values i_3 blocks_2 ) ”
  &&  “ (JointPairBlockPrefix values i_3 sad two blocks_2 ) ”
  &&  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2 ) ”
  &&  “ (0 <= sad) ”
  &&  “ (sad < n) ”
  &&  “ (0 <= two) ”
  &&  “ ((2 * two ) <= n) ”
  &&  ((( &( "i" ) )) # Int  |-> i_3)
  **  (Int64Array.full a n values )
  **  (IntArray.seg ones 0 oc blocks_2 )
  **  (IntArray.undef_seg ones oc n ))
  ||
  (EX (blocks_2: (@list Z)) ,
  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (allone = 0) ”
  &&  “ (AllOnePrefix values n allone ) ”
  &&  “ (ones <> 0) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= n) ”
  &&  “ (0 <= oc) ”
  &&  “ (oc <= n) ”
  &&  “ (((@Zlength Z) (blocks_2)) = oc) ”
  &&  “ (CoprimeEdgePrefixCount values (n - 1 ) sad ) ”
  &&  “ (PairSavingsPrefix values n two ) ”
  &&  “ (CanonicalInteriorOneRunPrefix values n blocks_2 ) ”
  &&  “ (JointPairBlockPrefix values n sad two blocks_2 ) ”
  &&  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2 ) ”
  &&  “ (0 <= sad) ”
  &&  “ (sad < n) ”
  &&  “ (0 <= two) ”
  &&  “ ((2 * two ) <= n) ”
  &&  ((( &( "i" ) )) # Int  |-> n)
  **  (Int64Array.full a n values )
  **  (IntArray.seg ones 0 oc blocks_2 )
  **  (IntArray.undef_seg ones oc n ))
  ||
  (EX (blocks_2: (@list Z))  (i_4: Z) ,
  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (allone = 0) ”
  &&  “ (AllOnePrefix values n allone ) ”
  &&  “ (ones <> 0) ”
  &&  “ (0 <= i_4) ”
  &&  “ (i_4 <= n) ”
  &&  “ (0 <= oc) ”
  &&  “ (oc <= i_4) ”
  &&  “ (((@Zlength Z) (blocks_2)) = oc) ”
  &&  “ (i_4 = 0) ”
  &&  “ (CoprimeEdgePrefixCount values (n - 1 ) sad ) ”
  &&  “ (PairSavingsPrefix values n two ) ”
  &&  “ (CanonicalInteriorOneRunPrefix values i_4 blocks_2 ) ”
  &&  “ (JointPairBlockPrefix values i_4 sad two blocks_2 ) ”
  &&  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2 ) ”
  &&  “ (0 <= sad) ”
  &&  “ (sad < n) ”
  &&  “ (0 <= two) ”
  &&  “ ((2 * two ) <= n) ”
  &&  ((( &( "i" ) )) # Int  |-> i_4)
  **  (Int64Array.full a n values )
  **  (IntArray.seg ones 0 oc blocks_2 )
  **  (IntArray.undef_seg ones oc n ))
.

Definition solver_entail_wit_13_9 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (blocks: (@list Z)) (allone: Z) (ones: Z) (i: Z) (oc: Z) (sad: Z) (two: Z)  (PreH1 : ((Znth i values 0) <> 1)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH8 : (allone = 0)) (PreH9 : (AllOnePrefix values n allone )) (PreH10 : (ones <> 0)) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (0 <= oc)) (PreH14 : (oc <= i)) (PreH15 : (((@Zlength Z) (blocks)) = oc)) (PreH16 : (i = 0)) (PreH17 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH18 : (PairSavingsPrefix values n two )) (PreH19 : (CanonicalInteriorOneRunPrefix values i blocks )) (PreH20 : (JointPairBlockPrefix values i sad two blocks )) (PreH21 : (CanonicalExamBlockCollectionCertificate values sad two blocks )) (PreH22 : (0 <= sad)) (PreH23 : (sad < n)) (PreH24 : (0 <= two)) (PreH25 : ((2 * two ) <= n)),
  (Int64Array.full a n values )
  **  ((( &( "i" ) )) # Int  |-> (i + 1 ))
  **  (IntArray.seg ones 0 oc blocks )
  **  (IntArray.undef_seg ones oc n )
|--
  (EX (blocks_2: (@list Z))  (i_2: Z) ,
  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (allone = 0) ”
  &&  “ (AllOnePrefix values n allone ) ”
  &&  “ (ones <> 0) ”
  &&  “ (0 <= i_2) ”
  &&  “ (i_2 <= n) ”
  &&  “ (0 <= oc) ”
  &&  “ (oc <= i_2) ”
  &&  “ (((@Zlength Z) (blocks_2)) = oc) ”
  &&  “ ((Znth (i_2 - 1 ) values 0) <> 1) ”
  &&  “ (CoprimeEdgePrefixCount values (n - 1 ) sad ) ”
  &&  “ (PairSavingsPrefix values n two ) ”
  &&  “ (CanonicalInteriorOneRunPrefix values i_2 blocks_2 ) ”
  &&  “ (JointPairBlockPrefix values i_2 sad two blocks_2 ) ”
  &&  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2 ) ”
  &&  “ (0 <= sad) ”
  &&  “ (sad < n) ”
  &&  “ (0 <= two) ”
  &&  “ ((2 * two ) <= n) ”
  &&  ((( &( "i" ) )) # Int  |-> i_2)
  **  (Int64Array.full a n values )
  **  (IntArray.seg ones 0 oc blocks_2 )
  **  (IntArray.undef_seg ones oc n ))
  ||
  (EX (blocks_2: (@list Z))  (i_3: Z) ,
  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (allone = 0) ”
  &&  “ (AllOnePrefix values n allone ) ”
  &&  “ (ones <> 0) ”
  &&  “ (0 <= i_3) ”
  &&  “ (i_3 <= n) ”
  &&  “ (0 <= oc) ”
  &&  “ (oc <= i_3) ”
  &&  “ (((@Zlength Z) (blocks_2)) = oc) ”
  &&  “ ((Znth i_3 values 0) <> 1) ”
  &&  “ (CoprimeEdgePrefixCount values (n - 1 ) sad ) ”
  &&  “ (PairSavingsPrefix values n two ) ”
  &&  “ (CanonicalInteriorOneRunPrefix values i_3 blocks_2 ) ”
  &&  “ (JointPairBlockPrefix values i_3 sad two blocks_2 ) ”
  &&  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2 ) ”
  &&  “ (0 <= sad) ”
  &&  “ (sad < n) ”
  &&  “ (0 <= two) ”
  &&  “ ((2 * two ) <= n) ”
  &&  ((( &( "i" ) )) # Int  |-> i_3)
  **  (Int64Array.full a n values )
  **  (IntArray.seg ones 0 oc blocks_2 )
  **  (IntArray.undef_seg ones oc n ))
  ||
  (EX (blocks_2: (@list Z)) ,
  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (allone = 0) ”
  &&  “ (AllOnePrefix values n allone ) ”
  &&  “ (ones <> 0) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= n) ”
  &&  “ (0 <= oc) ”
  &&  “ (oc <= n) ”
  &&  “ (((@Zlength Z) (blocks_2)) = oc) ”
  &&  “ (CoprimeEdgePrefixCount values (n - 1 ) sad ) ”
  &&  “ (PairSavingsPrefix values n two ) ”
  &&  “ (CanonicalInteriorOneRunPrefix values n blocks_2 ) ”
  &&  “ (JointPairBlockPrefix values n sad two blocks_2 ) ”
  &&  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2 ) ”
  &&  “ (0 <= sad) ”
  &&  “ (sad < n) ”
  &&  “ (0 <= two) ”
  &&  “ ((2 * two ) <= n) ”
  &&  ((( &( "i" ) )) # Int  |-> n)
  **  (Int64Array.full a n values )
  **  (IntArray.seg ones 0 oc blocks_2 )
  **  (IntArray.undef_seg ones oc n ))
  ||
  (EX (blocks_2: (@list Z))  (i_4: Z) ,
  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (allone = 0) ”
  &&  “ (AllOnePrefix values n allone ) ”
  &&  “ (ones <> 0) ”
  &&  “ (0 <= i_4) ”
  &&  “ (i_4 <= n) ”
  &&  “ (0 <= oc) ”
  &&  “ (oc <= i_4) ”
  &&  “ (((@Zlength Z) (blocks_2)) = oc) ”
  &&  “ (i_4 = 0) ”
  &&  “ (CoprimeEdgePrefixCount values (n - 1 ) sad ) ”
  &&  “ (PairSavingsPrefix values n two ) ”
  &&  “ (CanonicalInteriorOneRunPrefix values i_4 blocks_2 ) ”
  &&  “ (JointPairBlockPrefix values i_4 sad two blocks_2 ) ”
  &&  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2 ) ”
  &&  “ (0 <= sad) ”
  &&  “ (sad < n) ”
  &&  “ (0 <= two) ”
  &&  “ ((2 * two ) <= n) ”
  &&  ((( &( "i" ) )) # Int  |-> i_4)
  **  (Int64Array.full a n values )
  **  (IntArray.seg ones 0 oc blocks_2 )
  **  (IntArray.undef_seg ones oc n ))
.

Definition solver_entail_wit_14_1 :=
(
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (blocks: (@list Z)) (allone: Z) (ones: Z) (i: Z) (oc: Z) (sad: Z) (two: Z)  (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Z) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH7 : (allone = 0)) (PreH8 : (AllOnePrefix values n allone )) (PreH9 : (ones <> 0)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (0 <= oc)) (PreH13 : (oc <= i)) (PreH14 : (((@Zlength Z) (blocks)) = oc)) (PreH15 : ((Znth (i - 1 ) values 0) <> 1)) (PreH16 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH17 : (PairSavingsPrefix values n two )) (PreH18 : (CanonicalInteriorOneRunPrefix values i blocks )) (PreH19 : (JointPairBlockPrefix values i sad two blocks )) (PreH20 : (CanonicalExamBlockCollectionCertificate values sad two blocks )) (PreH21 : (0 <= sad)) (PreH22 : (sad < n)) (PreH23 : (0 <= two)) (PreH24 : ((2 * two ) <= n)),
  (Int64Array.full a n values )
  **  (IntArray.seg ones 0 oc blocks )
  **  (IntArray.undef_seg ones oc n )
|--
  EX (blocks_2: (@list Z)) ,
  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (allone = 0) ”
  &&  “ (AllOnePrefix values n allone ) ”
  &&  “ (ones <> 0) ”
  &&  “ (0 <= oc) ”
  &&  “ (oc <= n) ”
  &&  “ (((@Zlength Z) (blocks_2)) = oc) ”
  &&  “ (CoprimeEdgePrefixCount values (n - 1 ) sad ) ”
  &&  “ (PairSavingsPrefix values n two ) ”
  &&  “ (CanonicalInteriorOneRunPrefix values n blocks_2 ) ”
  &&  “ (JointPairBlockPrefix values n sad two blocks_2 ) ”
  &&  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2 ) ”
  &&  “ (ExamJointOptimizationCertificate values sad two blocks_2 ) ”
  &&  “ (ExamOptimizationSummary values sad two blocks_2 ) ”
  &&  “ (OptimizationSafetyBounds sad two blocks_2 ) ”
  &&  “ (0 <= sad) ”
  &&  “ (sad < n) ”
  &&  “ (0 <= two) ”
  &&  “ ((2 * two ) <= n) ”
  &&  (Int64Array.full a n values )
  **  (IntArray.seg ones 0 oc blocks_2 )
  **  (IntArray.undef_seg ones oc n )
) \/
(
forall (values: (@list Z)) (n: Z) (k: Z) (blocks: (@list Z)) (allone: Z) (ones: Z) (i: Z) (oc: Z) (sad: Z) (two: Z)  (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Z) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH7 : (allone = 0)) (PreH8 : (AllOnePrefix values n allone )) (PreH9 : (ones <> 0)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (0 <= oc)) (PreH13 : (oc <= i)) (PreH14 : (((@Zlength Z) (blocks)) = oc)) (PreH15 : ((Znth (i - 1 ) values 0) <> 1)) (PreH16 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH17 : (PairSavingsPrefix values n two )) (PreH18 : (CanonicalInteriorOneRunPrefix values i blocks )) (PreH19 : (JointPairBlockPrefix values i sad two blocks )) (PreH20 : (CanonicalExamBlockCollectionCertificate values sad two blocks )) (PreH21 : (0 <= sad)) (PreH22 : (sad < n)) (PreH23 : (0 <= two)) (PreH24 : ((2 * two ) <= n)),
  TT && emp 
|--
  “ (OptimizationSafetyBounds sad two blocks ) ”
  &&  “ (ExamOptimizationSummary values sad two blocks ) ”
  &&  “ (ExamJointOptimizationCertificate values sad two blocks ) ”
  &&  “ (JointPairBlockPrefix values n sad two blocks ) ”
  &&  “ (CanonicalInteriorOneRunPrefix values n blocks ) ”
  &&  emp
).

Definition solver_entail_wit_14_1_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (k: Z) (blocks: (@list Z)) (allone: Z) (ones: Z) (i: Z) (oc: Z) (sad: Z) (two: Z)  (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Z) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH7 : (allone = 0)) (PreH8 : (AllOnePrefix values n allone )) (PreH9 : (ones <> 0)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (0 <= oc)) (PreH13 : (oc <= i)) (PreH14 : (((@Zlength Z) (blocks)) = oc)) (PreH15 : ((Znth (i - 1 ) values 0) <> 1)) (PreH16 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH17 : (PairSavingsPrefix values n two )) (PreH18 : (CanonicalInteriorOneRunPrefix values i blocks )) (PreH19 : (JointPairBlockPrefix values i sad two blocks )) (PreH20 : (CanonicalExamBlockCollectionCertificate values sad two blocks )) (PreH21 : (0 <= sad)) (PreH22 : (sad < n)) (PreH23 : (0 <= two)) (PreH24 : ((2 * two ) <= n)),
  (OptimizationSafetyBounds sad two blocks )
.

Definition solver_entail_wit_14_1_split_goal_2 :=
forall (values: (@list Z)) (n: Z) (k: Z) (blocks: (@list Z)) (allone: Z) (ones: Z) (i: Z) (oc: Z) (sad: Z) (two: Z)  (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Z) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH7 : (allone = 0)) (PreH8 : (AllOnePrefix values n allone )) (PreH9 : (ones <> 0)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (0 <= oc)) (PreH13 : (oc <= i)) (PreH14 : (((@Zlength Z) (blocks)) = oc)) (PreH15 : ((Znth (i - 1 ) values 0) <> 1)) (PreH16 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH17 : (PairSavingsPrefix values n two )) (PreH18 : (CanonicalInteriorOneRunPrefix values i blocks )) (PreH19 : (JointPairBlockPrefix values i sad two blocks )) (PreH20 : (CanonicalExamBlockCollectionCertificate values sad two blocks )) (PreH21 : (0 <= sad)) (PreH22 : (sad < n)) (PreH23 : (0 <= two)) (PreH24 : ((2 * two ) <= n)),
  (ExamOptimizationSummary values sad two blocks )
.

Definition solver_entail_wit_14_1_split_goal_3 :=
forall (values: (@list Z)) (n: Z) (k: Z) (blocks: (@list Z)) (allone: Z) (ones: Z) (i: Z) (oc: Z) (sad: Z) (two: Z)  (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Z) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH7 : (allone = 0)) (PreH8 : (AllOnePrefix values n allone )) (PreH9 : (ones <> 0)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (0 <= oc)) (PreH13 : (oc <= i)) (PreH14 : (((@Zlength Z) (blocks)) = oc)) (PreH15 : ((Znth (i - 1 ) values 0) <> 1)) (PreH16 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH17 : (PairSavingsPrefix values n two )) (PreH18 : (CanonicalInteriorOneRunPrefix values i blocks )) (PreH19 : (JointPairBlockPrefix values i sad two blocks )) (PreH20 : (CanonicalExamBlockCollectionCertificate values sad two blocks )) (PreH21 : (0 <= sad)) (PreH22 : (sad < n)) (PreH23 : (0 <= two)) (PreH24 : ((2 * two ) <= n)),
  (ExamJointOptimizationCertificate values sad two blocks )
.

Definition solver_entail_wit_14_1_split_goal_4 :=
forall (values: (@list Z)) (n: Z) (k: Z) (blocks: (@list Z)) (allone: Z) (ones: Z) (i: Z) (oc: Z) (sad: Z) (two: Z)  (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Z) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH7 : (allone = 0)) (PreH8 : (AllOnePrefix values n allone )) (PreH9 : (ones <> 0)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (0 <= oc)) (PreH13 : (oc <= i)) (PreH14 : (((@Zlength Z) (blocks)) = oc)) (PreH15 : ((Znth (i - 1 ) values 0) <> 1)) (PreH16 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH17 : (PairSavingsPrefix values n two )) (PreH18 : (CanonicalInteriorOneRunPrefix values i blocks )) (PreH19 : (JointPairBlockPrefix values i sad two blocks )) (PreH20 : (CanonicalExamBlockCollectionCertificate values sad two blocks )) (PreH21 : (0 <= sad)) (PreH22 : (sad < n)) (PreH23 : (0 <= two)) (PreH24 : ((2 * two ) <= n)),
  (JointPairBlockPrefix values n sad two blocks )
.

Definition solver_entail_wit_14_1_split_goal_5 :=
forall (values: (@list Z)) (n: Z) (k: Z) (blocks: (@list Z)) (allone: Z) (ones: Z) (i: Z) (oc: Z) (sad: Z) (two: Z)  (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Z) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH7 : (allone = 0)) (PreH8 : (AllOnePrefix values n allone )) (PreH9 : (ones <> 0)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (0 <= oc)) (PreH13 : (oc <= i)) (PreH14 : (((@Zlength Z) (blocks)) = oc)) (PreH15 : ((Znth (i - 1 ) values 0) <> 1)) (PreH16 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH17 : (PairSavingsPrefix values n two )) (PreH18 : (CanonicalInteriorOneRunPrefix values i blocks )) (PreH19 : (JointPairBlockPrefix values i sad two blocks )) (PreH20 : (CanonicalExamBlockCollectionCertificate values sad two blocks )) (PreH21 : (0 <= sad)) (PreH22 : (sad < n)) (PreH23 : (0 <= two)) (PreH24 : ((2 * two ) <= n)),
  (CanonicalInteriorOneRunPrefix values n blocks )
.

Definition solver_entail_wit_14_2 :=
(
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (blocks: (@list Z)) (allone: Z) (ones: Z) (i: Z) (oc: Z) (sad: Z) (two: Z)  (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Z) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH7 : (allone = 0)) (PreH8 : (AllOnePrefix values n allone )) (PreH9 : (ones <> 0)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (0 <= oc)) (PreH13 : (oc <= i)) (PreH14 : (((@Zlength Z) (blocks)) = oc)) (PreH15 : ((Znth i values 0) <> 1)) (PreH16 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH17 : (PairSavingsPrefix values n two )) (PreH18 : (CanonicalInteriorOneRunPrefix values i blocks )) (PreH19 : (JointPairBlockPrefix values i sad two blocks )) (PreH20 : (CanonicalExamBlockCollectionCertificate values sad two blocks )) (PreH21 : (0 <= sad)) (PreH22 : (sad < n)) (PreH23 : (0 <= two)) (PreH24 : ((2 * two ) <= n)),
  (Int64Array.full a n values )
  **  (IntArray.seg ones 0 oc blocks )
  **  (IntArray.undef_seg ones oc n )
|--
  EX (blocks_2: (@list Z)) ,
  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (allone = 0) ”
  &&  “ (AllOnePrefix values n allone ) ”
  &&  “ (ones <> 0) ”
  &&  “ (0 <= oc) ”
  &&  “ (oc <= n) ”
  &&  “ (((@Zlength Z) (blocks_2)) = oc) ”
  &&  “ (CoprimeEdgePrefixCount values (n - 1 ) sad ) ”
  &&  “ (PairSavingsPrefix values n two ) ”
  &&  “ (CanonicalInteriorOneRunPrefix values n blocks_2 ) ”
  &&  “ (JointPairBlockPrefix values n sad two blocks_2 ) ”
  &&  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2 ) ”
  &&  “ (ExamJointOptimizationCertificate values sad two blocks_2 ) ”
  &&  “ (ExamOptimizationSummary values sad two blocks_2 ) ”
  &&  “ (OptimizationSafetyBounds sad two blocks_2 ) ”
  &&  “ (0 <= sad) ”
  &&  “ (sad < n) ”
  &&  “ (0 <= two) ”
  &&  “ ((2 * two ) <= n) ”
  &&  (Int64Array.full a n values )
  **  (IntArray.seg ones 0 oc blocks_2 )
  **  (IntArray.undef_seg ones oc n )
) \/
(
forall (values: (@list Z)) (n: Z) (k: Z) (blocks: (@list Z)) (allone: Z) (ones: Z) (i: Z) (oc: Z) (sad: Z) (two: Z)  (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Z) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH7 : (allone = 0)) (PreH8 : (AllOnePrefix values n allone )) (PreH9 : (ones <> 0)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (0 <= oc)) (PreH13 : (oc <= i)) (PreH14 : (((@Zlength Z) (blocks)) = oc)) (PreH15 : ((Znth i values 0) <> 1)) (PreH16 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH17 : (PairSavingsPrefix values n two )) (PreH18 : (CanonicalInteriorOneRunPrefix values i blocks )) (PreH19 : (JointPairBlockPrefix values i sad two blocks )) (PreH20 : (CanonicalExamBlockCollectionCertificate values sad two blocks )) (PreH21 : (0 <= sad)) (PreH22 : (sad < n)) (PreH23 : (0 <= two)) (PreH24 : ((2 * two ) <= n)),
  TT && emp 
|--
  “ (OptimizationSafetyBounds sad two blocks ) ”
  &&  “ (ExamOptimizationSummary values sad two blocks ) ”
  &&  “ (ExamJointOptimizationCertificate values sad two blocks ) ”
  &&  “ (JointPairBlockPrefix values n sad two blocks ) ”
  &&  “ (CanonicalInteriorOneRunPrefix values n blocks ) ”
  &&  emp
).

Definition solver_entail_wit_14_2_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (k: Z) (blocks: (@list Z)) (allone: Z) (ones: Z) (i: Z) (oc: Z) (sad: Z) (two: Z)  (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Z) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH7 : (allone = 0)) (PreH8 : (AllOnePrefix values n allone )) (PreH9 : (ones <> 0)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (0 <= oc)) (PreH13 : (oc <= i)) (PreH14 : (((@Zlength Z) (blocks)) = oc)) (PreH15 : ((Znth i values 0) <> 1)) (PreH16 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH17 : (PairSavingsPrefix values n two )) (PreH18 : (CanonicalInteriorOneRunPrefix values i blocks )) (PreH19 : (JointPairBlockPrefix values i sad two blocks )) (PreH20 : (CanonicalExamBlockCollectionCertificate values sad two blocks )) (PreH21 : (0 <= sad)) (PreH22 : (sad < n)) (PreH23 : (0 <= two)) (PreH24 : ((2 * two ) <= n)),
  (OptimizationSafetyBounds sad two blocks )
.

Definition solver_entail_wit_14_2_split_goal_2 :=
forall (values: (@list Z)) (n: Z) (k: Z) (blocks: (@list Z)) (allone: Z) (ones: Z) (i: Z) (oc: Z) (sad: Z) (two: Z)  (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Z) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH7 : (allone = 0)) (PreH8 : (AllOnePrefix values n allone )) (PreH9 : (ones <> 0)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (0 <= oc)) (PreH13 : (oc <= i)) (PreH14 : (((@Zlength Z) (blocks)) = oc)) (PreH15 : ((Znth i values 0) <> 1)) (PreH16 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH17 : (PairSavingsPrefix values n two )) (PreH18 : (CanonicalInteriorOneRunPrefix values i blocks )) (PreH19 : (JointPairBlockPrefix values i sad two blocks )) (PreH20 : (CanonicalExamBlockCollectionCertificate values sad two blocks )) (PreH21 : (0 <= sad)) (PreH22 : (sad < n)) (PreH23 : (0 <= two)) (PreH24 : ((2 * two ) <= n)),
  (ExamOptimizationSummary values sad two blocks )
.

Definition solver_entail_wit_14_2_split_goal_3 :=
forall (values: (@list Z)) (n: Z) (k: Z) (blocks: (@list Z)) (allone: Z) (ones: Z) (i: Z) (oc: Z) (sad: Z) (two: Z)  (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Z) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH7 : (allone = 0)) (PreH8 : (AllOnePrefix values n allone )) (PreH9 : (ones <> 0)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (0 <= oc)) (PreH13 : (oc <= i)) (PreH14 : (((@Zlength Z) (blocks)) = oc)) (PreH15 : ((Znth i values 0) <> 1)) (PreH16 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH17 : (PairSavingsPrefix values n two )) (PreH18 : (CanonicalInteriorOneRunPrefix values i blocks )) (PreH19 : (JointPairBlockPrefix values i sad two blocks )) (PreH20 : (CanonicalExamBlockCollectionCertificate values sad two blocks )) (PreH21 : (0 <= sad)) (PreH22 : (sad < n)) (PreH23 : (0 <= two)) (PreH24 : ((2 * two ) <= n)),
  (ExamJointOptimizationCertificate values sad two blocks )
.

Definition solver_entail_wit_14_2_split_goal_4 :=
forall (values: (@list Z)) (n: Z) (k: Z) (blocks: (@list Z)) (allone: Z) (ones: Z) (i: Z) (oc: Z) (sad: Z) (two: Z)  (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Z) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH7 : (allone = 0)) (PreH8 : (AllOnePrefix values n allone )) (PreH9 : (ones <> 0)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (0 <= oc)) (PreH13 : (oc <= i)) (PreH14 : (((@Zlength Z) (blocks)) = oc)) (PreH15 : ((Znth i values 0) <> 1)) (PreH16 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH17 : (PairSavingsPrefix values n two )) (PreH18 : (CanonicalInteriorOneRunPrefix values i blocks )) (PreH19 : (JointPairBlockPrefix values i sad two blocks )) (PreH20 : (CanonicalExamBlockCollectionCertificate values sad two blocks )) (PreH21 : (0 <= sad)) (PreH22 : (sad < n)) (PreH23 : (0 <= two)) (PreH24 : ((2 * two ) <= n)),
  (JointPairBlockPrefix values n sad two blocks )
.

Definition solver_entail_wit_14_2_split_goal_5 :=
forall (values: (@list Z)) (n: Z) (k: Z) (blocks: (@list Z)) (allone: Z) (ones: Z) (i: Z) (oc: Z) (sad: Z) (two: Z)  (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Z) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH7 : (allone = 0)) (PreH8 : (AllOnePrefix values n allone )) (PreH9 : (ones <> 0)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (0 <= oc)) (PreH13 : (oc <= i)) (PreH14 : (((@Zlength Z) (blocks)) = oc)) (PreH15 : ((Znth i values 0) <> 1)) (PreH16 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH17 : (PairSavingsPrefix values n two )) (PreH18 : (CanonicalInteriorOneRunPrefix values i blocks )) (PreH19 : (JointPairBlockPrefix values i sad two blocks )) (PreH20 : (CanonicalExamBlockCollectionCertificate values sad two blocks )) (PreH21 : (0 <= sad)) (PreH22 : (sad < n)) (PreH23 : (0 <= two)) (PreH24 : ((2 * two ) <= n)),
  (CanonicalInteriorOneRunPrefix values n blocks )
.

Definition solver_entail_wit_14_3 :=
(
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (blocks: (@list Z)) (allone: Z) (ones: Z) (oc: Z) (sad: Z) (two: Z)  (PreH1 : (n >= n)) (PreH2 : (n = ((@Zlength Z) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH7 : (allone = 0)) (PreH8 : (AllOnePrefix values n allone )) (PreH9 : (ones <> 0)) (PreH10 : (0 <= n)) (PreH11 : (n <= n)) (PreH12 : (0 <= oc)) (PreH13 : (oc <= n)) (PreH14 : (((@Zlength Z) (blocks)) = oc)) (PreH15 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH16 : (PairSavingsPrefix values n two )) (PreH17 : (CanonicalInteriorOneRunPrefix values n blocks )) (PreH18 : (JointPairBlockPrefix values n sad two blocks )) (PreH19 : (CanonicalExamBlockCollectionCertificate values sad two blocks )) (PreH20 : (0 <= sad)) (PreH21 : (sad < n)) (PreH22 : (0 <= two)) (PreH23 : ((2 * two ) <= n)),
  (Int64Array.full a n values )
  **  (IntArray.seg ones 0 oc blocks )
  **  (IntArray.undef_seg ones oc n )
|--
  EX (blocks_2: (@list Z)) ,
  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (allone = 0) ”
  &&  “ (AllOnePrefix values n allone ) ”
  &&  “ (ones <> 0) ”
  &&  “ (0 <= oc) ”
  &&  “ (oc <= n) ”
  &&  “ (((@Zlength Z) (blocks_2)) = oc) ”
  &&  “ (CoprimeEdgePrefixCount values (n - 1 ) sad ) ”
  &&  “ (PairSavingsPrefix values n two ) ”
  &&  “ (CanonicalInteriorOneRunPrefix values n blocks_2 ) ”
  &&  “ (JointPairBlockPrefix values n sad two blocks_2 ) ”
  &&  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2 ) ”
  &&  “ (ExamJointOptimizationCertificate values sad two blocks_2 ) ”
  &&  “ (ExamOptimizationSummary values sad two blocks_2 ) ”
  &&  “ (OptimizationSafetyBounds sad two blocks_2 ) ”
  &&  “ (0 <= sad) ”
  &&  “ (sad < n) ”
  &&  “ (0 <= two) ”
  &&  “ ((2 * two ) <= n) ”
  &&  (Int64Array.full a n values )
  **  (IntArray.seg ones 0 oc blocks_2 )
  **  (IntArray.undef_seg ones oc n )
) \/
(
forall (values: (@list Z)) (n: Z) (k: Z) (blocks: (@list Z)) (allone: Z) (ones: Z) (oc: Z) (sad: Z) (two: Z)  (PreH1 : (n >= n)) (PreH2 : (n = ((@Zlength Z) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH7 : (allone = 0)) (PreH8 : (AllOnePrefix values n allone )) (PreH9 : (ones <> 0)) (PreH10 : (0 <= n)) (PreH11 : (n <= n)) (PreH12 : (0 <= oc)) (PreH13 : (oc <= n)) (PreH14 : (((@Zlength Z) (blocks)) = oc)) (PreH15 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH16 : (PairSavingsPrefix values n two )) (PreH17 : (CanonicalInteriorOneRunPrefix values n blocks )) (PreH18 : (JointPairBlockPrefix values n sad two blocks )) (PreH19 : (CanonicalExamBlockCollectionCertificate values sad two blocks )) (PreH20 : (0 <= sad)) (PreH21 : (sad < n)) (PreH22 : (0 <= two)) (PreH23 : ((2 * two ) <= n)),
  TT && emp 
|--
  “ (OptimizationSafetyBounds sad two blocks ) ”
  &&  “ (ExamOptimizationSummary values sad two blocks ) ”
  &&  “ (ExamJointOptimizationCertificate values sad two blocks ) ”
  &&  emp
).

Definition solver_entail_wit_14_3_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (k: Z) (blocks: (@list Z)) (allone: Z) (ones: Z) (oc: Z) (sad: Z) (two: Z)  (PreH1 : (n >= n)) (PreH2 : (n = ((@Zlength Z) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH7 : (allone = 0)) (PreH8 : (AllOnePrefix values n allone )) (PreH9 : (ones <> 0)) (PreH10 : (0 <= n)) (PreH11 : (n <= n)) (PreH12 : (0 <= oc)) (PreH13 : (oc <= n)) (PreH14 : (((@Zlength Z) (blocks)) = oc)) (PreH15 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH16 : (PairSavingsPrefix values n two )) (PreH17 : (CanonicalInteriorOneRunPrefix values n blocks )) (PreH18 : (JointPairBlockPrefix values n sad two blocks )) (PreH19 : (CanonicalExamBlockCollectionCertificate values sad two blocks )) (PreH20 : (0 <= sad)) (PreH21 : (sad < n)) (PreH22 : (0 <= two)) (PreH23 : ((2 * two ) <= n)),
  (OptimizationSafetyBounds sad two blocks )
.

Definition solver_entail_wit_14_3_split_goal_2 :=
forall (values: (@list Z)) (n: Z) (k: Z) (blocks: (@list Z)) (allone: Z) (ones: Z) (oc: Z) (sad: Z) (two: Z)  (PreH1 : (n >= n)) (PreH2 : (n = ((@Zlength Z) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH7 : (allone = 0)) (PreH8 : (AllOnePrefix values n allone )) (PreH9 : (ones <> 0)) (PreH10 : (0 <= n)) (PreH11 : (n <= n)) (PreH12 : (0 <= oc)) (PreH13 : (oc <= n)) (PreH14 : (((@Zlength Z) (blocks)) = oc)) (PreH15 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH16 : (PairSavingsPrefix values n two )) (PreH17 : (CanonicalInteriorOneRunPrefix values n blocks )) (PreH18 : (JointPairBlockPrefix values n sad two blocks )) (PreH19 : (CanonicalExamBlockCollectionCertificate values sad two blocks )) (PreH20 : (0 <= sad)) (PreH21 : (sad < n)) (PreH22 : (0 <= two)) (PreH23 : ((2 * two ) <= n)),
  (ExamOptimizationSummary values sad two blocks )
.

Definition solver_entail_wit_14_3_split_goal_3 :=
forall (values: (@list Z)) (n: Z) (k: Z) (blocks: (@list Z)) (allone: Z) (ones: Z) (oc: Z) (sad: Z) (two: Z)  (PreH1 : (n >= n)) (PreH2 : (n = ((@Zlength Z) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH7 : (allone = 0)) (PreH8 : (AllOnePrefix values n allone )) (PreH9 : (ones <> 0)) (PreH10 : (0 <= n)) (PreH11 : (n <= n)) (PreH12 : (0 <= oc)) (PreH13 : (oc <= n)) (PreH14 : (((@Zlength Z) (blocks)) = oc)) (PreH15 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH16 : (PairSavingsPrefix values n two )) (PreH17 : (CanonicalInteriorOneRunPrefix values n blocks )) (PreH18 : (JointPairBlockPrefix values n sad two blocks )) (PreH19 : (CanonicalExamBlockCollectionCertificate values sad two blocks )) (PreH20 : (0 <= sad)) (PreH21 : (sad < n)) (PreH22 : (0 <= two)) (PreH23 : ((2 * two ) <= n)),
  (ExamJointOptimizationCertificate values sad two blocks )
.

Definition solver_entail_wit_15 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (blocks: (@list Z)) (allone: Z) (ones: Z) (oc: Z) (sad: Z) (two: Z)  (PreH1 : (n = ((@Zlength Z) (values)))) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 100000)) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH6 : (allone = 0)) (PreH7 : (AllOnePrefix values n allone )) (PreH8 : (ones <> 0)) (PreH9 : (0 <= oc)) (PreH10 : (oc <= n)) (PreH11 : (((@Zlength Z) (blocks)) = oc)) (PreH12 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH13 : (PairSavingsPrefix values n two )) (PreH14 : (CanonicalInteriorOneRunPrefix values n blocks )) (PreH15 : (JointPairBlockPrefix values n sad two blocks )) (PreH16 : (CanonicalExamBlockCollectionCertificate values sad two blocks )) (PreH17 : (ExamJointOptimizationCertificate values sad two blocks )) (PreH18 : (ExamOptimizationSummary values sad two blocks )) (PreH19 : (OptimizationSafetyBounds sad two blocks )) (PreH20 : (0 <= sad)) (PreH21 : (sad < n)) (PreH22 : (0 <= two)) (PreH23 : ((2 * two ) <= n)),
  (Int64Array.full a n values )
  **  (IntArray.seg ones 0 oc blocks )
  **  (IntArray.undef_seg ones oc n )
|--
  EX (blocks_2: (@list Z)) ,
  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (allone = 0) ”
  &&  “ (AllOnePrefix values n allone ) ”
  &&  “ (ones <> 0) ”
  &&  “ (0 <= oc) ”
  &&  “ (oc <= n) ”
  &&  “ (((@Zlength Z) (blocks_2)) = oc) ”
  &&  “ (CoprimeEdgePrefixCount values (n - 1 ) sad ) ”
  &&  “ (PairSavingsPrefix values n two ) ”
  &&  “ (CanonicalInteriorOneRunPrefix values n blocks_2 ) ”
  &&  “ (JointPairBlockPrefix values n sad two blocks_2 ) ”
  &&  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2 ) ”
  &&  “ (ExamJointOptimizationCertificate values sad two blocks_2 ) ”
  &&  “ (ExamOptimizationSummary values sad two blocks_2 ) ”
  &&  “ (OptimizationSafetyBounds sad two blocks_2 ) ”
  &&  “ (0 <= sad) ”
  &&  “ (sad < n) ”
  &&  “ (0 <= two) ”
  &&  “ ((2 * two ) <= n) ”
  &&  (Int64Array.full a n values )
  **  (IntArray.seg ones 0 oc blocks_2 )
  **  (IntArray.undef_seg ones oc n )
.

Definition solver_entail_wit_16_1 :=
(
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (blocks: (@list Z)) (allone: Z) (ones: Z) (oc: Z) (sad: Z) (two: Z) (sorted: (@list Z))  (PreH1 : (Permutation blocks sorted )) (PreH2 : (increasing sorted )) (PreH3 : (((@Zlength Z) (sorted)) = oc)) (PreH4 : (k < two)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 100000)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH10 : (allone = 0)) (PreH11 : (AllOnePrefix values n allone )) (PreH12 : (ones <> 0)) (PreH13 : (0 <= oc)) (PreH14 : (oc <= n)) (PreH15 : (((@Zlength Z) (blocks)) = oc)) (PreH16 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH17 : (PairSavingsPrefix values n two )) (PreH18 : (CanonicalInteriorOneRunPrefix values n blocks )) (PreH19 : (JointPairBlockPrefix values n sad two blocks )) (PreH20 : (CanonicalExamBlockCollectionCertificate values sad two blocks )) (PreH21 : (ExamJointOptimizationCertificate values sad two blocks )) (PreH22 : (ExamOptimizationSummary values sad two blocks )) (PreH23 : (OptimizationSafetyBounds sad two blocks )) (PreH24 : (0 <= sad)) (PreH25 : (sad < n)) (PreH26 : (0 <= two)) (PreH27 : ((2 * two ) <= n)),
(  (IntArray.seg ones 0 oc sorted )
  **  (Int64Array.full a n values )
  **  (IntArray.undef_seg ones oc n )
&&
(FnPtrSpec.cmpi.default))
|--
  EX (blocks_2: (@list Z))  (sorted_2: (@list Z)) ,
  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (allone = 0) ”
  &&  “ (ones <> 0) ”
  &&  “ (0 <= oc) ”
  &&  “ (oc <= n) ”
  &&  “ (((@Zlength Z) (blocks_2)) = oc) ”
  &&  “ (((@Zlength Z) (sorted_2)) = oc) ”
  &&  “ (Permutation blocks_2 sorted_2 ) ”
  &&  “ (increasing sorted_2 ) ”
  &&  “ (ExamOptimizationSummary values ((sad - (2 * k ) ) + (2 * k ) ) two blocks_2 ) ”
  &&  “ (OptimizationSafetyBounds ((sad - (2 * k ) ) + (2 * k ) ) two blocks_2 ) ”
  &&  “ (MinValue k two k ) ”
  &&  “ ((k - k ) = (k - k )) ”
  &&  “ ((sad - (2 * k ) ) = (((sad - (2 * k ) ) + (2 * k ) ) - (2 * k ) )) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= k) ”
  &&  “ (0 <= (k - k )) ”
  &&  “ ((k - k ) <= n) ”
  &&  (Int64Array.full a n values )
  **  (IntArray.seg ones 0 oc sorted_2 )
  **  (IntArray.undef_seg ones oc n )
) \/
(
forall (values: (@list Z)) (n: Z) (k: Z) (blocks: (@list Z)) (allone: Z) (ones: Z) (oc: Z) (sad: Z) (two: Z) (sorted: (@list Z))  (PreH1 : (Permutation blocks sorted )) (PreH2 : (increasing sorted )) (PreH3 : (((@Zlength Z) (sorted)) = oc)) (PreH4 : (k < two)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 100000)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH10 : (allone = 0)) (PreH11 : (AllOnePrefix values n allone )) (PreH12 : (ones <> 0)) (PreH13 : (0 <= oc)) (PreH14 : (oc <= n)) (PreH15 : (((@Zlength Z) (blocks)) = oc)) (PreH16 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH17 : (PairSavingsPrefix values n two )) (PreH18 : (CanonicalInteriorOneRunPrefix values n blocks )) (PreH19 : (JointPairBlockPrefix values n sad two blocks )) (PreH20 : (CanonicalExamBlockCollectionCertificate values sad two blocks )) (PreH21 : (ExamJointOptimizationCertificate values sad two blocks )) (PreH22 : (ExamOptimizationSummary values sad two blocks )) (PreH23 : (OptimizationSafetyBounds sad two blocks )) (PreH24 : (0 <= sad)) (PreH25 : (sad < n)) (PreH26 : (0 <= two)) (PreH27 : ((2 * two ) <= n)),
(  TT && emp 
&&
(FnPtrSpec.cmpi.default))
|--
  “ (MinValue k two k ) ”
  &&  “ (OptimizationSafetyBounds ((sad - (2 * k ) ) + (2 * k ) ) two sorted ) ”
  &&  “ (ExamOptimizationSummary values ((sad - (2 * k ) ) + (2 * k ) ) two sorted ) ”
  &&  “ (Permutation sorted sorted ) ”
  &&  emp
).

Definition solver_entail_wit_16_1_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (k: Z) (blocks: (@list Z)) (allone: Z) (ones: Z) (oc: Z) (sad: Z) (two: Z) (sorted: (@list Z))  (PreH1 : (Permutation blocks sorted )) (PreH2 : (increasing sorted )) (PreH3 : (((@Zlength Z) (sorted)) = oc)) (PreH4 : (k < two)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 100000)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH10 : (allone = 0)) (PreH11 : (AllOnePrefix values n allone )) (PreH12 : (ones <> 0)) (PreH13 : (0 <= oc)) (PreH14 : (oc <= n)) (PreH15 : (((@Zlength Z) (blocks)) = oc)) (PreH16 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH17 : (PairSavingsPrefix values n two )) (PreH18 : (CanonicalInteriorOneRunPrefix values n blocks )) (PreH19 : (JointPairBlockPrefix values n sad two blocks )) (PreH20 : (CanonicalExamBlockCollectionCertificate values sad two blocks )) (PreH21 : (ExamJointOptimizationCertificate values sad two blocks )) (PreH22 : (ExamOptimizationSummary values sad two blocks )) (PreH23 : (OptimizationSafetyBounds sad two blocks )) (PreH24 : (0 <= sad)) (PreH25 : (sad < n)) (PreH26 : (0 <= two)) (PreH27 : ((2 * two ) <= n)),
  (MinValue k two k )
.

Definition solver_entail_wit_16_1_split_goal_2 :=
forall (values: (@list Z)) (n: Z) (k: Z) (blocks: (@list Z)) (allone: Z) (ones: Z) (oc: Z) (sad: Z) (two: Z) (sorted: (@list Z))  (PreH1 : (Permutation blocks sorted )) (PreH2 : (increasing sorted )) (PreH3 : (((@Zlength Z) (sorted)) = oc)) (PreH4 : (k < two)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 100000)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH10 : (allone = 0)) (PreH11 : (AllOnePrefix values n allone )) (PreH12 : (ones <> 0)) (PreH13 : (0 <= oc)) (PreH14 : (oc <= n)) (PreH15 : (((@Zlength Z) (blocks)) = oc)) (PreH16 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH17 : (PairSavingsPrefix values n two )) (PreH18 : (CanonicalInteriorOneRunPrefix values n blocks )) (PreH19 : (JointPairBlockPrefix values n sad two blocks )) (PreH20 : (CanonicalExamBlockCollectionCertificate values sad two blocks )) (PreH21 : (ExamJointOptimizationCertificate values sad two blocks )) (PreH22 : (ExamOptimizationSummary values sad two blocks )) (PreH23 : (OptimizationSafetyBounds sad two blocks )) (PreH24 : (0 <= sad)) (PreH25 : (sad < n)) (PreH26 : (0 <= two)) (PreH27 : ((2 * two ) <= n)),
  (OptimizationSafetyBounds ((sad - (2 * k ) ) + (2 * k ) ) two sorted )
.

Definition solver_entail_wit_16_1_split_goal_3 :=
forall (values: (@list Z)) (n: Z) (k: Z) (blocks: (@list Z)) (allone: Z) (ones: Z) (oc: Z) (sad: Z) (two: Z) (sorted: (@list Z))  (PreH1 : (Permutation blocks sorted )) (PreH2 : (increasing sorted )) (PreH3 : (((@Zlength Z) (sorted)) = oc)) (PreH4 : (k < two)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 100000)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH10 : (allone = 0)) (PreH11 : (AllOnePrefix values n allone )) (PreH12 : (ones <> 0)) (PreH13 : (0 <= oc)) (PreH14 : (oc <= n)) (PreH15 : (((@Zlength Z) (blocks)) = oc)) (PreH16 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH17 : (PairSavingsPrefix values n two )) (PreH18 : (CanonicalInteriorOneRunPrefix values n blocks )) (PreH19 : (JointPairBlockPrefix values n sad two blocks )) (PreH20 : (CanonicalExamBlockCollectionCertificate values sad two blocks )) (PreH21 : (ExamJointOptimizationCertificate values sad two blocks )) (PreH22 : (ExamOptimizationSummary values sad two blocks )) (PreH23 : (OptimizationSafetyBounds sad two blocks )) (PreH24 : (0 <= sad)) (PreH25 : (sad < n)) (PreH26 : (0 <= two)) (PreH27 : ((2 * two ) <= n)),
  (ExamOptimizationSummary values ((sad - (2 * k ) ) + (2 * k ) ) two sorted )
.

Definition solver_entail_wit_16_1_split_goal_4 :=
forall (values: (@list Z)) (n: Z) (k: Z) (blocks: (@list Z)) (allone: Z) (ones: Z) (oc: Z) (sad: Z) (two: Z) (sorted: (@list Z))  (PreH1 : (Permutation blocks sorted )) (PreH2 : (increasing sorted )) (PreH3 : (((@Zlength Z) (sorted)) = oc)) (PreH4 : (k < two)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 100000)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH10 : (allone = 0)) (PreH11 : (AllOnePrefix values n allone )) (PreH12 : (ones <> 0)) (PreH13 : (0 <= oc)) (PreH14 : (oc <= n)) (PreH15 : (((@Zlength Z) (blocks)) = oc)) (PreH16 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH17 : (PairSavingsPrefix values n two )) (PreH18 : (CanonicalInteriorOneRunPrefix values n blocks )) (PreH19 : (JointPairBlockPrefix values n sad two blocks )) (PreH20 : (CanonicalExamBlockCollectionCertificate values sad two blocks )) (PreH21 : (ExamJointOptimizationCertificate values sad two blocks )) (PreH22 : (ExamOptimizationSummary values sad two blocks )) (PreH23 : (OptimizationSafetyBounds sad two blocks )) (PreH24 : (0 <= sad)) (PreH25 : (sad < n)) (PreH26 : (0 <= two)) (PreH27 : ((2 * two ) <= n)),
  (Permutation sorted sorted )
.

Definition solver_entail_wit_16_2 :=
(
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (blocks: (@list Z)) (allone: Z) (ones: Z) (oc: Z) (sad: Z) (two: Z) (sorted: (@list Z))  (PreH1 : (Permutation blocks sorted )) (PreH2 : (increasing sorted )) (PreH3 : (((@Zlength Z) (sorted)) = oc)) (PreH4 : (k >= two)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 100000)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH10 : (allone = 0)) (PreH11 : (AllOnePrefix values n allone )) (PreH12 : (ones <> 0)) (PreH13 : (0 <= oc)) (PreH14 : (oc <= n)) (PreH15 : (((@Zlength Z) (blocks)) = oc)) (PreH16 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH17 : (PairSavingsPrefix values n two )) (PreH18 : (CanonicalInteriorOneRunPrefix values n blocks )) (PreH19 : (JointPairBlockPrefix values n sad two blocks )) (PreH20 : (CanonicalExamBlockCollectionCertificate values sad two blocks )) (PreH21 : (ExamJointOptimizationCertificate values sad two blocks )) (PreH22 : (ExamOptimizationSummary values sad two blocks )) (PreH23 : (OptimizationSafetyBounds sad two blocks )) (PreH24 : (0 <= sad)) (PreH25 : (sad < n)) (PreH26 : (0 <= two)) (PreH27 : ((2 * two ) <= n)),
(  (IntArray.seg ones 0 oc sorted )
  **  (Int64Array.full a n values )
  **  (IntArray.undef_seg ones oc n )
&&
(FnPtrSpec.cmpi.default))
|--
  EX (blocks_2: (@list Z))  (sorted_2: (@list Z)) ,
  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (allone = 0) ”
  &&  “ (ones <> 0) ”
  &&  “ (0 <= oc) ”
  &&  “ (oc <= n) ”
  &&  “ (((@Zlength Z) (blocks_2)) = oc) ”
  &&  “ (((@Zlength Z) (sorted_2)) = oc) ”
  &&  “ (Permutation blocks_2 sorted_2 ) ”
  &&  “ (increasing sorted_2 ) ”
  &&  “ (ExamOptimizationSummary values ((sad - (2 * two ) ) + (2 * two ) ) two blocks_2 ) ”
  &&  “ (OptimizationSafetyBounds ((sad - (2 * two ) ) + (2 * two ) ) two blocks_2 ) ”
  &&  “ (MinValue k two two ) ”
  &&  “ ((k - two ) = (k - two )) ”
  &&  “ ((sad - (2 * two ) ) = (((sad - (2 * two ) ) + (2 * two ) ) - (2 * two ) )) ”
  &&  “ (0 <= two) ”
  &&  “ (two <= k) ”
  &&  “ (0 <= (k - two )) ”
  &&  “ ((k - two ) <= n) ”
  &&  (Int64Array.full a n values )
  **  (IntArray.seg ones 0 oc sorted_2 )
  **  (IntArray.undef_seg ones oc n )
) \/
(
forall (values: (@list Z)) (n: Z) (k: Z) (blocks: (@list Z)) (allone: Z) (ones: Z) (oc: Z) (sad: Z) (two: Z) (sorted: (@list Z))  (PreH1 : (Permutation blocks sorted )) (PreH2 : (increasing sorted )) (PreH3 : (((@Zlength Z) (sorted)) = oc)) (PreH4 : (k >= two)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 100000)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH10 : (allone = 0)) (PreH11 : (AllOnePrefix values n allone )) (PreH12 : (ones <> 0)) (PreH13 : (0 <= oc)) (PreH14 : (oc <= n)) (PreH15 : (((@Zlength Z) (blocks)) = oc)) (PreH16 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH17 : (PairSavingsPrefix values n two )) (PreH18 : (CanonicalInteriorOneRunPrefix values n blocks )) (PreH19 : (JointPairBlockPrefix values n sad two blocks )) (PreH20 : (CanonicalExamBlockCollectionCertificate values sad two blocks )) (PreH21 : (ExamJointOptimizationCertificate values sad two blocks )) (PreH22 : (ExamOptimizationSummary values sad two blocks )) (PreH23 : (OptimizationSafetyBounds sad two blocks )) (PreH24 : (0 <= sad)) (PreH25 : (sad < n)) (PreH26 : (0 <= two)) (PreH27 : ((2 * two ) <= n)),
(  TT && emp 
&&
(FnPtrSpec.cmpi.default))
|--
  “ (MinValue k two two ) ”
  &&  “ (OptimizationSafetyBounds ((sad - (2 * two ) ) + (2 * two ) ) two sorted ) ”
  &&  “ (ExamOptimizationSummary values ((sad - (2 * two ) ) + (2 * two ) ) two sorted ) ”
  &&  “ (Permutation sorted sorted ) ”
  &&  emp
).

Definition solver_entail_wit_16_2_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (k: Z) (blocks: (@list Z)) (allone: Z) (ones: Z) (oc: Z) (sad: Z) (two: Z) (sorted: (@list Z))  (PreH1 : (Permutation blocks sorted )) (PreH2 : (increasing sorted )) (PreH3 : (((@Zlength Z) (sorted)) = oc)) (PreH4 : (k >= two)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 100000)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH10 : (allone = 0)) (PreH11 : (AllOnePrefix values n allone )) (PreH12 : (ones <> 0)) (PreH13 : (0 <= oc)) (PreH14 : (oc <= n)) (PreH15 : (((@Zlength Z) (blocks)) = oc)) (PreH16 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH17 : (PairSavingsPrefix values n two )) (PreH18 : (CanonicalInteriorOneRunPrefix values n blocks )) (PreH19 : (JointPairBlockPrefix values n sad two blocks )) (PreH20 : (CanonicalExamBlockCollectionCertificate values sad two blocks )) (PreH21 : (ExamJointOptimizationCertificate values sad two blocks )) (PreH22 : (ExamOptimizationSummary values sad two blocks )) (PreH23 : (OptimizationSafetyBounds sad two blocks )) (PreH24 : (0 <= sad)) (PreH25 : (sad < n)) (PreH26 : (0 <= two)) (PreH27 : ((2 * two ) <= n)),
  (MinValue k two two )
.

Definition solver_entail_wit_16_2_split_goal_2 :=
forall (values: (@list Z)) (n: Z) (k: Z) (blocks: (@list Z)) (allone: Z) (ones: Z) (oc: Z) (sad: Z) (two: Z) (sorted: (@list Z))  (PreH1 : (Permutation blocks sorted )) (PreH2 : (increasing sorted )) (PreH3 : (((@Zlength Z) (sorted)) = oc)) (PreH4 : (k >= two)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 100000)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH10 : (allone = 0)) (PreH11 : (AllOnePrefix values n allone )) (PreH12 : (ones <> 0)) (PreH13 : (0 <= oc)) (PreH14 : (oc <= n)) (PreH15 : (((@Zlength Z) (blocks)) = oc)) (PreH16 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH17 : (PairSavingsPrefix values n two )) (PreH18 : (CanonicalInteriorOneRunPrefix values n blocks )) (PreH19 : (JointPairBlockPrefix values n sad two blocks )) (PreH20 : (CanonicalExamBlockCollectionCertificate values sad two blocks )) (PreH21 : (ExamJointOptimizationCertificate values sad two blocks )) (PreH22 : (ExamOptimizationSummary values sad two blocks )) (PreH23 : (OptimizationSafetyBounds sad two blocks )) (PreH24 : (0 <= sad)) (PreH25 : (sad < n)) (PreH26 : (0 <= two)) (PreH27 : ((2 * two ) <= n)),
  (OptimizationSafetyBounds ((sad - (2 * two ) ) + (2 * two ) ) two sorted )
.

Definition solver_entail_wit_16_2_split_goal_3 :=
forall (values: (@list Z)) (n: Z) (k: Z) (blocks: (@list Z)) (allone: Z) (ones: Z) (oc: Z) (sad: Z) (two: Z) (sorted: (@list Z))  (PreH1 : (Permutation blocks sorted )) (PreH2 : (increasing sorted )) (PreH3 : (((@Zlength Z) (sorted)) = oc)) (PreH4 : (k >= two)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 100000)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH10 : (allone = 0)) (PreH11 : (AllOnePrefix values n allone )) (PreH12 : (ones <> 0)) (PreH13 : (0 <= oc)) (PreH14 : (oc <= n)) (PreH15 : (((@Zlength Z) (blocks)) = oc)) (PreH16 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH17 : (PairSavingsPrefix values n two )) (PreH18 : (CanonicalInteriorOneRunPrefix values n blocks )) (PreH19 : (JointPairBlockPrefix values n sad two blocks )) (PreH20 : (CanonicalExamBlockCollectionCertificate values sad two blocks )) (PreH21 : (ExamJointOptimizationCertificate values sad two blocks )) (PreH22 : (ExamOptimizationSummary values sad two blocks )) (PreH23 : (OptimizationSafetyBounds sad two blocks )) (PreH24 : (0 <= sad)) (PreH25 : (sad < n)) (PreH26 : (0 <= two)) (PreH27 : ((2 * two ) <= n)),
  (ExamOptimizationSummary values ((sad - (2 * two ) ) + (2 * two ) ) two sorted )
.

Definition solver_entail_wit_16_2_split_goal_4 :=
forall (values: (@list Z)) (n: Z) (k: Z) (blocks: (@list Z)) (allone: Z) (ones: Z) (oc: Z) (sad: Z) (two: Z) (sorted: (@list Z))  (PreH1 : (Permutation blocks sorted )) (PreH2 : (increasing sorted )) (PreH3 : (((@Zlength Z) (sorted)) = oc)) (PreH4 : (k >= two)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 100000)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH10 : (allone = 0)) (PreH11 : (AllOnePrefix values n allone )) (PreH12 : (ones <> 0)) (PreH13 : (0 <= oc)) (PreH14 : (oc <= n)) (PreH15 : (((@Zlength Z) (blocks)) = oc)) (PreH16 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH17 : (PairSavingsPrefix values n two )) (PreH18 : (CanonicalInteriorOneRunPrefix values n blocks )) (PreH19 : (JointPairBlockPrefix values n sad two blocks )) (PreH20 : (CanonicalExamBlockCollectionCertificate values sad two blocks )) (PreH21 : (ExamJointOptimizationCertificate values sad two blocks )) (PreH22 : (ExamOptimizationSummary values sad two blocks )) (PreH23 : (OptimizationSafetyBounds sad two blocks )) (PreH24 : (0 <= sad)) (PreH25 : (sad < n)) (PreH26 : (0 <= two)) (PreH27 : ((2 * two ) <= n)),
  (Permutation sorted sorted )
.

Definition solver_entail_wit_17 :=
(
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (blocks: (@list Z)) (sorted: (@list Z)) (allone: Z) (ones: Z) (oc: Z) (two: Z) (sad: Z) (use: Z) (k_2: Z)  (PreH1 : (n = ((@Zlength Z) (values)))) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 100000)) (PreH5 : (allone = 0)) (PreH6 : (ones <> 0)) (PreH7 : (0 <= oc)) (PreH8 : (oc <= n)) (PreH9 : (((@Zlength Z) (blocks)) = oc)) (PreH10 : (((@Zlength Z) (sorted)) = oc)) (PreH11 : (Permutation blocks sorted )) (PreH12 : (increasing sorted )) (PreH13 : (ExamOptimizationSummary values (sad + (2 * use ) ) two blocks )) (PreH14 : (OptimizationSafetyBounds (sad + (2 * use ) ) two blocks )) (PreH15 : (MinValue k two use )) (PreH16 : (k_2 = (k - use ))) (PreH17 : (sad = ((sad + (2 * use ) ) - (2 * use ) ))) (PreH18 : (0 <= use)) (PreH19 : (use <= k)) (PreH20 : (0 <= k_2)) (PreH21 : (k_2 <= n)),
  (Int64Array.full a n values )
  **  (IntArray.seg ones 0 oc sorted )
  **  (IntArray.undef_seg ones oc n )
|--
  EX (blocks_2: (@list Z))  (sorted_2: (@list Z))  (base_sad: Z) ,
  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (allone = 0) ”
  &&  “ (ones <> 0) ”
  &&  “ (0 <= oc) ”
  &&  “ (oc <= n) ”
  &&  “ (((@Zlength Z) (blocks_2)) = oc) ”
  &&  “ (((@Zlength Z) (sorted_2)) = oc) ”
  &&  “ (Permutation blocks_2 sorted_2 ) ”
  &&  “ (increasing sorted_2 ) ”
  &&  “ (ExamOptimizationSummary values base_sad two blocks_2 ) ”
  &&  “ (OptimizationSafetyBounds base_sad two blocks_2 ) ”
  &&  “ (MinValue k two use ) ”
  &&  “ (0 <= use) ”
  &&  “ (use <= k) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= oc) ”
  &&  “ (0 <= sad) ”
  &&  “ (sad <= n) ”
  &&  “ (0 <= k_2) ”
  &&  “ (k_2 <= n) ”
  &&  “ (GreedyBlockState sorted_2 0 (k - use ) (base_sad - (2 * use ) ) k_2 sad ) ”
  &&  (Int64Array.full a n values )
  **  (IntArray.seg ones 0 oc sorted_2 )
  **  (IntArray.undef_seg ones oc n )
) \/
(
forall (values: (@list Z)) (n: Z) (k: Z) (blocks: (@list Z)) (sorted: (@list Z)) (allone: Z) (ones: Z) (oc: Z) (two: Z) (sad: Z) (use: Z) (k_2: Z)  (PreH1 : (n = ((@Zlength Z) (values)))) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 100000)) (PreH5 : (allone = 0)) (PreH6 : (ones <> 0)) (PreH7 : (0 <= oc)) (PreH8 : (oc <= n)) (PreH9 : (((@Zlength Z) (blocks)) = oc)) (PreH10 : (((@Zlength Z) (sorted)) = oc)) (PreH11 : (Permutation blocks sorted )) (PreH12 : (increasing sorted )) (PreH13 : (ExamOptimizationSummary values (sad + (2 * use ) ) two blocks )) (PreH14 : (OptimizationSafetyBounds (sad + (2 * use ) ) two blocks )) (PreH15 : (MinValue k two use )) (PreH16 : (k_2 = (k - use ))) (PreH17 : (sad = ((sad + (2 * use ) ) - (2 * use ) ))) (PreH18 : (0 <= use)) (PreH19 : (use <= k)) (PreH20 : (0 <= k_2)) (PreH21 : (k_2 <= n)),
  TT && emp 
|--
  EX (base_sad: Z) ,
  “ (ExamOptimizationSummary values base_sad two blocks ) ”
  &&  “ (OptimizationSafetyBounds base_sad two blocks ) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= ((sad + (2 * use ) ) - (2 * use ) )) ”
  &&  “ (((sad + (2 * use ) ) - (2 * use ) ) <= ((@Zlength Z) (values))) ”
  &&  “ (GreedyBlockState sorted 0 (k - use ) (base_sad - (2 * use ) ) (k - use ) ((sad + (2 * use ) ) - (2 * use ) ) ) ”
  &&  emp
).

Definition solver_entail_wit_18 :=
(
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (blocks: (@list Z)) (sorted: (@list Z)) (base_sad: Z) (allone: Z) (ones: Z) (oc: Z) (two: Z) (use: Z) (i: Z) (sad: Z) (k_2: Z)  (PreH1 : ((Znth (i - 0 ) sorted 0) <= k_2)) (PreH2 : (i < oc)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : (allone = 0)) (PreH8 : (ones <> 0)) (PreH9 : (0 <= oc)) (PreH10 : (oc <= n)) (PreH11 : (((@Zlength Z) (blocks)) = oc)) (PreH12 : (((@Zlength Z) (sorted)) = oc)) (PreH13 : (Permutation blocks sorted )) (PreH14 : (increasing sorted )) (PreH15 : (ExamOptimizationSummary values base_sad two blocks )) (PreH16 : (OptimizationSafetyBounds base_sad two blocks )) (PreH17 : (MinValue k two use )) (PreH18 : (0 <= use)) (PreH19 : (use <= k)) (PreH20 : (0 <= i)) (PreH21 : (i <= oc)) (PreH22 : (0 <= sad)) (PreH23 : (sad <= n)) (PreH24 : (0 <= k_2)) (PreH25 : (k_2 <= n)) (PreH26 : (GreedyBlockState sorted i (k - use ) (base_sad - (2 * use ) ) k_2 sad )),
  (IntArray.seg ones 0 oc sorted )
  **  (Int64Array.full a n values )
  **  (IntArray.undef_seg ones oc n )
|--
  EX (blocks_2: (@list Z))  (sorted_2: (@list Z))  (base_sad_2: Z) ,
  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (allone = 0) ”
  &&  “ (ones <> 0) ”
  &&  “ (0 <= oc) ”
  &&  “ (oc <= n) ”
  &&  “ (((@Zlength Z) (blocks_2)) = oc) ”
  &&  “ (((@Zlength Z) (sorted_2)) = oc) ”
  &&  “ (Permutation blocks_2 sorted_2 ) ”
  &&  “ (increasing sorted_2 ) ”
  &&  “ (ExamOptimizationSummary values base_sad_2 two blocks_2 ) ”
  &&  “ (OptimizationSafetyBounds base_sad_2 two blocks_2 ) ”
  &&  “ (MinValue k two use ) ”
  &&  “ (0 <= use) ”
  &&  “ (use <= k) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= oc) ”
  &&  “ (0 <= (sad - ((Znth (i - 0 ) sorted 0) + 1 ) )) ”
  &&  “ ((sad - ((Znth (i - 0 ) sorted 0) + 1 ) ) <= n) ”
  &&  “ (0 <= (k_2 - (Znth (i - 0 ) sorted 0) )) ”
  &&  “ ((k_2 - (Znth (i - 0 ) sorted 0) ) <= n) ”
  &&  “ (GreedyBlockState sorted_2 (i + 1 ) (k - use ) (base_sad_2 - (2 * use ) ) (k_2 - (Znth (i - 0 ) sorted 0) ) (sad - ((Znth (i - 0 ) sorted 0) + 1 ) ) ) ”
  &&  (Int64Array.full a n values )
  **  (IntArray.seg ones 0 oc sorted_2 )
  **  (IntArray.undef_seg ones oc n )
) \/
(
forall (values: (@list Z)) (n: Z) (k: Z) (blocks: (@list Z)) (sorted: (@list Z)) (base_sad: Z) (allone: Z) (ones: Z) (oc: Z) (two: Z) (use: Z) (i: Z) (sad: Z) (k_2: Z)  (PreH1 : ((Znth (i - 0 ) sorted 0) <= k_2)) (PreH2 : (i < oc)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : (allone = 0)) (PreH8 : (ones <> 0)) (PreH9 : (0 <= oc)) (PreH10 : (oc <= n)) (PreH11 : (((@Zlength Z) (blocks)) = oc)) (PreH12 : (((@Zlength Z) (sorted)) = oc)) (PreH13 : (Permutation blocks sorted )) (PreH14 : (increasing sorted )) (PreH15 : (ExamOptimizationSummary values base_sad two blocks )) (PreH16 : (OptimizationSafetyBounds base_sad two blocks )) (PreH17 : (MinValue k two use )) (PreH18 : (0 <= use)) (PreH19 : (use <= k)) (PreH20 : (0 <= i)) (PreH21 : (i <= oc)) (PreH22 : (0 <= sad)) (PreH23 : (sad <= n)) (PreH24 : (0 <= k_2)) (PreH25 : (k_2 <= n)) (PreH26 : (GreedyBlockState sorted i (k - use ) (base_sad - (2 * use ) ) k_2 sad )),
  TT && emp 
|--
  EX (base_sad_2: Z) ,
  “ (ExamOptimizationSummary values base_sad_2 two blocks ) ”
  &&  “ (OptimizationSafetyBounds base_sad_2 two blocks ) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= ((@Zlength Z) (blocks))) ”
  &&  “ (0 <= (sad - ((Znth (i - 0 ) sorted 0) + 1 ) )) ”
  &&  “ ((sad - ((Znth (i - 0 ) sorted 0) + 1 ) ) <= ((@Zlength Z) (values))) ”
  &&  “ (0 <= (k_2 - (Znth (i - 0 ) sorted 0) )) ”
  &&  “ ((k_2 - (Znth (i - 0 ) sorted 0) ) <= ((@Zlength Z) (values))) ”
  &&  “ (GreedyBlockState sorted (i + 1 ) (k - use ) (base_sad_2 - (2 * use ) ) (k_2 - (Znth (i - 0 ) sorted 0) ) (sad - ((Znth (i - 0 ) sorted 0) + 1 ) ) ) ”
  &&  emp
).

Definition solver_entail_wit_19_1 :=
(
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (blocks: (@list Z)) (sorted: (@list Z)) (base_sad: Z) (allone: Z) (ones: Z) (oc: Z) (two: Z) (use: Z) (i: Z) (sad: Z) (k_2: Z)  (PreH1 : ((sad - sad ) >= 0)) (PreH2 : (k_2 > sad)) (PreH3 : (i >= oc)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : (1 <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 100000)) (PreH8 : (allone = 0)) (PreH9 : (ones <> 0)) (PreH10 : (0 <= oc)) (PreH11 : (oc <= n)) (PreH12 : (((@Zlength Z) (blocks)) = oc)) (PreH13 : (((@Zlength Z) (sorted)) = oc)) (PreH14 : (Permutation blocks sorted )) (PreH15 : (increasing sorted )) (PreH16 : (ExamOptimizationSummary values base_sad two blocks )) (PreH17 : (OptimizationSafetyBounds base_sad two blocks )) (PreH18 : (MinValue k two use )) (PreH19 : (0 <= use)) (PreH20 : (use <= k)) (PreH21 : (0 <= i)) (PreH22 : (i <= oc)) (PreH23 : (0 <= sad)) (PreH24 : (sad <= n)) (PreH25 : (0 <= k_2)) (PreH26 : (k_2 <= n)) (PreH27 : (GreedyBlockState sorted i (k - use ) (base_sad - (2 * use ) ) k_2 sad )),
  (Int64Array.full a n values )
  **  (IntArray.seg ones 0 oc sorted )
  **  (IntArray.undef_seg ones oc n )
|--
  EX (blocks_2: (@list Z))  (sorted_2: (@list Z))  (base_sad_2: Z) ,
  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (ones <> 0) ”
  &&  “ (0 <= oc) ”
  &&  “ (oc <= n) ”
  &&  “ (((@Zlength Z) (blocks_2)) = oc) ”
  &&  “ (((@Zlength Z) (sorted_2)) = oc) ”
  &&  “ (Permutation blocks_2 sorted_2 ) ”
  &&  “ (increasing sorted_2 ) ”
  &&  “ (ExamOptimizationSummary values base_sad_2 two blocks_2 ) ”
  &&  “ (Spec k values (sad - sad ) ) ”
  &&  “ (0 <= (sad - sad )) ”
  &&  “ ((sad - sad ) < n) ”
  &&  “ (0 <= allone) ”
  &&  “ (allone <= 1) ”
  &&  “ (0 <= use) ”
  &&  “ (use <= n) ”
  &&  “ ((-n) <= sad) ”
  &&  “ (sad <= n) ”
  &&  (Int64Array.full a n values )
  **  (IntArray.seg ones 0 oc sorted_2 )
  **  (IntArray.undef_seg ones oc n )
) \/
(
forall (values: (@list Z)) (n: Z) (k: Z) (blocks: (@list Z)) (sorted: (@list Z)) (base_sad: Z) (allone: Z) (ones: Z) (oc: Z) (two: Z) (use: Z) (i: Z) (sad: Z) (k_2: Z)  (PreH1 : ((sad - sad ) >= 0)) (PreH2 : (k_2 > sad)) (PreH3 : (i >= oc)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : (1 <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 100000)) (PreH8 : (allone = 0)) (PreH9 : (ones <> 0)) (PreH10 : (0 <= oc)) (PreH11 : (oc <= n)) (PreH12 : (((@Zlength Z) (blocks)) = oc)) (PreH13 : (((@Zlength Z) (sorted)) = oc)) (PreH14 : (Permutation blocks sorted )) (PreH15 : (increasing sorted )) (PreH16 : (ExamOptimizationSummary values base_sad two blocks )) (PreH17 : (OptimizationSafetyBounds base_sad two blocks )) (PreH18 : (MinValue k two use )) (PreH19 : (0 <= use)) (PreH20 : (use <= k)) (PreH21 : (0 <= i)) (PreH22 : (i <= oc)) (PreH23 : (0 <= sad)) (PreH24 : (sad <= n)) (PreH25 : (0 <= k_2)) (PreH26 : (k_2 <= n)) (PreH27 : (GreedyBlockState sorted i (k - use ) (base_sad - (2 * use ) ) k_2 sad )),
  TT && emp 
|--
  “ (Spec k values (sad - sad ) ) ”
  &&  emp
).

Definition solver_entail_wit_19_1_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (k: Z) (blocks: (@list Z)) (sorted: (@list Z)) (base_sad: Z) (allone: Z) (ones: Z) (oc: Z) (two: Z) (use: Z) (i: Z) (sad: Z) (k_2: Z)  (PreH1 : ((sad - sad ) >= 0)) (PreH2 : (k_2 > sad)) (PreH3 : (i >= oc)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : (1 <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 100000)) (PreH8 : (allone = 0)) (PreH9 : (ones <> 0)) (PreH10 : (0 <= oc)) (PreH11 : (oc <= n)) (PreH12 : (((@Zlength Z) (blocks)) = oc)) (PreH13 : (((@Zlength Z) (sorted)) = oc)) (PreH14 : (Permutation blocks sorted )) (PreH15 : (increasing sorted )) (PreH16 : (ExamOptimizationSummary values base_sad two blocks )) (PreH17 : (OptimizationSafetyBounds base_sad two blocks )) (PreH18 : (MinValue k two use )) (PreH19 : (0 <= use)) (PreH20 : (use <= k)) (PreH21 : (0 <= i)) (PreH22 : (i <= oc)) (PreH23 : (0 <= sad)) (PreH24 : (sad <= n)) (PreH25 : (0 <= k_2)) (PreH26 : (k_2 <= n)) (PreH27 : (GreedyBlockState sorted i (k - use ) (base_sad - (2 * use ) ) k_2 sad )),
  (Spec k values (sad - sad ) )
.

Definition solver_entail_wit_19_2 :=
(
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (blocks: (@list Z)) (sorted: (@list Z)) (base_sad: Z) (allone: Z) (ones: Z) (oc: Z) (two: Z) (use: Z) (i: Z) (sad: Z) (k_2: Z)  (PreH1 : ((sad - sad ) >= 0)) (PreH2 : (k_2 > sad)) (PreH3 : ((Znth (i - 0 ) sorted 0) > k_2)) (PreH4 : (i < oc)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 100000)) (PreH9 : (allone = 0)) (PreH10 : (ones <> 0)) (PreH11 : (0 <= oc)) (PreH12 : (oc <= n)) (PreH13 : (((@Zlength Z) (blocks)) = oc)) (PreH14 : (((@Zlength Z) (sorted)) = oc)) (PreH15 : (Permutation blocks sorted )) (PreH16 : (increasing sorted )) (PreH17 : (ExamOptimizationSummary values base_sad two blocks )) (PreH18 : (OptimizationSafetyBounds base_sad two blocks )) (PreH19 : (MinValue k two use )) (PreH20 : (0 <= use)) (PreH21 : (use <= k)) (PreH22 : (0 <= i)) (PreH23 : (i <= oc)) (PreH24 : (0 <= sad)) (PreH25 : (sad <= n)) (PreH26 : (0 <= k_2)) (PreH27 : (k_2 <= n)) (PreH28 : (GreedyBlockState sorted i (k - use ) (base_sad - (2 * use ) ) k_2 sad )),
  (IntArray.seg ones 0 oc sorted )
  **  (Int64Array.full a n values )
  **  (IntArray.undef_seg ones oc n )
|--
  EX (blocks_2: (@list Z))  (sorted_2: (@list Z))  (base_sad_2: Z) ,
  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (ones <> 0) ”
  &&  “ (0 <= oc) ”
  &&  “ (oc <= n) ”
  &&  “ (((@Zlength Z) (blocks_2)) = oc) ”
  &&  “ (((@Zlength Z) (sorted_2)) = oc) ”
  &&  “ (Permutation blocks_2 sorted_2 ) ”
  &&  “ (increasing sorted_2 ) ”
  &&  “ (ExamOptimizationSummary values base_sad_2 two blocks_2 ) ”
  &&  “ (Spec k values (sad - sad ) ) ”
  &&  “ (0 <= (sad - sad )) ”
  &&  “ ((sad - sad ) < n) ”
  &&  “ (0 <= allone) ”
  &&  “ (allone <= 1) ”
  &&  “ (0 <= use) ”
  &&  “ (use <= n) ”
  &&  “ ((-n) <= sad) ”
  &&  “ (sad <= n) ”
  &&  (Int64Array.full a n values )
  **  (IntArray.seg ones 0 oc sorted_2 )
  **  (IntArray.undef_seg ones oc n )
) \/
(
forall (values: (@list Z)) (n: Z) (k: Z) (blocks: (@list Z)) (sorted: (@list Z)) (base_sad: Z) (allone: Z) (ones: Z) (oc: Z) (two: Z) (use: Z) (i: Z) (sad: Z) (k_2: Z)  (PreH1 : ((sad - sad ) >= 0)) (PreH2 : (k_2 > sad)) (PreH3 : ((Znth (i - 0 ) sorted 0) > k_2)) (PreH4 : (i < oc)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 100000)) (PreH9 : (allone = 0)) (PreH10 : (ones <> 0)) (PreH11 : (0 <= oc)) (PreH12 : (oc <= n)) (PreH13 : (((@Zlength Z) (blocks)) = oc)) (PreH14 : (((@Zlength Z) (sorted)) = oc)) (PreH15 : (Permutation blocks sorted )) (PreH16 : (increasing sorted )) (PreH17 : (ExamOptimizationSummary values base_sad two blocks )) (PreH18 : (OptimizationSafetyBounds base_sad two blocks )) (PreH19 : (MinValue k two use )) (PreH20 : (0 <= use)) (PreH21 : (use <= k)) (PreH22 : (0 <= i)) (PreH23 : (i <= oc)) (PreH24 : (0 <= sad)) (PreH25 : (sad <= n)) (PreH26 : (0 <= k_2)) (PreH27 : (k_2 <= n)) (PreH28 : (GreedyBlockState sorted i (k - use ) (base_sad - (2 * use ) ) k_2 sad )),
  TT && emp 
|--
  “ (Spec k values (sad - sad ) ) ”
  &&  emp
).

Definition solver_entail_wit_19_2_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (k: Z) (blocks: (@list Z)) (sorted: (@list Z)) (base_sad: Z) (allone: Z) (ones: Z) (oc: Z) (two: Z) (use: Z) (i: Z) (sad: Z) (k_2: Z)  (PreH1 : ((sad - sad ) >= 0)) (PreH2 : (k_2 > sad)) (PreH3 : ((Znth (i - 0 ) sorted 0) > k_2)) (PreH4 : (i < oc)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 100000)) (PreH9 : (allone = 0)) (PreH10 : (ones <> 0)) (PreH11 : (0 <= oc)) (PreH12 : (oc <= n)) (PreH13 : (((@Zlength Z) (blocks)) = oc)) (PreH14 : (((@Zlength Z) (sorted)) = oc)) (PreH15 : (Permutation blocks sorted )) (PreH16 : (increasing sorted )) (PreH17 : (ExamOptimizationSummary values base_sad two blocks )) (PreH18 : (OptimizationSafetyBounds base_sad two blocks )) (PreH19 : (MinValue k two use )) (PreH20 : (0 <= use)) (PreH21 : (use <= k)) (PreH22 : (0 <= i)) (PreH23 : (i <= oc)) (PreH24 : (0 <= sad)) (PreH25 : (sad <= n)) (PreH26 : (0 <= k_2)) (PreH27 : (k_2 <= n)) (PreH28 : (GreedyBlockState sorted i (k - use ) (base_sad - (2 * use ) ) k_2 sad )),
  (Spec k values (sad - sad ) )
.

Definition solver_entail_wit_19_3 :=
(
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (blocks: (@list Z)) (sorted: (@list Z)) (base_sad: Z) (allone: Z) (ones: Z) (oc: Z) (two: Z) (use: Z) (i: Z) (sad: Z) (k_2: Z)  (PreH1 : ((sad - k_2 ) >= 0)) (PreH2 : (k_2 <= sad)) (PreH3 : (i >= oc)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : (1 <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 100000)) (PreH8 : (allone = 0)) (PreH9 : (ones <> 0)) (PreH10 : (0 <= oc)) (PreH11 : (oc <= n)) (PreH12 : (((@Zlength Z) (blocks)) = oc)) (PreH13 : (((@Zlength Z) (sorted)) = oc)) (PreH14 : (Permutation blocks sorted )) (PreH15 : (increasing sorted )) (PreH16 : (ExamOptimizationSummary values base_sad two blocks )) (PreH17 : (OptimizationSafetyBounds base_sad two blocks )) (PreH18 : (MinValue k two use )) (PreH19 : (0 <= use)) (PreH20 : (use <= k)) (PreH21 : (0 <= i)) (PreH22 : (i <= oc)) (PreH23 : (0 <= sad)) (PreH24 : (sad <= n)) (PreH25 : (0 <= k_2)) (PreH26 : (k_2 <= n)) (PreH27 : (GreedyBlockState sorted i (k - use ) (base_sad - (2 * use ) ) k_2 sad )),
  (Int64Array.full a n values )
  **  (IntArray.seg ones 0 oc sorted )
  **  (IntArray.undef_seg ones oc n )
|--
  EX (blocks_2: (@list Z))  (sorted_2: (@list Z))  (base_sad_2: Z) ,
  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (ones <> 0) ”
  &&  “ (0 <= oc) ”
  &&  “ (oc <= n) ”
  &&  “ (((@Zlength Z) (blocks_2)) = oc) ”
  &&  “ (((@Zlength Z) (sorted_2)) = oc) ”
  &&  “ (Permutation blocks_2 sorted_2 ) ”
  &&  “ (increasing sorted_2 ) ”
  &&  “ (ExamOptimizationSummary values base_sad_2 two blocks_2 ) ”
  &&  “ (Spec k values (sad - k_2 ) ) ”
  &&  “ (0 <= (sad - k_2 )) ”
  &&  “ ((sad - k_2 ) < n) ”
  &&  “ (0 <= allone) ”
  &&  “ (allone <= 1) ”
  &&  “ (0 <= use) ”
  &&  “ (use <= n) ”
  &&  “ ((-n) <= k_2) ”
  &&  “ (k_2 <= n) ”
  &&  (Int64Array.full a n values )
  **  (IntArray.seg ones 0 oc sorted_2 )
  **  (IntArray.undef_seg ones oc n )
) \/
(
forall (values: (@list Z)) (n: Z) (k: Z) (blocks: (@list Z)) (sorted: (@list Z)) (base_sad: Z) (allone: Z) (ones: Z) (oc: Z) (two: Z) (use: Z) (i: Z) (sad: Z) (k_2: Z)  (PreH1 : ((sad - k_2 ) >= 0)) (PreH2 : (k_2 <= sad)) (PreH3 : (i >= oc)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : (1 <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 100000)) (PreH8 : (allone = 0)) (PreH9 : (ones <> 0)) (PreH10 : (0 <= oc)) (PreH11 : (oc <= n)) (PreH12 : (((@Zlength Z) (blocks)) = oc)) (PreH13 : (((@Zlength Z) (sorted)) = oc)) (PreH14 : (Permutation blocks sorted )) (PreH15 : (increasing sorted )) (PreH16 : (ExamOptimizationSummary values base_sad two blocks )) (PreH17 : (OptimizationSafetyBounds base_sad two blocks )) (PreH18 : (MinValue k two use )) (PreH19 : (0 <= use)) (PreH20 : (use <= k)) (PreH21 : (0 <= i)) (PreH22 : (i <= oc)) (PreH23 : (0 <= sad)) (PreH24 : (sad <= n)) (PreH25 : (0 <= k_2)) (PreH26 : (k_2 <= n)) (PreH27 : (GreedyBlockState sorted i (k - use ) (base_sad - (2 * use ) ) k_2 sad )),
  TT && emp 
|--
  “ ((sad - k_2 ) < n) ”
  &&  “ (Spec k values (sad - k_2 ) ) ”
  &&  emp
).

Definition solver_entail_wit_19_3_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (k: Z) (blocks: (@list Z)) (sorted: (@list Z)) (base_sad: Z) (allone: Z) (ones: Z) (oc: Z) (two: Z) (use: Z) (i: Z) (sad: Z) (k_2: Z)  (PreH1 : ((sad - k_2 ) >= 0)) (PreH2 : (k_2 <= sad)) (PreH3 : (i >= oc)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : (1 <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 100000)) (PreH8 : (allone = 0)) (PreH9 : (ones <> 0)) (PreH10 : (0 <= oc)) (PreH11 : (oc <= n)) (PreH12 : (((@Zlength Z) (blocks)) = oc)) (PreH13 : (((@Zlength Z) (sorted)) = oc)) (PreH14 : (Permutation blocks sorted )) (PreH15 : (increasing sorted )) (PreH16 : (ExamOptimizationSummary values base_sad two blocks )) (PreH17 : (OptimizationSafetyBounds base_sad two blocks )) (PreH18 : (MinValue k two use )) (PreH19 : (0 <= use)) (PreH20 : (use <= k)) (PreH21 : (0 <= i)) (PreH22 : (i <= oc)) (PreH23 : (0 <= sad)) (PreH24 : (sad <= n)) (PreH25 : (0 <= k_2)) (PreH26 : (k_2 <= n)) (PreH27 : (GreedyBlockState sorted i (k - use ) (base_sad - (2 * use ) ) k_2 sad )),
  ((sad - k_2 ) < n)
.

Definition solver_entail_wit_19_3_split_goal_2 :=
forall (values: (@list Z)) (n: Z) (k: Z) (blocks: (@list Z)) (sorted: (@list Z)) (base_sad: Z) (allone: Z) (ones: Z) (oc: Z) (two: Z) (use: Z) (i: Z) (sad: Z) (k_2: Z)  (PreH1 : ((sad - k_2 ) >= 0)) (PreH2 : (k_2 <= sad)) (PreH3 : (i >= oc)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : (1 <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 100000)) (PreH8 : (allone = 0)) (PreH9 : (ones <> 0)) (PreH10 : (0 <= oc)) (PreH11 : (oc <= n)) (PreH12 : (((@Zlength Z) (blocks)) = oc)) (PreH13 : (((@Zlength Z) (sorted)) = oc)) (PreH14 : (Permutation blocks sorted )) (PreH15 : (increasing sorted )) (PreH16 : (ExamOptimizationSummary values base_sad two blocks )) (PreH17 : (OptimizationSafetyBounds base_sad two blocks )) (PreH18 : (MinValue k two use )) (PreH19 : (0 <= use)) (PreH20 : (use <= k)) (PreH21 : (0 <= i)) (PreH22 : (i <= oc)) (PreH23 : (0 <= sad)) (PreH24 : (sad <= n)) (PreH25 : (0 <= k_2)) (PreH26 : (k_2 <= n)) (PreH27 : (GreedyBlockState sorted i (k - use ) (base_sad - (2 * use ) ) k_2 sad )),
  (Spec k values (sad - k_2 ) )
.

Definition solver_entail_wit_19_4 :=
(
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (blocks: (@list Z)) (sorted: (@list Z)) (base_sad: Z) (allone: Z) (ones: Z) (oc: Z) (two: Z) (use: Z) (i: Z) (sad: Z) (k_2: Z)  (PreH1 : ((sad - k_2 ) >= 0)) (PreH2 : (k_2 <= sad)) (PreH3 : ((Znth (i - 0 ) sorted 0) > k_2)) (PreH4 : (i < oc)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 100000)) (PreH9 : (allone = 0)) (PreH10 : (ones <> 0)) (PreH11 : (0 <= oc)) (PreH12 : (oc <= n)) (PreH13 : (((@Zlength Z) (blocks)) = oc)) (PreH14 : (((@Zlength Z) (sorted)) = oc)) (PreH15 : (Permutation blocks sorted )) (PreH16 : (increasing sorted )) (PreH17 : (ExamOptimizationSummary values base_sad two blocks )) (PreH18 : (OptimizationSafetyBounds base_sad two blocks )) (PreH19 : (MinValue k two use )) (PreH20 : (0 <= use)) (PreH21 : (use <= k)) (PreH22 : (0 <= i)) (PreH23 : (i <= oc)) (PreH24 : (0 <= sad)) (PreH25 : (sad <= n)) (PreH26 : (0 <= k_2)) (PreH27 : (k_2 <= n)) (PreH28 : (GreedyBlockState sorted i (k - use ) (base_sad - (2 * use ) ) k_2 sad )),
  (IntArray.seg ones 0 oc sorted )
  **  (Int64Array.full a n values )
  **  (IntArray.undef_seg ones oc n )
|--
  EX (blocks_2: (@list Z))  (sorted_2: (@list Z))  (base_sad_2: Z) ,
  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (ones <> 0) ”
  &&  “ (0 <= oc) ”
  &&  “ (oc <= n) ”
  &&  “ (((@Zlength Z) (blocks_2)) = oc) ”
  &&  “ (((@Zlength Z) (sorted_2)) = oc) ”
  &&  “ (Permutation blocks_2 sorted_2 ) ”
  &&  “ (increasing sorted_2 ) ”
  &&  “ (ExamOptimizationSummary values base_sad_2 two blocks_2 ) ”
  &&  “ (Spec k values (sad - k_2 ) ) ”
  &&  “ (0 <= (sad - k_2 )) ”
  &&  “ ((sad - k_2 ) < n) ”
  &&  “ (0 <= allone) ”
  &&  “ (allone <= 1) ”
  &&  “ (0 <= use) ”
  &&  “ (use <= n) ”
  &&  “ ((-n) <= k_2) ”
  &&  “ (k_2 <= n) ”
  &&  (Int64Array.full a n values )
  **  (IntArray.seg ones 0 oc sorted_2 )
  **  (IntArray.undef_seg ones oc n )
) \/
(
forall (values: (@list Z)) (n: Z) (k: Z) (blocks: (@list Z)) (sorted: (@list Z)) (base_sad: Z) (allone: Z) (ones: Z) (oc: Z) (two: Z) (use: Z) (i: Z) (sad: Z) (k_2: Z)  (PreH1 : ((sad - k_2 ) >= 0)) (PreH2 : (k_2 <= sad)) (PreH3 : ((Znth (i - 0 ) sorted 0) > k_2)) (PreH4 : (i < oc)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 100000)) (PreH9 : (allone = 0)) (PreH10 : (ones <> 0)) (PreH11 : (0 <= oc)) (PreH12 : (oc <= n)) (PreH13 : (((@Zlength Z) (blocks)) = oc)) (PreH14 : (((@Zlength Z) (sorted)) = oc)) (PreH15 : (Permutation blocks sorted )) (PreH16 : (increasing sorted )) (PreH17 : (ExamOptimizationSummary values base_sad two blocks )) (PreH18 : (OptimizationSafetyBounds base_sad two blocks )) (PreH19 : (MinValue k two use )) (PreH20 : (0 <= use)) (PreH21 : (use <= k)) (PreH22 : (0 <= i)) (PreH23 : (i <= oc)) (PreH24 : (0 <= sad)) (PreH25 : (sad <= n)) (PreH26 : (0 <= k_2)) (PreH27 : (k_2 <= n)) (PreH28 : (GreedyBlockState sorted i (k - use ) (base_sad - (2 * use ) ) k_2 sad )),
  TT && emp 
|--
  “ ((sad - k_2 ) < n) ”
  &&  “ (Spec k values (sad - k_2 ) ) ”
  &&  emp
).

Definition solver_entail_wit_19_4_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (k: Z) (blocks: (@list Z)) (sorted: (@list Z)) (base_sad: Z) (allone: Z) (ones: Z) (oc: Z) (two: Z) (use: Z) (i: Z) (sad: Z) (k_2: Z)  (PreH1 : ((sad - k_2 ) >= 0)) (PreH2 : (k_2 <= sad)) (PreH3 : ((Znth (i - 0 ) sorted 0) > k_2)) (PreH4 : (i < oc)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 100000)) (PreH9 : (allone = 0)) (PreH10 : (ones <> 0)) (PreH11 : (0 <= oc)) (PreH12 : (oc <= n)) (PreH13 : (((@Zlength Z) (blocks)) = oc)) (PreH14 : (((@Zlength Z) (sorted)) = oc)) (PreH15 : (Permutation blocks sorted )) (PreH16 : (increasing sorted )) (PreH17 : (ExamOptimizationSummary values base_sad two blocks )) (PreH18 : (OptimizationSafetyBounds base_sad two blocks )) (PreH19 : (MinValue k two use )) (PreH20 : (0 <= use)) (PreH21 : (use <= k)) (PreH22 : (0 <= i)) (PreH23 : (i <= oc)) (PreH24 : (0 <= sad)) (PreH25 : (sad <= n)) (PreH26 : (0 <= k_2)) (PreH27 : (k_2 <= n)) (PreH28 : (GreedyBlockState sorted i (k - use ) (base_sad - (2 * use ) ) k_2 sad )),
  ((sad - k_2 ) < n)
.

Definition solver_entail_wit_19_4_split_goal_2 :=
forall (values: (@list Z)) (n: Z) (k: Z) (blocks: (@list Z)) (sorted: (@list Z)) (base_sad: Z) (allone: Z) (ones: Z) (oc: Z) (two: Z) (use: Z) (i: Z) (sad: Z) (k_2: Z)  (PreH1 : ((sad - k_2 ) >= 0)) (PreH2 : (k_2 <= sad)) (PreH3 : ((Znth (i - 0 ) sorted 0) > k_2)) (PreH4 : (i < oc)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 100000)) (PreH9 : (allone = 0)) (PreH10 : (ones <> 0)) (PreH11 : (0 <= oc)) (PreH12 : (oc <= n)) (PreH13 : (((@Zlength Z) (blocks)) = oc)) (PreH14 : (((@Zlength Z) (sorted)) = oc)) (PreH15 : (Permutation blocks sorted )) (PreH16 : (increasing sorted )) (PreH17 : (ExamOptimizationSummary values base_sad two blocks )) (PreH18 : (OptimizationSafetyBounds base_sad two blocks )) (PreH19 : (MinValue k two use )) (PreH20 : (0 <= use)) (PreH21 : (use <= k)) (PreH22 : (0 <= i)) (PreH23 : (i <= oc)) (PreH24 : (0 <= sad)) (PreH25 : (sad <= n)) (PreH26 : (0 <= k_2)) (PreH27 : (k_2 <= n)) (PreH28 : (GreedyBlockState sorted i (k - use ) (base_sad - (2 * use ) ) k_2 sad )),
  (Spec k values (sad - k_2 ) )
.

Definition solver_return_wit_1 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (blocks: (@list Z)) (sorted: (@list Z)) (base_sad: Z) (ones: Z) (oc: Z) (two: Z) (sad: Z) (allone: Z) (use: Z) (k_2: Z)  (PreH1 : (n = ((@Zlength Z) (values)))) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 100000)) (PreH5 : (ones <> 0)) (PreH6 : (0 <= oc)) (PreH7 : (oc <= n)) (PreH8 : (((@Zlength Z) (blocks)) = oc)) (PreH9 : (((@Zlength Z) (sorted)) = oc)) (PreH10 : (Permutation blocks sorted )) (PreH11 : (increasing sorted )) (PreH12 : (ExamOptimizationSummary values base_sad two blocks )) (PreH13 : (Spec k values sad )) (PreH14 : (0 <= sad)) (PreH15 : (sad < n)) (PreH16 : (0 <= allone)) (PreH17 : (allone <= 1)) (PreH18 : (0 <= use)) (PreH19 : (use <= n)) (PreH20 : ((-n) <= k_2)) (PreH21 : (k_2 <= n)),
  (Int64Array.full a n values )
|--
  “ (Spec k values sad ) ”
  &&  (Int64Array.full a n values )
.

Definition solver_return_wit_2 :=
(
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (i: Z) (allone: Z)  (PreH1 : (k = n)) (PreH2 : (i >= n)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= allone)) (PreH11 : (allone <= 1)) (PreH12 : (AllOnePrefix values i allone )) (PreH13 : (allone <> 0)),
  (Int64Array.full a n values )
|--
  “ (Spec k values 0 ) ”
  &&  (Int64Array.full a n values )
) \/
(
forall (values: (@list Z)) (n: Z) (k: Z) (i: Z) (allone: Z)  (PreH1 : (k = n)) (PreH2 : (i >= n)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= allone)) (PreH11 : (allone <= 1)) (PreH12 : (AllOnePrefix values i allone )) (PreH13 : (allone <> 0)),
  TT && emp 
|--
  “ (Spec n values 0 ) ”
  &&  emp
).

Definition solver_return_wit_2_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (k: Z) (i: Z) (allone: Z)  (PreH1 : (k = n)) (PreH2 : (i >= n)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= allone)) (PreH11 : (allone <= 1)) (PreH12 : (AllOnePrefix values i allone )) (PreH13 : (allone <> 0)),
  (Spec n values 0 )
.

Definition solver_return_wit_3 :=
(
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (i: Z) (allone: Z)  (PreH1 : (k <> n)) (PreH2 : (i >= n)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= allone)) (PreH11 : (allone <= 1)) (PreH12 : (AllOnePrefix values i allone )) (PreH13 : (allone <> 0)),
  (Int64Array.full a n values )
|--
  “ (Spec k values (n - k ) ) ”
  &&  (Int64Array.full a n values )
) \/
(
forall (values: (@list Z)) (n: Z) (k: Z) (i: Z) (allone: Z)  (PreH1 : (k <> n)) (PreH2 : (i >= n)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= allone)) (PreH11 : (allone <= 1)) (PreH12 : (AllOnePrefix values i allone )) (PreH13 : (allone <> 0)),
  TT && emp 
|--
  “ (Spec k values (n - k ) ) ”
  &&  emp
).

Definition solver_return_wit_3_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (k: Z) (i: Z) (allone: Z)  (PreH1 : (k <> n)) (PreH2 : (i >= n)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= allone)) (PreH11 : (allone <= 1)) (PreH12 : (AllOnePrefix values i allone )) (PreH13 : (allone <> 0)),
  (Spec k values (n - k ) )
.

Definition solver_partial_solve_wit_1 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (i: Z) (allone: Z)  (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Z) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= allone)) (PreH10 : (allone <= 1)) (PreH11 : (AllOnePrefix values i allone )),
  (Int64Array.full a n values )
|--
  “ (i < n) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= allone) ”
  &&  “ (allone <= 1) ”
  &&  “ (AllOnePrefix values i allone ) ”
  &&  (((a + (i * sizeof(INT64)))) # Int64  |-> (Znth i values 0))
  **  (Int64Array.missing_i a i 0 n values )
.

Definition solver_partial_solve_wit_2 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (allone: Z) (two: Z) (i: Z) (sad: Z)  (PreH1 : ((i + 1 ) < n)) (PreH2 : (n = ((@Zlength Z) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH7 : (allone = 0)) (PreH8 : (two = 0)) (PreH9 : (AllOnePrefix values n allone )) (PreH10 : (0 <= i)) (PreH11 : (i <= (n - 1 ))) (PreH12 : (0 <= sad)) (PreH13 : (sad <= i)) (PreH14 : (CoprimeEdgePrefixCount values i sad )),
  (Int64Array.full a n values )
|--
  “ ((i + 1 ) < n) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (allone = 0) ”
  &&  “ (two = 0) ”
  &&  “ (AllOnePrefix values n allone ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= (n - 1 )) ”
  &&  “ (0 <= sad) ”
  &&  “ (sad <= i) ”
  &&  “ (CoprimeEdgePrefixCount values i sad ) ”
  &&  (((a + (i * sizeof(INT64)))) # Int64  |-> (Znth i values 0))
  **  (Int64Array.missing_i a i 0 n values )
.

Definition solver_partial_solve_wit_3 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (allone: Z) (two: Z) (i: Z) (sad: Z)  (PreH1 : ((i + 1 ) < n)) (PreH2 : (n = ((@Zlength Z) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH7 : (allone = 0)) (PreH8 : (two = 0)) (PreH9 : (AllOnePrefix values n allone )) (PreH10 : (0 <= i)) (PreH11 : (i <= (n - 1 ))) (PreH12 : (0 <= sad)) (PreH13 : (sad <= i)) (PreH14 : (CoprimeEdgePrefixCount values i sad )),
  (Int64Array.full a n values )
|--
  “ ((i + 1 ) < n) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (allone = 0) ”
  &&  “ (two = 0) ”
  &&  “ (AllOnePrefix values n allone ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= (n - 1 )) ”
  &&  “ (0 <= sad) ”
  &&  “ (sad <= i) ”
  &&  “ (CoprimeEdgePrefixCount values i sad ) ”
  &&  (((a + ((i + 1 ) * sizeof(INT64)))) # Int64  |-> (Znth (i + 1 ) values 0))
  **  (Int64Array.missing_i a (i + 1 ) 0 n values )
.

Definition solver_partial_solve_wit_4 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (allone: Z) (two: Z) (i: Z) (sad: Z)  (PreH1 : ((i + 1 ) < n)) (PreH2 : (n = ((@Zlength Z) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH7 : (allone = 0)) (PreH8 : (two = 0)) (PreH9 : (AllOnePrefix values n allone )) (PreH10 : (0 <= i)) (PreH11 : (i <= (n - 1 ))) (PreH12 : (0 <= sad)) (PreH13 : (sad <= i)) (PreH14 : (CoprimeEdgePrefixCount values i sad )),
  (Int64Array.full a n values )
|--
  “ (0 <= (Znth i values 0)) ”
  &&  “ ((Znth i values 0) <= 1000000000) ”
  &&  “ (0 <= (Znth (i + 1 ) values 0)) ”
  &&  “ ((Znth (i + 1 ) values 0) <= 1000000000) ”
  &&  “ ((i + 1 ) < n) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (allone = 0) ”
  &&  “ (two = 0) ”
  &&  “ (AllOnePrefix values n allone ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= (n - 1 )) ”
  &&  “ (0 <= sad) ”
  &&  “ (sad <= i) ”
  &&  “ (CoprimeEdgePrefixCount values i sad ) ”
  &&  (Int64Array.full a n values )
.

Definition solver_partial_solve_wit_5 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (allone: Z) (sad: Z) (i: Z) (two: Z)  (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Z) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH7 : (allone = 0)) (PreH8 : (AllOnePrefix values n allone )) (PreH9 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH10 : (0 <= sad)) (PreH11 : (sad < n)) (PreH12 : (0 <= i)) (PreH13 : (i <= n)) (PreH14 : (0 <= two)) (PreH15 : ((2 * two ) <= i)) (PreH16 : ((Znth (i - 1 ) values 0) = 1)) (PreH17 : (PairSavingsPrefix values i two )),
  (Int64Array.full a n values )
|--
  “ (i < n) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (allone = 0) ”
  &&  “ (AllOnePrefix values n allone ) ”
  &&  “ (CoprimeEdgePrefixCount values (n - 1 ) sad ) ”
  &&  “ (0 <= sad) ”
  &&  “ (sad < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= two) ”
  &&  “ ((2 * two ) <= i) ”
  &&  “ ((Znth (i - 1 ) values 0) = 1) ”
  &&  “ (PairSavingsPrefix values i two ) ”
  &&  (((a + (i * sizeof(INT64)))) # Int64  |-> (Znth i values 0))
  **  (Int64Array.missing_i a i 0 n values )
.

Definition solver_partial_solve_wit_6 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (allone: Z) (sad: Z) (i: Z) (two: Z)  (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Z) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH7 : (allone = 0)) (PreH8 : (AllOnePrefix values n allone )) (PreH9 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH10 : (0 <= sad)) (PreH11 : (sad < n)) (PreH12 : (0 <= i)) (PreH13 : (i <= n)) (PreH14 : (0 <= two)) (PreH15 : ((2 * two ) <= i)) (PreH16 : ((Znth i values 0) = 1)) (PreH17 : (PairSavingsPrefix values i two )),
  (Int64Array.full a n values )
|--
  “ (i < n) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (allone = 0) ”
  &&  “ (AllOnePrefix values n allone ) ”
  &&  “ (CoprimeEdgePrefixCount values (n - 1 ) sad ) ”
  &&  “ (0 <= sad) ”
  &&  “ (sad < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= two) ”
  &&  “ ((2 * two ) <= i) ”
  &&  “ ((Znth i values 0) = 1) ”
  &&  “ (PairSavingsPrefix values i two ) ”
  &&  (((a + (i * sizeof(INT64)))) # Int64  |-> (Znth i values 0))
  **  (Int64Array.missing_i a i 0 n values )
.

Definition solver_partial_solve_wit_7 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (allone: Z) (sad: Z) (i: Z) (two: Z)  (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Z) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH7 : (allone = 0)) (PreH8 : (AllOnePrefix values n allone )) (PreH9 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH10 : (0 <= sad)) (PreH11 : (sad < n)) (PreH12 : (0 <= i)) (PreH13 : (i <= n)) (PreH14 : (0 <= two)) (PreH15 : ((2 * two ) <= i)) (PreH16 : (i = 0)) (PreH17 : (PairSavingsPrefix values i two )),
  (Int64Array.full a n values )
|--
  “ (i < n) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (allone = 0) ”
  &&  “ (AllOnePrefix values n allone ) ”
  &&  “ (CoprimeEdgePrefixCount values (n - 1 ) sad ) ”
  &&  “ (0 <= sad) ”
  &&  “ (sad < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= two) ”
  &&  “ ((2 * two ) <= i) ”
  &&  “ (i = 0) ”
  &&  “ (PairSavingsPrefix values i two ) ”
  &&  (((a + (i * sizeof(INT64)))) # Int64  |-> (Znth i values 0))
  **  (Int64Array.missing_i a i 0 n values )
.

Definition solver_partial_solve_wit_8 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (allone: Z) (sad: Z) (i: Z) (two: Z) (run: Z) (scan_savings: Z)  (PreH1 : ((i + 1 ) < n)) (PreH2 : (n = ((@Zlength Z) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH7 : (allone = 0)) (PreH8 : (AllOnePrefix values n allone )) (PreH9 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH10 : (0 <= sad)) (PreH11 : (sad < n)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (0 <= two)) (PreH15 : (0 <= run)) (PreH16 : (run <= (i + 1 ))) (PreH17 : (PairRunSuffix values (i + 1 ) run )) (PreH18 : (scan_savings = (two + (run ÷ 2 ) ))) (PreH19 : (PairSavingsScan values (i + 1 ) two run scan_savings )),
  (Int64Array.full a n values )
|--
  “ ((i + 1 ) < n) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (allone = 0) ”
  &&  “ (AllOnePrefix values n allone ) ”
  &&  “ (CoprimeEdgePrefixCount values (n - 1 ) sad ) ”
  &&  “ (0 <= sad) ”
  &&  “ (sad < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= two) ”
  &&  “ (0 <= run) ”
  &&  “ (run <= (i + 1 )) ”
  &&  “ (PairRunSuffix values (i + 1 ) run ) ”
  &&  “ (scan_savings = (two + (run ÷ 2 ) )) ”
  &&  “ (PairSavingsScan values (i + 1 ) two run scan_savings ) ”
  &&  (((a + ((i + 1 ) * sizeof(INT64)))) # Int64  |-> (Znth (i + 1 ) values 0))
  **  (Int64Array.missing_i a (i + 1 ) 0 n values )
.

Definition solver_partial_solve_wit_9 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (allone: Z) (sad: Z) (i: Z) (two: Z) (run: Z) (scan_savings: Z)  (PreH1 : ((Znth (i + 1 ) values 0) <> 1)) (PreH2 : ((i + 1 ) < n)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH8 : (allone = 0)) (PreH9 : (AllOnePrefix values n allone )) (PreH10 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH11 : (0 <= sad)) (PreH12 : (sad < n)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (0 <= two)) (PreH16 : (0 <= run)) (PreH17 : (run <= (i + 1 ))) (PreH18 : (PairRunSuffix values (i + 1 ) run )) (PreH19 : (scan_savings = (two + (run ÷ 2 ) ))) (PreH20 : (PairSavingsScan values (i + 1 ) two run scan_savings )),
  (Int64Array.full a n values )
|--
  “ ((Znth (i + 1 ) values 0) <> 1) ”
  &&  “ ((i + 1 ) < n) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (allone = 0) ”
  &&  “ (AllOnePrefix values n allone ) ”
  &&  “ (CoprimeEdgePrefixCount values (n - 1 ) sad ) ”
  &&  “ (0 <= sad) ”
  &&  “ (sad < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= two) ”
  &&  “ (0 <= run) ”
  &&  “ (run <= (i + 1 )) ”
  &&  “ (PairRunSuffix values (i + 1 ) run ) ”
  &&  “ (scan_savings = (two + (run ÷ 2 ) )) ”
  &&  “ (PairSavingsScan values (i + 1 ) two run scan_savings ) ”
  &&  (((a + (i * sizeof(INT64)))) # Int64  |-> (Znth i values 0))
  **  (Int64Array.missing_i a i 0 n values )
.

Definition solver_partial_solve_wit_10 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (allone: Z) (sad: Z) (i: Z) (two: Z) (run: Z) (scan_savings: Z)  (PreH1 : ((Znth (i + 1 ) values 0) <> 1)) (PreH2 : ((i + 1 ) < n)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH8 : (allone = 0)) (PreH9 : (AllOnePrefix values n allone )) (PreH10 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH11 : (0 <= sad)) (PreH12 : (sad < n)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (0 <= two)) (PreH16 : (0 <= run)) (PreH17 : (run <= (i + 1 ))) (PreH18 : (PairRunSuffix values (i + 1 ) run )) (PreH19 : (scan_savings = (two + (run ÷ 2 ) ))) (PreH20 : (PairSavingsScan values (i + 1 ) two run scan_savings )),
  (Int64Array.full a n values )
|--
  “ ((Znth (i + 1 ) values 0) <> 1) ”
  &&  “ ((i + 1 ) < n) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (allone = 0) ”
  &&  “ (AllOnePrefix values n allone ) ”
  &&  “ (CoprimeEdgePrefixCount values (n - 1 ) sad ) ”
  &&  “ (0 <= sad) ”
  &&  “ (sad < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= two) ”
  &&  “ (0 <= run) ”
  &&  “ (run <= (i + 1 )) ”
  &&  “ (PairRunSuffix values (i + 1 ) run ) ”
  &&  “ (scan_savings = (two + (run ÷ 2 ) )) ”
  &&  “ (PairSavingsScan values (i + 1 ) two run scan_savings ) ”
  &&  (((a + ((i + 1 ) * sizeof(INT64)))) # Int64  |-> (Znth (i + 1 ) values 0))
  **  (Int64Array.missing_i a (i + 1 ) 0 n values )
.

Definition solver_partial_solve_wit_11 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (allone: Z) (sad: Z) (i: Z) (two: Z) (run: Z) (scan_savings: Z)  (PreH1 : ((Znth (i + 1 ) values 0) <> 1)) (PreH2 : ((i + 1 ) < n)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH8 : (allone = 0)) (PreH9 : (AllOnePrefix values n allone )) (PreH10 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH11 : (0 <= sad)) (PreH12 : (sad < n)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (0 <= two)) (PreH16 : (0 <= run)) (PreH17 : (run <= (i + 1 ))) (PreH18 : (PairRunSuffix values (i + 1 ) run )) (PreH19 : (scan_savings = (two + (run ÷ 2 ) ))) (PreH20 : (PairSavingsScan values (i + 1 ) two run scan_savings )),
  (Int64Array.full a n values )
|--
  “ (0 <= (Znth i values 0)) ”
  &&  “ ((Znth i values 0) <= 1000000000) ”
  &&  “ (0 <= (Znth (i + 1 ) values 0)) ”
  &&  “ ((Znth (i + 1 ) values 0) <= 1000000000) ”
  &&  “ ((Znth (i + 1 ) values 0) <> 1) ”
  &&  “ ((i + 1 ) < n) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (allone = 0) ”
  &&  “ (AllOnePrefix values n allone ) ”
  &&  “ (CoprimeEdgePrefixCount values (n - 1 ) sad ) ”
  &&  “ (0 <= sad) ”
  &&  “ (sad < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= two) ”
  &&  “ (0 <= run) ”
  &&  “ (run <= (i + 1 )) ”
  &&  “ (PairRunSuffix values (i + 1 ) run ) ”
  &&  “ (scan_savings = (two + (run ÷ 2 ) )) ”
  &&  “ (PairSavingsScan values (i + 1 ) two run scan_savings ) ”
  &&  (Int64Array.full a n values )
.

Definition solver_partial_solve_wit_12 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (allone: Z) (sad: Z) (two: Z)  (PreH1 : (n = ((@Zlength Z) (values)))) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 100000)) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH6 : (allone = 0)) (PreH7 : (AllOnePrefix values n allone )) (PreH8 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH9 : (PairSavingsPrefix values n two )) (PreH10 : (CanonicalExamBlockCollectionCertificate values sad two (@nil Z) )) (PreH11 : (0 <= sad)) (PreH12 : (sad < n)) (PreH13 : (0 <= two)) (PreH14 : ((2 * two ) <= n)),
  (Int64Array.full a n values )
|--
  “ (0 <= n) ”
  &&  “ ((n * sizeof(INT) ) = (n * sizeof(INT) )) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (allone = 0) ”
  &&  “ (AllOnePrefix values n allone ) ”
  &&  “ (CoprimeEdgePrefixCount values (n - 1 ) sad ) ”
  &&  “ (PairSavingsPrefix values n two ) ”
  &&  “ (CanonicalExamBlockCollectionCertificate values sad two (@nil Z) ) ”
  &&  “ (0 <= sad) ”
  &&  “ (sad < n) ”
  &&  “ (0 <= two) ”
  &&  “ ((2 * two ) <= n) ”
  &&  (Int64Array.full a n values )
.

Definition solver_partial_solve_wit_13 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (blocks: (@list Z)) (allone: Z) (ones: Z) (i: Z) (oc: Z) (sad: Z) (two: Z)  (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Z) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH7 : (allone = 0)) (PreH8 : (AllOnePrefix values n allone )) (PreH9 : (ones <> 0)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (0 <= oc)) (PreH13 : (oc <= i)) (PreH14 : (((@Zlength Z) (blocks)) = oc)) (PreH15 : ((Znth (i - 1 ) values 0) <> 1)) (PreH16 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH17 : (PairSavingsPrefix values n two )) (PreH18 : (CanonicalInteriorOneRunPrefix values i blocks )) (PreH19 : (JointPairBlockPrefix values i sad two blocks )) (PreH20 : (CanonicalExamBlockCollectionCertificate values sad two blocks )) (PreH21 : (0 <= sad)) (PreH22 : (sad < n)) (PreH23 : (0 <= two)) (PreH24 : ((2 * two ) <= n)),
  (Int64Array.full a n values )
  **  (IntArray.seg ones 0 oc blocks )
  **  (IntArray.undef_seg ones oc n )
|--
  “ (i < n) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (allone = 0) ”
  &&  “ (AllOnePrefix values n allone ) ”
  &&  “ (ones <> 0) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= oc) ”
  &&  “ (oc <= i) ”
  &&  “ (((@Zlength Z) (blocks)) = oc) ”
  &&  “ ((Znth (i - 1 ) values 0) <> 1) ”
  &&  “ (CoprimeEdgePrefixCount values (n - 1 ) sad ) ”
  &&  “ (PairSavingsPrefix values n two ) ”
  &&  “ (CanonicalInteriorOneRunPrefix values i blocks ) ”
  &&  “ (JointPairBlockPrefix values i sad two blocks ) ”
  &&  “ (CanonicalExamBlockCollectionCertificate values sad two blocks ) ”
  &&  “ (0 <= sad) ”
  &&  “ (sad < n) ”
  &&  “ (0 <= two) ”
  &&  “ ((2 * two ) <= n) ”
  &&  (((a + (i * sizeof(INT64)))) # Int64  |-> (Znth i values 0))
  **  (Int64Array.missing_i a i 0 n values )
  **  (IntArray.seg ones 0 oc blocks )
  **  (IntArray.undef_seg ones oc n )
.

Definition solver_partial_solve_wit_14 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (blocks: (@list Z)) (allone: Z) (ones: Z) (i: Z) (oc: Z) (sad: Z) (two: Z)  (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Z) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH7 : (allone = 0)) (PreH8 : (AllOnePrefix values n allone )) (PreH9 : (ones <> 0)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (0 <= oc)) (PreH13 : (oc <= i)) (PreH14 : (((@Zlength Z) (blocks)) = oc)) (PreH15 : ((Znth i values 0) <> 1)) (PreH16 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH17 : (PairSavingsPrefix values n two )) (PreH18 : (CanonicalInteriorOneRunPrefix values i blocks )) (PreH19 : (JointPairBlockPrefix values i sad two blocks )) (PreH20 : (CanonicalExamBlockCollectionCertificate values sad two blocks )) (PreH21 : (0 <= sad)) (PreH22 : (sad < n)) (PreH23 : (0 <= two)) (PreH24 : ((2 * two ) <= n)),
  (Int64Array.full a n values )
  **  (IntArray.seg ones 0 oc blocks )
  **  (IntArray.undef_seg ones oc n )
|--
  “ (i < n) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (allone = 0) ”
  &&  “ (AllOnePrefix values n allone ) ”
  &&  “ (ones <> 0) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= oc) ”
  &&  “ (oc <= i) ”
  &&  “ (((@Zlength Z) (blocks)) = oc) ”
  &&  “ ((Znth i values 0) <> 1) ”
  &&  “ (CoprimeEdgePrefixCount values (n - 1 ) sad ) ”
  &&  “ (PairSavingsPrefix values n two ) ”
  &&  “ (CanonicalInteriorOneRunPrefix values i blocks ) ”
  &&  “ (JointPairBlockPrefix values i sad two blocks ) ”
  &&  “ (CanonicalExamBlockCollectionCertificate values sad two blocks ) ”
  &&  “ (0 <= sad) ”
  &&  “ (sad < n) ”
  &&  “ (0 <= two) ”
  &&  “ ((2 * two ) <= n) ”
  &&  (((a + (i * sizeof(INT64)))) # Int64  |-> (Znth i values 0))
  **  (Int64Array.missing_i a i 0 n values )
  **  (IntArray.seg ones 0 oc blocks )
  **  (IntArray.undef_seg ones oc n )
.

Definition solver_partial_solve_wit_15 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (blocks: (@list Z)) (allone: Z) (ones: Z) (i: Z) (oc: Z) (sad: Z) (two: Z)  (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Z) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH7 : (allone = 0)) (PreH8 : (AllOnePrefix values n allone )) (PreH9 : (ones <> 0)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (0 <= oc)) (PreH13 : (oc <= i)) (PreH14 : (((@Zlength Z) (blocks)) = oc)) (PreH15 : (i = 0)) (PreH16 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH17 : (PairSavingsPrefix values n two )) (PreH18 : (CanonicalInteriorOneRunPrefix values i blocks )) (PreH19 : (JointPairBlockPrefix values i sad two blocks )) (PreH20 : (CanonicalExamBlockCollectionCertificate values sad two blocks )) (PreH21 : (0 <= sad)) (PreH22 : (sad < n)) (PreH23 : (0 <= two)) (PreH24 : ((2 * two ) <= n)),
  (Int64Array.full a n values )
  **  (IntArray.seg ones 0 oc blocks )
  **  (IntArray.undef_seg ones oc n )
|--
  “ (i < n) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (allone = 0) ”
  &&  “ (AllOnePrefix values n allone ) ”
  &&  “ (ones <> 0) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= oc) ”
  &&  “ (oc <= i) ”
  &&  “ (((@Zlength Z) (blocks)) = oc) ”
  &&  “ (i = 0) ”
  &&  “ (CoprimeEdgePrefixCount values (n - 1 ) sad ) ”
  &&  “ (PairSavingsPrefix values n two ) ”
  &&  “ (CanonicalInteriorOneRunPrefix values i blocks ) ”
  &&  “ (JointPairBlockPrefix values i sad two blocks ) ”
  &&  “ (CanonicalExamBlockCollectionCertificate values sad two blocks ) ”
  &&  “ (0 <= sad) ”
  &&  “ (sad < n) ”
  &&  “ (0 <= two) ”
  &&  “ ((2 * two ) <= n) ”
  &&  (((a + (i * sizeof(INT64)))) # Int64  |-> (Znth i values 0))
  **  (Int64Array.missing_i a i 0 n values )
  **  (IntArray.seg ones 0 oc blocks )
  **  (IntArray.undef_seg ones oc n )
.

Definition solver_partial_solve_wit_16 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (blocks: (@list Z)) (allone: Z) (ones: Z) (l: Z) (i: Z) (oc: Z) (sad: Z) (two: Z)  (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Z) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH7 : (allone = 0)) (PreH8 : (AllOnePrefix values n allone )) (PreH9 : (ones <> 0)) (PreH10 : (0 <= l)) (PreH11 : (l <= i)) (PreH12 : (i <= n)) (PreH13 : (0 <= oc)) (PreH14 : (oc <= l)) (PreH15 : (((@Zlength Z) (blocks)) = oc)) (PreH16 : ((Znth (l - 1 ) values 0) <> 1)) (PreH17 : ((Znth l values 0) = 1)) (PreH18 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH19 : (PairSavingsPrefix values n two )) (PreH20 : (CanonicalOneRunScanState values l i blocks )) (PreH21 : (JointPairBlockPrefix values l sad two blocks )) (PreH22 : (CanonicalExamBlockCollectionCertificate values sad two blocks )) (PreH23 : (0 <= sad)) (PreH24 : (sad < n)) (PreH25 : (0 <= two)) (PreH26 : ((2 * two ) <= n)),
  (Int64Array.full a n values )
  **  (IntArray.seg ones 0 oc blocks )
  **  (IntArray.undef_seg ones oc n )
|--
  “ (i < n) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (allone = 0) ”
  &&  “ (AllOnePrefix values n allone ) ”
  &&  “ (ones <> 0) ”
  &&  “ (0 <= l) ”
  &&  “ (l <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= oc) ”
  &&  “ (oc <= l) ”
  &&  “ (((@Zlength Z) (blocks)) = oc) ”
  &&  “ ((Znth (l - 1 ) values 0) <> 1) ”
  &&  “ ((Znth l values 0) = 1) ”
  &&  “ (CoprimeEdgePrefixCount values (n - 1 ) sad ) ”
  &&  “ (PairSavingsPrefix values n two ) ”
  &&  “ (CanonicalOneRunScanState values l i blocks ) ”
  &&  “ (JointPairBlockPrefix values l sad two blocks ) ”
  &&  “ (CanonicalExamBlockCollectionCertificate values sad two blocks ) ”
  &&  “ (0 <= sad) ”
  &&  “ (sad < n) ”
  &&  “ (0 <= two) ”
  &&  “ ((2 * two ) <= n) ”
  &&  (((a + (i * sizeof(INT64)))) # Int64  |-> (Znth i values 0))
  **  (Int64Array.missing_i a i 0 n values )
  **  (IntArray.seg ones 0 oc blocks )
  **  (IntArray.undef_seg ones oc n )
.

Definition solver_partial_solve_wit_17 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (blocks: (@list Z)) (allone: Z) (ones: Z) (l: Z) (i: Z) (oc: Z) (sad: Z) (two: Z)  (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Z) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH7 : (allone = 0)) (PreH8 : (AllOnePrefix values n allone )) (PreH9 : (ones <> 0)) (PreH10 : (0 <= l)) (PreH11 : (l <= i)) (PreH12 : (i <= n)) (PreH13 : (0 <= oc)) (PreH14 : (oc <= l)) (PreH15 : (((@Zlength Z) (blocks)) = oc)) (PreH16 : (l = 0)) (PreH17 : ((Znth l values 0) = 1)) (PreH18 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH19 : (PairSavingsPrefix values n two )) (PreH20 : (CanonicalOneRunScanState values l i blocks )) (PreH21 : (JointPairBlockPrefix values l sad two blocks )) (PreH22 : (CanonicalExamBlockCollectionCertificate values sad two blocks )) (PreH23 : (0 <= sad)) (PreH24 : (sad < n)) (PreH25 : (0 <= two)) (PreH26 : ((2 * two ) <= n)),
  (Int64Array.full a n values )
  **  (IntArray.seg ones 0 oc blocks )
  **  (IntArray.undef_seg ones oc n )
|--
  “ (i < n) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (allone = 0) ”
  &&  “ (AllOnePrefix values n allone ) ”
  &&  “ (ones <> 0) ”
  &&  “ (0 <= l) ”
  &&  “ (l <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= oc) ”
  &&  “ (oc <= l) ”
  &&  “ (((@Zlength Z) (blocks)) = oc) ”
  &&  “ (l = 0) ”
  &&  “ ((Znth l values 0) = 1) ”
  &&  “ (CoprimeEdgePrefixCount values (n - 1 ) sad ) ”
  &&  “ (PairSavingsPrefix values n two ) ”
  &&  “ (CanonicalOneRunScanState values l i blocks ) ”
  &&  “ (JointPairBlockPrefix values l sad two blocks ) ”
  &&  “ (CanonicalExamBlockCollectionCertificate values sad two blocks ) ”
  &&  “ (0 <= sad) ”
  &&  “ (sad < n) ”
  &&  “ (0 <= two) ”
  &&  “ ((2 * two ) <= n) ”
  &&  (((a + (i * sizeof(INT64)))) # Int64  |-> (Znth i values 0))
  **  (Int64Array.missing_i a i 0 n values )
  **  (IntArray.seg ones 0 oc blocks )
  **  (IntArray.undef_seg ones oc n )
.

Definition solver_partial_solve_wit_18 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (blocks: (@list Z)) (allone: Z) (ones: Z) (l: Z) (i: Z) (oc: Z) (sad: Z) (two: Z)  (PreH1 : (i < n)) (PreH2 : (l > 0)) (PreH3 : ((Znth i values 0) <> 1)) (PreH4 : (i < n)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 100000)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH10 : (allone = 0)) (PreH11 : (AllOnePrefix values n allone )) (PreH12 : (ones <> 0)) (PreH13 : (0 <= l)) (PreH14 : (l <= i)) (PreH15 : (i <= n)) (PreH16 : (0 <= oc)) (PreH17 : (oc <= l)) (PreH18 : (((@Zlength Z) (blocks)) = oc)) (PreH19 : ((Znth (l - 1 ) values 0) <> 1)) (PreH20 : ((Znth l values 0) = 1)) (PreH21 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH22 : (PairSavingsPrefix values n two )) (PreH23 : (CanonicalOneRunScanState values l i blocks )) (PreH24 : (JointPairBlockPrefix values l sad two blocks )) (PreH25 : (CanonicalExamBlockCollectionCertificate values sad two blocks )) (PreH26 : (0 <= sad)) (PreH27 : (sad < n)) (PreH28 : (0 <= two)) (PreH29 : ((2 * two ) <= n)),
  (Int64Array.full a n values )
  **  (IntArray.seg ones 0 oc blocks )
  **  (IntArray.undef_seg ones oc n )
|--
  “ (i < n) ”
  &&  “ (l > 0) ”
  &&  “ ((Znth i values 0) <> 1) ”
  &&  “ (i < n) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (allone = 0) ”
  &&  “ (AllOnePrefix values n allone ) ”
  &&  “ (ones <> 0) ”
  &&  “ (0 <= l) ”
  &&  “ (l <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= oc) ”
  &&  “ (oc <= l) ”
  &&  “ (((@Zlength Z) (blocks)) = oc) ”
  &&  “ ((Znth (l - 1 ) values 0) <> 1) ”
  &&  “ ((Znth l values 0) = 1) ”
  &&  “ (CoprimeEdgePrefixCount values (n - 1 ) sad ) ”
  &&  “ (PairSavingsPrefix values n two ) ”
  &&  “ (CanonicalOneRunScanState values l i blocks ) ”
  &&  “ (JointPairBlockPrefix values l sad two blocks ) ”
  &&  “ (CanonicalExamBlockCollectionCertificate values sad two blocks ) ”
  &&  “ (0 <= sad) ”
  &&  “ (sad < n) ”
  &&  “ (0 <= two) ”
  &&  “ ((2 * two ) <= n) ”
  &&  (((ones + (oc * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg ones (oc + 1 ) n )
  **  (Int64Array.full a n values )
  **  (IntArray.seg ones 0 oc blocks )
.

Definition solver_partial_solve_wit_19 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (blocks: (@list Z)) (allone: Z) (ones: Z) (oc: Z) (sad: Z) (two: Z)  (PreH1 : (k < two)) (PreH2 : (n = ((@Zlength Z) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH7 : (allone = 0)) (PreH8 : (AllOnePrefix values n allone )) (PreH9 : (ones <> 0)) (PreH10 : (0 <= oc)) (PreH11 : (oc <= n)) (PreH12 : (((@Zlength Z) (blocks)) = oc)) (PreH13 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH14 : (PairSavingsPrefix values n two )) (PreH15 : (CanonicalInteriorOneRunPrefix values n blocks )) (PreH16 : (JointPairBlockPrefix values n sad two blocks )) (PreH17 : (CanonicalExamBlockCollectionCertificate values sad two blocks )) (PreH18 : (ExamJointOptimizationCertificate values sad two blocks )) (PreH19 : (ExamOptimizationSummary values sad two blocks )) (PreH20 : (OptimizationSafetyBounds sad two blocks )) (PreH21 : (0 <= sad)) (PreH22 : (sad < n)) (PreH23 : (0 <= two)) (PreH24 : ((2 * two ) <= n)),
(  (Int64Array.full a n values )
  **  (IntArray.seg ones 0 oc blocks )
  **  (IntArray.undef_seg ones oc n )
&&
(FnPtrSpec.cmpi.default))
|--
(  “ (oc = ((@Zlength Z) (blocks))) ”
  &&  “ (sizeof(INT) = sizeof(INT)) ”
  &&  “ (k < two) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (allone = 0) ”
  &&  “ (AllOnePrefix values n allone ) ”
  &&  “ (ones <> 0) ”
  &&  “ (0 <= oc) ”
  &&  “ (oc <= n) ”
  &&  “ (((@Zlength Z) (blocks)) = oc) ”
  &&  “ (CoprimeEdgePrefixCount values (n - 1 ) sad ) ”
  &&  “ (PairSavingsPrefix values n two ) ”
  &&  “ (CanonicalInteriorOneRunPrefix values n blocks ) ”
  &&  “ (JointPairBlockPrefix values n sad two blocks ) ”
  &&  “ (CanonicalExamBlockCollectionCertificate values sad two blocks ) ”
  &&  “ (ExamJointOptimizationCertificate values sad two blocks ) ”
  &&  “ (ExamOptimizationSummary values sad two blocks ) ”
  &&  “ (OptimizationSafetyBounds sad two blocks ) ”
  &&  “ (0 <= sad) ”
  &&  “ (sad < n) ”
  &&  “ (0 <= two) ”
  &&  “ ((2 * two ) <= n) ”
  &&  (IntArray.seg ones 0 oc blocks )
  **  (Int64Array.full a n values )
  **  (IntArray.undef_seg ones oc n )
&&
(FnPtrSpec.cmpi.default))
.

Definition solver_partial_solve_wit_20 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (blocks: (@list Z)) (allone: Z) (ones: Z) (oc: Z) (sad: Z) (two: Z)  (PreH1 : (k >= two)) (PreH2 : (n = ((@Zlength Z) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH7 : (allone = 0)) (PreH8 : (AllOnePrefix values n allone )) (PreH9 : (ones <> 0)) (PreH10 : (0 <= oc)) (PreH11 : (oc <= n)) (PreH12 : (((@Zlength Z) (blocks)) = oc)) (PreH13 : (CoprimeEdgePrefixCount values (n - 1 ) sad )) (PreH14 : (PairSavingsPrefix values n two )) (PreH15 : (CanonicalInteriorOneRunPrefix values n blocks )) (PreH16 : (JointPairBlockPrefix values n sad two blocks )) (PreH17 : (CanonicalExamBlockCollectionCertificate values sad two blocks )) (PreH18 : (ExamJointOptimizationCertificate values sad two blocks )) (PreH19 : (ExamOptimizationSummary values sad two blocks )) (PreH20 : (OptimizationSafetyBounds sad two blocks )) (PreH21 : (0 <= sad)) (PreH22 : (sad < n)) (PreH23 : (0 <= two)) (PreH24 : ((2 * two ) <= n)),
(  (Int64Array.full a n values )
  **  (IntArray.seg ones 0 oc blocks )
  **  (IntArray.undef_seg ones oc n )
&&
(FnPtrSpec.cmpi.default))
|--
(  “ (oc = ((@Zlength Z) (blocks))) ”
  &&  “ (sizeof(INT) = sizeof(INT)) ”
  &&  “ (k >= two) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (allone = 0) ”
  &&  “ (AllOnePrefix values n allone ) ”
  &&  “ (ones <> 0) ”
  &&  “ (0 <= oc) ”
  &&  “ (oc <= n) ”
  &&  “ (((@Zlength Z) (blocks)) = oc) ”
  &&  “ (CoprimeEdgePrefixCount values (n - 1 ) sad ) ”
  &&  “ (PairSavingsPrefix values n two ) ”
  &&  “ (CanonicalInteriorOneRunPrefix values n blocks ) ”
  &&  “ (JointPairBlockPrefix values n sad two blocks ) ”
  &&  “ (CanonicalExamBlockCollectionCertificate values sad two blocks ) ”
  &&  “ (ExamJointOptimizationCertificate values sad two blocks ) ”
  &&  “ (ExamOptimizationSummary values sad two blocks ) ”
  &&  “ (OptimizationSafetyBounds sad two blocks ) ”
  &&  “ (0 <= sad) ”
  &&  “ (sad < n) ”
  &&  “ (0 <= two) ”
  &&  “ ((2 * two ) <= n) ”
  &&  (IntArray.seg ones 0 oc blocks )
  **  (Int64Array.full a n values )
  **  (IntArray.undef_seg ones oc n )
&&
(FnPtrSpec.cmpi.default))
.

Definition solver_partial_solve_wit_21 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (blocks: (@list Z)) (sorted: (@list Z)) (base_sad: Z) (allone: Z) (ones: Z) (oc: Z) (two: Z) (use: Z) (i: Z) (sad: Z) (k_2: Z)  (PreH1 : (i < oc)) (PreH2 : (n = ((@Zlength Z) (values)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : (allone = 0)) (PreH7 : (ones <> 0)) (PreH8 : (0 <= oc)) (PreH9 : (oc <= n)) (PreH10 : (((@Zlength Z) (blocks)) = oc)) (PreH11 : (((@Zlength Z) (sorted)) = oc)) (PreH12 : (Permutation blocks sorted )) (PreH13 : (increasing sorted )) (PreH14 : (ExamOptimizationSummary values base_sad two blocks )) (PreH15 : (OptimizationSafetyBounds base_sad two blocks )) (PreH16 : (MinValue k two use )) (PreH17 : (0 <= use)) (PreH18 : (use <= k)) (PreH19 : (0 <= i)) (PreH20 : (i <= oc)) (PreH21 : (0 <= sad)) (PreH22 : (sad <= n)) (PreH23 : (0 <= k_2)) (PreH24 : (k_2 <= n)) (PreH25 : (GreedyBlockState sorted i (k - use ) (base_sad - (2 * use ) ) k_2 sad )),
  (Int64Array.full a n values )
  **  (IntArray.seg ones 0 oc sorted )
  **  (IntArray.undef_seg ones oc n )
|--
  “ (i < oc) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (allone = 0) ”
  &&  “ (ones <> 0) ”
  &&  “ (0 <= oc) ”
  &&  “ (oc <= n) ”
  &&  “ (((@Zlength Z) (blocks)) = oc) ”
  &&  “ (((@Zlength Z) (sorted)) = oc) ”
  &&  “ (Permutation blocks sorted ) ”
  &&  “ (increasing sorted ) ”
  &&  “ (ExamOptimizationSummary values base_sad two blocks ) ”
  &&  “ (OptimizationSafetyBounds base_sad two blocks ) ”
  &&  “ (MinValue k two use ) ”
  &&  “ (0 <= use) ”
  &&  “ (use <= k) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= oc) ”
  &&  “ (0 <= sad) ”
  &&  “ (sad <= n) ”
  &&  “ (0 <= k_2) ”
  &&  “ (k_2 <= n) ”
  &&  “ (GreedyBlockState sorted i (k - use ) (base_sad - (2 * use ) ) k_2 sad ) ”
  &&  (((ones + (i * sizeof(INT)))) # Int  |-> (Znth (i - 0 ) sorted 0))
  **  (IntArray.missing_i ones i 0 oc sorted )
  **  (Int64Array.full a n values )
  **  (IntArray.undef_seg ones oc n )
.

Definition solver_partial_solve_wit_22 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (blocks: (@list Z)) (sorted: (@list Z)) (base_sad: Z) (allone: Z) (ones: Z) (oc: Z) (two: Z) (use: Z) (i: Z) (sad: Z) (k_2: Z)  (PreH1 : ((Znth (i - 0 ) sorted 0) <= k_2)) (PreH2 : (i < oc)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : (allone = 0)) (PreH8 : (ones <> 0)) (PreH9 : (0 <= oc)) (PreH10 : (oc <= n)) (PreH11 : (((@Zlength Z) (blocks)) = oc)) (PreH12 : (((@Zlength Z) (sorted)) = oc)) (PreH13 : (Permutation blocks sorted )) (PreH14 : (increasing sorted )) (PreH15 : (ExamOptimizationSummary values base_sad two blocks )) (PreH16 : (OptimizationSafetyBounds base_sad two blocks )) (PreH17 : (MinValue k two use )) (PreH18 : (0 <= use)) (PreH19 : (use <= k)) (PreH20 : (0 <= i)) (PreH21 : (i <= oc)) (PreH22 : (0 <= sad)) (PreH23 : (sad <= n)) (PreH24 : (0 <= k_2)) (PreH25 : (k_2 <= n)) (PreH26 : (GreedyBlockState sorted i (k - use ) (base_sad - (2 * use ) ) k_2 sad )),
  (IntArray.seg ones 0 oc sorted )
  **  (Int64Array.full a n values )
  **  (IntArray.undef_seg ones oc n )
|--
  “ ((Znth (i - 0 ) sorted 0) <= k_2) ”
  &&  “ (i < oc) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (allone = 0) ”
  &&  “ (ones <> 0) ”
  &&  “ (0 <= oc) ”
  &&  “ (oc <= n) ”
  &&  “ (((@Zlength Z) (blocks)) = oc) ”
  &&  “ (((@Zlength Z) (sorted)) = oc) ”
  &&  “ (Permutation blocks sorted ) ”
  &&  “ (increasing sorted ) ”
  &&  “ (ExamOptimizationSummary values base_sad two blocks ) ”
  &&  “ (OptimizationSafetyBounds base_sad two blocks ) ”
  &&  “ (MinValue k two use ) ”
  &&  “ (0 <= use) ”
  &&  “ (use <= k) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= oc) ”
  &&  “ (0 <= sad) ”
  &&  “ (sad <= n) ”
  &&  “ (0 <= k_2) ”
  &&  “ (k_2 <= n) ”
  &&  “ (GreedyBlockState sorted i (k - use ) (base_sad - (2 * use ) ) k_2 sad ) ”
  &&  (((ones + (i * sizeof(INT)))) # Int  |-> (Znth (i - 0 ) sorted 0))
  **  (IntArray.missing_i ones i 0 oc sorted )
  **  (Int64Array.full a n values )
  **  (IntArray.undef_seg ones oc n )
.

Definition solver_partial_solve_wit_23 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (blocks: (@list Z)) (sorted: (@list Z)) (base_sad: Z) (allone: Z) (ones: Z) (oc: Z) (two: Z) (use: Z) (i: Z) (sad: Z) (k_2: Z)  (PreH1 : ((Znth (i - 0 ) sorted 0) <= k_2)) (PreH2 : (i < oc)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100000)) (PreH7 : (allone = 0)) (PreH8 : (ones <> 0)) (PreH9 : (0 <= oc)) (PreH10 : (oc <= n)) (PreH11 : (((@Zlength Z) (blocks)) = oc)) (PreH12 : (((@Zlength Z) (sorted)) = oc)) (PreH13 : (Permutation blocks sorted )) (PreH14 : (increasing sorted )) (PreH15 : (ExamOptimizationSummary values base_sad two blocks )) (PreH16 : (OptimizationSafetyBounds base_sad two blocks )) (PreH17 : (MinValue k two use )) (PreH18 : (0 <= use)) (PreH19 : (use <= k)) (PreH20 : (0 <= i)) (PreH21 : (i <= oc)) (PreH22 : (0 <= sad)) (PreH23 : (sad <= n)) (PreH24 : (0 <= k_2)) (PreH25 : (k_2 <= n)) (PreH26 : (GreedyBlockState sorted i (k - use ) (base_sad - (2 * use ) ) k_2 sad )),
  (IntArray.seg ones 0 oc sorted )
  **  (Int64Array.full a n values )
  **  (IntArray.undef_seg ones oc n )
|--
  “ ((Znth (i - 0 ) sorted 0) <= k_2) ”
  &&  “ (i < oc) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (allone = 0) ”
  &&  “ (ones <> 0) ”
  &&  “ (0 <= oc) ”
  &&  “ (oc <= n) ”
  &&  “ (((@Zlength Z) (blocks)) = oc) ”
  &&  “ (((@Zlength Z) (sorted)) = oc) ”
  &&  “ (Permutation blocks sorted ) ”
  &&  “ (increasing sorted ) ”
  &&  “ (ExamOptimizationSummary values base_sad two blocks ) ”
  &&  “ (OptimizationSafetyBounds base_sad two blocks ) ”
  &&  “ (MinValue k two use ) ”
  &&  “ (0 <= use) ”
  &&  “ (use <= k) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= oc) ”
  &&  “ (0 <= sad) ”
  &&  “ (sad <= n) ”
  &&  “ (0 <= k_2) ”
  &&  “ (k_2 <= n) ”
  &&  “ (GreedyBlockState sorted i (k - use ) (base_sad - (2 * use ) ) k_2 sad ) ”
  &&  (((ones + (i * sizeof(INT)))) # Int  |-> (Znth (i - 0 ) sorted 0))
  **  (IntArray.missing_i ones i 0 oc sorted )
  **  (Int64Array.full a n values )
  **  (IntArray.undef_seg ones oc n )
.

Definition solver_partial_solve_wit_24 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (blocks: (@list Z)) (sorted: (@list Z)) (base_sad: Z) (ones: Z) (oc: Z) (two: Z) (sad: Z) (allone: Z) (use: Z) (k_2: Z)  (PreH1 : (n = ((@Zlength Z) (values)))) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 100000)) (PreH5 : (ones <> 0)) (PreH6 : (0 <= oc)) (PreH7 : (oc <= n)) (PreH8 : (((@Zlength Z) (blocks)) = oc)) (PreH9 : (((@Zlength Z) (sorted)) = oc)) (PreH10 : (Permutation blocks sorted )) (PreH11 : (increasing sorted )) (PreH12 : (ExamOptimizationSummary values base_sad two blocks )) (PreH13 : (Spec k values sad )) (PreH14 : (0 <= sad)) (PreH15 : (sad < n)) (PreH16 : (0 <= allone)) (PreH17 : (allone <= 1)) (PreH18 : (0 <= use)) (PreH19 : (use <= n)) (PreH20 : ((-n) <= k_2)) (PreH21 : (k_2 <= n)),
  (Int64Array.full a n values )
  **  (IntArray.seg ones 0 oc sorted )
  **  (IntArray.undef_seg ones oc n )
|--
  “ (0 <= ((@Zlength Z) (blocks))) ”
  &&  “ (((@Zlength Z) (blocks)) <= ((@Zlength Z) (values))) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (ones <> 0) ”
  &&  “ (0 <= oc) ”
  &&  “ (oc <= n) ”
  &&  “ (((@Zlength Z) (blocks)) = oc) ”
  &&  “ (((@Zlength Z) (sorted)) = oc) ”
  &&  “ (Permutation blocks sorted ) ”
  &&  “ (increasing sorted ) ”
  &&  “ (ExamOptimizationSummary values base_sad two blocks ) ”
  &&  “ (Spec k values sad ) ”
  &&  “ (0 <= sad) ”
  &&  “ (sad < n) ”
  &&  “ (0 <= allone) ”
  &&  “ (allone <= 1) ”
  &&  “ (0 <= use) ”
  &&  “ (use <= n) ”
  &&  “ ((-n) <= k_2) ”
  &&  “ (k_2 <= n) ”
  &&  (IntArray.seg ones 0 ((@Zlength Z) (blocks)) sorted )
  **  (IntArray.undef_seg ones ((@Zlength Z) (blocks)) ((@Zlength Z) (values)) )
  **  (Int64Array.full a n values )
.

Module Type VC_Correct.


Axiom proof_of_gcdll_safety_wit_1 : gcdll_safety_wit_1.
Axiom proof_of_gcdll_entail_wit_1 : gcdll_entail_wit_1.
Axiom proof_of_gcdll_entail_wit_2 : gcdll_entail_wit_2.
Axiom proof_of_gcdll_return_wit_1 : gcdll_return_wit_1.
Axiom proof_of_cmpi_safety_wit_1 : cmpi_safety_wit_1.
Axiom proof_of_cmpi_return_wit_1 : cmpi_return_wit_1.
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
Axiom proof_of_solver_entail_wit_1 : solver_entail_wit_1.
Axiom proof_of_solver_entail_wit_2_1 : solver_entail_wit_2_1.
Axiom proof_of_solver_entail_wit_2_2 : solver_entail_wit_2_2.
Axiom proof_of_solver_entail_wit_3 : solver_entail_wit_3.
Axiom proof_of_solver_entail_wit_4_1 : solver_entail_wit_4_1.
Axiom proof_of_solver_entail_wit_4_2 : solver_entail_wit_4_2.
Axiom proof_of_solver_entail_wit_5 : solver_entail_wit_5.
Axiom proof_of_solver_entail_wit_6_1 : solver_entail_wit_6_1.
Axiom proof_of_solver_entail_wit_6_2 : solver_entail_wit_6_2.
Axiom proof_of_solver_entail_wit_7_1 : solver_entail_wit_7_1.
Axiom proof_of_solver_entail_wit_7_2 : solver_entail_wit_7_2.
Axiom proof_of_solver_entail_wit_8_1 : solver_entail_wit_8_1.
Axiom proof_of_solver_entail_wit_8_2 : solver_entail_wit_8_2.
Axiom proof_of_solver_entail_wit_8_3 : solver_entail_wit_8_3.
Axiom proof_of_solver_entail_wit_8_4 : solver_entail_wit_8_4.
Axiom proof_of_solver_entail_wit_8_5 : solver_entail_wit_8_5.
Axiom proof_of_solver_entail_wit_9_1 : solver_entail_wit_9_1.
Axiom proof_of_solver_entail_wit_9_2 : solver_entail_wit_9_2.
Axiom proof_of_solver_entail_wit_9_3 : solver_entail_wit_9_3.
Axiom proof_of_solver_entail_wit_10 : solver_entail_wit_10.
Axiom proof_of_solver_entail_wit_11_1 : solver_entail_wit_11_1.
Axiom proof_of_solver_entail_wit_11_2 : solver_entail_wit_11_2.
Axiom proof_of_solver_entail_wit_12_1 : solver_entail_wit_12_1.
Axiom proof_of_solver_entail_wit_12_2 : solver_entail_wit_12_2.
Axiom proof_of_solver_entail_wit_13_1 : solver_entail_wit_13_1.
Axiom proof_of_solver_entail_wit_13_2 : solver_entail_wit_13_2.
Axiom proof_of_solver_entail_wit_13_3 : solver_entail_wit_13_3.
Axiom proof_of_solver_entail_wit_13_4 : solver_entail_wit_13_4.
Axiom proof_of_solver_entail_wit_13_5 : solver_entail_wit_13_5.
Axiom proof_of_solver_entail_wit_13_6 : solver_entail_wit_13_6.
Axiom proof_of_solver_entail_wit_13_7 : solver_entail_wit_13_7.
Axiom proof_of_solver_entail_wit_13_8 : solver_entail_wit_13_8.
Axiom proof_of_solver_entail_wit_13_9 : solver_entail_wit_13_9.
Axiom proof_of_solver_entail_wit_14_1 : solver_entail_wit_14_1.
Axiom proof_of_solver_entail_wit_14_2 : solver_entail_wit_14_2.
Axiom proof_of_solver_entail_wit_14_3 : solver_entail_wit_14_3.
Axiom proof_of_solver_entail_wit_15 : solver_entail_wit_15.
Axiom proof_of_solver_entail_wit_16_1 : solver_entail_wit_16_1.
Axiom proof_of_solver_entail_wit_16_2 : solver_entail_wit_16_2.
Axiom proof_of_solver_entail_wit_17 : solver_entail_wit_17.
Axiom proof_of_solver_entail_wit_18 : solver_entail_wit_18.
Axiom proof_of_solver_entail_wit_19_1 : solver_entail_wit_19_1.
Axiom proof_of_solver_entail_wit_19_2 : solver_entail_wit_19_2.
Axiom proof_of_solver_entail_wit_19_3 : solver_entail_wit_19_3.
Axiom proof_of_solver_entail_wit_19_4 : solver_entail_wit_19_4.
Axiom proof_of_solver_return_wit_1 : solver_return_wit_1.
Axiom proof_of_solver_return_wit_2 : solver_return_wit_2.
Axiom proof_of_solver_return_wit_3 : solver_return_wit_3.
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

End VC_Correct.
