From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P061_2042C_competitive_fishing_lib.
Local Open Scope sac.

Module Specs.
Module solver.
Definition default : naive_C_Rules.Spec ([ * i8; i32; i64], i32)%ctype :=
  fun F =>
ALL (f: (@list Z)),
HoareFun ([ * i8; i32; i64], i32)%ctype
  (fun '((_ as s), ((_ as n), (_ as k))) =>
  (“ (2 <= ((@Zlength Z) (f))) ”
  &&  “ (((@Zlength Z) (f)) <= 200000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (f)))) -> (((Znth i f 0) = 48) \/ ((Znth i f 0) = 49))) ”
  &&  “ (n = ((@Zlength Z) (f))) ”
  &&  (CharArray.full s (n + 1 ) ((@app Z) (f) (((@cons Z) (0) ((@nil Z))))) )))
  (fun '((_ as s), ((_ as n), (_ as k))) retval =>
  (“ (Spec k f retval ) ”
  &&  (CharArray.full s (n + 1 ) ((@app Z) (f) (((@cons Z) (0) ((@nil Z))))) )))
  F.
End solver.
Module free.
Definition free_int : naive_C_Rules.Spec ([ * void], void)%ctype :=
  fun F =>
ALL (values: (@list Z)),
HoareFun ([ * void], void)%ctype
  (fun ptr =>
  ((IntArray.full ptr ((@Zlength Z) (values)) values )))
  (fun ptr (_ : unit) =>
  (TT && emp ))
  F.
End free.
Module qsort.
Definition default : naive_C_Rules.Spec ([ * i32; u32; u32;  * (fn ( * void,  * void) i32)], void)%ctype :=
  fun F =>
ALL (contents: (@list Z)),
HoareFun ([ * i32; u32; u32;  * (fn ( * void,  * void) i32)], void)%ctype
  (fun '((_ as base), ((_ as nmemb), ((_ as size), (_ as compar)))) =>
  (“ (nmemb = ((@Zlength Z) (contents))) ”
  &&  “ (size = sizeof(INT)) ”
  &&  (IntArray.full base nmemb contents )))
  (fun '((_ as base), ((_ as nmemb), ((_ as size), (_ as compar)))) (_ : unit) =>
  (EX (sorted: (@list Z)) ,
  “ (Permutation contents sorted ) ”
  &&  “ (decreasing sorted ) ”
  &&  “ (((@Zlength Z) (sorted)) = nmemb) ”
  &&  (IntArray.full base nmemb sorted )))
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
Module cmp_desc.
Definition default : naive_C_Rules.Spec ([ * void;  * void], i32)%ctype :=
  fun F =>
ALL (va: Z),
ALL (vb: Z),
HoareFun ([ * void;  * void], i32)%ctype
  (fun '((_ as x), (_ as y)) =>
  (((x) # Int  |-> va)
  **  ((y) # Int  |-> vb)))
  (fun '((_ as x), (_ as y)) retval =>
(orp
  (“ (vb = va) ”
  &&  “ (retval = 0) ”
  &&  ((x) # Int  |-> va)
  **  ((y) # Int  |-> vb))
(orp
  (“ (vb < va) ”
  &&  “ (retval = (-1)) ”
  &&  ((x) # Int  |-> va)
  **  ((y) # Int  |-> vb))
  (“ (vb > va) ”
  &&  “ (retval = 1) ”
  &&  ((x) # Int  |-> va)
  **  ((y) # Int  |-> vb)))))
  F.
End cmp_desc.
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
Module qsort.
Definition default : Assertion :=
  func_ptr_spec ( &( "qsort" ) ) Specs.qsort.default.
End qsort.
Module malloc.
Definition malloc_int : Assertion :=
  func_ptr_spec ( &( "malloc" ) ) Specs.malloc.malloc_int.
End malloc.
Module cmp_desc.
Definition default : Assertion :=
  func_ptr_spec ( &( "cmp_desc" ) ) Specs.cmp_desc.default.
End cmp_desc.
End FnPtrSpec.

(*----- Function cmp_desc -----*)

Definition cmp_desc_safety_wit_1 :=
forall (va: Z) (vb: Z) (x: Z) (y: Z)  (PreH1 : (vb >= va)) (PreH2 : (vb > va)),
  ((( &( "b" ) )) # Int  |-> vb)
  **  ((( &( "a" ) )) # Int  |-> va)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((x) # Int  |-> va)
  **  ((y) # Int  |-> vb)
|--
  “ ((1 - 0 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (1 - 0 )) ”
.

Definition cmp_desc_safety_wit_2 :=
forall (va: Z) (vb: Z) (x: Z) (y: Z)  (PreH1 : (vb < va)) (PreH2 : (vb <= va)),
  ((( &( "b" ) )) # Int  |-> vb)
  **  ((( &( "a" ) )) # Int  |-> va)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((x) # Int  |-> va)
  **  ((y) # Int  |-> vb)
|--
  “ ((0 - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (0 - 1 )) ”
.

Definition cmp_desc_safety_wit_3 :=
forall (va: Z) (vb: Z) (x: Z) (y: Z)  (PreH1 : (vb >= va)) (PreH2 : (vb <= va)),
  ((( &( "b" ) )) # Int  |-> vb)
  **  ((( &( "a" ) )) # Int  |-> va)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((x) # Int  |-> va)
  **  ((y) # Int  |-> vb)
|--
  “ ((0 - 0 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (0 - 0 )) ”
.

Definition cmp_desc_safety_wit_4 :=
forall (va: Z) (vb: Z) (x: Z) (y: Z)  (PreH1 : (vb < va)) (PreH2 : (vb > va)),
  ((( &( "b" ) )) # Int  |-> vb)
  **  ((( &( "a" ) )) # Int  |-> va)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((x) # Int  |-> va)
  **  ((y) # Int  |-> vb)
|--
  “ False ”
.

Definition cmp_desc_return_wit_1 :=
forall (va: Z) (vb: Z) (x: Z) (y: Z)  (PreH1 : (vb >= va)) (PreH2 : (vb <= va)),
  ((x) # Int  |-> va)
  **  ((y) # Int  |-> vb)
|--
  “ (vb = va) ”
  &&  “ ((0 - 0 ) = 0) ”
  &&  ((x) # Int  |-> va)
  **  ((y) # Int  |-> vb)
.

Definition cmp_desc_return_wit_2 :=
forall (va: Z) (vb: Z) (x: Z) (y: Z)  (PreH1 : (vb < va)) (PreH2 : (vb <= va)),
  ((x) # Int  |-> va)
  **  ((y) # Int  |-> vb)
|--
  “ (vb < va) ”
  &&  “ ((0 - 1 ) = (-1)) ”
  &&  ((x) # Int  |-> va)
  **  ((y) # Int  |-> vb)
.

Definition cmp_desc_return_wit_3 :=
forall (va: Z) (vb: Z) (x: Z) (y: Z)  (PreH1 : (vb >= va)) (PreH2 : (vb > va)),
  ((x) # Int  |-> va)
  **  ((y) # Int  |-> vb)
|--
  “ (vb > va) ”
  &&  “ ((1 - 0 ) = 1) ”
  &&  ((x) # Int  |-> va)
  **  ((y) # Int  |-> vb)
.

(*----- Function solver -----*)

Definition solver_safety_wit_1 :=
forall (f: (@list Z)) (s: Z) (n: Z) (k: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (2 <= ((@Zlength Z) (f)))) (PreH3 : (((@Zlength Z) (f)) <= 200000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (f)))) -> (((Znth i f 0) = 48) \/ ((Znth i f 0) = 49)))) (PreH7 : (n = ((@Zlength Z) (f)))),
  ((( &( "sum" ) )) # Int  |->_)
  **  (IntArray.undef_full retval (n - 1 ) )
  **  ((( &( "gain" ) )) # Ptr  |-> retval)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  (CharArray.full s (n + 1 ) ((@app Z) (f) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ ((n - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n - 1 )) ”
.

Definition solver_safety_wit_2 :=
forall (f: (@list Z)) (s: Z) (n: Z) (k: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (2 <= ((@Zlength Z) (f)))) (PreH3 : (((@Zlength Z) (f)) <= 200000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (f)))) -> (((Znth i f 0) = 48) \/ ((Znth i f 0) = 49)))) (PreH7 : (n = ((@Zlength Z) (f)))),
  ((( &( "sum" ) )) # Int  |->_)
  **  (IntArray.undef_full retval (n - 1 ) )
  **  ((( &( "gain" ) )) # Ptr  |-> retval)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  (CharArray.full s (n + 1 ) ((@app Z) (f) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_3 :=
forall (f: (@list Z)) (s: Z) (n: Z) (k: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (2 <= ((@Zlength Z) (f)))) (PreH3 : (((@Zlength Z) (f)) <= 200000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (f)))) -> (((Znth i f 0) = 48) \/ ((Znth i f 0) = 49)))) (PreH7 : (n = ((@Zlength Z) (f)))),
  (CharArray.full s (n + 1 ) ((@app Z) (f) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  (IntArray.undef_full retval (n - 1 ) )
  **  ((( &( "gain" ) )) # Ptr  |-> retval)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
|--
  “ (49 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 49) ”
.

Definition solver_safety_wit_4 :=
forall (f: (@list Z)) (s: Z) (n: Z) (k: Z) (retval: Z)  (PreH1 : ((Znth (n - 1 ) ((@app Z) (f) (((@cons Z) (0) ((@nil Z))))) 0) = 49)) (PreH2 : (retval <> 0)) (PreH3 : (2 <= ((@Zlength Z) (f)))) (PreH4 : (((@Zlength Z) (f)) <= 200000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (f)))) -> (((Znth i f 0) = 48) \/ ((Znth i f 0) = 49)))) (PreH8 : (n = ((@Zlength Z) (f)))),
  (CharArray.full s (n + 1 ) ((@app Z) (f) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  (IntArray.undef_full retval (n - 1 ) )
  **  ((( &( "gain" ) )) # Ptr  |-> retval)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_5 :=
forall (f: (@list Z)) (s: Z) (n: Z) (k: Z) (retval: Z)  (PreH1 : ((Znth (n - 1 ) ((@app Z) (f) (((@cons Z) (0) ((@nil Z))))) 0) <> 49)) (PreH2 : (retval <> 0)) (PreH3 : (2 <= ((@Zlength Z) (f)))) (PreH4 : (((@Zlength Z) (f)) <= 200000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (f)))) -> (((Znth i f 0) = 48) \/ ((Znth i f 0) = 49)))) (PreH8 : (n = ((@Zlength Z) (f)))),
  (CharArray.full s (n + 1 ) ((@app Z) (f) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  (IntArray.undef_full retval (n - 1 ) )
  **  ((( &( "gain" ) )) # Ptr  |-> retval)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
|--
  “ (1 <> (INT_MIN)) ”
.

Definition solver_safety_wit_6 :=
forall (f: (@list Z)) (s: Z) (n: Z) (k: Z) (retval: Z)  (PreH1 : ((Znth (n - 1 ) ((@app Z) (f) (((@cons Z) (0) ((@nil Z))))) 0) <> 49)) (PreH2 : (retval <> 0)) (PreH3 : (2 <= ((@Zlength Z) (f)))) (PreH4 : (((@Zlength Z) (f)) <= 200000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (f)))) -> (((Znth i f 0) = 48) \/ ((Znth i f 0) = 49)))) (PreH8 : (n = ((@Zlength Z) (f)))),
  (CharArray.full s (n + 1 ) ((@app Z) (f) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  (IntArray.undef_full retval (n - 1 ) )
  **  ((( &( "gain" ) )) # Ptr  |-> retval)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_7 :=
forall (f: (@list Z)) (s: Z) (n: Z) (k: Z)  (PreH1 : (2 <= ((@Zlength Z) (f)))) (PreH2 : (((@Zlength Z) (f)) <= 200000)) (PreH3 : (1 <= k)) (PreH4 : (k <= 1000000000)) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (f)))) -> (((Znth i f 0) = 48) \/ ((Znth i f 0) = 49)))) (PreH6 : (n = ((@Zlength Z) (f)))),
  ((( &( "gain" ) )) # Ptr  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  (CharArray.full s (n + 1 ) ((@app Z) (f) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ ((n - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n - 1 )) ”
.

Definition solver_safety_wit_8 :=
forall (f: (@list Z)) (s: Z) (n: Z) (k: Z)  (PreH1 : (2 <= ((@Zlength Z) (f)))) (PreH2 : (((@Zlength Z) (f)) <= 200000)) (PreH3 : (1 <= k)) (PreH4 : (k <= 1000000000)) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (f)))) -> (((Znth i f 0) = 48) \/ ((Znth i f 0) = 49)))) (PreH6 : (n = ((@Zlength Z) (f)))),
  ((( &( "gain" ) )) # Ptr  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  (CharArray.full s (n + 1 ) ((@app Z) (f) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_9 :=
forall (f: (@list Z)) (s: Z) (n: Z) (k: Z) (retval: Z)  (PreH1 : ((Znth (n - 1 ) ((@app Z) (f) (((@cons Z) (0) ((@nil Z))))) 0) = 49)) (PreH2 : (retval <> 0)) (PreH3 : (2 <= ((@Zlength Z) (f)))) (PreH4 : (((@Zlength Z) (f)) <= 200000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (f)))) -> (((Znth i f 0) = 48) \/ ((Znth i f 0) = 49)))) (PreH8 : (n = ((@Zlength Z) (f)))),
  ((( &( "i" ) )) # Int  |->_)
  **  (CharArray.full s (n + 1 ) ((@app Z) (f) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "sum" ) )) # Int  |-> 1)
  **  (IntArray.undef_full retval (n - 1 ) )
  **  ((( &( "gain" ) )) # Ptr  |-> retval)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
|--
  “ ((n - 2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n - 2 )) ”
.

Definition solver_safety_wit_10 :=
forall (f: (@list Z)) (s: Z) (n: Z) (k: Z) (retval: Z)  (PreH1 : ((Znth (n - 1 ) ((@app Z) (f) (((@cons Z) (0) ((@nil Z))))) 0) = 49)) (PreH2 : (retval <> 0)) (PreH3 : (2 <= ((@Zlength Z) (f)))) (PreH4 : (((@Zlength Z) (f)) <= 200000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (f)))) -> (((Znth i f 0) = 48) \/ ((Znth i f 0) = 49)))) (PreH8 : (n = ((@Zlength Z) (f)))),
  ((( &( "i" ) )) # Int  |->_)
  **  (CharArray.full s (n + 1 ) ((@app Z) (f) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "sum" ) )) # Int  |-> 1)
  **  (IntArray.undef_full retval (n - 1 ) )
  **  ((( &( "gain" ) )) # Ptr  |-> retval)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_11 :=
forall (f: (@list Z)) (s: Z) (n: Z) (k: Z) (retval: Z)  (PreH1 : ((Znth (n - 1 ) ((@app Z) (f) (((@cons Z) (0) ((@nil Z))))) 0) <> 49)) (PreH2 : (retval <> 0)) (PreH3 : (2 <= ((@Zlength Z) (f)))) (PreH4 : (((@Zlength Z) (f)) <= 200000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (f)))) -> (((Znth i f 0) = 48) \/ ((Znth i f 0) = 49)))) (PreH8 : (n = ((@Zlength Z) (f)))),
  ((( &( "i" ) )) # Int  |->_)
  **  (CharArray.full s (n + 1 ) ((@app Z) (f) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "sum" ) )) # Int  |-> (-1))
  **  (IntArray.undef_full retval (n - 1 ) )
  **  ((( &( "gain" ) )) # Ptr  |-> retval)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
|--
  “ ((n - 2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n - 2 )) ”
.

Definition solver_safety_wit_12 :=
forall (f: (@list Z)) (s: Z) (n: Z) (k: Z) (retval: Z)  (PreH1 : ((Znth (n - 1 ) ((@app Z) (f) (((@cons Z) (0) ((@nil Z))))) 0) <> 49)) (PreH2 : (retval <> 0)) (PreH3 : (2 <= ((@Zlength Z) (f)))) (PreH4 : (((@Zlength Z) (f)) <= 200000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (f)))) -> (((Znth i f 0) = 48) \/ ((Znth i f 0) = 49)))) (PreH8 : (n = ((@Zlength Z) (f)))),
  ((( &( "i" ) )) # Int  |->_)
  **  (CharArray.full s (n + 1 ) ((@app Z) (f) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "sum" ) )) # Int  |-> (-1))
  **  (IntArray.undef_full retval (n - 1 ) )
  **  ((( &( "gain" ) )) # Ptr  |-> retval)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_13 :=
forall (f: (@list Z)) (s: Z) (n: Z) (k: Z) (built_gains: (@list Z)) (i: Z) (sum: Z) (gain: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (1 <= k)) (PreH4 : (k <= 1000000000)) (PreH5 : (((@Zlength Z) (f)) = n)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j f 0) = 48) \/ ((Znth j f 0) = 49)))) (PreH7 : ((-1) <= i)) (PreH8 : (i <= (n - 2 ))) (PreH9 : ((-n) <= sum)) (PreH10 : (sum <= n)) (PreH11 : (((@Zlength Z) (built_gains)) = ((n - i ) - 2 ))) (PreH12 : (GainBuildState f (i + 1 ) built_gains sum )),
  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  (CharArray.full s (n + 1 ) ((@app Z) (f) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "gain" ) )) # Ptr  |-> gain)
  **  (IntArray.undef_seg gain 0 (i + 1 ) )
  **  (IntArray.seg gain (i + 1 ) (n - 1 ) built_gains )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_14 :=
forall (f: (@list Z)) (s: Z) (n: Z) (k: Z) (built_gains: (@list Z)) (i: Z) (sum: Z) (gain: Z)  (PreH1 : ((Znth i ((@app Z) (f) (((@cons Z) (0) ((@nil Z))))) 0) <> 49)) (PreH2 : (i >= 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : (((@Zlength Z) (f)) = n)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j f 0) = 48) \/ ((Znth j f 0) = 49)))) (PreH9 : ((-1) <= i)) (PreH10 : (i <= (n - 2 ))) (PreH11 : ((-n) <= sum)) (PreH12 : (sum <= n)) (PreH13 : (((@Zlength Z) (built_gains)) = ((n - i ) - 2 ))) (PreH14 : (GainBuildState f (i + 1 ) built_gains sum )),
  (CharArray.full s (n + 1 ) ((@app Z) (f) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg gain 0 i )
  **  (((gain + (i * sizeof(INT)))) # Int  |-> sum)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "gain" ) )) # Ptr  |-> gain)
  **  (IntArray.seg gain (i + 1 ) (n - 1 ) built_gains )
|--
  “ ((sum + (-1) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (sum + (-1) )) ”
.

Definition solver_safety_wit_15 :=
forall (f: (@list Z)) (s: Z) (n: Z) (k: Z) (built_gains: (@list Z)) (i: Z) (sum: Z) (gain: Z)  (PreH1 : ((Znth i ((@app Z) (f) (((@cons Z) (0) ((@nil Z))))) 0) = 49)) (PreH2 : (i >= 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : (((@Zlength Z) (f)) = n)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j f 0) = 48) \/ ((Znth j f 0) = 49)))) (PreH9 : ((-1) <= i)) (PreH10 : (i <= (n - 2 ))) (PreH11 : ((-n) <= sum)) (PreH12 : (sum <= n)) (PreH13 : (((@Zlength Z) (built_gains)) = ((n - i ) - 2 ))) (PreH14 : (GainBuildState f (i + 1 ) built_gains sum )),
  (CharArray.full s (n + 1 ) ((@app Z) (f) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg gain 0 i )
  **  (((gain + (i * sizeof(INT)))) # Int  |-> sum)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "gain" ) )) # Ptr  |-> gain)
  **  (IntArray.seg gain (i + 1 ) (n - 1 ) built_gains )
|--
  “ ((sum + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (sum + 1 )) ”
.

Definition solver_safety_wit_16 :=
forall (f: (@list Z)) (s: Z) (n: Z) (k: Z) (built_gains: (@list Z)) (i: Z) (sum: Z) (gain: Z)  (PreH1 : (i >= 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (((@Zlength Z) (f)) = n)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j f 0) = 48) \/ ((Znth j f 0) = 49)))) (PreH8 : ((-1) <= i)) (PreH9 : (i <= (n - 2 ))) (PreH10 : ((-n) <= sum)) (PreH11 : (sum <= n)) (PreH12 : (((@Zlength Z) (built_gains)) = ((n - i ) - 2 ))) (PreH13 : (GainBuildState f (i + 1 ) built_gains sum )),
  (CharArray.full s (n + 1 ) ((@app Z) (f) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg gain 0 i )
  **  (((gain + (i * sizeof(INT)))) # Int  |-> sum)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "gain" ) )) # Ptr  |-> gain)
  **  (IntArray.seg gain (i + 1 ) (n - 1 ) built_gains )
|--
  “ (49 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 49) ”
.

Definition solver_safety_wit_17 :=
forall (f: (@list Z)) (s: Z) (n: Z) (k: Z) (built_gains: (@list Z)) (i: Z) (sum: Z) (gain: Z)  (PreH1 : ((Znth i ((@app Z) (f) (((@cons Z) (0) ((@nil Z))))) 0) = 49)) (PreH2 : (i >= 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : (((@Zlength Z) (f)) = n)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j f 0) = 48) \/ ((Znth j f 0) = 49)))) (PreH9 : ((-1) <= i)) (PreH10 : (i <= (n - 2 ))) (PreH11 : ((-n) <= sum)) (PreH12 : (sum <= n)) (PreH13 : (((@Zlength Z) (built_gains)) = ((n - i ) - 2 ))) (PreH14 : (GainBuildState f (i + 1 ) built_gains sum )),
  (CharArray.full s (n + 1 ) ((@app Z) (f) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg gain 0 i )
  **  (((gain + (i * sizeof(INT)))) # Int  |-> sum)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "gain" ) )) # Ptr  |-> gain)
  **  (IntArray.seg gain (i + 1 ) (n - 1 ) built_gains )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_18 :=
forall (f: (@list Z)) (s: Z) (n: Z) (k: Z) (built_gains: (@list Z)) (i: Z) (sum: Z) (gain: Z)  (PreH1 : ((Znth i ((@app Z) (f) (((@cons Z) (0) ((@nil Z))))) 0) <> 49)) (PreH2 : (i >= 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : (((@Zlength Z) (f)) = n)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j f 0) = 48) \/ ((Znth j f 0) = 49)))) (PreH9 : ((-1) <= i)) (PreH10 : (i <= (n - 2 ))) (PreH11 : ((-n) <= sum)) (PreH12 : (sum <= n)) (PreH13 : (((@Zlength Z) (built_gains)) = ((n - i ) - 2 ))) (PreH14 : (GainBuildState f (i + 1 ) built_gains sum )),
  (CharArray.full s (n + 1 ) ((@app Z) (f) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg gain 0 i )
  **  (((gain + (i * sizeof(INT)))) # Int  |-> sum)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "gain" ) )) # Ptr  |-> gain)
  **  (IntArray.seg gain (i + 1 ) (n - 1 ) built_gains )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition solver_safety_wit_19 :=
forall (f: (@list Z)) (s: Z) (n: Z) (k: Z) (built_gains: (@list Z)) (i: Z) (sum: Z) (gain: Z)  (PreH1 : ((Znth i ((@app Z) (f) (((@cons Z) (0) ((@nil Z))))) 0) <> 49)) (PreH2 : (i >= 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : (((@Zlength Z) (f)) = n)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j f 0) = 48) \/ ((Znth j f 0) = 49)))) (PreH9 : ((-1) <= i)) (PreH10 : (i <= (n - 2 ))) (PreH11 : ((-n) <= sum)) (PreH12 : (sum <= n)) (PreH13 : (((@Zlength Z) (built_gains)) = ((n - i ) - 2 ))) (PreH14 : (GainBuildState f (i + 1 ) built_gains sum )),
  (CharArray.full s (n + 1 ) ((@app Z) (f) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg gain 0 i )
  **  (((gain + (i * sizeof(INT)))) # Int  |-> sum)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "gain" ) )) # Ptr  |-> gain)
  **  (IntArray.seg gain (i + 1 ) (n - 1 ) built_gains )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_20 :=
forall (f: (@list Z)) (s: Z) (n: Z) (k: Z) (built_gains: (@list Z)) (i: Z) (sum: Z) (gain: Z)  (PreH1 : ((Znth i ((@app Z) (f) (((@cons Z) (0) ((@nil Z))))) 0) = 49)) (PreH2 : (i >= 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : (((@Zlength Z) (f)) = n)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j f 0) = 48) \/ ((Znth j f 0) = 49)))) (PreH9 : ((-1) <= i)) (PreH10 : (i <= (n - 2 ))) (PreH11 : ((-n) <= sum)) (PreH12 : (sum <= n)) (PreH13 : (((@Zlength Z) (built_gains)) = ((n - i ) - 2 ))) (PreH14 : (GainBuildState f (i + 1 ) built_gains sum )),
  (CharArray.full s (n + 1 ) ((@app Z) (f) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg gain 0 i )
  **  (((gain + (i * sizeof(INT)))) # Int  |-> sum)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sum" ) )) # Int  |-> (sum + 1 ))
  **  ((( &( "gain" ) )) # Ptr  |-> gain)
  **  (IntArray.seg gain (i + 1 ) (n - 1 ) built_gains )
|--
  “ ((i - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i - 1 )) ”
.

Definition solver_safety_wit_21 :=
forall (f: (@list Z)) (s: Z) (n: Z) (k: Z) (built_gains: (@list Z)) (i: Z) (sum: Z) (gain: Z)  (PreH1 : ((Znth i ((@app Z) (f) (((@cons Z) (0) ((@nil Z))))) 0) = 49)) (PreH2 : (i >= 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : (((@Zlength Z) (f)) = n)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j f 0) = 48) \/ ((Znth j f 0) = 49)))) (PreH9 : ((-1) <= i)) (PreH10 : (i <= (n - 2 ))) (PreH11 : ((-n) <= sum)) (PreH12 : (sum <= n)) (PreH13 : (((@Zlength Z) (built_gains)) = ((n - i ) - 2 ))) (PreH14 : (GainBuildState f (i + 1 ) built_gains sum )),
  (CharArray.full s (n + 1 ) ((@app Z) (f) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg gain 0 i )
  **  (((gain + (i * sizeof(INT)))) # Int  |-> sum)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sum" ) )) # Int  |-> (sum + 1 ))
  **  ((( &( "gain" ) )) # Ptr  |-> gain)
  **  (IntArray.seg gain (i + 1 ) (n - 1 ) built_gains )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_22 :=
forall (f: (@list Z)) (s: Z) (n: Z) (k: Z) (built_gains: (@list Z)) (i: Z) (sum: Z) (gain: Z)  (PreH1 : ((Znth i ((@app Z) (f) (((@cons Z) (0) ((@nil Z))))) 0) <> 49)) (PreH2 : (i >= 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : (((@Zlength Z) (f)) = n)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j f 0) = 48) \/ ((Znth j f 0) = 49)))) (PreH9 : ((-1) <= i)) (PreH10 : (i <= (n - 2 ))) (PreH11 : ((-n) <= sum)) (PreH12 : (sum <= n)) (PreH13 : (((@Zlength Z) (built_gains)) = ((n - i ) - 2 ))) (PreH14 : (GainBuildState f (i + 1 ) built_gains sum )),
  (CharArray.full s (n + 1 ) ((@app Z) (f) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg gain 0 i )
  **  (((gain + (i * sizeof(INT)))) # Int  |-> sum)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sum" ) )) # Int  |-> (sum + (-1) ))
  **  ((( &( "gain" ) )) # Ptr  |-> gain)
  **  (IntArray.seg gain (i + 1 ) (n - 1 ) built_gains )
|--
  “ ((i - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i - 1 )) ”
.

Definition solver_safety_wit_23 :=
forall (f: (@list Z)) (s: Z) (n: Z) (k: Z) (built_gains: (@list Z)) (i: Z) (sum: Z) (gain: Z)  (PreH1 : ((Znth i ((@app Z) (f) (((@cons Z) (0) ((@nil Z))))) 0) <> 49)) (PreH2 : (i >= 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : (((@Zlength Z) (f)) = n)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j f 0) = 48) \/ ((Znth j f 0) = 49)))) (PreH9 : ((-1) <= i)) (PreH10 : (i <= (n - 2 ))) (PreH11 : ((-n) <= sum)) (PreH12 : (sum <= n)) (PreH13 : (((@Zlength Z) (built_gains)) = ((n - i ) - 2 ))) (PreH14 : (GainBuildState f (i + 1 ) built_gains sum )),
  (CharArray.full s (n + 1 ) ((@app Z) (f) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg gain 0 i )
  **  (((gain + (i * sizeof(INT)))) # Int  |-> sum)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sum" ) )) # Int  |-> (sum + (-1) ))
  **  ((( &( "gain" ) )) # Ptr  |-> gain)
  **  (IntArray.seg gain (i + 1 ) (n - 1 ) built_gains )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_24 :=
forall (f: (@list Z)) (s: Z) (n: Z) (k: Z) (canonical_gains: (@list Z)) (sum: Z) (gain: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (1 <= k)) (PreH4 : (k <= 1000000000)) (PreH5 : (((@Zlength Z) (f)) = n)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j f 0) = 48) \/ ((Znth j f 0) = 49)))) (PreH7 : (((@Zlength Z) (canonical_gains)) = (n - 1 ))) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < (n - 1 ))) -> (((-n) <= (Znth j canonical_gains 0)) /\ ((Znth j canonical_gains 0) <= n)))) (PreH9 : ((-n) <= sum)) (PreH10 : (sum <= n)) (PreH11 : (GainBuildState f 0 canonical_gains sum )),
  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  (CharArray.full s (n + 1 ) ((@app Z) (f) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "gain" ) )) # Ptr  |-> gain)
  **  (IntArray.full gain (n - 1 ) canonical_gains )
|--
  “ ((n - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n - 1 )) ”
.

Definition solver_safety_wit_25 :=
forall (f: (@list Z)) (s: Z) (n: Z) (k: Z) (canonical_gains: (@list Z)) (sum: Z) (gain: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (1 <= k)) (PreH4 : (k <= 1000000000)) (PreH5 : (((@Zlength Z) (f)) = n)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j f 0) = 48) \/ ((Znth j f 0) = 49)))) (PreH7 : (((@Zlength Z) (canonical_gains)) = (n - 1 ))) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < (n - 1 ))) -> (((-n) <= (Znth j canonical_gains 0)) /\ ((Znth j canonical_gains 0) <= n)))) (PreH9 : ((-n) <= sum)) (PreH10 : (sum <= n)) (PreH11 : (GainBuildState f 0 canonical_gains sum )),
  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  (CharArray.full s (n + 1 ) ((@app Z) (f) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "gain" ) )) # Ptr  |-> gain)
  **  (IntArray.full gain (n - 1 ) canonical_gains )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_26 :=
forall (f: (@list Z)) (s: Z) (n: Z) (k: Z) (sorted_gains: (@list Z)) (sum: Z) (gain: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (1 <= k)) (PreH4 : (k <= 1000000000)) (PreH5 : (((@Zlength Z) (f)) = n)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j f 0) = 48) \/ ((Znth j f 0) = 49)))) (PreH7 : (((@Zlength Z) (sorted_gains)) = (n - 1 ))) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < (n - 1 ))) -> (((-n) <= (Znth j sorted_gains 0)) /\ ((Znth j sorted_gains 0) <= n)))) (PreH9 : ((-n) <= sum)) (PreH10 : (sum <= n)) (PreH11 : (PreparedGains f sorted_gains )),
  ((( &( "cur" ) )) # Int64  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  (CharArray.full s (n + 1 ) ((@app Z) (f) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "gain" ) )) # Ptr  |-> gain)
  **  (IntArray.full gain (n - 1 ) sorted_gains )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_27 :=
forall (f: (@list Z)) (s: Z) (n: Z) (k: Z) (sorted_gains: (@list Z)) (sum: Z) (gain: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (1 <= k)) (PreH4 : (k <= 1000000000)) (PreH5 : (((@Zlength Z) (f)) = n)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j f 0) = 48) \/ ((Znth j f 0) = 49)))) (PreH7 : (((@Zlength Z) (sorted_gains)) = (n - 1 ))) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < (n - 1 ))) -> (((-n) <= (Znth j sorted_gains 0)) /\ ((Znth j sorted_gains 0) <= n)))) (PreH9 : ((-n) <= sum)) (PreH10 : (sum <= n)) (PreH11 : (PreparedGains f sorted_gains )),
  ((( &( "ans" ) )) # Int  |->_)
  **  ((( &( "cur" ) )) # Int64  |-> 0)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  (CharArray.full s (n + 1 ) ((@app Z) (f) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "gain" ) )) # Ptr  |-> gain)
  **  (IntArray.full gain (n - 1 ) sorted_gains )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition solver_safety_wit_28 :=
forall (f: (@list Z)) (s: Z) (n: Z) (k: Z) (sorted_gains: (@list Z)) (sum: Z) (gain: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (1 <= k)) (PreH4 : (k <= 1000000000)) (PreH5 : (((@Zlength Z) (f)) = n)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j f 0) = 48) \/ ((Znth j f 0) = 49)))) (PreH7 : (((@Zlength Z) (sorted_gains)) = (n - 1 ))) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < (n - 1 ))) -> (((-n) <= (Znth j sorted_gains 0)) /\ ((Znth j sorted_gains 0) <= n)))) (PreH9 : ((-n) <= sum)) (PreH10 : (sum <= n)) (PreH11 : (PreparedGains f sorted_gains )),
  ((( &( "ans" ) )) # Int  |->_)
  **  ((( &( "cur" ) )) # Int64  |-> 0)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  (CharArray.full s (n + 1 ) ((@app Z) (f) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "gain" ) )) # Ptr  |-> gain)
  **  (IntArray.full gain (n - 1 ) sorted_gains )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_29 :=
forall (f: (@list Z)) (s: Z) (n: Z) (k: Z) (sorted_gains: (@list Z)) (sum: Z) (gain: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (1 <= k)) (PreH4 : (k <= 1000000000)) (PreH5 : (((@Zlength Z) (f)) = n)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j f 0) = 48) \/ ((Znth j f 0) = 49)))) (PreH7 : (((@Zlength Z) (sorted_gains)) = (n - 1 ))) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < (n - 1 ))) -> (((-n) <= (Znth j sorted_gains 0)) /\ ((Znth j sorted_gains 0) <= n)))) (PreH9 : ((-n) <= sum)) (PreH10 : (sum <= n)) (PreH11 : (PreparedGains f sorted_gains )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "ans" ) )) # Int  |-> (-1))
  **  ((( &( "cur" ) )) # Int64  |-> 0)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  (CharArray.full s (n + 1 ) ((@app Z) (f) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "gain" ) )) # Ptr  |-> gain)
  **  (IntArray.full gain (n - 1 ) sorted_gains )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_30 :=
forall (f: (@list Z)) (s: Z) (n: Z) (k: Z) (sorted_gains: (@list Z)) (i: Z) (ans: Z) (sum: Z) (cur: Z) (gain: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (1 <= k)) (PreH4 : (k <= 1000000000)) (PreH5 : (((@Zlength Z) (f)) = n)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j f 0) = 48) \/ ((Znth j f 0) = 49)))) (PreH7 : (0 <= i)) (PreH8 : (i <= (n - 1 ))) (PreH9 : (ans = (-1))) (PreH10 : ((-n) <= sum)) (PreH11 : (sum <= n)) (PreH12 : ((-40000000000) <= cur)) (PreH13 : (cur <= 40000000000)) (PreH14 : (((@Zlength Z) (sorted_gains)) = (n - 1 ))) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < (n - 1 ))) -> (((-n) <= (Znth j sorted_gains 0)) /\ ((Znth j sorted_gains 0) <= n)))) (PreH16 : (PreparedGains f sorted_gains )) (PreH17 : (GainSearchState k sorted_gains i cur )),
  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "cur" ) )) # Int64  |-> cur)
  **  (CharArray.full s (n + 1 ) ((@app Z) (f) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "gain" ) )) # Ptr  |-> gain)
  **  (IntArray.full gain (n - 1 ) sorted_gains )
|--
  “ ((n - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n - 1 )) ”
.

Definition solver_safety_wit_31 :=
forall (f: (@list Z)) (s: Z) (n: Z) (k: Z) (sorted_gains: (@list Z)) (i: Z) (ans: Z) (sum: Z) (cur: Z) (gain: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (1 <= k)) (PreH4 : (k <= 1000000000)) (PreH5 : (((@Zlength Z) (f)) = n)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j f 0) = 48) \/ ((Znth j f 0) = 49)))) (PreH7 : (0 <= i)) (PreH8 : (i <= (n - 1 ))) (PreH9 : (ans = (-1))) (PreH10 : ((-n) <= sum)) (PreH11 : (sum <= n)) (PreH12 : ((-40000000000) <= cur)) (PreH13 : (cur <= 40000000000)) (PreH14 : (((@Zlength Z) (sorted_gains)) = (n - 1 ))) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < (n - 1 ))) -> (((-n) <= (Znth j sorted_gains 0)) /\ ((Znth j sorted_gains 0) <= n)))) (PreH16 : (PreparedGains f sorted_gains )) (PreH17 : (GainSearchState k sorted_gains i cur )),
  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "cur" ) )) # Int64  |-> cur)
  **  (CharArray.full s (n + 1 ) ((@app Z) (f) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "gain" ) )) # Ptr  |-> gain)
  **  (IntArray.full gain (n - 1 ) sorted_gains )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_32 :=
forall (f: (@list Z)) (s: Z) (n: Z) (k: Z) (sorted_gains: (@list Z)) (i: Z) (ans: Z) (sum: Z) (cur: Z) (gain: Z)  (PreH1 : (i < (n - 1 ))) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (((@Zlength Z) (f)) = n)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j f 0) = 48) \/ ((Znth j f 0) = 49)))) (PreH8 : (0 <= i)) (PreH9 : (i <= (n - 1 ))) (PreH10 : (ans = (-1))) (PreH11 : ((-n) <= sum)) (PreH12 : (sum <= n)) (PreH13 : ((-40000000000) <= cur)) (PreH14 : (cur <= 40000000000)) (PreH15 : (((@Zlength Z) (sorted_gains)) = (n - 1 ))) (PreH16 : forall (j : Z), (((0 <= j) /\ (j < (n - 1 ))) -> (((-n) <= (Znth j sorted_gains 0)) /\ ((Znth j sorted_gains 0) <= n)))) (PreH17 : (PreparedGains f sorted_gains )) (PreH18 : (GainSearchState k sorted_gains i cur )),
  (IntArray.full gain (n - 1 ) sorted_gains )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "cur" ) )) # Int64  |-> cur)
  **  (CharArray.full s (n + 1 ) ((@app Z) (f) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "gain" ) )) # Ptr  |-> gain)
|--
  “ ((cur + (Znth i sorted_gains 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (cur + (Znth i sorted_gains 0) )) ”
.

Definition solver_safety_wit_33 :=
forall (f: (@list Z)) (s: Z) (n: Z) (k: Z) (sorted_gains: (@list Z)) (i: Z) (ans: Z) (sum: Z) (cur: Z) (gain: Z)  (PreH1 : ((cur + (Znth i sorted_gains 0) ) >= k)) (PreH2 : (i < (n - 1 ))) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : (((@Zlength Z) (f)) = n)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j f 0) = 48) \/ ((Znth j f 0) = 49)))) (PreH9 : (0 <= i)) (PreH10 : (i <= (n - 1 ))) (PreH11 : (ans = (-1))) (PreH12 : ((-n) <= sum)) (PreH13 : (sum <= n)) (PreH14 : ((-40000000000) <= cur)) (PreH15 : (cur <= 40000000000)) (PreH16 : (((@Zlength Z) (sorted_gains)) = (n - 1 ))) (PreH17 : forall (j : Z), (((0 <= j) /\ (j < (n - 1 ))) -> (((-n) <= (Znth j sorted_gains 0)) /\ ((Znth j sorted_gains 0) <= n)))) (PreH18 : (PreparedGains f sorted_gains )) (PreH19 : (GainSearchState k sorted_gains i cur )),
  (IntArray.full gain (n - 1 ) sorted_gains )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "cur" ) )) # Int64  |-> (cur + (Znth i sorted_gains 0) ))
  **  (CharArray.full s (n + 1 ) ((@app Z) (f) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "gain" ) )) # Ptr  |-> gain)
|--
  “ ((i + 2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 2 )) ”
.

Definition solver_safety_wit_34 :=
forall (f: (@list Z)) (s: Z) (n: Z) (k: Z) (sorted_gains: (@list Z)) (i: Z) (ans: Z) (sum: Z) (cur: Z) (gain: Z)  (PreH1 : ((cur + (Znth i sorted_gains 0) ) >= k)) (PreH2 : (i < (n - 1 ))) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : (((@Zlength Z) (f)) = n)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j f 0) = 48) \/ ((Znth j f 0) = 49)))) (PreH9 : (0 <= i)) (PreH10 : (i <= (n - 1 ))) (PreH11 : (ans = (-1))) (PreH12 : ((-n) <= sum)) (PreH13 : (sum <= n)) (PreH14 : ((-40000000000) <= cur)) (PreH15 : (cur <= 40000000000)) (PreH16 : (((@Zlength Z) (sorted_gains)) = (n - 1 ))) (PreH17 : forall (j : Z), (((0 <= j) /\ (j < (n - 1 ))) -> (((-n) <= (Znth j sorted_gains 0)) /\ ((Znth j sorted_gains 0) <= n)))) (PreH18 : (PreparedGains f sorted_gains )) (PreH19 : (GainSearchState k sorted_gains i cur )),
  (IntArray.full gain (n - 1 ) sorted_gains )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "cur" ) )) # Int64  |-> (cur + (Znth i sorted_gains 0) ))
  **  (CharArray.full s (n + 1 ) ((@app Z) (f) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "gain" ) )) # Ptr  |-> gain)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_35 :=
forall (f: (@list Z)) (s: Z) (n: Z) (k: Z) (sorted_gains: (@list Z)) (i: Z) (ans: Z) (sum: Z) (cur: Z) (gain: Z)  (PreH1 : ((cur + (Znth i sorted_gains 0) ) < k)) (PreH2 : (i < (n - 1 ))) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : (((@Zlength Z) (f)) = n)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j f 0) = 48) \/ ((Znth j f 0) = 49)))) (PreH9 : (0 <= i)) (PreH10 : (i <= (n - 1 ))) (PreH11 : (ans = (-1))) (PreH12 : ((-n) <= sum)) (PreH13 : (sum <= n)) (PreH14 : ((-40000000000) <= cur)) (PreH15 : (cur <= 40000000000)) (PreH16 : (((@Zlength Z) (sorted_gains)) = (n - 1 ))) (PreH17 : forall (j : Z), (((0 <= j) /\ (j < (n - 1 ))) -> (((-n) <= (Znth j sorted_gains 0)) /\ ((Znth j sorted_gains 0) <= n)))) (PreH18 : (PreparedGains f sorted_gains )) (PreH19 : (GainSearchState k sorted_gains i cur )),
  (IntArray.full gain (n - 1 ) sorted_gains )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "cur" ) )) # Int64  |-> (cur + (Znth i sorted_gains 0) ))
  **  (CharArray.full s (n + 1 ) ((@app Z) (f) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "gain" ) )) # Ptr  |-> gain)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_36 :=
forall (f: (@list Z)) (s: Z) (n: Z) (k: Z) (sorted_gains: (@list Z)) (i: Z) (ans: Z) (sum: Z) (cur: Z) (gain: Z)  (PreH1 : ((cur + (Znth i sorted_gains 0) ) < k)) (PreH2 : (i < (n - 1 ))) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : (((@Zlength Z) (f)) = n)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j f 0) = 48) \/ ((Znth j f 0) = 49)))) (PreH9 : (0 <= i)) (PreH10 : (i <= (n - 1 ))) (PreH11 : (ans = (-1))) (PreH12 : ((-n) <= sum)) (PreH13 : (sum <= n)) (PreH14 : ((-40000000000) <= cur)) (PreH15 : (cur <= 40000000000)) (PreH16 : (((@Zlength Z) (sorted_gains)) = (n - 1 ))) (PreH17 : forall (j : Z), (((0 <= j) /\ (j < (n - 1 ))) -> (((-n) <= (Znth j sorted_gains 0)) /\ ((Znth j sorted_gains 0) <= n)))) (PreH18 : (PreparedGains f sorted_gains )) (PreH19 : (GainSearchState k sorted_gains i cur )),
  (IntArray.full gain (n - 1 ) sorted_gains )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "cur" ) )) # Int64  |-> (cur + (Znth i sorted_gains 0) ))
  **  (CharArray.full s (n + 1 ) ((@app Z) (f) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "gain" ) )) # Ptr  |-> gain)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_entail_wit_1_1 :=
(
forall (f: (@list Z)) (s: Z) (n: Z) (k: Z) (retval: Z)  (PreH1 : ((Znth (n - 1 ) ((@app Z) (f) (((@cons Z) (0) ((@nil Z))))) 0) = 49)) (PreH2 : (retval <> 0)) (PreH3 : (2 <= ((@Zlength Z) (f)))) (PreH4 : (((@Zlength Z) (f)) <= 200000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (f)))) -> (((Znth i f 0) = 48) \/ ((Znth i f 0) = 49)))) (PreH8 : (n = ((@Zlength Z) (f)))),
  (CharArray.full s (n + 1 ) ((@app Z) (f) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_full retval (n - 1 ) )
|--
  EX (built_gains: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (((@Zlength Z) (f)) = n) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j f 0) = 48) \/ ((Znth j f 0) = 49))) ”
  &&  “ ((-1) <= (n - 2 )) ”
  &&  “ ((n - 2 ) <= (n - 2 )) ”
  &&  “ ((-n) <= 1) ”
  &&  “ (1 <= n) ”
  &&  “ (((@Zlength Z) (built_gains)) = ((n - (n - 2 ) ) - 2 )) ”
  &&  “ (GainBuildState f ((n - 2 ) + 1 ) built_gains 1 ) ”
  &&  (CharArray.full s (n + 1 ) ((@app Z) (f) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg retval 0 ((n - 2 ) + 1 ) )
  **  (IntArray.seg retval ((n - 2 ) + 1 ) (n - 1 ) built_gains )
) \/
(
forall (f: (@list Z)) (n: Z) (k: Z) (retval: Z)  (PreH1 : ((Znth (n - 1 ) ((@app Z) (f) (((@cons Z) (0) ((@nil Z))))) 0) = 49)) (PreH2 : (retval <> 0)) (PreH3 : (2 <= ((@Zlength Z) (f)))) (PreH4 : (((@Zlength Z) (f)) <= 200000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (f)))) -> (((Znth i f 0) = 48) \/ ((Znth i f 0) = 49)))) (PreH8 : (n = ((@Zlength Z) (f)))),
  (IntArray.undef_full retval (n - 1 ) )
|--
  EX (built_gains: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (((@Zlength Z) (f)) = n) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j f 0) = 48) \/ ((Znth j f 0) = 49))) ”
  &&  “ ((-1) <= (n - 2 )) ”
  &&  “ ((n - 2 ) <= (n - 2 )) ”
  &&  “ ((-n) <= 1) ”
  &&  “ (1 <= n) ”
  &&  “ (((@Zlength Z) (built_gains)) = ((n - (n - 2 ) ) - 2 )) ”
  &&  “ (GainBuildState f ((n - 2 ) + 1 ) built_gains 1 ) ”
  &&  (IntArray.undef_seg retval 0 ((n - 2 ) + 1 ) )
  **  (IntArray.seg retval ((n - 2 ) + 1 ) (n - 1 ) built_gains )
).

Definition solver_entail_wit_1_2 :=
(
forall (f: (@list Z)) (s: Z) (n: Z) (k: Z) (retval: Z)  (PreH1 : ((Znth (n - 1 ) ((@app Z) (f) (((@cons Z) (0) ((@nil Z))))) 0) <> 49)) (PreH2 : (retval <> 0)) (PreH3 : (2 <= ((@Zlength Z) (f)))) (PreH4 : (((@Zlength Z) (f)) <= 200000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (f)))) -> (((Znth i f 0) = 48) \/ ((Znth i f 0) = 49)))) (PreH8 : (n = ((@Zlength Z) (f)))),
  (CharArray.full s (n + 1 ) ((@app Z) (f) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_full retval (n - 1 ) )
|--
  EX (built_gains: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (((@Zlength Z) (f)) = n) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j f 0) = 48) \/ ((Znth j f 0) = 49))) ”
  &&  “ ((-1) <= (n - 2 )) ”
  &&  “ ((n - 2 ) <= (n - 2 )) ”
  &&  “ ((-n) <= (-1)) ”
  &&  “ ((-1) <= n) ”
  &&  “ (((@Zlength Z) (built_gains)) = ((n - (n - 2 ) ) - 2 )) ”
  &&  “ (GainBuildState f ((n - 2 ) + 1 ) built_gains (-1) ) ”
  &&  (CharArray.full s (n + 1 ) ((@app Z) (f) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg retval 0 ((n - 2 ) + 1 ) )
  **  (IntArray.seg retval ((n - 2 ) + 1 ) (n - 1 ) built_gains )
) \/
(
forall (f: (@list Z)) (n: Z) (k: Z) (retval: Z)  (PreH1 : ((Znth (n - 1 ) ((@app Z) (f) (((@cons Z) (0) ((@nil Z))))) 0) <> 49)) (PreH2 : (retval <> 0)) (PreH3 : (2 <= ((@Zlength Z) (f)))) (PreH4 : (((@Zlength Z) (f)) <= 200000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (f)))) -> (((Znth i f 0) = 48) \/ ((Znth i f 0) = 49)))) (PreH8 : (n = ((@Zlength Z) (f)))),
  (IntArray.undef_full retval (n - 1 ) )
|--
  EX (built_gains: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (((@Zlength Z) (f)) = n) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j f 0) = 48) \/ ((Znth j f 0) = 49))) ”
  &&  “ ((-1) <= (n - 2 )) ”
  &&  “ ((n - 2 ) <= (n - 2 )) ”
  &&  “ ((-n) <= (-1)) ”
  &&  “ ((-1) <= n) ”
  &&  “ (((@Zlength Z) (built_gains)) = ((n - (n - 2 ) ) - 2 )) ”
  &&  “ (GainBuildState f ((n - 2 ) + 1 ) built_gains (-1) ) ”
  &&  (IntArray.undef_seg retval 0 ((n - 2 ) + 1 ) )
  **  (IntArray.seg retval ((n - 2 ) + 1 ) (n - 1 ) built_gains )
).

Definition solver_entail_wit_2_1 :=
(
forall (f: (@list Z)) (s: Z) (n: Z) (k: Z) (built_gains: (@list Z)) (i: Z) (sum: Z) (gain: Z)  (PreH1 : ((Znth i ((@app Z) (f) (((@cons Z) (0) ((@nil Z))))) 0) = 49)) (PreH2 : (i >= 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : (((@Zlength Z) (f)) = n)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j f 0) = 48) \/ ((Znth j f 0) = 49)))) (PreH9 : ((-1) <= i)) (PreH10 : (i <= (n - 2 ))) (PreH11 : ((-n) <= sum)) (PreH12 : (sum <= n)) (PreH13 : (((@Zlength Z) (built_gains)) = ((n - i ) - 2 ))) (PreH14 : (GainBuildState f (i + 1 ) built_gains sum )),
  (CharArray.full s (n + 1 ) ((@app Z) (f) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg gain 0 i )
  **  (((gain + (i * sizeof(INT)))) # Int  |-> sum)
  **  (IntArray.seg gain (i + 1 ) (n - 1 ) built_gains )
|--
  EX (built_gains_2: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (((@Zlength Z) (f)) = n) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j f 0) = 48) \/ ((Znth j f 0) = 49))) ”
  &&  “ ((-1) <= (i - 1 )) ”
  &&  “ ((i - 1 ) <= (n - 2 )) ”
  &&  “ ((-n) <= (sum + 1 )) ”
  &&  “ ((sum + 1 ) <= n) ”
  &&  “ (((@Zlength Z) (built_gains_2)) = ((n - (i - 1 ) ) - 2 )) ”
  &&  “ (GainBuildState f ((i - 1 ) + 1 ) built_gains_2 (sum + 1 ) ) ”
  &&  (CharArray.full s (n + 1 ) ((@app Z) (f) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg gain 0 ((i - 1 ) + 1 ) )
  **  (IntArray.seg gain ((i - 1 ) + 1 ) (n - 1 ) built_gains_2 )
) \/
(
forall (f: (@list Z)) (n: Z) (k: Z) (built_gains: (@list Z)) (i: Z) (sum: Z) (gain: Z)  (PreH1 : (sum <= INT_MAX)) (PreH2 : (sum >= INT_MIN)) (PreH3 : ((Znth i ((@app Z) (f) (((@cons Z) (0) ((@nil Z))))) 0) = 49)) (PreH4 : (i >= 0)) (PreH5 : (2 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (1 <= k)) (PreH8 : (k <= 1000000000)) (PreH9 : (((@Zlength Z) (f)) = n)) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j f 0) = 48) \/ ((Znth j f 0) = 49)))) (PreH11 : ((-1) <= i)) (PreH12 : (i <= (n - 2 ))) (PreH13 : ((-n) <= sum)) (PreH14 : (sum <= n)) (PreH15 : (((@Zlength Z) (built_gains)) = ((n - i ) - 2 ))) (PreH16 : (GainBuildState f (i + 1 ) built_gains sum )),
  (((gain + (i * sizeof(INT)))) # Int  |-> sum)
  **  (IntArray.seg gain (i + 1 ) (n - 1 ) built_gains )
|--
  EX (built_gains_2: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (((@Zlength Z) (f)) = n) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j f 0) = 48) \/ ((Znth j f 0) = 49))) ”
  &&  “ ((-1) <= (i - 1 )) ”
  &&  “ ((i - 1 ) <= (n - 2 )) ”
  &&  “ ((-n) <= (sum + 1 )) ”
  &&  “ ((sum + 1 ) <= n) ”
  &&  “ (((@Zlength Z) (built_gains_2)) = ((n - (i - 1 ) ) - 2 )) ”
  &&  “ (GainBuildState f ((i - 1 ) + 1 ) built_gains_2 (sum + 1 ) ) ”
  &&  (IntArray.seg gain ((i - 1 ) + 1 ) (n - 1 ) built_gains_2 )
).

Definition solver_entail_wit_2_2 :=
(
forall (f: (@list Z)) (s: Z) (n: Z) (k: Z) (built_gains: (@list Z)) (i: Z) (sum: Z) (gain: Z)  (PreH1 : ((Znth i ((@app Z) (f) (((@cons Z) (0) ((@nil Z))))) 0) <> 49)) (PreH2 : (i >= 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : (((@Zlength Z) (f)) = n)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j f 0) = 48) \/ ((Znth j f 0) = 49)))) (PreH9 : ((-1) <= i)) (PreH10 : (i <= (n - 2 ))) (PreH11 : ((-n) <= sum)) (PreH12 : (sum <= n)) (PreH13 : (((@Zlength Z) (built_gains)) = ((n - i ) - 2 ))) (PreH14 : (GainBuildState f (i + 1 ) built_gains sum )),
  (CharArray.full s (n + 1 ) ((@app Z) (f) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg gain 0 i )
  **  (((gain + (i * sizeof(INT)))) # Int  |-> sum)
  **  (IntArray.seg gain (i + 1 ) (n - 1 ) built_gains )
|--
  EX (built_gains_2: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (((@Zlength Z) (f)) = n) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j f 0) = 48) \/ ((Znth j f 0) = 49))) ”
  &&  “ ((-1) <= (i - 1 )) ”
  &&  “ ((i - 1 ) <= (n - 2 )) ”
  &&  “ ((-n) <= (sum + (-1) )) ”
  &&  “ ((sum + (-1) ) <= n) ”
  &&  “ (((@Zlength Z) (built_gains_2)) = ((n - (i - 1 ) ) - 2 )) ”
  &&  “ (GainBuildState f ((i - 1 ) + 1 ) built_gains_2 (sum + (-1) ) ) ”
  &&  (CharArray.full s (n + 1 ) ((@app Z) (f) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg gain 0 ((i - 1 ) + 1 ) )
  **  (IntArray.seg gain ((i - 1 ) + 1 ) (n - 1 ) built_gains_2 )
) \/
(
forall (f: (@list Z)) (n: Z) (k: Z) (built_gains: (@list Z)) (i: Z) (sum: Z) (gain: Z)  (PreH1 : (sum <= INT_MAX)) (PreH2 : (sum >= INT_MIN)) (PreH3 : ((Znth i ((@app Z) (f) (((@cons Z) (0) ((@nil Z))))) 0) <> 49)) (PreH4 : (i >= 0)) (PreH5 : (2 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (1 <= k)) (PreH8 : (k <= 1000000000)) (PreH9 : (((@Zlength Z) (f)) = n)) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j f 0) = 48) \/ ((Znth j f 0) = 49)))) (PreH11 : ((-1) <= i)) (PreH12 : (i <= (n - 2 ))) (PreH13 : ((-n) <= sum)) (PreH14 : (sum <= n)) (PreH15 : (((@Zlength Z) (built_gains)) = ((n - i ) - 2 ))) (PreH16 : (GainBuildState f (i + 1 ) built_gains sum )),
  (((gain + (i * sizeof(INT)))) # Int  |-> sum)
  **  (IntArray.seg gain (i + 1 ) (n - 1 ) built_gains )
|--
  EX (built_gains_2: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (((@Zlength Z) (f)) = n) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j f 0) = 48) \/ ((Znth j f 0) = 49))) ”
  &&  “ ((-1) <= (i - 1 )) ”
  &&  “ ((i - 1 ) <= (n - 2 )) ”
  &&  “ ((-n) <= (sum + (-1) )) ”
  &&  “ ((sum + (-1) ) <= n) ”
  &&  “ (((@Zlength Z) (built_gains_2)) = ((n - (i - 1 ) ) - 2 )) ”
  &&  “ (GainBuildState f ((i - 1 ) + 1 ) built_gains_2 (sum + (-1) ) ) ”
  &&  (IntArray.seg gain ((i - 1 ) + 1 ) (n - 1 ) built_gains_2 )
).

Definition solver_entail_wit_3 :=
(
forall (f: (@list Z)) (s: Z) (n: Z) (k: Z) (built_gains: (@list Z)) (i: Z) (sum: Z) (gain: Z)  (PreH1 : (i < 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (((@Zlength Z) (f)) = n)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j f 0) = 48) \/ ((Znth j f 0) = 49)))) (PreH8 : ((-1) <= i)) (PreH9 : (i <= (n - 2 ))) (PreH10 : ((-n) <= sum)) (PreH11 : (sum <= n)) (PreH12 : (((@Zlength Z) (built_gains)) = ((n - i ) - 2 ))) (PreH13 : (GainBuildState f (i + 1 ) built_gains sum )),
  (CharArray.full s (n + 1 ) ((@app Z) (f) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg gain 0 (i + 1 ) )
  **  (IntArray.seg gain (i + 1 ) (n - 1 ) built_gains )
|--
  EX (canonical_gains: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (((@Zlength Z) (f)) = n) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j f 0) = 48) \/ ((Znth j f 0) = 49))) ”
  &&  “ (((@Zlength Z) (canonical_gains)) = (n - 1 )) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < (n - 1 ))) -> (((-n) <= (Znth j canonical_gains 0)) /\ ((Znth j canonical_gains 0) <= n))) ”
  &&  “ ((-n) <= sum) ”
  &&  “ (sum <= n) ”
  &&  “ (GainBuildState f 0 canonical_gains sum ) ”
  &&  (CharArray.full s (n + 1 ) ((@app Z) (f) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.full gain (n - 1 ) canonical_gains )
) \/
(
forall (f: (@list Z)) (n: Z) (k: Z) (built_gains: (@list Z)) (i: Z) (sum: Z) (gain: Z)  (PreH1 : (i < 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (((@Zlength Z) (f)) = n)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j f 0) = 48) \/ ((Znth j f 0) = 49)))) (PreH8 : ((-1) <= i)) (PreH9 : (i <= (n - 2 ))) (PreH10 : ((-n) <= sum)) (PreH11 : (sum <= n)) (PreH12 : (((@Zlength Z) (built_gains)) = ((n - i ) - 2 ))) (PreH13 : (GainBuildState f (i + 1 ) built_gains sum )),
  (IntArray.seg gain (i + 1 ) (n - 1 ) built_gains )
|--
  EX (canonical_gains: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (((@Zlength Z) (f)) = n) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j f 0) = 48) \/ ((Znth j f 0) = 49))) ”
  &&  “ (((@Zlength Z) (canonical_gains)) = (n - 1 )) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < (n - 1 ))) -> (((-n) <= (Znth j canonical_gains 0)) /\ ((Znth j canonical_gains 0) <= n))) ”
  &&  “ ((-n) <= sum) ”
  &&  “ (sum <= n) ”
  &&  “ (GainBuildState f 0 canonical_gains sum ) ”
  &&  (IntArray.full gain (n - 1 ) canonical_gains )
).

Definition solver_entail_wit_4 :=
(
forall (f: (@list Z)) (s: Z) (n: Z) (k: Z) (canonical_gains: (@list Z)) (sum: Z) (gain: Z) (sorted: (@list Z))  (PreH1 : (Permutation canonical_gains sorted )) (PreH2 : (decreasing sorted )) (PreH3 : (((@Zlength Z) (sorted)) = (n - 1 ))) (PreH4 : (2 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (1 <= k)) (PreH7 : (k <= 1000000000)) (PreH8 : (((@Zlength Z) (f)) = n)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j f 0) = 48) \/ ((Znth j f 0) = 49)))) (PreH10 : (((@Zlength Z) (canonical_gains)) = (n - 1 ))) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < (n - 1 ))) -> (((-n) <= (Znth j canonical_gains 0)) /\ ((Znth j canonical_gains 0) <= n)))) (PreH12 : ((-n) <= sum)) (PreH13 : (sum <= n)) (PreH14 : (GainBuildState f 0 canonical_gains sum )),
(  (IntArray.full gain (n - 1 ) sorted )
  **  (CharArray.full s (n + 1 ) ((@app Z) (f) (((@cons Z) (0) ((@nil Z))))) )
&&
(FnPtrSpec.cmp_desc.default))
|--
  EX (sorted_gains: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (((@Zlength Z) (f)) = n) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j f 0) = 48) \/ ((Znth j f 0) = 49))) ”
  &&  “ (((@Zlength Z) (sorted_gains)) = (n - 1 )) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < (n - 1 ))) -> (((-n) <= (Znth j sorted_gains 0)) /\ ((Znth j sorted_gains 0) <= n))) ”
  &&  “ ((-n) <= sum) ”
  &&  “ (sum <= n) ”
  &&  “ (PreparedGains f sorted_gains ) ”
  &&  (CharArray.full s (n + 1 ) ((@app Z) (f) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.full gain (n - 1 ) sorted_gains )
) \/
(
forall (f: (@list Z)) (n: Z) (k: Z) (canonical_gains: (@list Z)) (sum: Z) (sorted: (@list Z))  (PreH1 : (Permutation canonical_gains sorted )) (PreH2 : (decreasing sorted )) (PreH3 : (((@Zlength Z) (sorted)) = (n - 1 ))) (PreH4 : (2 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (1 <= k)) (PreH7 : (k <= 1000000000)) (PreH8 : (((@Zlength Z) (f)) = n)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j f 0) = 48) \/ ((Znth j f 0) = 49)))) (PreH10 : (((@Zlength Z) (canonical_gains)) = (n - 1 ))) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < (n - 1 ))) -> (((-n) <= (Znth j canonical_gains 0)) /\ ((Znth j canonical_gains 0) <= n)))) (PreH12 : ((-n) <= sum)) (PreH13 : (sum <= n)) (PreH14 : (GainBuildState f 0 canonical_gains sum )),
(  TT && emp 
&&
(FnPtrSpec.cmp_desc.default))
|--
  “ (PreparedGains f sorted ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < (n - 1 ))) -> (((-n) <= (Znth j sorted 0)) /\ ((Znth j sorted 0) <= n))) ”
  &&  emp
).

Definition solver_entail_wit_4_split_goal_1 :=
forall (f: (@list Z)) (n: Z) (k: Z) (canonical_gains: (@list Z)) (sum: Z) (sorted: (@list Z))  (PreH1 : (Permutation canonical_gains sorted )) (PreH2 : (decreasing sorted )) (PreH3 : (((@Zlength Z) (sorted)) = (n - 1 ))) (PreH4 : (2 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (1 <= k)) (PreH7 : (k <= 1000000000)) (PreH8 : (((@Zlength Z) (f)) = n)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j f 0) = 48) \/ ((Znth j f 0) = 49)))) (PreH10 : (((@Zlength Z) (canonical_gains)) = (n - 1 ))) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < (n - 1 ))) -> (((-n) <= (Znth j canonical_gains 0)) /\ ((Znth j canonical_gains 0) <= n)))) (PreH12 : ((-n) <= sum)) (PreH13 : (sum <= n)) (PreH14 : (GainBuildState f 0 canonical_gains sum )),
  (PreparedGains f sorted )
.

Definition solver_entail_wit_4_split_goal_2 :=
forall (f: (@list Z)) (n: Z) (k: Z) (canonical_gains: (@list Z)) (sum: Z) (sorted: (@list Z))  (PreH1 : (Permutation canonical_gains sorted )) (PreH2 : (decreasing sorted )) (PreH3 : (((@Zlength Z) (sorted)) = (n - 1 ))) (PreH4 : (2 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (1 <= k)) (PreH7 : (k <= 1000000000)) (PreH8 : (((@Zlength Z) (f)) = n)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j f 0) = 48) \/ ((Znth j f 0) = 49)))) (PreH10 : (((@Zlength Z) (canonical_gains)) = (n - 1 ))) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < (n - 1 ))) -> (((-n) <= (Znth j canonical_gains 0)) /\ ((Znth j canonical_gains 0) <= n)))) (PreH12 : ((-n) <= sum)) (PreH13 : (sum <= n)) (PreH14 : (GainBuildState f 0 canonical_gains sum )),
  forall (j : Z), (((0 <= j) /\ (j < (n - 1 ))) -> (((-n) <= (Znth j sorted 0)) /\ ((Znth j sorted 0) <= n)))
.

Definition solver_entail_wit_5 :=
(
forall (f: (@list Z)) (s: Z) (n: Z) (k: Z) (sorted_gains: (@list Z)) (sum: Z) (gain: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (1 <= k)) (PreH4 : (k <= 1000000000)) (PreH5 : (((@Zlength Z) (f)) = n)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j f 0) = 48) \/ ((Znth j f 0) = 49)))) (PreH7 : (((@Zlength Z) (sorted_gains)) = (n - 1 ))) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < (n - 1 ))) -> (((-n) <= (Znth j sorted_gains 0)) /\ ((Znth j sorted_gains 0) <= n)))) (PreH9 : ((-n) <= sum)) (PreH10 : (sum <= n)) (PreH11 : (PreparedGains f sorted_gains )),
  (CharArray.full s (n + 1 ) ((@app Z) (f) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.full gain (n - 1 ) sorted_gains )
|--
  EX (sorted_gains_2: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (((@Zlength Z) (f)) = n) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j f 0) = 48) \/ ((Znth j f 0) = 49))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (n - 1 )) ”
  &&  “ ((-1) = (-1)) ”
  &&  “ ((-n) <= sum) ”
  &&  “ (sum <= n) ”
  &&  “ ((-40000000000) <= 0) ”
  &&  “ (0 <= 40000000000) ”
  &&  “ (((@Zlength Z) (sorted_gains_2)) = (n - 1 )) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < (n - 1 ))) -> (((-n) <= (Znth j sorted_gains_2 0)) /\ ((Znth j sorted_gains_2 0) <= n))) ”
  &&  “ (PreparedGains f sorted_gains_2 ) ”
  &&  “ (GainSearchState k sorted_gains_2 0 0 ) ”
  &&  (CharArray.full s (n + 1 ) ((@app Z) (f) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.full gain (n - 1 ) sorted_gains_2 )
) \/
(
forall (f: (@list Z)) (n: Z) (k: Z) (sorted_gains: (@list Z)) (sum: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (1 <= k)) (PreH4 : (k <= 1000000000)) (PreH5 : (((@Zlength Z) (f)) = n)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j f 0) = 48) \/ ((Znth j f 0) = 49)))) (PreH7 : (((@Zlength Z) (sorted_gains)) = (n - 1 ))) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < (n - 1 ))) -> (((-n) <= (Znth j sorted_gains 0)) /\ ((Znth j sorted_gains 0) <= n)))) (PreH9 : ((-n) <= sum)) (PreH10 : (sum <= n)) (PreH11 : (PreparedGains f sorted_gains )),
  TT && emp 
|--
  “ (GainSearchState k sorted_gains 0 0 ) ”
  &&  emp
).

Definition solver_entail_wit_5_split_goal_1 :=
forall (f: (@list Z)) (n: Z) (k: Z) (sorted_gains: (@list Z)) (sum: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (1 <= k)) (PreH4 : (k <= 1000000000)) (PreH5 : (((@Zlength Z) (f)) = n)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j f 0) = 48) \/ ((Znth j f 0) = 49)))) (PreH7 : (((@Zlength Z) (sorted_gains)) = (n - 1 ))) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < (n - 1 ))) -> (((-n) <= (Znth j sorted_gains 0)) /\ ((Znth j sorted_gains 0) <= n)))) (PreH9 : ((-n) <= sum)) (PreH10 : (sum <= n)) (PreH11 : (PreparedGains f sorted_gains )),
  (GainSearchState k sorted_gains 0 0 )
.

Definition solver_entail_wit_6 :=
(
forall (f: (@list Z)) (s: Z) (n: Z) (k: Z) (sorted_gains: (@list Z)) (i: Z) (ans: Z) (sum: Z) (cur: Z) (gain: Z)  (PreH1 : ((cur + (Znth i sorted_gains 0) ) < k)) (PreH2 : (i < (n - 1 ))) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : (((@Zlength Z) (f)) = n)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j f 0) = 48) \/ ((Znth j f 0) = 49)))) (PreH9 : (0 <= i)) (PreH10 : (i <= (n - 1 ))) (PreH11 : (ans = (-1))) (PreH12 : ((-n) <= sum)) (PreH13 : (sum <= n)) (PreH14 : ((-40000000000) <= cur)) (PreH15 : (cur <= 40000000000)) (PreH16 : (((@Zlength Z) (sorted_gains)) = (n - 1 ))) (PreH17 : forall (j : Z), (((0 <= j) /\ (j < (n - 1 ))) -> (((-n) <= (Znth j sorted_gains 0)) /\ ((Znth j sorted_gains 0) <= n)))) (PreH18 : (PreparedGains f sorted_gains )) (PreH19 : (GainSearchState k sorted_gains i cur )),
  (IntArray.full gain (n - 1 ) sorted_gains )
  **  (CharArray.full s (n + 1 ) ((@app Z) (f) (((@cons Z) (0) ((@nil Z))))) )
|--
  EX (sorted_gains_2: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (((@Zlength Z) (f)) = n) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j f 0) = 48) \/ ((Znth j f 0) = 49))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= (n - 1 )) ”
  &&  “ (ans = (-1)) ”
  &&  “ ((-n) <= sum) ”
  &&  “ (sum <= n) ”
  &&  “ ((-40000000000) <= (cur + (Znth i sorted_gains 0) )) ”
  &&  “ ((cur + (Znth i sorted_gains 0) ) <= 40000000000) ”
  &&  “ (((@Zlength Z) (sorted_gains_2)) = (n - 1 )) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < (n - 1 ))) -> (((-n) <= (Znth j sorted_gains_2 0)) /\ ((Znth j sorted_gains_2 0) <= n))) ”
  &&  “ (PreparedGains f sorted_gains_2 ) ”
  &&  “ (GainSearchState k sorted_gains_2 (i + 1 ) (cur + (Znth i sorted_gains 0) ) ) ”
  &&  (CharArray.full s (n + 1 ) ((@app Z) (f) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.full gain (n - 1 ) sorted_gains_2 )
) \/
(
forall (f: (@list Z)) (n: Z) (k: Z) (sorted_gains: (@list Z)) (i: Z) (ans: Z) (sum: Z) (cur: Z)  (PreH1 : ((cur + (Znth i sorted_gains 0) ) < k)) (PreH2 : (i < (n - 1 ))) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : (((@Zlength Z) (f)) = n)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j f 0) = 48) \/ ((Znth j f 0) = 49)))) (PreH9 : (0 <= i)) (PreH10 : (i <= (n - 1 ))) (PreH11 : (ans = (-1))) (PreH12 : ((-n) <= sum)) (PreH13 : (sum <= n)) (PreH14 : ((-40000000000) <= cur)) (PreH15 : (cur <= 40000000000)) (PreH16 : (((@Zlength Z) (sorted_gains)) = (n - 1 ))) (PreH17 : forall (j : Z), (((0 <= j) /\ (j < (n - 1 ))) -> (((-n) <= (Znth j sorted_gains 0)) /\ ((Znth j sorted_gains 0) <= n)))) (PreH18 : (PreparedGains f sorted_gains )) (PreH19 : (GainSearchState k sorted_gains i cur )),
  TT && emp 
|--
  “ (GainSearchState k sorted_gains (i + 1 ) (cur + (Znth i sorted_gains 0) ) ) ”
  &&  “ ((-40000000000) <= (cur + (Znth i sorted_gains 0) )) ”
  &&  emp
).

Definition solver_entail_wit_6_split_goal_1 :=
forall (f: (@list Z)) (n: Z) (k: Z) (sorted_gains: (@list Z)) (i: Z) (ans: Z) (sum: Z) (cur: Z)  (PreH1 : ((cur + (Znth i sorted_gains 0) ) < k)) (PreH2 : (i < (n - 1 ))) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : (((@Zlength Z) (f)) = n)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j f 0) = 48) \/ ((Znth j f 0) = 49)))) (PreH9 : (0 <= i)) (PreH10 : (i <= (n - 1 ))) (PreH11 : (ans = (-1))) (PreH12 : ((-n) <= sum)) (PreH13 : (sum <= n)) (PreH14 : ((-40000000000) <= cur)) (PreH15 : (cur <= 40000000000)) (PreH16 : (((@Zlength Z) (sorted_gains)) = (n - 1 ))) (PreH17 : forall (j : Z), (((0 <= j) /\ (j < (n - 1 ))) -> (((-n) <= (Znth j sorted_gains 0)) /\ ((Znth j sorted_gains 0) <= n)))) (PreH18 : (PreparedGains f sorted_gains )) (PreH19 : (GainSearchState k sorted_gains i cur )),
  (GainSearchState k sorted_gains (i + 1 ) (cur + (Znth i sorted_gains 0) ) )
.

Definition solver_entail_wit_6_split_goal_2 :=
forall (f: (@list Z)) (n: Z) (k: Z) (sorted_gains: (@list Z)) (i: Z) (ans: Z) (sum: Z) (cur: Z)  (PreH1 : ((cur + (Znth i sorted_gains 0) ) < k)) (PreH2 : (i < (n - 1 ))) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : (((@Zlength Z) (f)) = n)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j f 0) = 48) \/ ((Znth j f 0) = 49)))) (PreH9 : (0 <= i)) (PreH10 : (i <= (n - 1 ))) (PreH11 : (ans = (-1))) (PreH12 : ((-n) <= sum)) (PreH13 : (sum <= n)) (PreH14 : ((-40000000000) <= cur)) (PreH15 : (cur <= 40000000000)) (PreH16 : (((@Zlength Z) (sorted_gains)) = (n - 1 ))) (PreH17 : forall (j : Z), (((0 <= j) /\ (j < (n - 1 ))) -> (((-n) <= (Znth j sorted_gains 0)) /\ ((Znth j sorted_gains 0) <= n)))) (PreH18 : (PreparedGains f sorted_gains )) (PreH19 : (GainSearchState k sorted_gains i cur )),
  ((-40000000000) <= (cur + (Znth i sorted_gains 0) ))
.

Definition solver_entail_wit_7_1 :=
(
forall (f: (@list Z)) (s: Z) (n: Z) (k: Z) (sorted_gains: (@list Z)) (i: Z) (ans: Z) (sum: Z) (cur: Z) (gain: Z)  (PreH1 : (i >= (n - 1 ))) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (((@Zlength Z) (f)) = n)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j f 0) = 48) \/ ((Znth j f 0) = 49)))) (PreH8 : (0 <= i)) (PreH9 : (i <= (n - 1 ))) (PreH10 : (ans = (-1))) (PreH11 : ((-n) <= sum)) (PreH12 : (sum <= n)) (PreH13 : ((-40000000000) <= cur)) (PreH14 : (cur <= 40000000000)) (PreH15 : (((@Zlength Z) (sorted_gains)) = (n - 1 ))) (PreH16 : forall (j : Z), (((0 <= j) /\ (j < (n - 1 ))) -> (((-n) <= (Znth j sorted_gains 0)) /\ ((Znth j sorted_gains 0) <= n)))) (PreH17 : (PreparedGains f sorted_gains )) (PreH18 : (GainSearchState k sorted_gains i cur )),
  (CharArray.full s (n + 1 ) ((@app Z) (f) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.full gain (n - 1 ) sorted_gains )
|--
  EX (sorted_gains_2: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (((@Zlength Z) (f)) = n) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j f 0) = 48) \/ ((Znth j f 0) = 49))) ”
  &&  “ ((-1) <= ans) ”
  &&  “ (ans <= n) ”
  &&  “ ((-n) <= sum) ”
  &&  “ (sum <= n) ”
  &&  “ ((-40000000000) <= cur) ”
  &&  “ (cur <= 40000000000) ”
  &&  “ (((@Zlength Z) (sorted_gains_2)) = (n - 1 )) ”
  &&  “ (PreparedGains f sorted_gains_2 ) ”
  &&  “ (FishingSearchResult k f sorted_gains_2 ans ) ”
  &&  “ (Spec k f ans ) ”
  &&  (CharArray.full s (n + 1 ) ((@app Z) (f) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.full gain ((@Zlength Z) (sorted_gains_2)) sorted_gains_2 )
) \/
(
forall (f: (@list Z)) (n: Z) (k: Z) (sorted_gains: (@list Z)) (i: Z) (ans: Z) (sum: Z) (cur: Z) (gain: Z)  (PreH1 : (i >= (n - 1 ))) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (((@Zlength Z) (f)) = n)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j f 0) = 48) \/ ((Znth j f 0) = 49)))) (PreH8 : (0 <= i)) (PreH9 : (i <= (n - 1 ))) (PreH10 : (ans = (-1))) (PreH11 : ((-n) <= sum)) (PreH12 : (sum <= n)) (PreH13 : ((-40000000000) <= cur)) (PreH14 : (cur <= 40000000000)) (PreH15 : (((@Zlength Z) (sorted_gains)) = (n - 1 ))) (PreH16 : forall (j : Z), (((0 <= j) /\ (j < (n - 1 ))) -> (((-n) <= (Znth j sorted_gains 0)) /\ ((Znth j sorted_gains 0) <= n)))) (PreH17 : (PreparedGains f sorted_gains )) (PreH18 : (GainSearchState k sorted_gains i cur )),
  (IntArray.full gain (n - 1 ) sorted_gains )
|--
  EX (sorted_gains_2: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (((@Zlength Z) (f)) = n) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j f 0) = 48) \/ ((Znth j f 0) = 49))) ”
  &&  “ ((-1) <= ans) ”
  &&  “ (ans <= n) ”
  &&  “ ((-n) <= sum) ”
  &&  “ (sum <= n) ”
  &&  “ ((-40000000000) <= cur) ”
  &&  “ (cur <= 40000000000) ”
  &&  “ (((@Zlength Z) (sorted_gains_2)) = (n - 1 )) ”
  &&  “ (PreparedGains f sorted_gains_2 ) ”
  &&  “ (FishingSearchResult k f sorted_gains_2 ans ) ”
  &&  “ (Spec k f ans ) ”
  &&  (IntArray.full gain ((@Zlength Z) (sorted_gains_2)) sorted_gains_2 )
).

Definition solver_entail_wit_7_2 :=
(
forall (f: (@list Z)) (s: Z) (n: Z) (k: Z) (sorted_gains: (@list Z)) (i: Z) (ans: Z) (sum: Z) (cur: Z) (gain: Z)  (PreH1 : ((cur + (Znth i sorted_gains 0) ) >= k)) (PreH2 : (i < (n - 1 ))) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : (((@Zlength Z) (f)) = n)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j f 0) = 48) \/ ((Znth j f 0) = 49)))) (PreH9 : (0 <= i)) (PreH10 : (i <= (n - 1 ))) (PreH11 : (ans = (-1))) (PreH12 : ((-n) <= sum)) (PreH13 : (sum <= n)) (PreH14 : ((-40000000000) <= cur)) (PreH15 : (cur <= 40000000000)) (PreH16 : (((@Zlength Z) (sorted_gains)) = (n - 1 ))) (PreH17 : forall (j : Z), (((0 <= j) /\ (j < (n - 1 ))) -> (((-n) <= (Znth j sorted_gains 0)) /\ ((Znth j sorted_gains 0) <= n)))) (PreH18 : (PreparedGains f sorted_gains )) (PreH19 : (GainSearchState k sorted_gains i cur )),
  (IntArray.full gain (n - 1 ) sorted_gains )
  **  (CharArray.full s (n + 1 ) ((@app Z) (f) (((@cons Z) (0) ((@nil Z))))) )
|--
  EX (sorted_gains_2: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (((@Zlength Z) (f)) = n) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j f 0) = 48) \/ ((Znth j f 0) = 49))) ”
  &&  “ ((-1) <= (i + 2 )) ”
  &&  “ ((i + 2 ) <= n) ”
  &&  “ ((-n) <= sum) ”
  &&  “ (sum <= n) ”
  &&  “ ((-40000000000) <= (cur + (Znth i sorted_gains 0) )) ”
  &&  “ ((cur + (Znth i sorted_gains 0) ) <= 40000000000) ”
  &&  “ (((@Zlength Z) (sorted_gains_2)) = (n - 1 )) ”
  &&  “ (PreparedGains f sorted_gains_2 ) ”
  &&  “ (FishingSearchResult k f sorted_gains_2 (i + 2 ) ) ”
  &&  “ (Spec k f (i + 2 ) ) ”
  &&  (CharArray.full s (n + 1 ) ((@app Z) (f) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.full gain ((@Zlength Z) (sorted_gains_2)) sorted_gains_2 )
) \/
(
forall (f: (@list Z)) (n: Z) (k: Z) (sorted_gains: (@list Z)) (i: Z) (ans: Z) (sum: Z) (cur: Z) (gain: Z)  (PreH1 : ((cur + (Znth i sorted_gains 0) ) >= k)) (PreH2 : (i < (n - 1 ))) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : (((@Zlength Z) (f)) = n)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j f 0) = 48) \/ ((Znth j f 0) = 49)))) (PreH9 : (0 <= i)) (PreH10 : (i <= (n - 1 ))) (PreH11 : (ans = (-1))) (PreH12 : ((-n) <= sum)) (PreH13 : (sum <= n)) (PreH14 : ((-40000000000) <= cur)) (PreH15 : (cur <= 40000000000)) (PreH16 : (((@Zlength Z) (sorted_gains)) = (n - 1 ))) (PreH17 : forall (j : Z), (((0 <= j) /\ (j < (n - 1 ))) -> (((-n) <= (Znth j sorted_gains 0)) /\ ((Znth j sorted_gains 0) <= n)))) (PreH18 : (PreparedGains f sorted_gains )) (PreH19 : (GainSearchState k sorted_gains i cur )),
  (IntArray.full gain (n - 1 ) sorted_gains )
|--
  EX (sorted_gains_2: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (((@Zlength Z) (f)) = n) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j f 0) = 48) \/ ((Znth j f 0) = 49))) ”
  &&  “ ((-1) <= (i + 2 )) ”
  &&  “ ((i + 2 ) <= n) ”
  &&  “ ((-n) <= sum) ”
  &&  “ (sum <= n) ”
  &&  “ ((-40000000000) <= (cur + (Znth i sorted_gains 0) )) ”
  &&  “ ((cur + (Znth i sorted_gains 0) ) <= 40000000000) ”
  &&  “ (((@Zlength Z) (sorted_gains_2)) = (n - 1 )) ”
  &&  “ (PreparedGains f sorted_gains_2 ) ”
  &&  “ (FishingSearchResult k f sorted_gains_2 (i + 2 ) ) ”
  &&  “ (Spec k f (i + 2 ) ) ”
  &&  (IntArray.full gain ((@Zlength Z) (sorted_gains_2)) sorted_gains_2 )
).

Definition solver_return_wit_1 :=
forall (f: (@list Z)) (s: Z) (n: Z) (k: Z) (sorted_gains: (@list Z)) (ans: Z) (sum: Z) (cur: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (1 <= k)) (PreH4 : (k <= 1000000000)) (PreH5 : (((@Zlength Z) (f)) = n)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j f 0) = 48) \/ ((Znth j f 0) = 49)))) (PreH7 : ((-1) <= ans)) (PreH8 : (ans <= n)) (PreH9 : ((-n) <= sum)) (PreH10 : (sum <= n)) (PreH11 : ((-40000000000) <= cur)) (PreH12 : (cur <= 40000000000)) (PreH13 : (((@Zlength Z) (sorted_gains)) = (n - 1 ))) (PreH14 : (PreparedGains f sorted_gains )) (PreH15 : (FishingSearchResult k f sorted_gains ans )) (PreH16 : (Spec k f ans )),
  (CharArray.full s (n + 1 ) ((@app Z) (f) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ (Spec k f ans ) ”
  &&  (CharArray.full s (n + 1 ) ((@app Z) (f) (((@cons Z) (0) ((@nil Z))))) )
.

Definition solver_partial_solve_wit_1 :=
forall (f: (@list Z)) (s: Z) (n: Z) (k: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (2 <= ((@Zlength Z) (f)))) (PreH3 : (((@Zlength Z) (f)) <= 200000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (f)))) -> (((Znth i f 0) = 48) \/ ((Znth i f 0) = 49)))) (PreH7 : (n = ((@Zlength Z) (f)))),
  (IntArray.undef_full retval (n - 1 ) )
  **  (CharArray.full s (n + 1 ) ((@app Z) (f) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ (retval <> 0) ”
  &&  “ (2 <= ((@Zlength Z) (f))) ”
  &&  “ (((@Zlength Z) (f)) <= 200000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (f)))) -> (((Znth i f 0) = 48) \/ ((Znth i f 0) = 49))) ”
  &&  “ (n = ((@Zlength Z) (f))) ”
  &&  (((s + ((n - 1 ) * sizeof(CHAR)))) # Char  |-> (Znth (n - 1 ) ((@app Z) (f) (((@cons Z) (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i s (n - 1 ) 0 (n + 1 ) ((@app Z) (f) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_full retval (n - 1 ) )
.

Definition solver_partial_solve_wit_2 :=
forall (f: (@list Z)) (s: Z) (n: Z) (k: Z)  (PreH1 : (2 <= ((@Zlength Z) (f)))) (PreH2 : (((@Zlength Z) (f)) <= 200000)) (PreH3 : (1 <= k)) (PreH4 : (k <= 1000000000)) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (f)))) -> (((Znth i f 0) = 48) \/ ((Znth i f 0) = 49)))) (PreH6 : (n = ((@Zlength Z) (f)))),
  (CharArray.full s (n + 1 ) ((@app Z) (f) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ (0 <= (n - 1 )) ”
  &&  “ (((n - 1 ) * sizeof(INT) ) = ((n - 1 ) * sizeof(INT) )) ”
  &&  “ (2 <= ((@Zlength Z) (f))) ”
  &&  “ (((@Zlength Z) (f)) <= 200000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (f)))) -> (((Znth i f 0) = 48) \/ ((Znth i f 0) = 49))) ”
  &&  “ (n = ((@Zlength Z) (f))) ”
  &&  (CharArray.full s (n + 1 ) ((@app Z) (f) (((@cons Z) (0) ((@nil Z))))) )
.

Definition solver_partial_solve_wit_3 :=
forall (f: (@list Z)) (s: Z) (n: Z) (k: Z) (built_gains: (@list Z)) (i: Z) (sum: Z) (gain: Z)  (PreH1 : (i >= 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (((@Zlength Z) (f)) = n)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j f 0) = 48) \/ ((Znth j f 0) = 49)))) (PreH8 : ((-1) <= i)) (PreH9 : (i <= (n - 2 ))) (PreH10 : ((-n) <= sum)) (PreH11 : (sum <= n)) (PreH12 : (((@Zlength Z) (built_gains)) = ((n - i ) - 2 ))) (PreH13 : (GainBuildState f (i + 1 ) built_gains sum )),
  (CharArray.full s (n + 1 ) ((@app Z) (f) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg gain 0 (i + 1 ) )
  **  (IntArray.seg gain (i + 1 ) (n - 1 ) built_gains )
|--
  “ (i >= 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (((@Zlength Z) (f)) = n) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j f 0) = 48) \/ ((Znth j f 0) = 49))) ”
  &&  “ ((-1) <= i) ”
  &&  “ (i <= (n - 2 )) ”
  &&  “ ((-n) <= sum) ”
  &&  “ (sum <= n) ”
  &&  “ (((@Zlength Z) (built_gains)) = ((n - i ) - 2 )) ”
  &&  “ (GainBuildState f (i + 1 ) built_gains sum ) ”
  &&  (((gain + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_missing_i gain i 0 (i + 1 ) )
  **  (CharArray.full s (n + 1 ) ((@app Z) (f) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.seg gain (i + 1 ) (n - 1 ) built_gains )
.

Definition solver_partial_solve_wit_4 :=
forall (f: (@list Z)) (s: Z) (n: Z) (k: Z) (built_gains: (@list Z)) (i: Z) (sum: Z) (gain: Z)  (PreH1 : (i >= 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (((@Zlength Z) (f)) = n)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j f 0) = 48) \/ ((Znth j f 0) = 49)))) (PreH8 : ((-1) <= i)) (PreH9 : (i <= (n - 2 ))) (PreH10 : ((-n) <= sum)) (PreH11 : (sum <= n)) (PreH12 : (((@Zlength Z) (built_gains)) = ((n - i ) - 2 ))) (PreH13 : (GainBuildState f (i + 1 ) built_gains sum )),
  (IntArray.undef_seg gain 0 i )
  **  (((gain + (i * sizeof(INT)))) # Int  |-> sum)
  **  (CharArray.full s (n + 1 ) ((@app Z) (f) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.seg gain (i + 1 ) (n - 1 ) built_gains )
|--
  “ (i >= 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (((@Zlength Z) (f)) = n) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j f 0) = 48) \/ ((Znth j f 0) = 49))) ”
  &&  “ ((-1) <= i) ”
  &&  “ (i <= (n - 2 )) ”
  &&  “ ((-n) <= sum) ”
  &&  “ (sum <= n) ”
  &&  “ (((@Zlength Z) (built_gains)) = ((n - i ) - 2 )) ”
  &&  “ (GainBuildState f (i + 1 ) built_gains sum ) ”
  &&  (((s + (i * sizeof(CHAR)))) # Char  |-> (Znth i ((@app Z) (f) (((@cons Z) (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i s i 0 (n + 1 ) ((@app Z) (f) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg gain 0 i )
  **  (((gain + (i * sizeof(INT)))) # Int  |-> sum)
  **  (IntArray.seg gain (i + 1 ) (n - 1 ) built_gains )
.

Definition solver_partial_solve_wit_5 :=
forall (f: (@list Z)) (s: Z) (n: Z) (k: Z) (canonical_gains: (@list Z)) (sum: Z) (gain: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (1 <= k)) (PreH4 : (k <= 1000000000)) (PreH5 : (((@Zlength Z) (f)) = n)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j f 0) = 48) \/ ((Znth j f 0) = 49)))) (PreH7 : (((@Zlength Z) (canonical_gains)) = (n - 1 ))) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < (n - 1 ))) -> (((-n) <= (Znth j canonical_gains 0)) /\ ((Znth j canonical_gains 0) <= n)))) (PreH9 : ((-n) <= sum)) (PreH10 : (sum <= n)) (PreH11 : (GainBuildState f 0 canonical_gains sum )),
(  (CharArray.full s (n + 1 ) ((@app Z) (f) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.full gain (n - 1 ) canonical_gains )
&&
(FnPtrSpec.cmp_desc.default))
|--
(  “ ((n - 1 ) = ((@Zlength Z) (canonical_gains))) ”
  &&  “ (sizeof(INT) = sizeof(INT)) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (((@Zlength Z) (f)) = n) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j f 0) = 48) \/ ((Znth j f 0) = 49))) ”
  &&  “ (((@Zlength Z) (canonical_gains)) = (n - 1 )) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < (n - 1 ))) -> (((-n) <= (Znth j canonical_gains 0)) /\ ((Znth j canonical_gains 0) <= n))) ”
  &&  “ ((-n) <= sum) ”
  &&  “ (sum <= n) ”
  &&  “ (GainBuildState f 0 canonical_gains sum ) ”
  &&  (IntArray.full gain (n - 1 ) canonical_gains )
  **  (CharArray.full s (n + 1 ) ((@app Z) (f) (((@cons Z) (0) ((@nil Z))))) )
&&
(FnPtrSpec.cmp_desc.default))
.

Definition solver_partial_solve_wit_6 :=
forall (f: (@list Z)) (s: Z) (n: Z) (k: Z) (sorted_gains: (@list Z)) (i: Z) (ans: Z) (sum: Z) (cur: Z) (gain: Z)  (PreH1 : (i < (n - 1 ))) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (((@Zlength Z) (f)) = n)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j f 0) = 48) \/ ((Znth j f 0) = 49)))) (PreH8 : (0 <= i)) (PreH9 : (i <= (n - 1 ))) (PreH10 : (ans = (-1))) (PreH11 : ((-n) <= sum)) (PreH12 : (sum <= n)) (PreH13 : ((-40000000000) <= cur)) (PreH14 : (cur <= 40000000000)) (PreH15 : (((@Zlength Z) (sorted_gains)) = (n - 1 ))) (PreH16 : forall (j : Z), (((0 <= j) /\ (j < (n - 1 ))) -> (((-n) <= (Znth j sorted_gains 0)) /\ ((Znth j sorted_gains 0) <= n)))) (PreH17 : (PreparedGains f sorted_gains )) (PreH18 : (GainSearchState k sorted_gains i cur )),
  (CharArray.full s (n + 1 ) ((@app Z) (f) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.full gain (n - 1 ) sorted_gains )
|--
  “ (i < (n - 1 )) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (((@Zlength Z) (f)) = n) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j f 0) = 48) \/ ((Znth j f 0) = 49))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= (n - 1 )) ”
  &&  “ (ans = (-1)) ”
  &&  “ ((-n) <= sum) ”
  &&  “ (sum <= n) ”
  &&  “ ((-40000000000) <= cur) ”
  &&  “ (cur <= 40000000000) ”
  &&  “ (((@Zlength Z) (sorted_gains)) = (n - 1 )) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < (n - 1 ))) -> (((-n) <= (Znth j sorted_gains 0)) /\ ((Znth j sorted_gains 0) <= n))) ”
  &&  “ (PreparedGains f sorted_gains ) ”
  &&  “ (GainSearchState k sorted_gains i cur ) ”
  &&  (((gain + (i * sizeof(INT)))) # Int  |-> (Znth i sorted_gains 0))
  **  (IntArray.missing_i gain i 0 (n - 1 ) sorted_gains )
  **  (CharArray.full s (n + 1 ) ((@app Z) (f) (((@cons Z) (0) ((@nil Z))))) )
.

Definition solver_partial_solve_wit_7 :=
forall (f: (@list Z)) (s: Z) (n: Z) (k: Z) (sorted_gains: (@list Z)) (ans: Z) (sum: Z) (cur: Z) (gain: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (1 <= k)) (PreH4 : (k <= 1000000000)) (PreH5 : (((@Zlength Z) (f)) = n)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j f 0) = 48) \/ ((Znth j f 0) = 49)))) (PreH7 : ((-1) <= ans)) (PreH8 : (ans <= n)) (PreH9 : ((-n) <= sum)) (PreH10 : (sum <= n)) (PreH11 : ((-40000000000) <= cur)) (PreH12 : (cur <= 40000000000)) (PreH13 : (((@Zlength Z) (sorted_gains)) = (n - 1 ))) (PreH14 : (PreparedGains f sorted_gains )) (PreH15 : (FishingSearchResult k f sorted_gains ans )) (PreH16 : (Spec k f ans )),
  (CharArray.full s (n + 1 ) ((@app Z) (f) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.full gain ((@Zlength Z) (sorted_gains)) sorted_gains )
|--
  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (((@Zlength Z) (f)) = n) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j f 0) = 48) \/ ((Znth j f 0) = 49))) ”
  &&  “ ((-1) <= ans) ”
  &&  “ (ans <= n) ”
  &&  “ ((-n) <= sum) ”
  &&  “ (sum <= n) ”
  &&  “ ((-40000000000) <= cur) ”
  &&  “ (cur <= 40000000000) ”
  &&  “ (((@Zlength Z) (sorted_gains)) = (n - 1 )) ”
  &&  “ (PreparedGains f sorted_gains ) ”
  &&  “ (FishingSearchResult k f sorted_gains ans ) ”
  &&  “ (Spec k f ans ) ”
  &&  (IntArray.full gain ((@Zlength Z) (sorted_gains)) sorted_gains )
  **  (CharArray.full s (n + 1 ) ((@app Z) (f) (((@cons Z) (0) ((@nil Z))))) )
.

Module Type VC_Correct.


Axiom proof_of_cmp_desc_safety_wit_1 : cmp_desc_safety_wit_1.
Axiom proof_of_cmp_desc_safety_wit_2 : cmp_desc_safety_wit_2.
Axiom proof_of_cmp_desc_safety_wit_3 : cmp_desc_safety_wit_3.
Axiom proof_of_cmp_desc_safety_wit_4 : cmp_desc_safety_wit_4.
Axiom proof_of_cmp_desc_return_wit_1 : cmp_desc_return_wit_1.
Axiom proof_of_cmp_desc_return_wit_2 : cmp_desc_return_wit_2.
Axiom proof_of_cmp_desc_return_wit_3 : cmp_desc_return_wit_3.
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
Axiom proof_of_solver_entail_wit_1_1 : solver_entail_wit_1_1.
Axiom proof_of_solver_entail_wit_1_2 : solver_entail_wit_1_2.
Axiom proof_of_solver_entail_wit_2_1 : solver_entail_wit_2_1.
Axiom proof_of_solver_entail_wit_2_2 : solver_entail_wit_2_2.
Axiom proof_of_solver_entail_wit_3 : solver_entail_wit_3.
Axiom proof_of_solver_entail_wit_4 : solver_entail_wit_4.
Axiom proof_of_solver_entail_wit_5 : solver_entail_wit_5.
Axiom proof_of_solver_entail_wit_6 : solver_entail_wit_6.
Axiom proof_of_solver_entail_wit_7_1 : solver_entail_wit_7_1.
Axiom proof_of_solver_entail_wit_7_2 : solver_entail_wit_7_2.
Axiom proof_of_solver_return_wit_1 : solver_return_wit_1.
Axiom proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1.
Axiom proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2.
Axiom proof_of_solver_partial_solve_wit_3 : solver_partial_solve_wit_3.
Axiom proof_of_solver_partial_solve_wit_4 : solver_partial_solve_wit_4.
Axiom proof_of_solver_partial_solve_wit_5 : solver_partial_solve_wit_5.
Axiom proof_of_solver_partial_solve_wit_6 : solver_partial_solve_wit_6.
Axiom proof_of_solver_partial_solve_wit_7 : solver_partial_solve_wit_7.

End VC_Correct.
