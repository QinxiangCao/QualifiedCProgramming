From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P004_1890A_doremys_paint_3_lib.
Local Open Scope sac.

Module Specs.
Module solver.
Definition default : naive_C_Rules.Spec ([ * i32; i32], i32)%ctype :=
  fun F =>
ALL (input: (@list Z)),
HoareFun ([ * i32; i32], i32)%ctype
  (fun '((_ as a), (_ as n)) =>
  (“ (n = ((@Zlength Z) (input))) ”
  &&  “ (2 <= ((@Zlength Z) (input))) ”
  &&  “ (((@Zlength Z) (input)) <= 100) ”
  &&  “ forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (input)))) -> ((1 <= (Znth idx input 0)) /\ ((Znth idx input 0) <= 100000))) ”
  &&  (IntArray.full a n input )
  **  (IntArray.undef_seg a n 100 )))
  (fun '((_ as a), (_ as n)) retval =>
  (“ (Spec input retval ) ”
  &&  (IntArray.full a n input )
  **  (IntArray.undef_seg a n 100 )))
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
forall (input: (@list Z)) (a: Z) (n: Z)  (PreH1 : (n = ((@Zlength Z) (input)))) (PreH2 : (2 <= ((@Zlength Z) (input)))) (PreH3 : (((@Zlength Z) (input)) <= 100)) (PreH4 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (input)))) -> ((1 <= (Znth idx input 0)) /\ ((Znth idx input 0) <= 100000)))),
  ((( &( "cy" ) )) # Int  |->_)
  **  ((( &( "cx" ) )) # Int  |-> 0)
  **  ((( &( "y" ) )) # Int  |-> (-1))
  **  (IntArray.full a n input )
  **  ((( &( "x" ) )) # Int  |-> (Znth 0 input 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.undef_seg a n 100 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_2 :=
forall (input: (@list Z)) (a: Z) (n: Z)  (PreH1 : (n = ((@Zlength Z) (input)))) (PreH2 : (2 <= ((@Zlength Z) (input)))) (PreH3 : (((@Zlength Z) (input)) <= 100)) (PreH4 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (input)))) -> ((1 <= (Znth idx input 0)) /\ ((Znth idx input 0) <= 100000)))),
  ((( &( "cx" ) )) # Int  |->_)
  **  ((( &( "y" ) )) # Int  |-> (-1))
  **  (IntArray.full a n input )
  **  ((( &( "x" ) )) # Int  |-> (Znth 0 input 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.undef_seg a n 100 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_3 :=
forall (input: (@list Z)) (a: Z) (n: Z)  (PreH1 : (n = ((@Zlength Z) (input)))) (PreH2 : (2 <= ((@Zlength Z) (input)))) (PreH3 : (((@Zlength Z) (input)) <= 100)) (PreH4 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (input)))) -> ((1 <= (Znth idx input 0)) /\ ((Znth idx input 0) <= 100000)))),
  ((( &( "y" ) )) # Int  |->_)
  **  (IntArray.full a n input )
  **  ((( &( "x" ) )) # Int  |-> (Znth 0 input 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.undef_seg a n 100 )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition solver_safety_wit_4 :=
forall (input: (@list Z)) (a: Z) (n: Z)  (PreH1 : (n = ((@Zlength Z) (input)))) (PreH2 : (2 <= ((@Zlength Z) (input)))) (PreH3 : (((@Zlength Z) (input)) <= 100)) (PreH4 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (input)))) -> ((1 <= (Znth idx input 0)) /\ ((Znth idx input 0) <= 100000)))),
  ((( &( "y" ) )) # Int  |->_)
  **  (IntArray.full a n input )
  **  ((( &( "x" ) )) # Int  |-> (Znth 0 input 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.undef_seg a n 100 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_5 :=
forall (input: (@list Z)) (a: Z) (n: Z)  (PreH1 : (n = ((@Zlength Z) (input)))) (PreH2 : (2 <= ((@Zlength Z) (input)))) (PreH3 : (((@Zlength Z) (input)) <= 100)) (PreH4 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (input)))) -> ((1 <= (Znth idx input 0)) /\ ((Znth idx input 0) <= 100000)))),
  ((( &( "x" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.full a n input )
  **  (IntArray.undef_seg a n 100 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_6 :=
forall (input: (@list Z)) (a: Z) (n: Z)  (PreH1 : (n = ((@Zlength Z) (input)))) (PreH2 : (2 <= ((@Zlength Z) (input)))) (PreH3 : (((@Zlength Z) (input)) <= 100)) (PreH4 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (input)))) -> ((1 <= (Znth idx input 0)) /\ ((Znth idx input 0) <= 100000)))),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "cy" ) )) # Int  |-> 0)
  **  ((( &( "cx" ) )) # Int  |-> 0)
  **  ((( &( "y" ) )) # Int  |-> (-1))
  **  (IntArray.full a n input )
  **  ((( &( "x" ) )) # Int  |-> (Znth 0 input 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.undef_seg a n 100 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_7 :=
(
forall (input: (@list Z)) (a: Z) (n: Z) (i: Z) (cy: Z) (cx: Z) (y: Z) (x: Z)  (PreH1 : ((Znth i input 0) = x)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (input)))) (PreH4 : (2 <= n)) (PreH5 : (n <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : forall (idx : Z), (((0 <= idx) /\ (idx < n)) -> ((1 <= (Znth idx input 0)) /\ ((Znth idx input 0) <= 100000)))) (PreH9 : (PaintScanState input i x y cx cy )),
  (IntArray.full a n input )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cy" ) )) # Int  |-> cy)
  **  ((( &( "cx" ) )) # Int  |-> cx)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  (IntArray.undef_seg a n 100 )
|--
  “ ((cx + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (cx + 1 )) ”
) \/
(
forall (input: (@list Z)) (a: Z) (n: Z) (i: Z) (cy: Z) (cx: Z) (y: Z) (x: Z)  (PreH1 : ((Znth i input 0) = x)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (input)))) (PreH4 : (2 <= n)) (PreH5 : (n <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : forall (idx : Z), (((0 <= idx) /\ (idx < n)) -> ((1 <= (Znth idx input 0)) /\ ((Znth idx input 0) <= 100000)))) (PreH9 : (PaintScanState input i x y cx cy )),
  (IntArray.full a n input )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cy" ) )) # Int  |-> cy)
  **  ((( &( "cx" ) )) # Int  |-> cx)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  (IntArray.undef_seg a n 100 )
|--
  “ ((cx + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (cx + 1 )) ”
).

Definition solver_safety_wit_7_split_goal_1 :=
forall (input: (@list Z)) (a: Z) (n: Z) (i: Z) (cy: Z) (cx: Z) (y: Z) (x: Z)  (PreH1 : ((Znth i input 0) = x)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (input)))) (PreH4 : (2 <= n)) (PreH5 : (n <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : forall (idx : Z), (((0 <= idx) /\ (idx < n)) -> ((1 <= (Znth idx input 0)) /\ ((Znth idx input 0) <= 100000)))) (PreH9 : (PaintScanState input i x y cx cy )),
  (IntArray.full a n input )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cy" ) )) # Int  |-> cy)
  **  ((( &( "cx" ) )) # Int  |-> cx)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  (IntArray.undef_seg a n 100 )
|--
  “ ((cx + 1 ) <= INT_MAX) ”
.

Definition solver_safety_wit_7_split_goal_2 :=
forall (input: (@list Z)) (a: Z) (n: Z) (i: Z) (cy: Z) (cx: Z) (y: Z) (x: Z)  (PreH1 : ((Znth i input 0) = x)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (input)))) (PreH4 : (2 <= n)) (PreH5 : (n <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : forall (idx : Z), (((0 <= idx) /\ (idx < n)) -> ((1 <= (Znth idx input 0)) /\ ((Znth idx input 0) <= 100000)))) (PreH9 : (PaintScanState input i x y cx cy )),
  (IntArray.full a n input )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cy" ) )) # Int  |-> cy)
  **  ((( &( "cx" ) )) # Int  |-> cx)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  (IntArray.undef_seg a n 100 )
|--
  “ ((INT_MIN) <= (cx + 1 )) ”
.

Definition solver_safety_wit_8 :=
forall (input: (@list Z)) (a: Z) (n: Z) (i: Z) (cy: Z) (cx: Z) (y: Z) (x: Z)  (PreH1 : ((Znth i input 0) = x)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (input)))) (PreH4 : (2 <= n)) (PreH5 : (n <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : forall (idx : Z), (((0 <= idx) /\ (idx < n)) -> ((1 <= (Znth idx input 0)) /\ ((Znth idx input 0) <= 100000)))) (PreH9 : (PaintScanState input i x y cx cy )),
  (IntArray.full a n input )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cy" ) )) # Int  |-> cy)
  **  ((( &( "cx" ) )) # Int  |-> cx)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  (IntArray.undef_seg a n 100 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_9 :=
forall (input: (@list Z)) (a: Z) (n: Z) (i: Z) (cy: Z) (cx: Z) (y: Z) (x: Z)  (PreH1 : ((Znth i input 0) <> x)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (input)))) (PreH4 : (2 <= n)) (PreH5 : (n <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : forall (idx : Z), (((0 <= idx) /\ (idx < n)) -> ((1 <= (Znth idx input 0)) /\ ((Znth idx input 0) <= 100000)))) (PreH9 : (PaintScanState input i x y cx cy )),
  (IntArray.full a n input )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cy" ) )) # Int  |-> cy)
  **  ((( &( "cx" ) )) # Int  |-> cx)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  (IntArray.undef_seg a n 100 )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition solver_safety_wit_10 :=
forall (input: (@list Z)) (a: Z) (n: Z) (i: Z) (cy: Z) (cx: Z) (y: Z) (x: Z)  (PreH1 : ((Znth i input 0) <> x)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (input)))) (PreH4 : (2 <= n)) (PreH5 : (n <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : forall (idx : Z), (((0 <= idx) /\ (idx < n)) -> ((1 <= (Znth idx input 0)) /\ ((Znth idx input 0) <= 100000)))) (PreH9 : (PaintScanState input i x y cx cy )),
  (IntArray.full a n input )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cy" ) )) # Int  |-> cy)
  **  ((( &( "cx" ) )) # Int  |-> cx)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  (IntArray.undef_seg a n 100 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_11 :=
(
forall (input: (@list Z)) (a: Z) (n: Z) (i: Z) (cy: Z) (cx: Z) (y: Z) (x: Z)  (PreH1 : (y = (-1))) (PreH2 : ((Znth i input 0) <> x)) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Z) (input)))) (PreH5 : (2 <= n)) (PreH6 : (n <= 100)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : forall (idx : Z), (((0 <= idx) /\ (idx < n)) -> ((1 <= (Znth idx input 0)) /\ ((Znth idx input 0) <= 100000)))) (PreH10 : (PaintScanState input i x y cx cy )),
  (IntArray.full a n input )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cy" ) )) # Int  |-> cy)
  **  ((( &( "cx" ) )) # Int  |-> cx)
  **  ((( &( "y" ) )) # Int  |-> (Znth i input 0))
  **  ((( &( "x" ) )) # Int  |-> x)
  **  (IntArray.undef_seg a n 100 )
|--
  “ ((cy + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (cy + 1 )) ”
) \/
(
forall (input: (@list Z)) (a: Z) (n: Z) (i: Z) (cy: Z) (cx: Z) (y: Z) (x: Z)  (PreH1 : (y = (-1))) (PreH2 : ((Znth i input 0) <> x)) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Z) (input)))) (PreH5 : (2 <= n)) (PreH6 : (n <= 100)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : forall (idx : Z), (((0 <= idx) /\ (idx < n)) -> ((1 <= (Znth idx input 0)) /\ ((Znth idx input 0) <= 100000)))) (PreH10 : (PaintScanState input i x y cx cy )),
  (IntArray.full a n input )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cy" ) )) # Int  |-> cy)
  **  ((( &( "cx" ) )) # Int  |-> cx)
  **  ((( &( "y" ) )) # Int  |-> (Znth i input 0))
  **  ((( &( "x" ) )) # Int  |-> x)
  **  (IntArray.undef_seg a n 100 )
|--
  “ ((cy + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (cy + 1 )) ”
).

Definition solver_safety_wit_11_split_goal_1 :=
forall (input: (@list Z)) (a: Z) (n: Z) (i: Z) (cy: Z) (cx: Z) (y: Z) (x: Z)  (PreH1 : (y = (-1))) (PreH2 : ((Znth i input 0) <> x)) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Z) (input)))) (PreH5 : (2 <= n)) (PreH6 : (n <= 100)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : forall (idx : Z), (((0 <= idx) /\ (idx < n)) -> ((1 <= (Znth idx input 0)) /\ ((Znth idx input 0) <= 100000)))) (PreH10 : (PaintScanState input i x y cx cy )),
  (IntArray.full a n input )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cy" ) )) # Int  |-> cy)
  **  ((( &( "cx" ) )) # Int  |-> cx)
  **  ((( &( "y" ) )) # Int  |-> (Znth i input 0))
  **  ((( &( "x" ) )) # Int  |-> x)
  **  (IntArray.undef_seg a n 100 )
|--
  “ ((cy + 1 ) <= INT_MAX) ”
.

Definition solver_safety_wit_11_split_goal_2 :=
forall (input: (@list Z)) (a: Z) (n: Z) (i: Z) (cy: Z) (cx: Z) (y: Z) (x: Z)  (PreH1 : (y = (-1))) (PreH2 : ((Znth i input 0) <> x)) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Z) (input)))) (PreH5 : (2 <= n)) (PreH6 : (n <= 100)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : forall (idx : Z), (((0 <= idx) /\ (idx < n)) -> ((1 <= (Znth idx input 0)) /\ ((Znth idx input 0) <= 100000)))) (PreH10 : (PaintScanState input i x y cx cy )),
  (IntArray.full a n input )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cy" ) )) # Int  |-> cy)
  **  ((( &( "cx" ) )) # Int  |-> cx)
  **  ((( &( "y" ) )) # Int  |-> (Znth i input 0))
  **  ((( &( "x" ) )) # Int  |-> x)
  **  (IntArray.undef_seg a n 100 )
|--
  “ ((INT_MIN) <= (cy + 1 )) ”
.

Definition solver_safety_wit_12 :=
forall (input: (@list Z)) (a: Z) (n: Z) (i: Z) (cy: Z) (cx: Z) (y: Z) (x: Z)  (PreH1 : (y = (-1))) (PreH2 : ((Znth i input 0) <> x)) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Z) (input)))) (PreH5 : (2 <= n)) (PreH6 : (n <= 100)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : forall (idx : Z), (((0 <= idx) /\ (idx < n)) -> ((1 <= (Znth idx input 0)) /\ ((Znth idx input 0) <= 100000)))) (PreH10 : (PaintScanState input i x y cx cy )),
  (IntArray.full a n input )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cy" ) )) # Int  |-> cy)
  **  ((( &( "cx" ) )) # Int  |-> cx)
  **  ((( &( "y" ) )) # Int  |-> (Znth i input 0))
  **  ((( &( "x" ) )) # Int  |-> x)
  **  (IntArray.undef_seg a n 100 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_13 :=
(
forall (input: (@list Z)) (a: Z) (n: Z) (i: Z) (cy: Z) (cx: Z) (y: Z) (x: Z)  (PreH1 : ((Znth i input 0) = y)) (PreH2 : (y <> (-1))) (PreH3 : ((Znth i input 0) <> x)) (PreH4 : (i < n)) (PreH5 : (n = ((@Zlength Z) (input)))) (PreH6 : (2 <= n)) (PreH7 : (n <= 100)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : forall (idx : Z), (((0 <= idx) /\ (idx < n)) -> ((1 <= (Znth idx input 0)) /\ ((Znth idx input 0) <= 100000)))) (PreH11 : (PaintScanState input i x y cx cy )),
  (IntArray.full a n input )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cy" ) )) # Int  |-> cy)
  **  ((( &( "cx" ) )) # Int  |-> cx)
  **  ((( &( "y" ) )) # Int  |-> (Znth i input 0))
  **  ((( &( "x" ) )) # Int  |-> x)
  **  (IntArray.undef_seg a n 100 )
|--
  “ ((cy + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (cy + 1 )) ”
) \/
(
forall (input: (@list Z)) (a: Z) (n: Z) (i: Z) (cy: Z) (cx: Z) (y: Z) (x: Z)  (PreH1 : ((Znth i input 0) = y)) (PreH2 : (y <> (-1))) (PreH3 : ((Znth i input 0) <> x)) (PreH4 : (i < n)) (PreH5 : (n = ((@Zlength Z) (input)))) (PreH6 : (2 <= n)) (PreH7 : (n <= 100)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : forall (idx : Z), (((0 <= idx) /\ (idx < n)) -> ((1 <= (Znth idx input 0)) /\ ((Znth idx input 0) <= 100000)))) (PreH11 : (PaintScanState input i x y cx cy )),
  (IntArray.full a n input )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cy" ) )) # Int  |-> cy)
  **  ((( &( "cx" ) )) # Int  |-> cx)
  **  ((( &( "y" ) )) # Int  |-> (Znth i input 0))
  **  ((( &( "x" ) )) # Int  |-> x)
  **  (IntArray.undef_seg a n 100 )
|--
  “ ((cy + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (cy + 1 )) ”
).

Definition solver_safety_wit_13_split_goal_1 :=
forall (input: (@list Z)) (a: Z) (n: Z) (i: Z) (cy: Z) (cx: Z) (y: Z) (x: Z)  (PreH1 : ((Znth i input 0) = y)) (PreH2 : (y <> (-1))) (PreH3 : ((Znth i input 0) <> x)) (PreH4 : (i < n)) (PreH5 : (n = ((@Zlength Z) (input)))) (PreH6 : (2 <= n)) (PreH7 : (n <= 100)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : forall (idx : Z), (((0 <= idx) /\ (idx < n)) -> ((1 <= (Znth idx input 0)) /\ ((Znth idx input 0) <= 100000)))) (PreH11 : (PaintScanState input i x y cx cy )),
  (IntArray.full a n input )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cy" ) )) # Int  |-> cy)
  **  ((( &( "cx" ) )) # Int  |-> cx)
  **  ((( &( "y" ) )) # Int  |-> (Znth i input 0))
  **  ((( &( "x" ) )) # Int  |-> x)
  **  (IntArray.undef_seg a n 100 )
|--
  “ ((cy + 1 ) <= INT_MAX) ”
.

Definition solver_safety_wit_13_split_goal_2 :=
forall (input: (@list Z)) (a: Z) (n: Z) (i: Z) (cy: Z) (cx: Z) (y: Z) (x: Z)  (PreH1 : ((Znth i input 0) = y)) (PreH2 : (y <> (-1))) (PreH3 : ((Znth i input 0) <> x)) (PreH4 : (i < n)) (PreH5 : (n = ((@Zlength Z) (input)))) (PreH6 : (2 <= n)) (PreH7 : (n <= 100)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : forall (idx : Z), (((0 <= idx) /\ (idx < n)) -> ((1 <= (Znth idx input 0)) /\ ((Znth idx input 0) <= 100000)))) (PreH11 : (PaintScanState input i x y cx cy )),
  (IntArray.full a n input )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cy" ) )) # Int  |-> cy)
  **  ((( &( "cx" ) )) # Int  |-> cx)
  **  ((( &( "y" ) )) # Int  |-> (Znth i input 0))
  **  ((( &( "x" ) )) # Int  |-> x)
  **  (IntArray.undef_seg a n 100 )
|--
  “ ((INT_MIN) <= (cy + 1 )) ”
.

Definition solver_safety_wit_14 :=
forall (input: (@list Z)) (a: Z) (n: Z) (i: Z) (cy: Z) (cx: Z) (y: Z) (x: Z)  (PreH1 : ((Znth i input 0) = y)) (PreH2 : (y <> (-1))) (PreH3 : ((Znth i input 0) <> x)) (PreH4 : (i < n)) (PreH5 : (n = ((@Zlength Z) (input)))) (PreH6 : (2 <= n)) (PreH7 : (n <= 100)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : forall (idx : Z), (((0 <= idx) /\ (idx < n)) -> ((1 <= (Znth idx input 0)) /\ ((Znth idx input 0) <= 100000)))) (PreH11 : (PaintScanState input i x y cx cy )),
  (IntArray.full a n input )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cy" ) )) # Int  |-> cy)
  **  ((( &( "cx" ) )) # Int  |-> cx)
  **  ((( &( "y" ) )) # Int  |-> (Znth i input 0))
  **  ((( &( "x" ) )) # Int  |-> x)
  **  (IntArray.undef_seg a n 100 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_15 :=
forall (input: (@list Z)) (a: Z) (n: Z) (i: Z) (cy: Z) (cx: Z) (y: Z) (x: Z)  (PreH1 : ((Znth i input 0) <> y)) (PreH2 : (y <> (-1))) (PreH3 : ((Znth i input 0) <> x)) (PreH4 : (i < n)) (PreH5 : (n = ((@Zlength Z) (input)))) (PreH6 : (2 <= n)) (PreH7 : (n <= 100)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : forall (idx : Z), (((0 <= idx) /\ (idx < n)) -> ((1 <= (Znth idx input 0)) /\ ((Znth idx input 0) <= 100000)))) (PreH11 : (PaintScanState input i x y cx cy )),
  (IntArray.full a n input )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cy" ) )) # Int  |-> cy)
  **  ((( &( "cx" ) )) # Int  |-> cx)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  (IntArray.undef_seg a n 100 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_16 :=
forall (input: (@list Z)) (a: Z) (n: Z) (i: Z) (cy: Z) (cx: Z) (y: Z) (x: Z)  (PreH1 : ((Znth i input 0) = x)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (input)))) (PreH4 : (2 <= n)) (PreH5 : (n <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : forall (idx : Z), (((0 <= idx) /\ (idx < n)) -> ((1 <= (Znth idx input 0)) /\ ((Znth idx input 0) <= 100000)))) (PreH9 : (PaintScanState input i x y cx cy )),
  (IntArray.full a n input )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cy" ) )) # Int  |-> cy)
  **  ((( &( "cx" ) )) # Int  |-> (cx + 1 ))
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  (IntArray.undef_seg a n 100 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_17 :=
forall (input: (@list Z)) (a: Z) (n: Z) (i: Z) (cy: Z) (cx: Z) (y: Z) (x: Z)  (PreH1 : ((Znth i input 0) = x)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (input)))) (PreH4 : (2 <= n)) (PreH5 : (n <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : forall (idx : Z), (((0 <= idx) /\ (idx < n)) -> ((1 <= (Znth idx input 0)) /\ ((Znth idx input 0) <= 100000)))) (PreH9 : (PaintScanState input i x y cx cy )),
  (IntArray.full a n input )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cy" ) )) # Int  |-> cy)
  **  ((( &( "cx" ) )) # Int  |-> (cx + 1 ))
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  (IntArray.undef_seg a n 100 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_18 :=
forall (input: (@list Z)) (a: Z) (n: Z) (i: Z) (cy: Z) (cx: Z) (y: Z) (x: Z)  (PreH1 : (y = (-1))) (PreH2 : ((Znth i input 0) <> x)) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Z) (input)))) (PreH5 : (2 <= n)) (PreH6 : (n <= 100)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : forall (idx : Z), (((0 <= idx) /\ (idx < n)) -> ((1 <= (Znth idx input 0)) /\ ((Znth idx input 0) <= 100000)))) (PreH10 : (PaintScanState input i x y cx cy )),
  (IntArray.full a n input )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cy" ) )) # Int  |-> (cy + 1 ))
  **  ((( &( "cx" ) )) # Int  |-> cx)
  **  ((( &( "y" ) )) # Int  |-> (Znth i input 0))
  **  ((( &( "x" ) )) # Int  |-> x)
  **  (IntArray.undef_seg a n 100 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_19 :=
forall (input: (@list Z)) (a: Z) (n: Z) (i: Z) (cy: Z) (cx: Z) (y: Z) (x: Z)  (PreH1 : (y = (-1))) (PreH2 : ((Znth i input 0) <> x)) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Z) (input)))) (PreH5 : (2 <= n)) (PreH6 : (n <= 100)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : forall (idx : Z), (((0 <= idx) /\ (idx < n)) -> ((1 <= (Znth idx input 0)) /\ ((Znth idx input 0) <= 100000)))) (PreH10 : (PaintScanState input i x y cx cy )),
  (IntArray.full a n input )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cy" ) )) # Int  |-> (cy + 1 ))
  **  ((( &( "cx" ) )) # Int  |-> cx)
  **  ((( &( "y" ) )) # Int  |-> (Znth i input 0))
  **  ((( &( "x" ) )) # Int  |-> x)
  **  (IntArray.undef_seg a n 100 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_20 :=
forall (input: (@list Z)) (a: Z) (n: Z) (i: Z) (cy: Z) (cx: Z) (y: Z) (x: Z)  (PreH1 : ((Znth i input 0) = y)) (PreH2 : (y <> (-1))) (PreH3 : ((Znth i input 0) <> x)) (PreH4 : (i < n)) (PreH5 : (n = ((@Zlength Z) (input)))) (PreH6 : (2 <= n)) (PreH7 : (n <= 100)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : forall (idx : Z), (((0 <= idx) /\ (idx < n)) -> ((1 <= (Znth idx input 0)) /\ ((Znth idx input 0) <= 100000)))) (PreH11 : (PaintScanState input i x y cx cy )),
  (IntArray.full a n input )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cy" ) )) # Int  |-> (cy + 1 ))
  **  ((( &( "cx" ) )) # Int  |-> cx)
  **  ((( &( "y" ) )) # Int  |-> (Znth i input 0))
  **  ((( &( "x" ) )) # Int  |-> x)
  **  (IntArray.undef_seg a n 100 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_21 :=
forall (input: (@list Z)) (a: Z) (n: Z) (i: Z) (cy: Z) (cx: Z) (y: Z) (x: Z)  (PreH1 : ((Znth i input 0) = y)) (PreH2 : (y <> (-1))) (PreH3 : ((Znth i input 0) <> x)) (PreH4 : (i < n)) (PreH5 : (n = ((@Zlength Z) (input)))) (PreH6 : (2 <= n)) (PreH7 : (n <= 100)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : forall (idx : Z), (((0 <= idx) /\ (idx < n)) -> ((1 <= (Znth idx input 0)) /\ ((Znth idx input 0) <= 100000)))) (PreH11 : (PaintScanState input i x y cx cy )),
  (IntArray.full a n input )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cy" ) )) # Int  |-> (cy + 1 ))
  **  ((( &( "cx" ) )) # Int  |-> cx)
  **  ((( &( "y" ) )) # Int  |-> (Znth i input 0))
  **  ((( &( "x" ) )) # Int  |-> x)
  **  (IntArray.undef_seg a n 100 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_22 :=
forall (input: (@list Z)) (a: Z) (n: Z) (i: Z) (cy: Z) (cx: Z) (y: Z) (x: Z)  (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Z) (input)))) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : forall (idx : Z), (((0 <= idx) /\ (idx < n)) -> ((1 <= (Znth idx input 0)) /\ ((Znth idx input 0) <= 100000)))) (PreH8 : (PaintScanState input i x y cx cy )),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cy" ) )) # Int  |-> cy)
  **  ((( &( "cx" ) )) # Int  |-> cx)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  (IntArray.full a n input )
  **  (IntArray.undef_seg a n 100 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_23 :=
(
forall (input: (@list Z)) (a: Z) (n: Z) (i: Z) (cy: Z) (cx: Z) (y: Z) (x: Z)  (PreH1 : (cy <> 0)) (PreH2 : (i >= n)) (PreH3 : (n = ((@Zlength Z) (input)))) (PreH4 : (2 <= n)) (PreH5 : (n <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : forall (idx : Z), (((0 <= idx) /\ (idx < n)) -> ((1 <= (Znth idx input 0)) /\ ((Znth idx input 0) <= 100000)))) (PreH9 : (PaintScanState input i x y cx cy )),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cy" ) )) # Int  |-> cy)
  **  ((( &( "cx" ) )) # Int  |-> cx)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  (IntArray.full a n input )
  **  (IntArray.undef_seg a n 100 )
|--
  “ ((cx - cy ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (cx - cy )) ”
) \/
(
forall (input: (@list Z)) (a: Z) (n: Z) (i: Z) (cy: Z) (cx: Z) (y: Z) (x: Z)  (PreH1 : (cy <> 0)) (PreH2 : (i >= n)) (PreH3 : (n = ((@Zlength Z) (input)))) (PreH4 : (2 <= n)) (PreH5 : (n <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : forall (idx : Z), (((0 <= idx) /\ (idx < n)) -> ((1 <= (Znth idx input 0)) /\ ((Znth idx input 0) <= 100000)))) (PreH9 : (PaintScanState input i x y cx cy )),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cy" ) )) # Int  |-> cy)
  **  ((( &( "cx" ) )) # Int  |-> cx)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  (IntArray.full a n input )
  **  (IntArray.undef_seg a n 100 )
|--
  “ ((cx - cy ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (cx - cy )) ”
).

Definition solver_safety_wit_23_split_goal_1 :=
forall (input: (@list Z)) (a: Z) (n: Z) (i: Z) (cy: Z) (cx: Z) (y: Z) (x: Z)  (PreH1 : (cy <> 0)) (PreH2 : (i >= n)) (PreH3 : (n = ((@Zlength Z) (input)))) (PreH4 : (2 <= n)) (PreH5 : (n <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : forall (idx : Z), (((0 <= idx) /\ (idx < n)) -> ((1 <= (Znth idx input 0)) /\ ((Znth idx input 0) <= 100000)))) (PreH9 : (PaintScanState input i x y cx cy )),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cy" ) )) # Int  |-> cy)
  **  ((( &( "cx" ) )) # Int  |-> cx)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  (IntArray.full a n input )
  **  (IntArray.undef_seg a n 100 )
|--
  “ ((cx - cy ) <= INT_MAX) ”
.

Definition solver_safety_wit_23_split_goal_2 :=
forall (input: (@list Z)) (a: Z) (n: Z) (i: Z) (cy: Z) (cx: Z) (y: Z) (x: Z)  (PreH1 : (cy <> 0)) (PreH2 : (i >= n)) (PreH3 : (n = ((@Zlength Z) (input)))) (PreH4 : (2 <= n)) (PreH5 : (n <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : forall (idx : Z), (((0 <= idx) /\ (idx < n)) -> ((1 <= (Znth idx input 0)) /\ ((Znth idx input 0) <= 100000)))) (PreH9 : (PaintScanState input i x y cx cy )),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cy" ) )) # Int  |-> cy)
  **  ((( &( "cx" ) )) # Int  |-> cx)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  (IntArray.full a n input )
  **  (IntArray.undef_seg a n 100 )
|--
  “ ((INT_MIN) <= (cx - cy )) ”
.

Definition solver_safety_wit_24 :=
forall (input: (@list Z)) (a: Z) (n: Z) (i: Z) (cy: Z) (cx: Z) (y: Z) (x: Z)  (PreH1 : (cy <> 0)) (PreH2 : (i >= n)) (PreH3 : (n = ((@Zlength Z) (input)))) (PreH4 : (2 <= n)) (PreH5 : (n <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : forall (idx : Z), (((0 <= idx) /\ (idx < n)) -> ((1 <= (Znth idx input 0)) /\ ((Znth idx input 0) <= 100000)))) (PreH9 : (PaintScanState input i x y cx cy )),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cy" ) )) # Int  |-> cy)
  **  ((( &( "cx" ) )) # Int  |-> cx)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  (IntArray.full a n input )
  **  (IntArray.undef_seg a n 100 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_25 :=
(
forall (input: (@list Z)) (a: Z) (n: Z) (i: Z) (cy: Z) (cx: Z) (y: Z) (x: Z)  (PreH1 : ((cx - cy ) <= 1)) (PreH2 : (cy <> 0)) (PreH3 : (i >= n)) (PreH4 : (n = ((@Zlength Z) (input)))) (PreH5 : (2 <= n)) (PreH6 : (n <= 100)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : forall (idx : Z), (((0 <= idx) /\ (idx < n)) -> ((1 <= (Znth idx input 0)) /\ ((Znth idx input 0) <= 100000)))) (PreH10 : (PaintScanState input i x y cx cy )),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cy" ) )) # Int  |-> cy)
  **  ((( &( "cx" ) )) # Int  |-> cx)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  (IntArray.full a n input )
  **  (IntArray.undef_seg a n 100 )
|--
  “ ((cy - cx ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (cy - cx )) ”
) \/
(
forall (input: (@list Z)) (a: Z) (n: Z) (i: Z) (cy: Z) (cx: Z) (y: Z) (x: Z)  (PreH1 : ((cx - cy ) <= 1)) (PreH2 : (cy <> 0)) (PreH3 : (i >= n)) (PreH4 : (n = ((@Zlength Z) (input)))) (PreH5 : (2 <= n)) (PreH6 : (n <= 100)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : forall (idx : Z), (((0 <= idx) /\ (idx < n)) -> ((1 <= (Znth idx input 0)) /\ ((Znth idx input 0) <= 100000)))) (PreH10 : (PaintScanState input i x y cx cy )),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cy" ) )) # Int  |-> cy)
  **  ((( &( "cx" ) )) # Int  |-> cx)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  (IntArray.full a n input )
  **  (IntArray.undef_seg a n 100 )
|--
  “ ((cy - cx ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (cy - cx )) ”
).

Definition solver_safety_wit_25_split_goal_1 :=
forall (input: (@list Z)) (a: Z) (n: Z) (i: Z) (cy: Z) (cx: Z) (y: Z) (x: Z)  (PreH1 : ((cx - cy ) <= 1)) (PreH2 : (cy <> 0)) (PreH3 : (i >= n)) (PreH4 : (n = ((@Zlength Z) (input)))) (PreH5 : (2 <= n)) (PreH6 : (n <= 100)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : forall (idx : Z), (((0 <= idx) /\ (idx < n)) -> ((1 <= (Znth idx input 0)) /\ ((Znth idx input 0) <= 100000)))) (PreH10 : (PaintScanState input i x y cx cy )),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cy" ) )) # Int  |-> cy)
  **  ((( &( "cx" ) )) # Int  |-> cx)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  (IntArray.full a n input )
  **  (IntArray.undef_seg a n 100 )
|--
  “ ((cy - cx ) <= INT_MAX) ”
.

Definition solver_safety_wit_25_split_goal_2 :=
forall (input: (@list Z)) (a: Z) (n: Z) (i: Z) (cy: Z) (cx: Z) (y: Z) (x: Z)  (PreH1 : ((cx - cy ) <= 1)) (PreH2 : (cy <> 0)) (PreH3 : (i >= n)) (PreH4 : (n = ((@Zlength Z) (input)))) (PreH5 : (2 <= n)) (PreH6 : (n <= 100)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : forall (idx : Z), (((0 <= idx) /\ (idx < n)) -> ((1 <= (Znth idx input 0)) /\ ((Znth idx input 0) <= 100000)))) (PreH10 : (PaintScanState input i x y cx cy )),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cy" ) )) # Int  |-> cy)
  **  ((( &( "cx" ) )) # Int  |-> cx)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  (IntArray.full a n input )
  **  (IntArray.undef_seg a n 100 )
|--
  “ ((INT_MIN) <= (cy - cx )) ”
.

Definition solver_safety_wit_26 :=
forall (input: (@list Z)) (a: Z) (n: Z) (i: Z) (cy: Z) (cx: Z) (y: Z) (x: Z)  (PreH1 : ((cx - cy ) <= 1)) (PreH2 : (cy <> 0)) (PreH3 : (i >= n)) (PreH4 : (n = ((@Zlength Z) (input)))) (PreH5 : (2 <= n)) (PreH6 : (n <= 100)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : forall (idx : Z), (((0 <= idx) /\ (idx < n)) -> ((1 <= (Znth idx input 0)) /\ ((Znth idx input 0) <= 100000)))) (PreH10 : (PaintScanState input i x y cx cy )),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cy" ) )) # Int  |-> cy)
  **  ((( &( "cx" ) )) # Int  |-> cx)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  (IntArray.full a n input )
  **  (IntArray.undef_seg a n 100 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_entail_wit_1 :=
(
forall (input: (@list Z)) (a: Z) (n: Z)  (PreH1 : (n = ((@Zlength Z) (input)))) (PreH2 : (2 <= ((@Zlength Z) (input)))) (PreH3 : (((@Zlength Z) (input)) <= 100)) (PreH4 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (input)))) -> ((1 <= (Znth idx input 0)) /\ ((Znth idx input 0) <= 100000)))),
  (IntArray.full a n input )
  **  (IntArray.undef_seg a n 100 )
|--
  “ (n = ((@Zlength Z) (input))) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ forall (idx : Z), (((0 <= idx) /\ (idx < n)) -> ((1 <= (Znth idx input 0)) /\ ((Znth idx input 0) <= 100000))) ”
  &&  “ (PaintScanState input 0 (Znth 0 input 0) (-1) 0 0 ) ”
  &&  (IntArray.full a n input )
  **  (IntArray.undef_seg a n 100 )
) \/
(
forall (input: (@list Z)) (n: Z)  (PreH1 : (n = ((@Zlength Z) (input)))) (PreH2 : (2 <= ((@Zlength Z) (input)))) (PreH3 : (((@Zlength Z) (input)) <= 100)) (PreH4 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (input)))) -> ((1 <= (Znth idx input 0)) /\ ((Znth idx input 0) <= 100000)))),
  TT && emp 
|--
  “ (PaintScanState input 0 (Znth 0 input 0) (-1) 0 0 ) ”
  &&  emp
).

Definition solver_entail_wit_1_split_goal_1 :=
forall (input: (@list Z)) (n: Z)  (PreH1 : (n = ((@Zlength Z) (input)))) (PreH2 : (2 <= ((@Zlength Z) (input)))) (PreH3 : (((@Zlength Z) (input)) <= 100)) (PreH4 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (input)))) -> ((1 <= (Znth idx input 0)) /\ ((Znth idx input 0) <= 100000)))),
  (PaintScanState input 0 (Znth 0 input 0) (-1) 0 0 )
.

Definition solver_entail_wit_2_1 :=
(
forall (input: (@list Z)) (a: Z) (n: Z) (i: Z) (cy: Z) (cx: Z) (y: Z) (x: Z)  (PreH1 : ((Znth i input 0) = x)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (input)))) (PreH4 : (2 <= n)) (PreH5 : (n <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : forall (idx : Z), (((0 <= idx) /\ (idx < n)) -> ((1 <= (Znth idx input 0)) /\ ((Znth idx input 0) <= 100000)))) (PreH9 : (PaintScanState input i x y cx cy )),
  (IntArray.full a n input )
  **  (IntArray.undef_seg a n 100 )
|--
  “ (n = ((@Zlength Z) (input))) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ forall (idx : Z), (((0 <= idx) /\ (idx < n)) -> ((1 <= (Znth idx input 0)) /\ ((Znth idx input 0) <= 100000))) ”
  &&  “ (PaintScanState input (i + 1 ) x y (cx + 1 ) cy ) ”
  &&  (IntArray.full a n input )
  **  (IntArray.undef_seg a n 100 )
) \/
(
forall (input: (@list Z)) (n: Z) (i: Z) (cy: Z) (cx: Z) (y: Z) (x: Z)  (PreH1 : ((Znth i input 0) = x)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (input)))) (PreH4 : (2 <= n)) (PreH5 : (n <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : forall (idx : Z), (((0 <= idx) /\ (idx < n)) -> ((1 <= (Znth idx input 0)) /\ ((Znth idx input 0) <= 100000)))) (PreH9 : (PaintScanState input i x y cx cy )),
  TT && emp 
|--
  “ (PaintScanState input (i + 1 ) x y (cx + 1 ) cy ) ”
  &&  emp
).

Definition solver_entail_wit_2_1_split_goal_1 :=
forall (input: (@list Z)) (n: Z) (i: Z) (cy: Z) (cx: Z) (y: Z) (x: Z)  (PreH1 : ((Znth i input 0) = x)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (input)))) (PreH4 : (2 <= n)) (PreH5 : (n <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : forall (idx : Z), (((0 <= idx) /\ (idx < n)) -> ((1 <= (Znth idx input 0)) /\ ((Znth idx input 0) <= 100000)))) (PreH9 : (PaintScanState input i x y cx cy )),
  (PaintScanState input (i + 1 ) x y (cx + 1 ) cy )
.

Definition solver_entail_wit_2_2 :=
(
forall (input: (@list Z)) (a: Z) (n: Z) (i: Z) (cy: Z) (cx: Z) (y: Z) (x: Z)  (PreH1 : (y = (-1))) (PreH2 : ((Znth i input 0) <> x)) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Z) (input)))) (PreH5 : (2 <= n)) (PreH6 : (n <= 100)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : forall (idx : Z), (((0 <= idx) /\ (idx < n)) -> ((1 <= (Znth idx input 0)) /\ ((Znth idx input 0) <= 100000)))) (PreH10 : (PaintScanState input i x y cx cy )),
  (IntArray.full a n input )
  **  (IntArray.undef_seg a n 100 )
|--
  “ (n = ((@Zlength Z) (input))) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ forall (idx : Z), (((0 <= idx) /\ (idx < n)) -> ((1 <= (Znth idx input 0)) /\ ((Znth idx input 0) <= 100000))) ”
  &&  “ (PaintScanState input (i + 1 ) x (Znth i input 0) cx (cy + 1 ) ) ”
  &&  (IntArray.full a n input )
  **  (IntArray.undef_seg a n 100 )
) \/
(
forall (input: (@list Z)) (n: Z) (i: Z) (cy: Z) (cx: Z) (y: Z) (x: Z)  (PreH1 : (y = (-1))) (PreH2 : ((Znth i input 0) <> x)) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Z) (input)))) (PreH5 : (2 <= n)) (PreH6 : (n <= 100)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : forall (idx : Z), (((0 <= idx) /\ (idx < n)) -> ((1 <= (Znth idx input 0)) /\ ((Znth idx input 0) <= 100000)))) (PreH10 : (PaintScanState input i x y cx cy )),
  TT && emp 
|--
  “ (PaintScanState input (i + 1 ) x (Znth i input 0) cx (cy + 1 ) ) ”
  &&  emp
).

Definition solver_entail_wit_2_2_split_goal_1 :=
forall (input: (@list Z)) (n: Z) (i: Z) (cy: Z) (cx: Z) (y: Z) (x: Z)  (PreH1 : (y = (-1))) (PreH2 : ((Znth i input 0) <> x)) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Z) (input)))) (PreH5 : (2 <= n)) (PreH6 : (n <= 100)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : forall (idx : Z), (((0 <= idx) /\ (idx < n)) -> ((1 <= (Znth idx input 0)) /\ ((Znth idx input 0) <= 100000)))) (PreH10 : (PaintScanState input i x y cx cy )),
  (PaintScanState input (i + 1 ) x (Znth i input 0) cx (cy + 1 ) )
.

Definition solver_entail_wit_2_3 :=
(
forall (input: (@list Z)) (a: Z) (n: Z) (i: Z) (cy: Z) (cx: Z) (y: Z) (x: Z)  (PreH1 : ((Znth i input 0) = y)) (PreH2 : (y <> (-1))) (PreH3 : ((Znth i input 0) <> x)) (PreH4 : (i < n)) (PreH5 : (n = ((@Zlength Z) (input)))) (PreH6 : (2 <= n)) (PreH7 : (n <= 100)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : forall (idx : Z), (((0 <= idx) /\ (idx < n)) -> ((1 <= (Znth idx input 0)) /\ ((Znth idx input 0) <= 100000)))) (PreH11 : (PaintScanState input i x y cx cy )),
  (IntArray.full a n input )
  **  (IntArray.undef_seg a n 100 )
|--
  “ (n = ((@Zlength Z) (input))) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ forall (idx : Z), (((0 <= idx) /\ (idx < n)) -> ((1 <= (Znth idx input 0)) /\ ((Znth idx input 0) <= 100000))) ”
  &&  “ (PaintScanState input (i + 1 ) x (Znth i input 0) cx (cy + 1 ) ) ”
  &&  (IntArray.full a n input )
  **  (IntArray.undef_seg a n 100 )
) \/
(
forall (input: (@list Z)) (n: Z) (i: Z) (cy: Z) (cx: Z) (y: Z) (x: Z)  (PreH1 : ((Znth i input 0) = y)) (PreH2 : (y <> (-1))) (PreH3 : ((Znth i input 0) <> x)) (PreH4 : (i < n)) (PreH5 : (n = ((@Zlength Z) (input)))) (PreH6 : (2 <= n)) (PreH7 : (n <= 100)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : forall (idx : Z), (((0 <= idx) /\ (idx < n)) -> ((1 <= (Znth idx input 0)) /\ ((Znth idx input 0) <= 100000)))) (PreH11 : (PaintScanState input i x y cx cy )),
  TT && emp 
|--
  “ (PaintScanState input (i + 1 ) x y cx (cy + 1 ) ) ”
  &&  emp
).

Definition solver_entail_wit_2_3_split_goal_1 :=
forall (input: (@list Z)) (n: Z) (i: Z) (cy: Z) (cx: Z) (y: Z) (x: Z)  (PreH1 : ((Znth i input 0) = y)) (PreH2 : (y <> (-1))) (PreH3 : ((Znth i input 0) <> x)) (PreH4 : (i < n)) (PreH5 : (n = ((@Zlength Z) (input)))) (PreH6 : (2 <= n)) (PreH7 : (n <= 100)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : forall (idx : Z), (((0 <= idx) /\ (idx < n)) -> ((1 <= (Znth idx input 0)) /\ ((Znth idx input 0) <= 100000)))) (PreH11 : (PaintScanState input i x y cx cy )),
  (PaintScanState input (i + 1 ) x y cx (cy + 1 ) )
.

Definition solver_return_wit_1 :=
(
forall (input: (@list Z)) (a: Z) (n: Z) (i: Z) (cy: Z) (cx: Z) (y: Z) (x: Z)  (PreH1 : (cy = 0)) (PreH2 : (i >= n)) (PreH3 : (n = ((@Zlength Z) (input)))) (PreH4 : (2 <= n)) (PreH5 : (n <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : forall (idx : Z), (((0 <= idx) /\ (idx < n)) -> ((1 <= (Znth idx input 0)) /\ ((Znth idx input 0) <= 100000)))) (PreH9 : (PaintScanState input i x y cx cy )),
  (IntArray.full a n input )
  **  (IntArray.undef_seg a n 100 )
|--
  “ (Spec input 1 ) ”
  &&  (IntArray.full a n input )
  **  (IntArray.undef_seg a n 100 )
) \/
(
forall (input: (@list Z)) (n: Z) (i: Z) (cy: Z) (cx: Z) (y: Z) (x: Z)  (PreH1 : (cy = 0)) (PreH2 : (i >= n)) (PreH3 : (n = ((@Zlength Z) (input)))) (PreH4 : (2 <= n)) (PreH5 : (n <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : forall (idx : Z), (((0 <= idx) /\ (idx < n)) -> ((1 <= (Znth idx input 0)) /\ ((Znth idx input 0) <= 100000)))) (PreH9 : (PaintScanState input i x y cx cy )),
  TT && emp 
|--
  “ (Spec input 1 ) ”
  &&  emp
).

Definition solver_return_wit_1_split_goal_1 :=
forall (input: (@list Z)) (n: Z) (i: Z) (cy: Z) (cx: Z) (y: Z) (x: Z)  (PreH1 : (cy = 0)) (PreH2 : (i >= n)) (PreH3 : (n = ((@Zlength Z) (input)))) (PreH4 : (2 <= n)) (PreH5 : (n <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : forall (idx : Z), (((0 <= idx) /\ (idx < n)) -> ((1 <= (Znth idx input 0)) /\ ((Znth idx input 0) <= 100000)))) (PreH9 : (PaintScanState input i x y cx cy )),
  (Spec input 1 )
.

Definition solver_return_wit_2 :=
(
forall (input: (@list Z)) (a: Z) (n: Z) (i: Z) (cy: Z) (cx: Z) (y: Z) (x: Z)  (PreH1 : ((cy - cx ) > 1)) (PreH2 : ((cx - cy ) <= 1)) (PreH3 : (cy <> 0)) (PreH4 : (i >= n)) (PreH5 : (n = ((@Zlength Z) (input)))) (PreH6 : (2 <= n)) (PreH7 : (n <= 100)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : forall (idx : Z), (((0 <= idx) /\ (idx < n)) -> ((1 <= (Znth idx input 0)) /\ ((Znth idx input 0) <= 100000)))) (PreH11 : (PaintScanState input i x y cx cy )),
  (IntArray.full a n input )
  **  (IntArray.undef_seg a n 100 )
|--
  “ (Spec input 0 ) ”
  &&  (IntArray.full a n input )
  **  (IntArray.undef_seg a n 100 )
) \/
(
forall (input: (@list Z)) (n: Z) (i: Z) (cy: Z) (cx: Z) (y: Z) (x: Z)  (PreH1 : ((cy - cx ) > 1)) (PreH2 : ((cx - cy ) <= 1)) (PreH3 : (cy <> 0)) (PreH4 : (i >= n)) (PreH5 : (n = ((@Zlength Z) (input)))) (PreH6 : (2 <= n)) (PreH7 : (n <= 100)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : forall (idx : Z), (((0 <= idx) /\ (idx < n)) -> ((1 <= (Znth idx input 0)) /\ ((Znth idx input 0) <= 100000)))) (PreH11 : (PaintScanState input i x y cx cy )),
  TT && emp 
|--
  “ (Spec input 0 ) ”
  &&  emp
).

Definition solver_return_wit_2_split_goal_1 :=
forall (input: (@list Z)) (n: Z) (i: Z) (cy: Z) (cx: Z) (y: Z) (x: Z)  (PreH1 : ((cy - cx ) > 1)) (PreH2 : ((cx - cy ) <= 1)) (PreH3 : (cy <> 0)) (PreH4 : (i >= n)) (PreH5 : (n = ((@Zlength Z) (input)))) (PreH6 : (2 <= n)) (PreH7 : (n <= 100)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : forall (idx : Z), (((0 <= idx) /\ (idx < n)) -> ((1 <= (Znth idx input 0)) /\ ((Znth idx input 0) <= 100000)))) (PreH11 : (PaintScanState input i x y cx cy )),
  (Spec input 0 )
.

Definition solver_return_wit_3 :=
(
forall (input: (@list Z)) (a: Z) (n: Z) (i: Z) (cy: Z) (cx: Z) (y: Z) (x: Z)  (PreH1 : ((cy - cx ) <= 1)) (PreH2 : ((cx - cy ) <= 1)) (PreH3 : (cy <> 0)) (PreH4 : (i >= n)) (PreH5 : (n = ((@Zlength Z) (input)))) (PreH6 : (2 <= n)) (PreH7 : (n <= 100)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : forall (idx : Z), (((0 <= idx) /\ (idx < n)) -> ((1 <= (Znth idx input 0)) /\ ((Znth idx input 0) <= 100000)))) (PreH11 : (PaintScanState input i x y cx cy )),
  (IntArray.full a n input )
  **  (IntArray.undef_seg a n 100 )
|--
  “ (Spec input 1 ) ”
  &&  (IntArray.full a n input )
  **  (IntArray.undef_seg a n 100 )
) \/
(
forall (input: (@list Z)) (n: Z) (i: Z) (cy: Z) (cx: Z) (y: Z) (x: Z)  (PreH1 : ((cy - cx ) <= 1)) (PreH2 : ((cx - cy ) <= 1)) (PreH3 : (cy <> 0)) (PreH4 : (i >= n)) (PreH5 : (n = ((@Zlength Z) (input)))) (PreH6 : (2 <= n)) (PreH7 : (n <= 100)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : forall (idx : Z), (((0 <= idx) /\ (idx < n)) -> ((1 <= (Znth idx input 0)) /\ ((Znth idx input 0) <= 100000)))) (PreH11 : (PaintScanState input i x y cx cy )),
  TT && emp 
|--
  “ (Spec input 1 ) ”
  &&  emp
).

Definition solver_return_wit_3_split_goal_1 :=
forall (input: (@list Z)) (n: Z) (i: Z) (cy: Z) (cx: Z) (y: Z) (x: Z)  (PreH1 : ((cy - cx ) <= 1)) (PreH2 : ((cx - cy ) <= 1)) (PreH3 : (cy <> 0)) (PreH4 : (i >= n)) (PreH5 : (n = ((@Zlength Z) (input)))) (PreH6 : (2 <= n)) (PreH7 : (n <= 100)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : forall (idx : Z), (((0 <= idx) /\ (idx < n)) -> ((1 <= (Znth idx input 0)) /\ ((Znth idx input 0) <= 100000)))) (PreH11 : (PaintScanState input i x y cx cy )),
  (Spec input 1 )
.

Definition solver_return_wit_4 :=
(
forall (input: (@list Z)) (a: Z) (n: Z) (i: Z) (cy: Z) (cx: Z) (y: Z) (x: Z)  (PreH1 : ((cx - cy ) > 1)) (PreH2 : (cy <> 0)) (PreH3 : (i >= n)) (PreH4 : (n = ((@Zlength Z) (input)))) (PreH5 : (2 <= n)) (PreH6 : (n <= 100)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : forall (idx : Z), (((0 <= idx) /\ (idx < n)) -> ((1 <= (Znth idx input 0)) /\ ((Znth idx input 0) <= 100000)))) (PreH10 : (PaintScanState input i x y cx cy )),
  (IntArray.full a n input )
  **  (IntArray.undef_seg a n 100 )
|--
  “ (Spec input 0 ) ”
  &&  (IntArray.full a n input )
  **  (IntArray.undef_seg a n 100 )
) \/
(
forall (input: (@list Z)) (n: Z) (i: Z) (cy: Z) (cx: Z) (y: Z) (x: Z)  (PreH1 : ((cx - cy ) > 1)) (PreH2 : (cy <> 0)) (PreH3 : (i >= n)) (PreH4 : (n = ((@Zlength Z) (input)))) (PreH5 : (2 <= n)) (PreH6 : (n <= 100)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : forall (idx : Z), (((0 <= idx) /\ (idx < n)) -> ((1 <= (Znth idx input 0)) /\ ((Znth idx input 0) <= 100000)))) (PreH10 : (PaintScanState input i x y cx cy )),
  TT && emp 
|--
  “ (Spec input 0 ) ”
  &&  emp
).

Definition solver_return_wit_4_split_goal_1 :=
forall (input: (@list Z)) (n: Z) (i: Z) (cy: Z) (cx: Z) (y: Z) (x: Z)  (PreH1 : ((cx - cy ) > 1)) (PreH2 : (cy <> 0)) (PreH3 : (i >= n)) (PreH4 : (n = ((@Zlength Z) (input)))) (PreH5 : (2 <= n)) (PreH6 : (n <= 100)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : forall (idx : Z), (((0 <= idx) /\ (idx < n)) -> ((1 <= (Znth idx input 0)) /\ ((Znth idx input 0) <= 100000)))) (PreH10 : (PaintScanState input i x y cx cy )),
  (Spec input 0 )
.

Definition solver_return_wit_5 :=
(
forall (input: (@list Z)) (a: Z) (n: Z) (i: Z) (cy: Z) (cx: Z) (y: Z) (x: Z)  (PreH1 : ((Znth i input 0) <> y)) (PreH2 : (y <> (-1))) (PreH3 : ((Znth i input 0) <> x)) (PreH4 : (i < n)) (PreH5 : (n = ((@Zlength Z) (input)))) (PreH6 : (2 <= n)) (PreH7 : (n <= 100)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : forall (idx : Z), (((0 <= idx) /\ (idx < n)) -> ((1 <= (Znth idx input 0)) /\ ((Znth idx input 0) <= 100000)))) (PreH11 : (PaintScanState input i x y cx cy )),
  (IntArray.full a n input )
  **  (IntArray.undef_seg a n 100 )
|--
  “ (Spec input 0 ) ”
  &&  (IntArray.full a n input )
  **  (IntArray.undef_seg a n 100 )
) \/
(
forall (input: (@list Z)) (n: Z) (i: Z) (cy: Z) (cx: Z) (y: Z) (x: Z)  (PreH1 : ((Znth i input 0) <> y)) (PreH2 : (y <> (-1))) (PreH3 : ((Znth i input 0) <> x)) (PreH4 : (i < n)) (PreH5 : (n = ((@Zlength Z) (input)))) (PreH6 : (2 <= n)) (PreH7 : (n <= 100)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : forall (idx : Z), (((0 <= idx) /\ (idx < n)) -> ((1 <= (Znth idx input 0)) /\ ((Znth idx input 0) <= 100000)))) (PreH11 : (PaintScanState input i x y cx cy )),
  TT && emp 
|--
  “ (Spec input 0 ) ”
  &&  emp
).

Definition solver_return_wit_5_split_goal_1 :=
forall (input: (@list Z)) (n: Z) (i: Z) (cy: Z) (cx: Z) (y: Z) (x: Z)  (PreH1 : ((Znth i input 0) <> y)) (PreH2 : (y <> (-1))) (PreH3 : ((Znth i input 0) <> x)) (PreH4 : (i < n)) (PreH5 : (n = ((@Zlength Z) (input)))) (PreH6 : (2 <= n)) (PreH7 : (n <= 100)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : forall (idx : Z), (((0 <= idx) /\ (idx < n)) -> ((1 <= (Znth idx input 0)) /\ ((Znth idx input 0) <= 100000)))) (PreH11 : (PaintScanState input i x y cx cy )),
  (Spec input 0 )
.

Definition solver_partial_solve_wit_1 :=
forall (input: (@list Z)) (a: Z) (n: Z)  (PreH1 : (n = ((@Zlength Z) (input)))) (PreH2 : (2 <= ((@Zlength Z) (input)))) (PreH3 : (((@Zlength Z) (input)) <= 100)) (PreH4 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (input)))) -> ((1 <= (Znth idx input 0)) /\ ((Znth idx input 0) <= 100000)))),
  (IntArray.full a n input )
  **  (IntArray.undef_seg a n 100 )
|--
  “ (n = ((@Zlength Z) (input))) ”
  &&  “ (2 <= ((@Zlength Z) (input))) ”
  &&  “ (((@Zlength Z) (input)) <= 100) ”
  &&  “ forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (input)))) -> ((1 <= (Znth idx input 0)) /\ ((Znth idx input 0) <= 100000))) ”
  &&  (((a + (0 * sizeof(INT)))) # Int  |-> (Znth 0 input 0))
  **  (IntArray.missing_i a 0 0 n input )
  **  (IntArray.undef_seg a n 100 )
.

Definition solver_partial_solve_wit_2 :=
forall (input: (@list Z)) (a: Z) (n: Z) (i: Z) (cy: Z) (cx: Z) (y: Z) (x: Z)  (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Z) (input)))) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : forall (idx : Z), (((0 <= idx) /\ (idx < n)) -> ((1 <= (Znth idx input 0)) /\ ((Znth idx input 0) <= 100000)))) (PreH8 : (PaintScanState input i x y cx cy )),
  (IntArray.full a n input )
  **  (IntArray.undef_seg a n 100 )
|--
  “ (i < n) ”
  &&  “ (n = ((@Zlength Z) (input))) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ forall (idx : Z), (((0 <= idx) /\ (idx < n)) -> ((1 <= (Znth idx input 0)) /\ ((Znth idx input 0) <= 100000))) ”
  &&  “ (PaintScanState input i x y cx cy ) ”
  &&  (((a + (i * sizeof(INT)))) # Int  |-> (Znth i input 0))
  **  (IntArray.missing_i a i 0 n input )
  **  (IntArray.undef_seg a n 100 )
.

Definition solver_partial_solve_wit_3 :=
forall (input: (@list Z)) (a: Z) (n: Z) (i: Z) (cy: Z) (cx: Z) (y: Z) (x: Z)  (PreH1 : (y <> (-1))) (PreH2 : ((Znth i input 0) <> x)) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Z) (input)))) (PreH5 : (2 <= n)) (PreH6 : (n <= 100)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : forall (idx : Z), (((0 <= idx) /\ (idx < n)) -> ((1 <= (Znth idx input 0)) /\ ((Znth idx input 0) <= 100000)))) (PreH10 : (PaintScanState input i x y cx cy )),
  (IntArray.full a n input )
  **  (IntArray.undef_seg a n 100 )
|--
  “ (y <> (-1)) ”
  &&  “ ((Znth i input 0) <> x) ”
  &&  “ (i < n) ”
  &&  “ (n = ((@Zlength Z) (input))) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ forall (idx : Z), (((0 <= idx) /\ (idx < n)) -> ((1 <= (Znth idx input 0)) /\ ((Znth idx input 0) <= 100000))) ”
  &&  “ (PaintScanState input i x y cx cy ) ”
  &&  (((a + (i * sizeof(INT)))) # Int  |-> (Znth i input 0))
  **  (IntArray.missing_i a i 0 n input )
  **  (IntArray.undef_seg a n 100 )
.

Definition solver_partial_solve_wit_4 :=
forall (input: (@list Z)) (a: Z) (n: Z) (i: Z) (cy: Z) (cx: Z) (y: Z) (x: Z)  (PreH1 : (y = (-1))) (PreH2 : ((Znth i input 0) <> x)) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Z) (input)))) (PreH5 : (2 <= n)) (PreH6 : (n <= 100)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : forall (idx : Z), (((0 <= idx) /\ (idx < n)) -> ((1 <= (Znth idx input 0)) /\ ((Znth idx input 0) <= 100000)))) (PreH10 : (PaintScanState input i x y cx cy )),
  (IntArray.full a n input )
  **  (IntArray.undef_seg a n 100 )
|--
  “ (y = (-1)) ”
  &&  “ ((Znth i input 0) <> x) ”
  &&  “ (i < n) ”
  &&  “ (n = ((@Zlength Z) (input))) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ forall (idx : Z), (((0 <= idx) /\ (idx < n)) -> ((1 <= (Znth idx input 0)) /\ ((Znth idx input 0) <= 100000))) ”
  &&  “ (PaintScanState input i x y cx cy ) ”
  &&  (((a + (i * sizeof(INT)))) # Int  |-> (Znth i input 0))
  **  (IntArray.missing_i a i 0 n input )
  **  (IntArray.undef_seg a n 100 )
.

Definition solver_partial_solve_wit_5 :=
forall (input: (@list Z)) (a: Z) (n: Z) (i: Z) (cy: Z) (cx: Z) (y: Z) (x: Z)  (PreH1 : ((Znth i input 0) = y)) (PreH2 : (y <> (-1))) (PreH3 : ((Znth i input 0) <> x)) (PreH4 : (i < n)) (PreH5 : (n = ((@Zlength Z) (input)))) (PreH6 : (2 <= n)) (PreH7 : (n <= 100)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : forall (idx : Z), (((0 <= idx) /\ (idx < n)) -> ((1 <= (Znth idx input 0)) /\ ((Znth idx input 0) <= 100000)))) (PreH11 : (PaintScanState input i x y cx cy )),
  (IntArray.full a n input )
  **  (IntArray.undef_seg a n 100 )
|--
  “ ((Znth i input 0) = y) ”
  &&  “ (y <> (-1)) ”
  &&  “ ((Znth i input 0) <> x) ”
  &&  “ (i < n) ”
  &&  “ (n = ((@Zlength Z) (input))) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ forall (idx : Z), (((0 <= idx) /\ (idx < n)) -> ((1 <= (Znth idx input 0)) /\ ((Znth idx input 0) <= 100000))) ”
  &&  “ (PaintScanState input i x y cx cy ) ”
  &&  (((a + (i * sizeof(INT)))) # Int  |-> (Znth i input 0))
  **  (IntArray.missing_i a i 0 n input )
  **  (IntArray.undef_seg a n 100 )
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
Axiom proof_of_solver_entail_wit_1 : solver_entail_wit_1.
Axiom proof_of_solver_entail_wit_2_1 : solver_entail_wit_2_1.
Axiom proof_of_solver_entail_wit_2_2 : solver_entail_wit_2_2.
Axiom proof_of_solver_entail_wit_2_3 : solver_entail_wit_2_3.
Axiom proof_of_solver_return_wit_1 : solver_return_wit_1.
Axiom proof_of_solver_return_wit_2 : solver_return_wit_2.
Axiom proof_of_solver_return_wit_3 : solver_return_wit_3.
Axiom proof_of_solver_return_wit_4 : solver_return_wit_4.
Axiom proof_of_solver_return_wit_5 : solver_return_wit_5.
Axiom proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1.
Axiom proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2.
Axiom proof_of_solver_partial_solve_wit_3 : solver_partial_solve_wit_3.
Axiom proof_of_solver_partial_solve_wit_4 : solver_partial_solve_wit_4.
Axiom proof_of_solver_partial_solve_wit_5 : solver_partial_solve_wit_5.

End VC_Correct.
