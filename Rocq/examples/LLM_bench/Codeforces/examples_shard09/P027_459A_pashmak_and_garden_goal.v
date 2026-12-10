From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P027_459A_pashmak_and_garden_lib.
Local Open Scope sac.

Module Specs.
Module solver.
Definition default : naive_C_Rules.Spec ([i32; i32; i32; i32;  * i32], i32)%ctype :=
  fun F =>
HoareFun ([i32; i32; i32; i32;  * i32], i32)%ctype
  (fun '((_ as x1), ((_ as y1), ((_ as x2), ((_ as y2), (_ as out))))) =>
  (“ ((-100) <= x1) ”
  &&  “ (x1 <= 100) ”
  &&  “ ((-100) <= y1) ”
  &&  “ (y1 <= 100) ”
  &&  “ ((-100) <= x2) ”
  &&  “ (x2 <= 100) ”
  &&  “ ((-100) <= y2) ”
  &&  “ (y2 <= 100) ”
  &&  “ (Pre x1 y1 x2 y2 ) ”
  &&  (IntArray.undef_full out 4 )))
  (fun '((_ as x1), ((_ as y1), ((_ as x2), ((_ as y2), (_ as out))))) retval =>
(orp
  (“ (retval = 0) ”
  &&  “ (NoCompletion x1 y1 x2 y2 ) ”
  &&  (IntArray.undef_full out 4 ))
  (EX (x3: Z)  (y3: Z)  (x4: Z)  (y4: Z) ,
  “ (retval = 1) ”
  &&  “ (CompletesSquare x1 y1 x2 y2 x3 y3 x4 y4 ) ”
  &&  (IntArray.full out 4 ((@cons Z) (x3) (((@cons Z) (y3) (((@cons Z) (x4) (((@cons Z) (y4) ((@nil Z))))))))) ))))
  F.
End solver.
Module iabs.
Definition default : naive_C_Rules.Spec ([i32], i32)%ctype :=
  fun F =>
HoareFun ([i32], i32)%ctype
  (fun x =>
  (“ ((-200) <= x) ”
  &&  “ (x <= 200) ”
  &&  emp))
  (fun x retval =>
  (“ (retval = (Z.abs (x))) ”
  &&  emp))
  F.
End iabs.
End Specs.

Module FnPtrSpec.
Module solver.
Definition default : Assertion :=
  func_ptr_spec ( &( "solver" ) ) Specs.solver.default.
End solver.
Module iabs.
Definition default : Assertion :=
  func_ptr_spec ( &( "iabs" ) ) Specs.iabs.default.
End iabs.
End FnPtrSpec.

(*----- Function iabs -----*)

Definition iabs_safety_wit_1 :=
forall (x: Z)  (PreH1 : (x < 0)) (PreH2 : ((-200) <= x)) (PreH3 : (x <= 200)),
  ((( &( "x" ) )) # Int  |-> x)
|--
  “ (x <> (INT_MIN)) ”
.

Definition iabs_safety_wit_2 :=
forall (x: Z)  (PreH1 : ((-200) <= x)) (PreH2 : (x <= 200)),
  ((( &( "x" ) )) # Int  |-> x)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition iabs_return_wit_1 :=
(
forall (x: Z)  (PreH1 : (x < 0)) (PreH2 : ((-200) <= x)) (PreH3 : (x <= 200)),
  TT && emp 
|--
  “ ((-x) = (Z.abs (x))) ”
  &&  emp
) \/
(
forall (x: Z)  (PreH1 : (x < 0)) (PreH2 : ((-200) <= x)) (PreH3 : (x <= 200)),
  TT && emp 
|--
  “ ((-x) = (Z.abs (x))) ”
  &&  emp
).

Definition iabs_return_wit_1_split_goal_1 :=
forall (x: Z)  (PreH1 : (x < 0)) (PreH2 : ((-200) <= x)) (PreH3 : (x <= 200)),
  ((-x) = (Z.abs (x)))
.

Definition iabs_return_wit_2 :=
(
forall (x: Z)  (PreH1 : (x >= 0)) (PreH2 : ((-200) <= x)) (PreH3 : (x <= 200)),
  TT && emp 
|--
  “ (x = (Z.abs (x))) ”
  &&  emp
) \/
(
forall (x: Z)  (PreH1 : (x >= 0)) (PreH2 : ((-200) <= x)) (PreH3 : (x <= 200)),
  TT && emp 
|--
  “ (x = (Z.abs (x))) ”
  &&  emp
).

Definition iabs_return_wit_2_split_goal_1 :=
forall (x: Z)  (PreH1 : (x >= 0)) (PreH2 : ((-200) <= x)) (PreH3 : (x <= 200)),
  (x = (Z.abs (x)))
.

(*----- Function solver -----*)

Definition solver_safety_wit_1 :=
forall (x1: Z) (y1: Z) (x2: Z) (y2: Z) (out: Z)  (PreH1 : (x1 = x2)) (PreH2 : ((-100) <= x1)) (PreH3 : (x1 <= 100)) (PreH4 : ((-100) <= y1)) (PreH5 : (y1 <= 100)) (PreH6 : ((-100) <= x2)) (PreH7 : (x2 <= 100)) (PreH8 : ((-100) <= y2)) (PreH9 : (y2 <= 100)) (PreH10 : (Pre x1 y1 x2 y2 )),
  ((( &( "d" ) )) # Int  |->_)
  **  ((( &( "x1" ) )) # Int  |-> x1)
  **  ((( &( "y1" ) )) # Int  |-> y1)
  **  ((( &( "x2" ) )) # Int  |-> x2)
  **  ((( &( "y2" ) )) # Int  |-> y2)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (IntArray.undef_full out 4 )
|--
  “ ((y1 - y2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (y1 - y2 )) ”
.

Definition solver_safety_wit_2 :=
forall (x1: Z) (y1: Z) (x2: Z) (y2: Z) (out: Z) (retval: Z)  (PreH1 : (retval = (Z.abs ((y1 - y2 ))))) (PreH2 : (x1 = x2)) (PreH3 : ((-100) <= x1)) (PreH4 : (x1 <= 100)) (PreH5 : ((-100) <= y1)) (PreH6 : (y1 <= 100)) (PreH7 : ((-100) <= x2)) (PreH8 : (x2 <= 100)) (PreH9 : ((-100) <= y2)) (PreH10 : (y2 <= 100)) (PreH11 : (Pre x1 y1 x2 y2 )),
  ((( &( "d" ) )) # Int  |-> retval)
  **  ((( &( "x1" ) )) # Int  |-> x1)
  **  ((( &( "y1" ) )) # Int  |-> y1)
  **  ((( &( "x2" ) )) # Int  |-> x2)
  **  ((( &( "y2" ) )) # Int  |-> y2)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (IntArray.undef_full out 4 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_3 :=
(
forall (x1: Z) (y1: Z) (x2: Z) (y2: Z) (out: Z) (retval: Z)  (PreH1 : (retval = (Z.abs ((y1 - y2 ))))) (PreH2 : (x1 = x2)) (PreH3 : ((-100) <= x1)) (PreH4 : (x1 <= 100)) (PreH5 : ((-100) <= y1)) (PreH6 : (y1 <= 100)) (PreH7 : ((-100) <= x2)) (PreH8 : (x2 <= 100)) (PreH9 : ((-100) <= y2)) (PreH10 : (y2 <= 100)) (PreH11 : (Pre x1 y1 x2 y2 )),
  ((( &( "d" ) )) # Int  |-> retval)
  **  ((( &( "x1" ) )) # Int  |-> x1)
  **  ((( &( "y1" ) )) # Int  |-> y1)
  **  ((( &( "x2" ) )) # Int  |-> x2)
  **  ((( &( "y2" ) )) # Int  |-> y2)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (IntArray.undef_full out 4 )
|--
  “ ((x1 + retval ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (x1 + retval )) ”
) \/
(
forall (x1: Z) (y1: Z) (x2: Z) (y2: Z) (out: Z) (retval: Z)  (PreH1 : (retval = (Z.abs ((y1 - y2 ))))) (PreH2 : (x1 = x2)) (PreH3 : ((-100) <= x1)) (PreH4 : (x1 <= 100)) (PreH5 : ((-100) <= y1)) (PreH6 : (y1 <= 100)) (PreH7 : ((-100) <= x2)) (PreH8 : (x2 <= 100)) (PreH9 : ((-100) <= y2)) (PreH10 : (y2 <= 100)) (PreH11 : (Pre x1 y1 x2 y2 )),
  ((( &( "d" ) )) # Int  |-> retval)
  **  ((( &( "x1" ) )) # Int  |-> x1)
  **  ((( &( "y1" ) )) # Int  |-> y1)
  **  ((( &( "x2" ) )) # Int  |-> x2)
  **  ((( &( "y2" ) )) # Int  |-> y2)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (IntArray.undef_full out 4 )
|--
  “ ((x1 + retval ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (x1 + retval )) ”
).

Definition solver_safety_wit_3_split_goal_1 :=
forall (x1: Z) (y1: Z) (x2: Z) (y2: Z) (out: Z) (retval: Z)  (PreH1 : (retval = (Z.abs ((y1 - y2 ))))) (PreH2 : (x1 = x2)) (PreH3 : ((-100) <= x1)) (PreH4 : (x1 <= 100)) (PreH5 : ((-100) <= y1)) (PreH6 : (y1 <= 100)) (PreH7 : ((-100) <= x2)) (PreH8 : (x2 <= 100)) (PreH9 : ((-100) <= y2)) (PreH10 : (y2 <= 100)) (PreH11 : (Pre x1 y1 x2 y2 )),
  ((( &( "d" ) )) # Int  |-> retval)
  **  ((( &( "x1" ) )) # Int  |-> x1)
  **  ((( &( "y1" ) )) # Int  |-> y1)
  **  ((( &( "x2" ) )) # Int  |-> x2)
  **  ((( &( "y2" ) )) # Int  |-> y2)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (IntArray.undef_full out 4 )
|--
  “ ((x1 + retval ) <= INT_MAX) ”
.

Definition solver_safety_wit_3_split_goal_2 :=
forall (x1: Z) (y1: Z) (x2: Z) (y2: Z) (out: Z) (retval: Z)  (PreH1 : (retval = (Z.abs ((y1 - y2 ))))) (PreH2 : (x1 = x2)) (PreH3 : ((-100) <= x1)) (PreH4 : (x1 <= 100)) (PreH5 : ((-100) <= y1)) (PreH6 : (y1 <= 100)) (PreH7 : ((-100) <= x2)) (PreH8 : (x2 <= 100)) (PreH9 : ((-100) <= y2)) (PreH10 : (y2 <= 100)) (PreH11 : (Pre x1 y1 x2 y2 )),
  ((( &( "d" ) )) # Int  |-> retval)
  **  ((( &( "x1" ) )) # Int  |-> x1)
  **  ((( &( "y1" ) )) # Int  |-> y1)
  **  ((( &( "x2" ) )) # Int  |-> x2)
  **  ((( &( "y2" ) )) # Int  |-> y2)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (IntArray.undef_full out 4 )
|--
  “ ((INT_MIN) <= (x1 + retval )) ”
.

Definition solver_safety_wit_4 :=
forall (x1: Z) (y1: Z) (x2: Z) (y2: Z) (out: Z) (retval: Z)  (PreH1 : (retval = (Z.abs ((y1 - y2 ))))) (PreH2 : (x1 = x2)) (PreH3 : ((-100) <= x1)) (PreH4 : (x1 <= 100)) (PreH5 : ((-100) <= y1)) (PreH6 : (y1 <= 100)) (PreH7 : ((-100) <= x2)) (PreH8 : (x2 <= 100)) (PreH9 : ((-100) <= y2)) (PreH10 : (y2 <= 100)) (PreH11 : (Pre x1 y1 x2 y2 )),
  (((out + (0 * sizeof(INT)))) # Int  |-> (x1 + retval ))
  **  (IntArray.undef_seg out 1 4 )
  **  ((( &( "d" ) )) # Int  |-> retval)
  **  ((( &( "x1" ) )) # Int  |-> x1)
  **  ((( &( "y1" ) )) # Int  |-> y1)
  **  ((( &( "x2" ) )) # Int  |-> x2)
  **  ((( &( "y2" ) )) # Int  |-> y2)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_5 :=
forall (x1: Z) (y1: Z) (x2: Z) (y2: Z) (out: Z) (retval: Z)  (PreH1 : (retval = (Z.abs ((y1 - y2 ))))) (PreH2 : (x1 = x2)) (PreH3 : ((-100) <= x1)) (PreH4 : (x1 <= 100)) (PreH5 : ((-100) <= y1)) (PreH6 : (y1 <= 100)) (PreH7 : ((-100) <= x2)) (PreH8 : (x2 <= 100)) (PreH9 : ((-100) <= y2)) (PreH10 : (y2 <= 100)) (PreH11 : (Pre x1 y1 x2 y2 )),
  (((out + (1 * sizeof(INT)))) # Int  |-> y1)
  **  (IntArray.undef_seg out (1 + 1 ) 4 )
  **  (((out + (0 * sizeof(INT)))) # Int  |-> (x1 + retval ))
  **  ((( &( "d" ) )) # Int  |-> retval)
  **  ((( &( "x1" ) )) # Int  |-> x1)
  **  ((( &( "y1" ) )) # Int  |-> y1)
  **  ((( &( "x2" ) )) # Int  |-> x2)
  **  ((( &( "y2" ) )) # Int  |-> y2)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_6 :=
forall (x1: Z) (y1: Z) (x2: Z) (y2: Z) (out: Z) (retval: Z)  (PreH1 : (retval = (Z.abs ((y1 - y2 ))))) (PreH2 : (x1 = x2)) (PreH3 : ((-100) <= x1)) (PreH4 : (x1 <= 100)) (PreH5 : ((-100) <= y1)) (PreH6 : (y1 <= 100)) (PreH7 : ((-100) <= x2)) (PreH8 : (x2 <= 100)) (PreH9 : ((-100) <= y2)) (PreH10 : (y2 <= 100)) (PreH11 : (Pre x1 y1 x2 y2 )),
  (((out + (1 * sizeof(INT)))) # Int  |-> y1)
  **  (IntArray.undef_seg out (1 + 1 ) 4 )
  **  (((out + (0 * sizeof(INT)))) # Int  |-> (x1 + retval ))
  **  ((( &( "d" ) )) # Int  |-> retval)
  **  ((( &( "x1" ) )) # Int  |-> x1)
  **  ((( &( "y1" ) )) # Int  |-> y1)
  **  ((( &( "x2" ) )) # Int  |-> x2)
  **  ((( &( "y2" ) )) # Int  |-> y2)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((x2 + retval ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (x2 + retval )) ”
.

Definition solver_safety_wit_7 :=
forall (x1: Z) (y1: Z) (x2: Z) (y2: Z) (out: Z) (retval: Z)  (PreH1 : (retval = (Z.abs ((y1 - y2 ))))) (PreH2 : (x1 = x2)) (PreH3 : ((-100) <= x1)) (PreH4 : (x1 <= 100)) (PreH5 : ((-100) <= y1)) (PreH6 : (y1 <= 100)) (PreH7 : ((-100) <= x2)) (PreH8 : (x2 <= 100)) (PreH9 : ((-100) <= y2)) (PreH10 : (y2 <= 100)) (PreH11 : (Pre x1 y1 x2 y2 )),
  (IntArray.undef_seg out ((1 + 1 ) + 1 ) 4 )
  **  (((out + (2 * sizeof(INT)))) # Int  |-> (x2 + retval ))
  **  (((out + (1 * sizeof(INT)))) # Int  |-> y1)
  **  (((out + (0 * sizeof(INT)))) # Int  |-> (x1 + retval ))
  **  ((( &( "d" ) )) # Int  |-> retval)
  **  ((( &( "x1" ) )) # Int  |-> x1)
  **  ((( &( "y1" ) )) # Int  |-> y1)
  **  ((( &( "x2" ) )) # Int  |-> x2)
  **  ((( &( "y2" ) )) # Int  |-> y2)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ (3 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 3) ”
.

Definition solver_safety_wit_8 :=
forall (x1: Z) (y1: Z) (x2: Z) (y2: Z) (out: Z) (retval: Z)  (PreH1 : (retval = (Z.abs ((y1 - y2 ))))) (PreH2 : (x1 = x2)) (PreH3 : ((-100) <= x1)) (PreH4 : (x1 <= 100)) (PreH5 : ((-100) <= y1)) (PreH6 : (y1 <= 100)) (PreH7 : ((-100) <= x2)) (PreH8 : (x2 <= 100)) (PreH9 : ((-100) <= y2)) (PreH10 : (y2 <= 100)) (PreH11 : (Pre x1 y1 x2 y2 )),
  (IntArray.undef_seg out (((1 + 1 ) + 1 ) + 1 ) 4 )
  **  (((out + (3 * sizeof(INT)))) # Int  |-> y2)
  **  (((out + (2 * sizeof(INT)))) # Int  |-> (x2 + retval ))
  **  (((out + (1 * sizeof(INT)))) # Int  |-> y1)
  **  (((out + (0 * sizeof(INT)))) # Int  |-> (x1 + retval ))
  **  ((( &( "d" ) )) # Int  |-> retval)
  **  ((( &( "x1" ) )) # Int  |-> x1)
  **  ((( &( "y1" ) )) # Int  |-> y1)
  **  ((( &( "x2" ) )) # Int  |-> x2)
  **  ((( &( "y2" ) )) # Int  |-> y2)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_9 :=
forall (x1: Z) (y1: Z) (x2: Z) (y2: Z) (out: Z)  (PreH1 : (y1 = y2)) (PreH2 : (x1 <> x2)) (PreH3 : ((-100) <= x1)) (PreH4 : (x1 <= 100)) (PreH5 : ((-100) <= y1)) (PreH6 : (y1 <= 100)) (PreH7 : ((-100) <= x2)) (PreH8 : (x2 <= 100)) (PreH9 : ((-100) <= y2)) (PreH10 : (y2 <= 100)) (PreH11 : (Pre x1 y1 x2 y2 )),
  ((( &( "d" ) )) # Int  |->_)
  **  ((( &( "x1" ) )) # Int  |-> x1)
  **  ((( &( "y1" ) )) # Int  |-> y1)
  **  ((( &( "x2" ) )) # Int  |-> x2)
  **  ((( &( "y2" ) )) # Int  |-> y2)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (IntArray.undef_full out 4 )
|--
  “ ((x1 - x2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (x1 - x2 )) ”
.

Definition solver_safety_wit_10 :=
forall (x1: Z) (y1: Z) (x2: Z) (y2: Z) (out: Z) (retval: Z)  (PreH1 : (retval = (Z.abs ((x1 - x2 ))))) (PreH2 : (y1 = y2)) (PreH3 : (x1 <> x2)) (PreH4 : ((-100) <= x1)) (PreH5 : (x1 <= 100)) (PreH6 : ((-100) <= y1)) (PreH7 : (y1 <= 100)) (PreH8 : ((-100) <= x2)) (PreH9 : (x2 <= 100)) (PreH10 : ((-100) <= y2)) (PreH11 : (y2 <= 100)) (PreH12 : (Pre x1 y1 x2 y2 )),
  ((( &( "d" ) )) # Int  |-> retval)
  **  ((( &( "x1" ) )) # Int  |-> x1)
  **  ((( &( "y1" ) )) # Int  |-> y1)
  **  ((( &( "x2" ) )) # Int  |-> x2)
  **  ((( &( "y2" ) )) # Int  |-> y2)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (IntArray.undef_full out 4 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_11 :=
forall (x1: Z) (y1: Z) (x2: Z) (y2: Z) (out: Z) (retval: Z)  (PreH1 : (retval = (Z.abs ((x1 - x2 ))))) (PreH2 : (y1 = y2)) (PreH3 : (x1 <> x2)) (PreH4 : ((-100) <= x1)) (PreH5 : (x1 <= 100)) (PreH6 : ((-100) <= y1)) (PreH7 : (y1 <= 100)) (PreH8 : ((-100) <= x2)) (PreH9 : (x2 <= 100)) (PreH10 : ((-100) <= y2)) (PreH11 : (y2 <= 100)) (PreH12 : (Pre x1 y1 x2 y2 )),
  (((out + (0 * sizeof(INT)))) # Int  |-> x1)
  **  (IntArray.undef_seg out 1 4 )
  **  ((( &( "d" ) )) # Int  |-> retval)
  **  ((( &( "x1" ) )) # Int  |-> x1)
  **  ((( &( "y1" ) )) # Int  |-> y1)
  **  ((( &( "x2" ) )) # Int  |-> x2)
  **  ((( &( "y2" ) )) # Int  |-> y2)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_12 :=
(
forall (x1: Z) (y1: Z) (x2: Z) (y2: Z) (out: Z) (retval: Z)  (PreH1 : (retval = (Z.abs ((x1 - x2 ))))) (PreH2 : (y1 = y2)) (PreH3 : (x1 <> x2)) (PreH4 : ((-100) <= x1)) (PreH5 : (x1 <= 100)) (PreH6 : ((-100) <= y1)) (PreH7 : (y1 <= 100)) (PreH8 : ((-100) <= x2)) (PreH9 : (x2 <= 100)) (PreH10 : ((-100) <= y2)) (PreH11 : (y2 <= 100)) (PreH12 : (Pre x1 y1 x2 y2 )),
  (((out + (0 * sizeof(INT)))) # Int  |-> x1)
  **  (IntArray.undef_seg out 1 4 )
  **  ((( &( "d" ) )) # Int  |-> retval)
  **  ((( &( "x1" ) )) # Int  |-> x1)
  **  ((( &( "y1" ) )) # Int  |-> y1)
  **  ((( &( "x2" ) )) # Int  |-> x2)
  **  ((( &( "y2" ) )) # Int  |-> y2)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((y1 + retval ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (y1 + retval )) ”
) \/
(
forall (x1: Z) (y1: Z) (x2: Z) (y2: Z) (out: Z) (retval: Z)  (PreH1 : (retval = (Z.abs ((x1 - x2 ))))) (PreH2 : (y1 = y2)) (PreH3 : (x1 <> x2)) (PreH4 : ((-100) <= x1)) (PreH5 : (x1 <= 100)) (PreH6 : ((-100) <= y1)) (PreH7 : (y1 <= 100)) (PreH8 : ((-100) <= x2)) (PreH9 : (x2 <= 100)) (PreH10 : ((-100) <= y2)) (PreH11 : (y2 <= 100)) (PreH12 : (Pre x1 y1 x2 y2 )),
  (((out + (0 * sizeof(INT)))) # Int  |-> x1)
  **  (IntArray.undef_seg out 1 4 )
  **  ((( &( "d" ) )) # Int  |-> retval)
  **  ((( &( "x1" ) )) # Int  |-> x1)
  **  ((( &( "y1" ) )) # Int  |-> y1)
  **  ((( &( "x2" ) )) # Int  |-> x2)
  **  ((( &( "y2" ) )) # Int  |-> y2)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((y1 + retval ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (y1 + retval )) ”
).

Definition solver_safety_wit_12_split_goal_1 :=
forall (x1: Z) (y1: Z) (x2: Z) (y2: Z) (out: Z) (retval: Z)  (PreH1 : (retval = (Z.abs ((x1 - x2 ))))) (PreH2 : (y1 = y2)) (PreH3 : (x1 <> x2)) (PreH4 : ((-100) <= x1)) (PreH5 : (x1 <= 100)) (PreH6 : ((-100) <= y1)) (PreH7 : (y1 <= 100)) (PreH8 : ((-100) <= x2)) (PreH9 : (x2 <= 100)) (PreH10 : ((-100) <= y2)) (PreH11 : (y2 <= 100)) (PreH12 : (Pre x1 y1 x2 y2 )),
  (((out + (0 * sizeof(INT)))) # Int  |-> x1)
  **  (IntArray.undef_seg out 1 4 )
  **  ((( &( "d" ) )) # Int  |-> retval)
  **  ((( &( "x1" ) )) # Int  |-> x1)
  **  ((( &( "y1" ) )) # Int  |-> y1)
  **  ((( &( "x2" ) )) # Int  |-> x2)
  **  ((( &( "y2" ) )) # Int  |-> y2)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((y1 + retval ) <= INT_MAX) ”
.

Definition solver_safety_wit_12_split_goal_2 :=
forall (x1: Z) (y1: Z) (x2: Z) (y2: Z) (out: Z) (retval: Z)  (PreH1 : (retval = (Z.abs ((x1 - x2 ))))) (PreH2 : (y1 = y2)) (PreH3 : (x1 <> x2)) (PreH4 : ((-100) <= x1)) (PreH5 : (x1 <= 100)) (PreH6 : ((-100) <= y1)) (PreH7 : (y1 <= 100)) (PreH8 : ((-100) <= x2)) (PreH9 : (x2 <= 100)) (PreH10 : ((-100) <= y2)) (PreH11 : (y2 <= 100)) (PreH12 : (Pre x1 y1 x2 y2 )),
  (((out + (0 * sizeof(INT)))) # Int  |-> x1)
  **  (IntArray.undef_seg out 1 4 )
  **  ((( &( "d" ) )) # Int  |-> retval)
  **  ((( &( "x1" ) )) # Int  |-> x1)
  **  ((( &( "y1" ) )) # Int  |-> y1)
  **  ((( &( "x2" ) )) # Int  |-> x2)
  **  ((( &( "y2" ) )) # Int  |-> y2)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((INT_MIN) <= (y1 + retval )) ”
.

Definition solver_safety_wit_13 :=
forall (x1: Z) (y1: Z) (x2: Z) (y2: Z) (out: Z) (retval: Z)  (PreH1 : (retval = (Z.abs ((x1 - x2 ))))) (PreH2 : (y1 = y2)) (PreH3 : (x1 <> x2)) (PreH4 : ((-100) <= x1)) (PreH5 : (x1 <= 100)) (PreH6 : ((-100) <= y1)) (PreH7 : (y1 <= 100)) (PreH8 : ((-100) <= x2)) (PreH9 : (x2 <= 100)) (PreH10 : ((-100) <= y2)) (PreH11 : (y2 <= 100)) (PreH12 : (Pre x1 y1 x2 y2 )),
  (((out + (1 * sizeof(INT)))) # Int  |-> (y1 + retval ))
  **  (IntArray.undef_seg out (1 + 1 ) 4 )
  **  (((out + (0 * sizeof(INT)))) # Int  |-> x1)
  **  ((( &( "d" ) )) # Int  |-> retval)
  **  ((( &( "x1" ) )) # Int  |-> x1)
  **  ((( &( "y1" ) )) # Int  |-> y1)
  **  ((( &( "x2" ) )) # Int  |-> x2)
  **  ((( &( "y2" ) )) # Int  |-> y2)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_14 :=
forall (x1: Z) (y1: Z) (x2: Z) (y2: Z) (out: Z) (retval: Z)  (PreH1 : (retval = (Z.abs ((x1 - x2 ))))) (PreH2 : (y1 = y2)) (PreH3 : (x1 <> x2)) (PreH4 : ((-100) <= x1)) (PreH5 : (x1 <= 100)) (PreH6 : ((-100) <= y1)) (PreH7 : (y1 <= 100)) (PreH8 : ((-100) <= x2)) (PreH9 : (x2 <= 100)) (PreH10 : ((-100) <= y2)) (PreH11 : (y2 <= 100)) (PreH12 : (Pre x1 y1 x2 y2 )),
  (IntArray.undef_seg out ((1 + 1 ) + 1 ) 4 )
  **  (((out + (2 * sizeof(INT)))) # Int  |-> x2)
  **  (((out + (1 * sizeof(INT)))) # Int  |-> (y1 + retval ))
  **  (((out + (0 * sizeof(INT)))) # Int  |-> x1)
  **  ((( &( "d" ) )) # Int  |-> retval)
  **  ((( &( "x1" ) )) # Int  |-> x1)
  **  ((( &( "y1" ) )) # Int  |-> y1)
  **  ((( &( "x2" ) )) # Int  |-> x2)
  **  ((( &( "y2" ) )) # Int  |-> y2)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ (3 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 3) ”
.

Definition solver_safety_wit_15 :=
forall (x1: Z) (y1: Z) (x2: Z) (y2: Z) (out: Z) (retval: Z)  (PreH1 : (retval = (Z.abs ((x1 - x2 ))))) (PreH2 : (y1 = y2)) (PreH3 : (x1 <> x2)) (PreH4 : ((-100) <= x1)) (PreH5 : (x1 <= 100)) (PreH6 : ((-100) <= y1)) (PreH7 : (y1 <= 100)) (PreH8 : ((-100) <= x2)) (PreH9 : (x2 <= 100)) (PreH10 : ((-100) <= y2)) (PreH11 : (y2 <= 100)) (PreH12 : (Pre x1 y1 x2 y2 )),
  (IntArray.undef_seg out ((1 + 1 ) + 1 ) 4 )
  **  (((out + (2 * sizeof(INT)))) # Int  |-> x2)
  **  (((out + (1 * sizeof(INT)))) # Int  |-> (y1 + retval ))
  **  (((out + (0 * sizeof(INT)))) # Int  |-> x1)
  **  ((( &( "d" ) )) # Int  |-> retval)
  **  ((( &( "x1" ) )) # Int  |-> x1)
  **  ((( &( "y1" ) )) # Int  |-> y1)
  **  ((( &( "x2" ) )) # Int  |-> x2)
  **  ((( &( "y2" ) )) # Int  |-> y2)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((y2 + retval ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (y2 + retval )) ”
.

Definition solver_safety_wit_16 :=
forall (x1: Z) (y1: Z) (x2: Z) (y2: Z) (out: Z) (retval: Z)  (PreH1 : (retval = (Z.abs ((x1 - x2 ))))) (PreH2 : (y1 = y2)) (PreH3 : (x1 <> x2)) (PreH4 : ((-100) <= x1)) (PreH5 : (x1 <= 100)) (PreH6 : ((-100) <= y1)) (PreH7 : (y1 <= 100)) (PreH8 : ((-100) <= x2)) (PreH9 : (x2 <= 100)) (PreH10 : ((-100) <= y2)) (PreH11 : (y2 <= 100)) (PreH12 : (Pre x1 y1 x2 y2 )),
  (IntArray.undef_seg out (((1 + 1 ) + 1 ) + 1 ) 4 )
  **  (((out + (3 * sizeof(INT)))) # Int  |-> (y2 + retval ))
  **  (((out + (2 * sizeof(INT)))) # Int  |-> x2)
  **  (((out + (1 * sizeof(INT)))) # Int  |-> (y1 + retval ))
  **  (((out + (0 * sizeof(INT)))) # Int  |-> x1)
  **  ((( &( "d" ) )) # Int  |-> retval)
  **  ((( &( "x1" ) )) # Int  |-> x1)
  **  ((( &( "y1" ) )) # Int  |-> y1)
  **  ((( &( "x2" ) )) # Int  |-> x2)
  **  ((( &( "y2" ) )) # Int  |-> y2)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_17 :=
forall (x1: Z) (y1: Z) (x2: Z) (y2: Z) (out: Z)  (PreH1 : (y1 <> y2)) (PreH2 : (x1 <> x2)) (PreH3 : ((-100) <= x1)) (PreH4 : (x1 <= 100)) (PreH5 : ((-100) <= y1)) (PreH6 : (y1 <= 100)) (PreH7 : ((-100) <= x2)) (PreH8 : (x2 <= 100)) (PreH9 : ((-100) <= y2)) (PreH10 : (y2 <= 100)) (PreH11 : (Pre x1 y1 x2 y2 )),
  ((( &( "x1" ) )) # Int  |-> x1)
  **  ((( &( "y1" ) )) # Int  |-> y1)
  **  ((( &( "x2" ) )) # Int  |-> x2)
  **  ((( &( "y2" ) )) # Int  |-> y2)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (IntArray.undef_full out 4 )
|--
  “ ((x1 - x2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (x1 - x2 )) ”
.

Definition solver_safety_wit_18 :=
forall (x1: Z) (y1: Z) (x2: Z) (y2: Z) (out: Z) (retval: Z)  (PreH1 : (retval = (Z.abs ((x1 - x2 ))))) (PreH2 : (y1 <> y2)) (PreH3 : (x1 <> x2)) (PreH4 : ((-100) <= x1)) (PreH5 : (x1 <= 100)) (PreH6 : ((-100) <= y1)) (PreH7 : (y1 <= 100)) (PreH8 : ((-100) <= x2)) (PreH9 : (x2 <= 100)) (PreH10 : ((-100) <= y2)) (PreH11 : (y2 <= 100)) (PreH12 : (Pre x1 y1 x2 y2 )),
  ((( &( "x1" ) )) # Int  |-> x1)
  **  ((( &( "y1" ) )) # Int  |-> y1)
  **  ((( &( "x2" ) )) # Int  |-> x2)
  **  ((( &( "y2" ) )) # Int  |-> y2)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (IntArray.undef_full out 4 )
|--
  “ ((y1 - y2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (y1 - y2 )) ”
.

Definition solver_safety_wit_19 :=
forall (x1: Z) (y1: Z) (x2: Z) (y2: Z) (out: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval = retval_2)) (PreH2 : (retval_2 = (Z.abs ((y1 - y2 ))))) (PreH3 : (retval = (Z.abs ((x1 - x2 ))))) (PreH4 : (y1 <> y2)) (PreH5 : (x1 <> x2)) (PreH6 : ((-100) <= x1)) (PreH7 : (x1 <= 100)) (PreH8 : ((-100) <= y1)) (PreH9 : (y1 <= 100)) (PreH10 : ((-100) <= x2)) (PreH11 : (x2 <= 100)) (PreH12 : ((-100) <= y2)) (PreH13 : (y2 <= 100)) (PreH14 : (Pre x1 y1 x2 y2 )),
  ((( &( "x1" ) )) # Int  |-> x1)
  **  ((( &( "y1" ) )) # Int  |-> y1)
  **  ((( &( "x2" ) )) # Int  |-> x2)
  **  ((( &( "y2" ) )) # Int  |-> y2)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (IntArray.undef_full out 4 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_20 :=
forall (x1: Z) (y1: Z) (x2: Z) (y2: Z) (out: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval = retval_2)) (PreH2 : (retval_2 = (Z.abs ((y1 - y2 ))))) (PreH3 : (retval = (Z.abs ((x1 - x2 ))))) (PreH4 : (y1 <> y2)) (PreH5 : (x1 <> x2)) (PreH6 : ((-100) <= x1)) (PreH7 : (x1 <= 100)) (PreH8 : ((-100) <= y1)) (PreH9 : (y1 <= 100)) (PreH10 : ((-100) <= x2)) (PreH11 : (x2 <= 100)) (PreH12 : ((-100) <= y2)) (PreH13 : (y2 <= 100)) (PreH14 : (Pre x1 y1 x2 y2 )),
  (((out + (0 * sizeof(INT)))) # Int  |-> x1)
  **  (IntArray.undef_seg out 1 4 )
  **  ((( &( "x1" ) )) # Int  |-> x1)
  **  ((( &( "y1" ) )) # Int  |-> y1)
  **  ((( &( "x2" ) )) # Int  |-> x2)
  **  ((( &( "y2" ) )) # Int  |-> y2)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_21 :=
forall (x1: Z) (y1: Z) (x2: Z) (y2: Z) (out: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval = retval_2)) (PreH2 : (retval_2 = (Z.abs ((y1 - y2 ))))) (PreH3 : (retval = (Z.abs ((x1 - x2 ))))) (PreH4 : (y1 <> y2)) (PreH5 : (x1 <> x2)) (PreH6 : ((-100) <= x1)) (PreH7 : (x1 <= 100)) (PreH8 : ((-100) <= y1)) (PreH9 : (y1 <= 100)) (PreH10 : ((-100) <= x2)) (PreH11 : (x2 <= 100)) (PreH12 : ((-100) <= y2)) (PreH13 : (y2 <= 100)) (PreH14 : (Pre x1 y1 x2 y2 )),
  (((out + (1 * sizeof(INT)))) # Int  |-> y2)
  **  (IntArray.undef_seg out (1 + 1 ) 4 )
  **  (((out + (0 * sizeof(INT)))) # Int  |-> x1)
  **  ((( &( "x1" ) )) # Int  |-> x1)
  **  ((( &( "y1" ) )) # Int  |-> y1)
  **  ((( &( "x2" ) )) # Int  |-> x2)
  **  ((( &( "y2" ) )) # Int  |-> y2)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_22 :=
forall (x1: Z) (y1: Z) (x2: Z) (y2: Z) (out: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval = retval_2)) (PreH2 : (retval_2 = (Z.abs ((y1 - y2 ))))) (PreH3 : (retval = (Z.abs ((x1 - x2 ))))) (PreH4 : (y1 <> y2)) (PreH5 : (x1 <> x2)) (PreH6 : ((-100) <= x1)) (PreH7 : (x1 <= 100)) (PreH8 : ((-100) <= y1)) (PreH9 : (y1 <= 100)) (PreH10 : ((-100) <= x2)) (PreH11 : (x2 <= 100)) (PreH12 : ((-100) <= y2)) (PreH13 : (y2 <= 100)) (PreH14 : (Pre x1 y1 x2 y2 )),
  (IntArray.undef_seg out ((1 + 1 ) + 1 ) 4 )
  **  (((out + (2 * sizeof(INT)))) # Int  |-> x2)
  **  (((out + (1 * sizeof(INT)))) # Int  |-> y2)
  **  (((out + (0 * sizeof(INT)))) # Int  |-> x1)
  **  ((( &( "x1" ) )) # Int  |-> x1)
  **  ((( &( "y1" ) )) # Int  |-> y1)
  **  ((( &( "x2" ) )) # Int  |-> x2)
  **  ((( &( "y2" ) )) # Int  |-> y2)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ (3 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 3) ”
.

Definition solver_safety_wit_23 :=
forall (x1: Z) (y1: Z) (x2: Z) (y2: Z) (out: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval = retval_2)) (PreH2 : (retval_2 = (Z.abs ((y1 - y2 ))))) (PreH3 : (retval = (Z.abs ((x1 - x2 ))))) (PreH4 : (y1 <> y2)) (PreH5 : (x1 <> x2)) (PreH6 : ((-100) <= x1)) (PreH7 : (x1 <= 100)) (PreH8 : ((-100) <= y1)) (PreH9 : (y1 <= 100)) (PreH10 : ((-100) <= x2)) (PreH11 : (x2 <= 100)) (PreH12 : ((-100) <= y2)) (PreH13 : (y2 <= 100)) (PreH14 : (Pre x1 y1 x2 y2 )),
  (IntArray.undef_seg out (((1 + 1 ) + 1 ) + 1 ) 4 )
  **  (((out + (3 * sizeof(INT)))) # Int  |-> y1)
  **  (((out + (2 * sizeof(INT)))) # Int  |-> x2)
  **  (((out + (1 * sizeof(INT)))) # Int  |-> y2)
  **  (((out + (0 * sizeof(INT)))) # Int  |-> x1)
  **  ((( &( "x1" ) )) # Int  |-> x1)
  **  ((( &( "y1" ) )) # Int  |-> y1)
  **  ((( &( "x2" ) )) # Int  |-> x2)
  **  ((( &( "y2" ) )) # Int  |-> y2)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_24 :=
forall (x1: Z) (y1: Z) (x2: Z) (y2: Z) (out: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval <> retval_2)) (PreH2 : (retval_2 = (Z.abs ((y1 - y2 ))))) (PreH3 : (retval = (Z.abs ((x1 - x2 ))))) (PreH4 : (y1 <> y2)) (PreH5 : (x1 <> x2)) (PreH6 : ((-100) <= x1)) (PreH7 : (x1 <= 100)) (PreH8 : ((-100) <= y1)) (PreH9 : (y1 <= 100)) (PreH10 : ((-100) <= x2)) (PreH11 : (x2 <= 100)) (PreH12 : ((-100) <= y2)) (PreH13 : (y2 <= 100)) (PreH14 : (Pre x1 y1 x2 y2 )),
  ((( &( "x1" ) )) # Int  |-> x1)
  **  ((( &( "y1" ) )) # Int  |-> y1)
  **  ((( &( "x2" ) )) # Int  |-> x2)
  **  ((( &( "y2" ) )) # Int  |-> y2)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (IntArray.undef_full out 4 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_return_wit_1 :=
(
forall (x1: Z) (y1: Z) (x2: Z) (y2: Z) (out: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval <> retval_2)) (PreH2 : (retval_2 = (Z.abs ((y1 - y2 ))))) (PreH3 : (retval = (Z.abs ((x1 - x2 ))))) (PreH4 : (y1 <> y2)) (PreH5 : (x1 <> x2)) (PreH6 : ((-100) <= x1)) (PreH7 : (x1 <= 100)) (PreH8 : ((-100) <= y1)) (PreH9 : (y1 <= 100)) (PreH10 : ((-100) <= x2)) (PreH11 : (x2 <= 100)) (PreH12 : ((-100) <= y2)) (PreH13 : (y2 <= 100)) (PreH14 : (Pre x1 y1 x2 y2 )),
  (IntArray.undef_full out 4 )
|--
  “ (0 = 0) ”
  &&  “ (NoCompletion x1 y1 x2 y2 ) ”
  &&  (IntArray.undef_full out 4 )
) \/
(
forall (x1: Z) (y1: Z) (x2: Z) (y2: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval <> retval_2)) (PreH2 : (retval_2 = (Z.abs ((y1 - y2 ))))) (PreH3 : (retval = (Z.abs ((x1 - x2 ))))) (PreH4 : (y1 <> y2)) (PreH5 : (x1 <> x2)) (PreH6 : ((-100) <= x1)) (PreH7 : (x1 <= 100)) (PreH8 : ((-100) <= y1)) (PreH9 : (y1 <= 100)) (PreH10 : ((-100) <= x2)) (PreH11 : (x2 <= 100)) (PreH12 : ((-100) <= y2)) (PreH13 : (y2 <= 100)) (PreH14 : (Pre x1 y1 x2 y2 )),
  TT && emp 
|--
  “ (NoCompletion x1 y1 x2 y2 ) ”
  &&  emp
).

Definition solver_return_wit_1_split_goal_1 :=
forall (x1: Z) (y1: Z) (x2: Z) (y2: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval <> retval_2)) (PreH2 : (retval_2 = (Z.abs ((y1 - y2 ))))) (PreH3 : (retval = (Z.abs ((x1 - x2 ))))) (PreH4 : (y1 <> y2)) (PreH5 : (x1 <> x2)) (PreH6 : ((-100) <= x1)) (PreH7 : (x1 <= 100)) (PreH8 : ((-100) <= y1)) (PreH9 : (y1 <= 100)) (PreH10 : ((-100) <= x2)) (PreH11 : (x2 <= 100)) (PreH12 : ((-100) <= y2)) (PreH13 : (y2 <= 100)) (PreH14 : (Pre x1 y1 x2 y2 )),
  (NoCompletion x1 y1 x2 y2 )
.

Definition solver_return_wit_2 :=
(
forall (x1: Z) (y1: Z) (x2: Z) (y2: Z) (out: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval = retval_2)) (PreH2 : (retval_2 = (Z.abs ((y1 - y2 ))))) (PreH3 : (retval = (Z.abs ((x1 - x2 ))))) (PreH4 : (y1 <> y2)) (PreH5 : (x1 <> x2)) (PreH6 : ((-100) <= x1)) (PreH7 : (x1 <= 100)) (PreH8 : ((-100) <= y1)) (PreH9 : (y1 <= 100)) (PreH10 : ((-100) <= x2)) (PreH11 : (x2 <= 100)) (PreH12 : ((-100) <= y2)) (PreH13 : (y2 <= 100)) (PreH14 : (Pre x1 y1 x2 y2 )),
  (IntArray.undef_seg out (((1 + 1 ) + 1 ) + 1 ) 4 )
  **  (((out + (3 * sizeof(INT)))) # Int  |-> y1)
  **  (((out + (2 * sizeof(INT)))) # Int  |-> x2)
  **  (((out + (1 * sizeof(INT)))) # Int  |-> y2)
  **  (((out + (0 * sizeof(INT)))) # Int  |-> x1)
|--
  EX (x3: Z)  (y3: Z)  (x4: Z)  (y4: Z) ,
  “ (1 = 1) ”
  &&  “ (CompletesSquare x1 y1 x2 y2 x3 y3 x4 y4 ) ”
  &&  (IntArray.full out 4 ((@cons Z) (x3) (((@cons Z) (y3) (((@cons Z) (x4) (((@cons Z) (y4) ((@nil Z))))))))) )
) \/
(
forall (x1: Z) (y1: Z) (x2: Z) (y2: Z) (out: Z) (retval: Z) (retval_2: Z)  (PreH1 : (x1 <= INT_MAX)) (PreH2 : (y2 <= INT_MAX)) (PreH3 : (x2 <= INT_MAX)) (PreH4 : (y1 <= INT_MAX)) (PreH5 : (x1 >= INT_MIN)) (PreH6 : (y2 >= INT_MIN)) (PreH7 : (x2 >= INT_MIN)) (PreH8 : (y1 >= INT_MIN)) (PreH9 : (retval = retval_2)) (PreH10 : (retval_2 = (Z.abs ((y1 - y2 ))))) (PreH11 : (retval = (Z.abs ((x1 - x2 ))))) (PreH12 : (y1 <> y2)) (PreH13 : (x1 <> x2)) (PreH14 : ((-100) <= x1)) (PreH15 : (x1 <= 100)) (PreH16 : ((-100) <= y1)) (PreH17 : (y1 <= 100)) (PreH18 : ((-100) <= x2)) (PreH19 : (x2 <= 100)) (PreH20 : ((-100) <= y2)) (PreH21 : (y2 <= 100)) (PreH22 : (Pre x1 y1 x2 y2 )),
  (((out + (3 * sizeof(INT)))) # Int  |-> y1)
  **  (((out + (2 * sizeof(INT)))) # Int  |-> x2)
  **  (((out + (1 * sizeof(INT)))) # Int  |-> y2)
  **  (((out + (0 * sizeof(INT)))) # Int  |-> x1)
|--
  EX (x3: Z)  (y3: Z)  (x4: Z)  (y4: Z) ,
  “ (CompletesSquare x1 y1 x2 y2 x3 y3 x4 y4 ) ”
  &&  (IntArray.full out 4 ((@cons Z) (x3) (((@cons Z) (y3) (((@cons Z) (x4) (((@cons Z) (y4) ((@nil Z))))))))) )
).

Definition solver_return_wit_3 :=
(
forall (x1: Z) (y1: Z) (x2: Z) (y2: Z) (out: Z) (retval: Z)  (PreH1 : (retval = (Z.abs ((x1 - x2 ))))) (PreH2 : (y1 = y2)) (PreH3 : (x1 <> x2)) (PreH4 : ((-100) <= x1)) (PreH5 : (x1 <= 100)) (PreH6 : ((-100) <= y1)) (PreH7 : (y1 <= 100)) (PreH8 : ((-100) <= x2)) (PreH9 : (x2 <= 100)) (PreH10 : ((-100) <= y2)) (PreH11 : (y2 <= 100)) (PreH12 : (Pre x1 y1 x2 y2 )),
  (IntArray.undef_seg out (((1 + 1 ) + 1 ) + 1 ) 4 )
  **  (((out + (3 * sizeof(INT)))) # Int  |-> (y2 + retval ))
  **  (((out + (2 * sizeof(INT)))) # Int  |-> x2)
  **  (((out + (1 * sizeof(INT)))) # Int  |-> (y1 + retval ))
  **  (((out + (0 * sizeof(INT)))) # Int  |-> x1)
|--
  EX (x3: Z)  (y3: Z)  (x4: Z)  (y4: Z) ,
  “ (1 = 1) ”
  &&  “ (CompletesSquare x1 y1 x2 y2 x3 y3 x4 y4 ) ”
  &&  (IntArray.full out 4 ((@cons Z) (x3) (((@cons Z) (y3) (((@cons Z) (x4) (((@cons Z) (y4) ((@nil Z))))))))) )
) \/
(
forall (x1: Z) (y1: Z) (x2: Z) (y2: Z) (out: Z) (retval: Z)  (PreH1 : (x1 <= INT_MAX)) (PreH2 : ((y1 + retval ) <= INT_MAX)) (PreH3 : (x2 <= INT_MAX)) (PreH4 : ((y2 + retval ) <= INT_MAX)) (PreH5 : (x1 >= INT_MIN)) (PreH6 : ((y1 + retval ) >= INT_MIN)) (PreH7 : (x2 >= INT_MIN)) (PreH8 : ((y2 + retval ) >= INT_MIN)) (PreH9 : (retval = (Z.abs ((x1 - x2 ))))) (PreH10 : (y1 = y2)) (PreH11 : (x1 <> x2)) (PreH12 : ((-100) <= x1)) (PreH13 : (x1 <= 100)) (PreH14 : ((-100) <= y1)) (PreH15 : (y1 <= 100)) (PreH16 : ((-100) <= x2)) (PreH17 : (x2 <= 100)) (PreH18 : ((-100) <= y2)) (PreH19 : (y2 <= 100)) (PreH20 : (Pre x1 y1 x2 y2 )),
  (((out + (3 * sizeof(INT)))) # Int  |-> (y2 + retval ))
  **  (((out + (2 * sizeof(INT)))) # Int  |-> x2)
  **  (((out + (1 * sizeof(INT)))) # Int  |-> (y1 + retval ))
  **  (((out + (0 * sizeof(INT)))) # Int  |-> x1)
|--
  EX (x3: Z)  (y3: Z)  (x4: Z)  (y4: Z) ,
  “ (CompletesSquare x1 y1 x2 y2 x3 y3 x4 y4 ) ”
  &&  (IntArray.full out 4 ((@cons Z) (x3) (((@cons Z) (y3) (((@cons Z) (x4) (((@cons Z) (y4) ((@nil Z))))))))) )
).

Definition solver_return_wit_4 :=
(
forall (x1: Z) (y1: Z) (x2: Z) (y2: Z) (out: Z) (retval: Z)  (PreH1 : (retval = (Z.abs ((y1 - y2 ))))) (PreH2 : (x1 = x2)) (PreH3 : ((-100) <= x1)) (PreH4 : (x1 <= 100)) (PreH5 : ((-100) <= y1)) (PreH6 : (y1 <= 100)) (PreH7 : ((-100) <= x2)) (PreH8 : (x2 <= 100)) (PreH9 : ((-100) <= y2)) (PreH10 : (y2 <= 100)) (PreH11 : (Pre x1 y1 x2 y2 )),
  (IntArray.undef_seg out (((1 + 1 ) + 1 ) + 1 ) 4 )
  **  (((out + (3 * sizeof(INT)))) # Int  |-> y2)
  **  (((out + (2 * sizeof(INT)))) # Int  |-> (x2 + retval ))
  **  (((out + (1 * sizeof(INT)))) # Int  |-> y1)
  **  (((out + (0 * sizeof(INT)))) # Int  |-> (x1 + retval ))
|--
  EX (x3: Z)  (y3: Z)  (x4: Z)  (y4: Z) ,
  “ (1 = 1) ”
  &&  “ (CompletesSquare x1 y1 x2 y2 x3 y3 x4 y4 ) ”
  &&  (IntArray.full out 4 ((@cons Z) (x3) (((@cons Z) (y3) (((@cons Z) (x4) (((@cons Z) (y4) ((@nil Z))))))))) )
) \/
(
forall (x1: Z) (y1: Z) (x2: Z) (y2: Z) (out: Z) (retval: Z)  (PreH1 : ((x1 + retval ) <= INT_MAX)) (PreH2 : (y1 <= INT_MAX)) (PreH3 : ((x2 + retval ) <= INT_MAX)) (PreH4 : (y2 <= INT_MAX)) (PreH5 : ((x1 + retval ) >= INT_MIN)) (PreH6 : (y1 >= INT_MIN)) (PreH7 : ((x2 + retval ) >= INT_MIN)) (PreH8 : (y2 >= INT_MIN)) (PreH9 : (retval = (Z.abs ((y1 - y2 ))))) (PreH10 : (x1 = x2)) (PreH11 : ((-100) <= x1)) (PreH12 : (x1 <= 100)) (PreH13 : ((-100) <= y1)) (PreH14 : (y1 <= 100)) (PreH15 : ((-100) <= x2)) (PreH16 : (x2 <= 100)) (PreH17 : ((-100) <= y2)) (PreH18 : (y2 <= 100)) (PreH19 : (Pre x1 y1 x2 y2 )),
  (((out + (3 * sizeof(INT)))) # Int  |-> y2)
  **  (((out + (2 * sizeof(INT)))) # Int  |-> (x2 + retval ))
  **  (((out + (1 * sizeof(INT)))) # Int  |-> y1)
  **  (((out + (0 * sizeof(INT)))) # Int  |-> (x1 + retval ))
|--
  EX (x3: Z)  (y3: Z)  (x4: Z)  (y4: Z) ,
  “ (CompletesSquare x1 y1 x2 y2 x3 y3 x4 y4 ) ”
  &&  (IntArray.full out 4 ((@cons Z) (x3) (((@cons Z) (y3) (((@cons Z) (x4) (((@cons Z) (y4) ((@nil Z))))))))) )
).

Definition solver_partial_solve_wit_1 :=
forall (x1: Z) (y1: Z) (x2: Z) (y2: Z) (out: Z)  (PreH1 : (x1 = x2)) (PreH2 : ((-100) <= x1)) (PreH3 : (x1 <= 100)) (PreH4 : ((-100) <= y1)) (PreH5 : (y1 <= 100)) (PreH6 : ((-100) <= x2)) (PreH7 : (x2 <= 100)) (PreH8 : ((-100) <= y2)) (PreH9 : (y2 <= 100)) (PreH10 : (Pre x1 y1 x2 y2 )),
  (IntArray.undef_full out 4 )
|--
  “ ((-200) <= (y1 - y2 )) ”
  &&  “ ((y1 - y2 ) <= 200) ”
  &&  “ (x1 = x2) ”
  &&  “ ((-100) <= x1) ”
  &&  “ (x1 <= 100) ”
  &&  “ ((-100) <= y1) ”
  &&  “ (y1 <= 100) ”
  &&  “ ((-100) <= x2) ”
  &&  “ (x2 <= 100) ”
  &&  “ ((-100) <= y2) ”
  &&  “ (y2 <= 100) ”
  &&  “ (Pre x1 y1 x2 y2 ) ”
  &&  (IntArray.undef_full out 4 )
.

Definition solver_partial_solve_wit_2 :=
forall (x1: Z) (y1: Z) (x2: Z) (y2: Z) (out: Z) (retval: Z)  (PreH1 : (retval = (Z.abs ((y1 - y2 ))))) (PreH2 : (x1 = x2)) (PreH3 : ((-100) <= x1)) (PreH4 : (x1 <= 100)) (PreH5 : ((-100) <= y1)) (PreH6 : (y1 <= 100)) (PreH7 : ((-100) <= x2)) (PreH8 : (x2 <= 100)) (PreH9 : ((-100) <= y2)) (PreH10 : (y2 <= 100)) (PreH11 : (Pre x1 y1 x2 y2 )),
  (IntArray.undef_full out 4 )
|--
  “ (retval = (Z.abs ((y1 - y2 )))) ”
  &&  “ (x1 = x2) ”
  &&  “ ((-100) <= x1) ”
  &&  “ (x1 <= 100) ”
  &&  “ ((-100) <= y1) ”
  &&  “ (y1 <= 100) ”
  &&  “ ((-100) <= x2) ”
  &&  “ (x2 <= 100) ”
  &&  “ ((-100) <= y2) ”
  &&  “ (y2 <= 100) ”
  &&  “ (Pre x1 y1 x2 y2 ) ”
  &&  (((out + (0 * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg out 1 4 )
.

Definition solver_partial_solve_wit_3 :=
forall (x1: Z) (y1: Z) (x2: Z) (y2: Z) (out: Z) (retval: Z)  (PreH1 : (retval = (Z.abs ((y1 - y2 ))))) (PreH2 : (x1 = x2)) (PreH3 : ((-100) <= x1)) (PreH4 : (x1 <= 100)) (PreH5 : ((-100) <= y1)) (PreH6 : (y1 <= 100)) (PreH7 : ((-100) <= x2)) (PreH8 : (x2 <= 100)) (PreH9 : ((-100) <= y2)) (PreH10 : (y2 <= 100)) (PreH11 : (Pre x1 y1 x2 y2 )),
  (((out + (0 * sizeof(INT)))) # Int  |-> (x1 + retval ))
  **  (IntArray.undef_seg out 1 4 )
|--
  “ (retval = (Z.abs ((y1 - y2 )))) ”
  &&  “ (x1 = x2) ”
  &&  “ ((-100) <= x1) ”
  &&  “ (x1 <= 100) ”
  &&  “ ((-100) <= y1) ”
  &&  “ (y1 <= 100) ”
  &&  “ ((-100) <= x2) ”
  &&  “ (x2 <= 100) ”
  &&  “ ((-100) <= y2) ”
  &&  “ (y2 <= 100) ”
  &&  “ (Pre x1 y1 x2 y2 ) ”
  &&  (((out + (1 * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg out (1 + 1 ) 4 )
  **  (((out + (0 * sizeof(INT)))) # Int  |-> (x1 + retval ))
.

Definition solver_partial_solve_wit_4 :=
forall (x1: Z) (y1: Z) (x2: Z) (y2: Z) (out: Z) (retval: Z)  (PreH1 : (retval = (Z.abs ((y1 - y2 ))))) (PreH2 : (x1 = x2)) (PreH3 : ((-100) <= x1)) (PreH4 : (x1 <= 100)) (PreH5 : ((-100) <= y1)) (PreH6 : (y1 <= 100)) (PreH7 : ((-100) <= x2)) (PreH8 : (x2 <= 100)) (PreH9 : ((-100) <= y2)) (PreH10 : (y2 <= 100)) (PreH11 : (Pre x1 y1 x2 y2 )),
  (((out + (1 * sizeof(INT)))) # Int  |-> y1)
  **  (IntArray.undef_seg out (1 + 1 ) 4 )
  **  (((out + (0 * sizeof(INT)))) # Int  |-> (x1 + retval ))
|--
  “ (retval = (Z.abs ((y1 - y2 )))) ”
  &&  “ (x1 = x2) ”
  &&  “ ((-100) <= x1) ”
  &&  “ (x1 <= 100) ”
  &&  “ ((-100) <= y1) ”
  &&  “ (y1 <= 100) ”
  &&  “ ((-100) <= x2) ”
  &&  “ (x2 <= 100) ”
  &&  “ ((-100) <= y2) ”
  &&  “ (y2 <= 100) ”
  &&  “ (Pre x1 y1 x2 y2 ) ”
  &&  (((out + (2 * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_missing_i out 2 (1 + 1 ) 4 )
  **  (((out + (1 * sizeof(INT)))) # Int  |-> y1)
  **  (((out + (0 * sizeof(INT)))) # Int  |-> (x1 + retval ))
.

Definition solver_partial_solve_wit_5 :=
forall (x1: Z) (y1: Z) (x2: Z) (y2: Z) (out: Z) (retval: Z)  (PreH1 : (retval = (Z.abs ((y1 - y2 ))))) (PreH2 : (x1 = x2)) (PreH3 : ((-100) <= x1)) (PreH4 : (x1 <= 100)) (PreH5 : ((-100) <= y1)) (PreH6 : (y1 <= 100)) (PreH7 : ((-100) <= x2)) (PreH8 : (x2 <= 100)) (PreH9 : ((-100) <= y2)) (PreH10 : (y2 <= 100)) (PreH11 : (Pre x1 y1 x2 y2 )),
  (IntArray.undef_seg out ((1 + 1 ) + 1 ) 4 )
  **  (((out + (2 * sizeof(INT)))) # Int  |-> (x2 + retval ))
  **  (((out + (1 * sizeof(INT)))) # Int  |-> y1)
  **  (((out + (0 * sizeof(INT)))) # Int  |-> (x1 + retval ))
|--
  “ (retval = (Z.abs ((y1 - y2 )))) ”
  &&  “ (x1 = x2) ”
  &&  “ ((-100) <= x1) ”
  &&  “ (x1 <= 100) ”
  &&  “ ((-100) <= y1) ”
  &&  “ (y1 <= 100) ”
  &&  “ ((-100) <= x2) ”
  &&  “ (x2 <= 100) ”
  &&  “ ((-100) <= y2) ”
  &&  “ (y2 <= 100) ”
  &&  “ (Pre x1 y1 x2 y2 ) ”
  &&  (((out + (3 * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_missing_i out 3 ((1 + 1 ) + 1 ) 4 )
  **  (((out + (2 * sizeof(INT)))) # Int  |-> (x2 + retval ))
  **  (((out + (1 * sizeof(INT)))) # Int  |-> y1)
  **  (((out + (0 * sizeof(INT)))) # Int  |-> (x1 + retval ))
.

Definition solver_partial_solve_wit_6 :=
forall (x1: Z) (y1: Z) (x2: Z) (y2: Z) (out: Z)  (PreH1 : (y1 = y2)) (PreH2 : (x1 <> x2)) (PreH3 : ((-100) <= x1)) (PreH4 : (x1 <= 100)) (PreH5 : ((-100) <= y1)) (PreH6 : (y1 <= 100)) (PreH7 : ((-100) <= x2)) (PreH8 : (x2 <= 100)) (PreH9 : ((-100) <= y2)) (PreH10 : (y2 <= 100)) (PreH11 : (Pre x1 y1 x2 y2 )),
  (IntArray.undef_full out 4 )
|--
  “ ((-200) <= (x1 - x2 )) ”
  &&  “ ((x1 - x2 ) <= 200) ”
  &&  “ (y1 = y2) ”
  &&  “ (x1 <> x2) ”
  &&  “ ((-100) <= x1) ”
  &&  “ (x1 <= 100) ”
  &&  “ ((-100) <= y1) ”
  &&  “ (y1 <= 100) ”
  &&  “ ((-100) <= x2) ”
  &&  “ (x2 <= 100) ”
  &&  “ ((-100) <= y2) ”
  &&  “ (y2 <= 100) ”
  &&  “ (Pre x1 y1 x2 y2 ) ”
  &&  (IntArray.undef_full out 4 )
.

Definition solver_partial_solve_wit_7 :=
forall (x1: Z) (y1: Z) (x2: Z) (y2: Z) (out: Z) (retval: Z)  (PreH1 : (retval = (Z.abs ((x1 - x2 ))))) (PreH2 : (y1 = y2)) (PreH3 : (x1 <> x2)) (PreH4 : ((-100) <= x1)) (PreH5 : (x1 <= 100)) (PreH6 : ((-100) <= y1)) (PreH7 : (y1 <= 100)) (PreH8 : ((-100) <= x2)) (PreH9 : (x2 <= 100)) (PreH10 : ((-100) <= y2)) (PreH11 : (y2 <= 100)) (PreH12 : (Pre x1 y1 x2 y2 )),
  (IntArray.undef_full out 4 )
|--
  “ (retval = (Z.abs ((x1 - x2 )))) ”
  &&  “ (y1 = y2) ”
  &&  “ (x1 <> x2) ”
  &&  “ ((-100) <= x1) ”
  &&  “ (x1 <= 100) ”
  &&  “ ((-100) <= y1) ”
  &&  “ (y1 <= 100) ”
  &&  “ ((-100) <= x2) ”
  &&  “ (x2 <= 100) ”
  &&  “ ((-100) <= y2) ”
  &&  “ (y2 <= 100) ”
  &&  “ (Pre x1 y1 x2 y2 ) ”
  &&  (((out + (0 * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg out 1 4 )
.

Definition solver_partial_solve_wit_8 :=
forall (x1: Z) (y1: Z) (x2: Z) (y2: Z) (out: Z) (retval: Z)  (PreH1 : (retval = (Z.abs ((x1 - x2 ))))) (PreH2 : (y1 = y2)) (PreH3 : (x1 <> x2)) (PreH4 : ((-100) <= x1)) (PreH5 : (x1 <= 100)) (PreH6 : ((-100) <= y1)) (PreH7 : (y1 <= 100)) (PreH8 : ((-100) <= x2)) (PreH9 : (x2 <= 100)) (PreH10 : ((-100) <= y2)) (PreH11 : (y2 <= 100)) (PreH12 : (Pre x1 y1 x2 y2 )),
  (((out + (0 * sizeof(INT)))) # Int  |-> x1)
  **  (IntArray.undef_seg out 1 4 )
|--
  “ (retval = (Z.abs ((x1 - x2 )))) ”
  &&  “ (y1 = y2) ”
  &&  “ (x1 <> x2) ”
  &&  “ ((-100) <= x1) ”
  &&  “ (x1 <= 100) ”
  &&  “ ((-100) <= y1) ”
  &&  “ (y1 <= 100) ”
  &&  “ ((-100) <= x2) ”
  &&  “ (x2 <= 100) ”
  &&  “ ((-100) <= y2) ”
  &&  “ (y2 <= 100) ”
  &&  “ (Pre x1 y1 x2 y2 ) ”
  &&  (((out + (1 * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg out (1 + 1 ) 4 )
  **  (((out + (0 * sizeof(INT)))) # Int  |-> x1)
.

Definition solver_partial_solve_wit_9 :=
forall (x1: Z) (y1: Z) (x2: Z) (y2: Z) (out: Z) (retval: Z)  (PreH1 : (retval = (Z.abs ((x1 - x2 ))))) (PreH2 : (y1 = y2)) (PreH3 : (x1 <> x2)) (PreH4 : ((-100) <= x1)) (PreH5 : (x1 <= 100)) (PreH6 : ((-100) <= y1)) (PreH7 : (y1 <= 100)) (PreH8 : ((-100) <= x2)) (PreH9 : (x2 <= 100)) (PreH10 : ((-100) <= y2)) (PreH11 : (y2 <= 100)) (PreH12 : (Pre x1 y1 x2 y2 )),
  (((out + (1 * sizeof(INT)))) # Int  |-> (y1 + retval ))
  **  (IntArray.undef_seg out (1 + 1 ) 4 )
  **  (((out + (0 * sizeof(INT)))) # Int  |-> x1)
|--
  “ (retval = (Z.abs ((x1 - x2 )))) ”
  &&  “ (y1 = y2) ”
  &&  “ (x1 <> x2) ”
  &&  “ ((-100) <= x1) ”
  &&  “ (x1 <= 100) ”
  &&  “ ((-100) <= y1) ”
  &&  “ (y1 <= 100) ”
  &&  “ ((-100) <= x2) ”
  &&  “ (x2 <= 100) ”
  &&  “ ((-100) <= y2) ”
  &&  “ (y2 <= 100) ”
  &&  “ (Pre x1 y1 x2 y2 ) ”
  &&  (((out + (2 * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_missing_i out 2 (1 + 1 ) 4 )
  **  (((out + (1 * sizeof(INT)))) # Int  |-> (y1 + retval ))
  **  (((out + (0 * sizeof(INT)))) # Int  |-> x1)
.

Definition solver_partial_solve_wit_10 :=
forall (x1: Z) (y1: Z) (x2: Z) (y2: Z) (out: Z) (retval: Z)  (PreH1 : (retval = (Z.abs ((x1 - x2 ))))) (PreH2 : (y1 = y2)) (PreH3 : (x1 <> x2)) (PreH4 : ((-100) <= x1)) (PreH5 : (x1 <= 100)) (PreH6 : ((-100) <= y1)) (PreH7 : (y1 <= 100)) (PreH8 : ((-100) <= x2)) (PreH9 : (x2 <= 100)) (PreH10 : ((-100) <= y2)) (PreH11 : (y2 <= 100)) (PreH12 : (Pre x1 y1 x2 y2 )),
  (IntArray.undef_seg out ((1 + 1 ) + 1 ) 4 )
  **  (((out + (2 * sizeof(INT)))) # Int  |-> x2)
  **  (((out + (1 * sizeof(INT)))) # Int  |-> (y1 + retval ))
  **  (((out + (0 * sizeof(INT)))) # Int  |-> x1)
|--
  “ (retval = (Z.abs ((x1 - x2 )))) ”
  &&  “ (y1 = y2) ”
  &&  “ (x1 <> x2) ”
  &&  “ ((-100) <= x1) ”
  &&  “ (x1 <= 100) ”
  &&  “ ((-100) <= y1) ”
  &&  “ (y1 <= 100) ”
  &&  “ ((-100) <= x2) ”
  &&  “ (x2 <= 100) ”
  &&  “ ((-100) <= y2) ”
  &&  “ (y2 <= 100) ”
  &&  “ (Pre x1 y1 x2 y2 ) ”
  &&  (((out + (3 * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_missing_i out 3 ((1 + 1 ) + 1 ) 4 )
  **  (((out + (2 * sizeof(INT)))) # Int  |-> x2)
  **  (((out + (1 * sizeof(INT)))) # Int  |-> (y1 + retval ))
  **  (((out + (0 * sizeof(INT)))) # Int  |-> x1)
.

Definition solver_partial_solve_wit_11 :=
forall (x1: Z) (y1: Z) (x2: Z) (y2: Z) (out: Z)  (PreH1 : (y1 <> y2)) (PreH2 : (x1 <> x2)) (PreH3 : ((-100) <= x1)) (PreH4 : (x1 <= 100)) (PreH5 : ((-100) <= y1)) (PreH6 : (y1 <= 100)) (PreH7 : ((-100) <= x2)) (PreH8 : (x2 <= 100)) (PreH9 : ((-100) <= y2)) (PreH10 : (y2 <= 100)) (PreH11 : (Pre x1 y1 x2 y2 )),
  (IntArray.undef_full out 4 )
|--
  “ ((-200) <= (x1 - x2 )) ”
  &&  “ ((x1 - x2 ) <= 200) ”
  &&  “ (y1 <> y2) ”
  &&  “ (x1 <> x2) ”
  &&  “ ((-100) <= x1) ”
  &&  “ (x1 <= 100) ”
  &&  “ ((-100) <= y1) ”
  &&  “ (y1 <= 100) ”
  &&  “ ((-100) <= x2) ”
  &&  “ (x2 <= 100) ”
  &&  “ ((-100) <= y2) ”
  &&  “ (y2 <= 100) ”
  &&  “ (Pre x1 y1 x2 y2 ) ”
  &&  (IntArray.undef_full out 4 )
.

Definition solver_partial_solve_wit_12 :=
forall (x1: Z) (y1: Z) (x2: Z) (y2: Z) (out: Z) (retval: Z)  (PreH1 : (retval = (Z.abs ((x1 - x2 ))))) (PreH2 : (y1 <> y2)) (PreH3 : (x1 <> x2)) (PreH4 : ((-100) <= x1)) (PreH5 : (x1 <= 100)) (PreH6 : ((-100) <= y1)) (PreH7 : (y1 <= 100)) (PreH8 : ((-100) <= x2)) (PreH9 : (x2 <= 100)) (PreH10 : ((-100) <= y2)) (PreH11 : (y2 <= 100)) (PreH12 : (Pre x1 y1 x2 y2 )),
  (IntArray.undef_full out 4 )
|--
  “ ((-200) <= (y1 - y2 )) ”
  &&  “ ((y1 - y2 ) <= 200) ”
  &&  “ (retval = (Z.abs ((x1 - x2 )))) ”
  &&  “ (y1 <> y2) ”
  &&  “ (x1 <> x2) ”
  &&  “ ((-100) <= x1) ”
  &&  “ (x1 <= 100) ”
  &&  “ ((-100) <= y1) ”
  &&  “ (y1 <= 100) ”
  &&  “ ((-100) <= x2) ”
  &&  “ (x2 <= 100) ”
  &&  “ ((-100) <= y2) ”
  &&  “ (y2 <= 100) ”
  &&  “ (Pre x1 y1 x2 y2 ) ”
  &&  (IntArray.undef_full out 4 )
.

Definition solver_partial_solve_wit_13 :=
forall (x1: Z) (y1: Z) (x2: Z) (y2: Z) (out: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval = retval_2)) (PreH2 : (retval_2 = (Z.abs ((y1 - y2 ))))) (PreH3 : (retval = (Z.abs ((x1 - x2 ))))) (PreH4 : (y1 <> y2)) (PreH5 : (x1 <> x2)) (PreH6 : ((-100) <= x1)) (PreH7 : (x1 <= 100)) (PreH8 : ((-100) <= y1)) (PreH9 : (y1 <= 100)) (PreH10 : ((-100) <= x2)) (PreH11 : (x2 <= 100)) (PreH12 : ((-100) <= y2)) (PreH13 : (y2 <= 100)) (PreH14 : (Pre x1 y1 x2 y2 )),
  (IntArray.undef_full out 4 )
|--
  “ (retval = retval_2) ”
  &&  “ (retval_2 = (Z.abs ((y1 - y2 )))) ”
  &&  “ (retval = (Z.abs ((x1 - x2 )))) ”
  &&  “ (y1 <> y2) ”
  &&  “ (x1 <> x2) ”
  &&  “ ((-100) <= x1) ”
  &&  “ (x1 <= 100) ”
  &&  “ ((-100) <= y1) ”
  &&  “ (y1 <= 100) ”
  &&  “ ((-100) <= x2) ”
  &&  “ (x2 <= 100) ”
  &&  “ ((-100) <= y2) ”
  &&  “ (y2 <= 100) ”
  &&  “ (Pre x1 y1 x2 y2 ) ”
  &&  (((out + (0 * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg out 1 4 )
.

Definition solver_partial_solve_wit_14 :=
forall (x1: Z) (y1: Z) (x2: Z) (y2: Z) (out: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval = retval_2)) (PreH2 : (retval_2 = (Z.abs ((y1 - y2 ))))) (PreH3 : (retval = (Z.abs ((x1 - x2 ))))) (PreH4 : (y1 <> y2)) (PreH5 : (x1 <> x2)) (PreH6 : ((-100) <= x1)) (PreH7 : (x1 <= 100)) (PreH8 : ((-100) <= y1)) (PreH9 : (y1 <= 100)) (PreH10 : ((-100) <= x2)) (PreH11 : (x2 <= 100)) (PreH12 : ((-100) <= y2)) (PreH13 : (y2 <= 100)) (PreH14 : (Pre x1 y1 x2 y2 )),
  (((out + (0 * sizeof(INT)))) # Int  |-> x1)
  **  (IntArray.undef_seg out 1 4 )
|--
  “ (retval = retval_2) ”
  &&  “ (retval_2 = (Z.abs ((y1 - y2 )))) ”
  &&  “ (retval = (Z.abs ((x1 - x2 )))) ”
  &&  “ (y1 <> y2) ”
  &&  “ (x1 <> x2) ”
  &&  “ ((-100) <= x1) ”
  &&  “ (x1 <= 100) ”
  &&  “ ((-100) <= y1) ”
  &&  “ (y1 <= 100) ”
  &&  “ ((-100) <= x2) ”
  &&  “ (x2 <= 100) ”
  &&  “ ((-100) <= y2) ”
  &&  “ (y2 <= 100) ”
  &&  “ (Pre x1 y1 x2 y2 ) ”
  &&  (((out + (1 * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg out (1 + 1 ) 4 )
  **  (((out + (0 * sizeof(INT)))) # Int  |-> x1)
.

Definition solver_partial_solve_wit_15 :=
forall (x1: Z) (y1: Z) (x2: Z) (y2: Z) (out: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval = retval_2)) (PreH2 : (retval_2 = (Z.abs ((y1 - y2 ))))) (PreH3 : (retval = (Z.abs ((x1 - x2 ))))) (PreH4 : (y1 <> y2)) (PreH5 : (x1 <> x2)) (PreH6 : ((-100) <= x1)) (PreH7 : (x1 <= 100)) (PreH8 : ((-100) <= y1)) (PreH9 : (y1 <= 100)) (PreH10 : ((-100) <= x2)) (PreH11 : (x2 <= 100)) (PreH12 : ((-100) <= y2)) (PreH13 : (y2 <= 100)) (PreH14 : (Pre x1 y1 x2 y2 )),
  (((out + (1 * sizeof(INT)))) # Int  |-> y2)
  **  (IntArray.undef_seg out (1 + 1 ) 4 )
  **  (((out + (0 * sizeof(INT)))) # Int  |-> x1)
|--
  “ (retval = retval_2) ”
  &&  “ (retval_2 = (Z.abs ((y1 - y2 )))) ”
  &&  “ (retval = (Z.abs ((x1 - x2 )))) ”
  &&  “ (y1 <> y2) ”
  &&  “ (x1 <> x2) ”
  &&  “ ((-100) <= x1) ”
  &&  “ (x1 <= 100) ”
  &&  “ ((-100) <= y1) ”
  &&  “ (y1 <= 100) ”
  &&  “ ((-100) <= x2) ”
  &&  “ (x2 <= 100) ”
  &&  “ ((-100) <= y2) ”
  &&  “ (y2 <= 100) ”
  &&  “ (Pre x1 y1 x2 y2 ) ”
  &&  (((out + (2 * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_missing_i out 2 (1 + 1 ) 4 )
  **  (((out + (1 * sizeof(INT)))) # Int  |-> y2)
  **  (((out + (0 * sizeof(INT)))) # Int  |-> x1)
.

Definition solver_partial_solve_wit_16 :=
forall (x1: Z) (y1: Z) (x2: Z) (y2: Z) (out: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval = retval_2)) (PreH2 : (retval_2 = (Z.abs ((y1 - y2 ))))) (PreH3 : (retval = (Z.abs ((x1 - x2 ))))) (PreH4 : (y1 <> y2)) (PreH5 : (x1 <> x2)) (PreH6 : ((-100) <= x1)) (PreH7 : (x1 <= 100)) (PreH8 : ((-100) <= y1)) (PreH9 : (y1 <= 100)) (PreH10 : ((-100) <= x2)) (PreH11 : (x2 <= 100)) (PreH12 : ((-100) <= y2)) (PreH13 : (y2 <= 100)) (PreH14 : (Pre x1 y1 x2 y2 )),
  (IntArray.undef_seg out ((1 + 1 ) + 1 ) 4 )
  **  (((out + (2 * sizeof(INT)))) # Int  |-> x2)
  **  (((out + (1 * sizeof(INT)))) # Int  |-> y2)
  **  (((out + (0 * sizeof(INT)))) # Int  |-> x1)
|--
  “ (retval = retval_2) ”
  &&  “ (retval_2 = (Z.abs ((y1 - y2 )))) ”
  &&  “ (retval = (Z.abs ((x1 - x2 )))) ”
  &&  “ (y1 <> y2) ”
  &&  “ (x1 <> x2) ”
  &&  “ ((-100) <= x1) ”
  &&  “ (x1 <= 100) ”
  &&  “ ((-100) <= y1) ”
  &&  “ (y1 <= 100) ”
  &&  “ ((-100) <= x2) ”
  &&  “ (x2 <= 100) ”
  &&  “ ((-100) <= y2) ”
  &&  “ (y2 <= 100) ”
  &&  “ (Pre x1 y1 x2 y2 ) ”
  &&  (((out + (3 * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_missing_i out 3 ((1 + 1 ) + 1 ) 4 )
  **  (((out + (2 * sizeof(INT)))) # Int  |-> x2)
  **  (((out + (1 * sizeof(INT)))) # Int  |-> y2)
  **  (((out + (0 * sizeof(INT)))) # Int  |-> x1)
.

Module Type VC_Correct.


Axiom proof_of_iabs_safety_wit_1 : iabs_safety_wit_1.
Axiom proof_of_iabs_safety_wit_2 : iabs_safety_wit_2.
Axiom proof_of_iabs_return_wit_1 : iabs_return_wit_1.
Axiom proof_of_iabs_return_wit_2 : iabs_return_wit_2.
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
Axiom proof_of_solver_return_wit_1 : solver_return_wit_1.
Axiom proof_of_solver_return_wit_2 : solver_return_wit_2.
Axiom proof_of_solver_return_wit_3 : solver_return_wit_3.
Axiom proof_of_solver_return_wit_4 : solver_return_wit_4.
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

End VC_Correct.
