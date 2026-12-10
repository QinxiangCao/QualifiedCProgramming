From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P047_1582D_vupsen_pupsen_and_0_lib.
Local Open Scope sac.

Module Specs.
Module solver.
Definition default : naive_C_Rules.Spec ([ * i32; i32;  * i64], void)%ctype :=
  fun F =>
ALL (values: (@list Z)),
HoareFun ([ * i32; i32;  * i64], void)%ctype
  (fun '((_ as a), ((_ as n), (_ as b))) =>
  (“ (2 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((-10000) <= (Znth i values 0)) /\ ((Znth i values 0) <= 10000)) /\ ((Znth i values 0) <> 0))) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  (IntArray.full a n values )
  **  (Int64Array.undef_full b n )))
  (fun '((_ as a), ((_ as n), (_ as b))) (_ : unit) =>
  (EX (out: (@list Z)) ,
  “ (Spec values out ) ”
  &&  (IntArray.full a n values )
  **  (Int64Array.full b n out )))
  F.
End solver.
Module pair_fill.
Definition default : naive_C_Rules.Spec ([i64; i64;  * i64], void)%ctype :=
  fun F =>
HoareFun ([i64; i64;  * i64], void)%ctype
  (fun '((_ as a), ((_ as b), (_ as out))) =>
  (“ ((-10000) <= a) ”
  &&  “ (a <= 10000) ”
  &&  “ (a <> 0) ”
  &&  “ ((-10000) <= b) ”
  &&  “ (b <= 10000) ”
  &&  “ (b <> 0) ”
  &&  (Int64Array.undef_full out 2 )))
  (fun '((_ as a), ((_ as b), (_ as out))) (_ : unit) =>
  (EX (pair_out: (@list Z)) ,
  “ (OutputPrefix ((@cons Z) (a) (((@cons Z) (b) ((@nil Z))))) pair_out 0 ) ”
  &&  (Int64Array.full out 2 pair_out )))
  F.
End pair_fill.
Module gcdll.
Definition default : naive_C_Rules.Spec ([i64; i64], i64)%ctype :=
  fun F =>
HoareFun ([i64; i64], i64)%ctype
  (fun '((_ as a), (_ as b)) =>
  (“ (1 <= a) ”
  &&  “ (a <= 10000) ”
  &&  “ (1 <= b) ”
  &&  “ (b <= 10000) ”
  &&  emp))
  (fun '((_ as a), (_ as b)) retval =>
  (“ (retval = (GcdValue (a) (b))) ”
  &&  emp))
  F.
End gcdll.
Module llabs.
Definition default : naive_C_Rules.Spec ([i64], i64)%ctype :=
  fun F =>
HoareFun ([i64], i64)%ctype
  (fun x =>
  (“ ((-10000) <= x) ”
  &&  “ (x <= 10000) ”
  &&  emp))
  (fun x retval =>
  (“ (retval = (Z.abs (x))) ”
  &&  emp))
  F.
End llabs.
End Specs.

Module FnPtrSpec.
Module solver.
Definition default : Assertion :=
  func_ptr_spec ( &( "solver" ) ) Specs.solver.default.
End solver.
Module pair_fill.
Definition default : Assertion :=
  func_ptr_spec ( &( "pair_fill" ) ) Specs.pair_fill.default.
End pair_fill.
Module gcdll.
Definition default : Assertion :=
  func_ptr_spec ( &( "gcdll" ) ) Specs.gcdll.default.
End gcdll.
Module llabs.
Definition default : Assertion :=
  func_ptr_spec ( &( "llabs" ) ) Specs.llabs.default.
End llabs.
End FnPtrSpec.

(*----- Function llabs -----*)

Definition llabs_safety_wit_1 :=
forall (x: Z)  (PreH1 : (x < 0)) (PreH2 : ((-10000) <= x)) (PreH3 : (x <= 10000)),
  ((( &( "x" ) )) # Int64  |-> x)
|--
  “ (x <> (INT64_MIN)) ”
.

Definition llabs_safety_wit_2 :=
forall (x: Z)  (PreH1 : ((-10000) <= x)) (PreH2 : (x <= 10000)),
  ((( &( "x" ) )) # Int64  |-> x)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition llabs_return_wit_1 :=
(
forall (x: Z)  (PreH1 : (x < 0)) (PreH2 : ((-10000) <= x)) (PreH3 : (x <= 10000)),
  TT && emp 
|--
  “ ((-x) = (Z.abs (x))) ”
  &&  emp
) \/
(
forall (x: Z)  (PreH1 : (x < 0)) (PreH2 : ((-10000) <= x)) (PreH3 : (x <= 10000)),
  TT && emp 
|--
  “ ((-x) = (Z.abs (x))) ”
  &&  emp
).

Definition llabs_return_wit_1_split_goal_1 :=
forall (x: Z)  (PreH1 : (x < 0)) (PreH2 : ((-10000) <= x)) (PreH3 : (x <= 10000)),
  ((-x) = (Z.abs (x)))
.

Definition llabs_return_wit_2 :=
(
forall (x: Z)  (PreH1 : (x >= 0)) (PreH2 : ((-10000) <= x)) (PreH3 : (x <= 10000)),
  TT && emp 
|--
  “ (x = (Z.abs (x))) ”
  &&  emp
) \/
(
forall (x: Z)  (PreH1 : (x >= 0)) (PreH2 : ((-10000) <= x)) (PreH3 : (x <= 10000)),
  TT && emp 
|--
  “ (x = (Z.abs (x))) ”
  &&  emp
).

Definition llabs_return_wit_2_split_goal_1 :=
forall (x: Z)  (PreH1 : (x >= 0)) (PreH2 : ((-10000) <= x)) (PreH3 : (x <= 10000)),
  (x = (Z.abs (x)))
.

(*----- Function gcdll -----*)

Definition gcdll_safety_wit_1 :=
forall (a: Z) (b: Z) (a_2: Z) (b_2: Z)  (PreH1 : (1 <= a_2)) (PreH2 : (a_2 <= 10000)) (PreH3 : (0 <= b_2)) (PreH4 : (b_2 <= 10000)) (PreH5 : ((GcdValue (a_2) (b_2)) = (GcdValue (a) (b)))) (PreH6 : (b_2 <> 0)),
  ((( &( "r" ) )) # Int64  |->_)
  **  ((( &( "a" ) )) # Int64  |-> a_2)
  **  ((( &( "b" ) )) # Int64  |-> b_2)
|--
  “ ((a_2 <> (INT64_MIN)) \/ (b_2 <> (-1))) ”
  &&  “ (b_2 <> 0) ”
.

Definition gcdll_safety_wit_2 :=
forall (a: Z) (b: Z) (a_2: Z) (b_2: Z)  (PreH1 : (1 <= a_2)) (PreH2 : (a_2 <= 10000)) (PreH3 : (0 <= b_2)) (PreH4 : (b_2 <= 10000)) (PreH5 : ((GcdValue (a_2) (b_2)) = (GcdValue (a) (b)))) (PreH6 : (b_2 = 0)),
  ((( &( "a" ) )) # Int64  |-> a_2)
  **  ((( &( "b" ) )) # Int64  |-> b_2)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition gcdll_safety_wit_3 :=
forall (a: Z) (b: Z) (a_2: Z) (b_2: Z)  (PreH1 : (a_2 < 0)) (PreH2 : (1 <= a_2)) (PreH3 : (a_2 <= 10000)) (PreH4 : (0 <= b_2)) (PreH5 : (b_2 <= 10000)) (PreH6 : ((GcdValue (a_2) (b_2)) = (GcdValue (a) (b)))) (PreH7 : (b_2 = 0)),
  ((( &( "a" ) )) # Int64  |-> a_2)
  **  ((( &( "b" ) )) # Int64  |-> b_2)
|--
  “ False ”
.

Definition gcdll_entail_wit_1 :=
forall (a: Z) (b: Z)  (PreH1 : (1 <= a)) (PreH2 : (a <= 10000)) (PreH3 : (1 <= b)) (PreH4 : (b <= 10000)),
  TT && emp 
|--
  “ (1 <= a) ”
  &&  “ (a <= 10000) ”
  &&  “ (0 <= b) ”
  &&  “ (b <= 10000) ”
  &&  “ ((GcdValue (a) (b)) = (GcdValue (a) (b))) ”
  &&  emp
.

Definition gcdll_entail_wit_2 :=
(
forall (a: Z) (b: Z) (a_2: Z) (b_2: Z)  (PreH1 : (1 <= a_2)) (PreH2 : (a_2 <= 10000)) (PreH3 : (0 <= b_2)) (PreH4 : (b_2 <= 10000)) (PreH5 : ((GcdValue (a_2) (b_2)) = (GcdValue (a) (b)))) (PreH6 : (b_2 <> 0)),
  TT && emp 
|--
  “ (1 <= b_2) ”
  &&  “ (b_2 <= 10000) ”
  &&  “ (0 <= (a_2 % ( b_2 ) )) ”
  &&  “ ((a_2 % ( b_2 ) ) <= 10000) ”
  &&  “ ((GcdValue (b_2) ((a_2 % ( b_2 ) ))) = (GcdValue (a) (b))) ”
  &&  emp
) \/
(
forall (a: Z) (b: Z) (a_2: Z) (b_2: Z)  (PreH1 : (1 <= a_2)) (PreH2 : (a_2 <= 10000)) (PreH3 : (0 <= b_2)) (PreH4 : (b_2 <= 10000)) (PreH5 : ((GcdValue (a_2) (b_2)) = (GcdValue (a) (b)))) (PreH6 : (b_2 <> 0)),
  TT && emp 
|--
  “ ((GcdValue (b_2) ((a_2 % ( b_2 ) ))) = (GcdValue (a) (b))) ”
  &&  “ ((a_2 % ( b_2 ) ) <= 10000) ”
  &&  “ (0 <= (a_2 % ( b_2 ) )) ”
  &&  emp
).

Definition gcdll_entail_wit_2_split_goal_1 :=
forall (a: Z) (b: Z) (a_2: Z) (b_2: Z)  (PreH1 : (1 <= a_2)) (PreH2 : (a_2 <= 10000)) (PreH3 : (0 <= b_2)) (PreH4 : (b_2 <= 10000)) (PreH5 : ((GcdValue (a_2) (b_2)) = (GcdValue (a) (b)))) (PreH6 : (b_2 <> 0)),
  ((GcdValue (b_2) ((a_2 % ( b_2 ) ))) = (GcdValue (a) (b)))
.

Definition gcdll_entail_wit_2_split_goal_2 :=
forall (a: Z) (b: Z) (a_2: Z) (b_2: Z)  (PreH1 : (1 <= a_2)) (PreH2 : (a_2 <= 10000)) (PreH3 : (0 <= b_2)) (PreH4 : (b_2 <= 10000)) (PreH5 : ((GcdValue (a_2) (b_2)) = (GcdValue (a) (b)))) (PreH6 : (b_2 <> 0)),
  ((a_2 % ( b_2 ) ) <= 10000)
.

Definition gcdll_entail_wit_2_split_goal_3 :=
forall (a: Z) (b: Z) (a_2: Z) (b_2: Z)  (PreH1 : (1 <= a_2)) (PreH2 : (a_2 <= 10000)) (PreH3 : (0 <= b_2)) (PreH4 : (b_2 <= 10000)) (PreH5 : ((GcdValue (a_2) (b_2)) = (GcdValue (a) (b)))) (PreH6 : (b_2 <> 0)),
  (0 <= (a_2 % ( b_2 ) ))
.

Definition gcdll_return_wit_1 :=
(
forall (a: Z) (b: Z) (a_2: Z) (b_2: Z)  (PreH1 : (a_2 >= 0)) (PreH2 : (1 <= a_2)) (PreH3 : (a_2 <= 10000)) (PreH4 : (0 <= b_2)) (PreH5 : (b_2 <= 10000)) (PreH6 : ((GcdValue (a_2) (b_2)) = (GcdValue (a) (b)))) (PreH7 : (b_2 = 0)),
  TT && emp 
|--
  “ (a_2 = (GcdValue (a) (b))) ”
  &&  emp
) \/
(
forall (a: Z) (b: Z) (a_2: Z) (b_2: Z)  (PreH1 : (a_2 >= 0)) (PreH2 : (1 <= a_2)) (PreH3 : (a_2 <= 10000)) (PreH4 : (0 <= b_2)) (PreH5 : (b_2 <= 10000)) (PreH6 : ((GcdValue (a_2) (b_2)) = (GcdValue (a) (b)))) (PreH7 : (b_2 = 0)),
  TT && emp 
|--
  “ (a_2 = (GcdValue (a) (b))) ”
  &&  emp
).

Definition gcdll_return_wit_1_split_goal_1 :=
forall (a: Z) (b: Z) (a_2: Z) (b_2: Z)  (PreH1 : (a_2 >= 0)) (PreH2 : (1 <= a_2)) (PreH3 : (a_2 <= 10000)) (PreH4 : (0 <= b_2)) (PreH5 : (b_2 <= 10000)) (PreH6 : ((GcdValue (a_2) (b_2)) = (GcdValue (a) (b)))) (PreH7 : (b_2 = 0)),
  (a_2 = (GcdValue (a) (b)))
.

(*----- Function pair_fill -----*)

Definition pair_fill_safety_wit_1 :=
forall (a: Z) (b: Z) (out: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 = (GcdValue (retval) (retval_2)))) (PreH2 : (retval_2 = (Z.abs (b)))) (PreH3 : (retval = (Z.abs (a)))) (PreH4 : ((-10000) <= a)) (PreH5 : (a <= 10000)) (PreH6 : (a <> 0)) (PreH7 : ((-10000) <= b)) (PreH8 : (b <= 10000)) (PreH9 : (b <> 0)),
  ((( &( "g" ) )) # Int64  |-> retval_3)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (Int64Array.undef_full out 2 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition pair_fill_safety_wit_2 :=
(
forall (a: Z) (b: Z) (out: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 = (GcdValue (retval) (retval_2)))) (PreH2 : (retval_2 = (Z.abs (b)))) (PreH3 : (retval = (Z.abs (a)))) (PreH4 : ((-10000) <= a)) (PreH5 : (a <= 10000)) (PreH6 : (a <> 0)) (PreH7 : ((-10000) <= b)) (PreH8 : (b <= 10000)) (PreH9 : (b <> 0)),
  ((( &( "g" ) )) # Int64  |-> retval_3)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (Int64Array.undef_full out 2 )
|--
  “ ((b <> (INT64_MIN)) \/ (retval_3 <> (-1))) ”
  &&  “ (retval_3 <> 0) ”
) \/
(
forall (a: Z) (b: Z) (out: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 = (GcdValue (retval) (retval_2)))) (PreH2 : (retval_2 = (Z.abs (b)))) (PreH3 : (retval = (Z.abs (a)))) (PreH4 : ((-10000) <= a)) (PreH5 : (a <= 10000)) (PreH6 : (a <> 0)) (PreH7 : ((-10000) <= b)) (PreH8 : (b <= 10000)) (PreH9 : (b <> 0)),
  ((( &( "g" ) )) # Int64  |-> retval_3)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (Int64Array.undef_full out 2 )
|--
  “ ((b <> (INT64_MIN)) \/ (retval_3 <> (-1))) ”
  &&  “ (retval_3 <> 0) ”
).

Definition pair_fill_safety_wit_2_split_goal_1 :=
forall (a: Z) (b: Z) (out: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 = (GcdValue (retval) (retval_2)))) (PreH2 : (retval_2 = (Z.abs (b)))) (PreH3 : (retval = (Z.abs (a)))) (PreH4 : ((-10000) <= a)) (PreH5 : (a <= 10000)) (PreH6 : (a <> 0)) (PreH7 : ((-10000) <= b)) (PreH8 : (b <= 10000)) (PreH9 : (b <> 0)),
  ((( &( "g" ) )) # Int64  |-> retval_3)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (Int64Array.undef_full out 2 )
|--
  “ ((b <> (INT64_MIN)) \/ (retval_3 <> (-1))) ”
.

Definition pair_fill_safety_wit_2_split_goal_2 :=
forall (a: Z) (b: Z) (out: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 = (GcdValue (retval) (retval_2)))) (PreH2 : (retval_2 = (Z.abs (b)))) (PreH3 : (retval = (Z.abs (a)))) (PreH4 : ((-10000) <= a)) (PreH5 : (a <= 10000)) (PreH6 : (a <> 0)) (PreH7 : ((-10000) <= b)) (PreH8 : (b <= 10000)) (PreH9 : (b <> 0)),
  ((( &( "g" ) )) # Int64  |-> retval_3)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (Int64Array.undef_full out 2 )
|--
  “ (retval_3 <> 0) ”
.

Definition pair_fill_safety_wit_3 :=
forall (a: Z) (b: Z) (out: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 = (GcdValue (retval) (retval_2)))) (PreH2 : (retval_2 = (Z.abs (b)))) (PreH3 : (retval = (Z.abs (a)))) (PreH4 : ((-10000) <= a)) (PreH5 : (a <= 10000)) (PreH6 : (a <> 0)) (PreH7 : ((-10000) <= b)) (PreH8 : (b <= 10000)) (PreH9 : (b <> 0)),
  (((out + (0 * sizeof(INT64)))) # Int64  |-> (b ÷ retval_3 ))
  **  (Int64Array.undef_seg out 1 2 )
  **  ((( &( "g" ) )) # Int64  |-> retval_3)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition pair_fill_safety_wit_4 :=
(
forall (a: Z) (b: Z) (out: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 = (GcdValue (retval) (retval_2)))) (PreH2 : (retval_2 = (Z.abs (b)))) (PreH3 : (retval = (Z.abs (a)))) (PreH4 : ((-10000) <= a)) (PreH5 : (a <= 10000)) (PreH6 : (a <> 0)) (PreH7 : ((-10000) <= b)) (PreH8 : (b <= 10000)) (PreH9 : (b <> 0)),
  (((out + (0 * sizeof(INT64)))) # Int64  |-> (b ÷ retval_3 ))
  **  (Int64Array.undef_seg out 1 2 )
  **  ((( &( "g" ) )) # Int64  |-> retval_3)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ (((-a) <> (INT64_MIN)) \/ (retval_3 <> (-1))) ”
  &&  “ (retval_3 <> 0) ”
) \/
(
forall (a: Z) (b: Z) (out: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 = (GcdValue (retval) (retval_2)))) (PreH2 : (retval_2 = (Z.abs (b)))) (PreH3 : (retval = (Z.abs (a)))) (PreH4 : ((-10000) <= a)) (PreH5 : (a <= 10000)) (PreH6 : (a <> 0)) (PreH7 : ((-10000) <= b)) (PreH8 : (b <= 10000)) (PreH9 : (b <> 0)),
  (((out + (0 * sizeof(INT64)))) # Int64  |-> (b ÷ retval_3 ))
  **  (Int64Array.undef_seg out 1 2 )
  **  ((( &( "g" ) )) # Int64  |-> retval_3)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ (((-a) <> (INT64_MIN)) \/ (retval_3 <> (-1))) ”
  &&  “ (retval_3 <> 0) ”
).

Definition pair_fill_safety_wit_4_split_goal_1 :=
forall (a: Z) (b: Z) (out: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 = (GcdValue (retval) (retval_2)))) (PreH2 : (retval_2 = (Z.abs (b)))) (PreH3 : (retval = (Z.abs (a)))) (PreH4 : ((-10000) <= a)) (PreH5 : (a <= 10000)) (PreH6 : (a <> 0)) (PreH7 : ((-10000) <= b)) (PreH8 : (b <= 10000)) (PreH9 : (b <> 0)),
  (((out + (0 * sizeof(INT64)))) # Int64  |-> (b ÷ retval_3 ))
  **  (Int64Array.undef_seg out 1 2 )
  **  ((( &( "g" ) )) # Int64  |-> retval_3)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ (((-a) <> (INT64_MIN)) \/ (retval_3 <> (-1))) ”
.

Definition pair_fill_safety_wit_4_split_goal_2 :=
forall (a: Z) (b: Z) (out: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 = (GcdValue (retval) (retval_2)))) (PreH2 : (retval_2 = (Z.abs (b)))) (PreH3 : (retval = (Z.abs (a)))) (PreH4 : ((-10000) <= a)) (PreH5 : (a <= 10000)) (PreH6 : (a <> 0)) (PreH7 : ((-10000) <= b)) (PreH8 : (b <= 10000)) (PreH9 : (b <> 0)),
  (((out + (0 * sizeof(INT64)))) # Int64  |-> (b ÷ retval_3 ))
  **  (Int64Array.undef_seg out 1 2 )
  **  ((( &( "g" ) )) # Int64  |-> retval_3)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ (retval_3 <> 0) ”
.

Definition pair_fill_safety_wit_5 :=
forall (a: Z) (b: Z) (out: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 = (GcdValue (retval) (retval_2)))) (PreH2 : (retval_2 = (Z.abs (b)))) (PreH3 : (retval = (Z.abs (a)))) (PreH4 : ((-10000) <= a)) (PreH5 : (a <= 10000)) (PreH6 : (a <> 0)) (PreH7 : ((-10000) <= b)) (PreH8 : (b <= 10000)) (PreH9 : (b <> 0)),
  (((out + (0 * sizeof(INT64)))) # Int64  |-> (b ÷ retval_3 ))
  **  (Int64Array.undef_seg out 1 2 )
  **  ((( &( "g" ) )) # Int64  |-> retval_3)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ (a <> (INT64_MIN)) ”
.

Definition pair_fill_return_wit_1 :=
(
forall (a: Z) (b: Z) (out: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 = (GcdValue (retval) (retval_2)))) (PreH2 : (retval_2 = (Z.abs (b)))) (PreH3 : (retval = (Z.abs (a)))) (PreH4 : ((-10000) <= a)) (PreH5 : (a <= 10000)) (PreH6 : (a <> 0)) (PreH7 : ((-10000) <= b)) (PreH8 : (b <= 10000)) (PreH9 : (b <> 0)),
  (((out + (1 * sizeof(INT64)))) # Int64  |-> ((-a) ÷ retval_3 ))
  **  (((out + (0 * sizeof(INT64)))) # Int64  |-> (b ÷ retval_3 ))
|--
  EX (pair_out: (@list Z)) ,
  “ (OutputPrefix ((@cons Z) (a) (((@cons Z) (b) ((@nil Z))))) pair_out 0 ) ”
  &&  (Int64Array.full out 2 pair_out )
) \/
(
forall (a: Z) (b: Z) (out: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : ((b ÷ retval_3 ) <= INT64_MAX)) (PreH2 : (((-a) ÷ retval_3 ) <= INT64_MAX)) (PreH3 : ((b ÷ retval_3 ) >= INT64_MIN)) (PreH4 : (((-a) ÷ retval_3 ) >= INT64_MIN)) (PreH5 : (retval_3 = (GcdValue (retval) (retval_2)))) (PreH6 : (retval_2 = (Z.abs (b)))) (PreH7 : (retval = (Z.abs (a)))) (PreH8 : ((-10000) <= a)) (PreH9 : (a <= 10000)) (PreH10 : (a <> 0)) (PreH11 : ((-10000) <= b)) (PreH12 : (b <= 10000)) (PreH13 : (b <> 0)),
  (((out + (1 * sizeof(INT64)))) # Int64  |-> ((-a) ÷ retval_3 ))
  **  (((out + (0 * sizeof(INT64)))) # Int64  |-> (b ÷ retval_3 ))
|--
  EX (pair_out: (@list Z)) ,
  “ (OutputPrefix ((@cons Z) (a) (((@cons Z) (b) ((@nil Z))))) pair_out 0 ) ”
  &&  (Int64Array.full out 2 pair_out )
).

Definition pair_fill_partial_solve_wit_1 :=
forall (a: Z) (b: Z) (out: Z)  (PreH1 : ((-10000) <= a)) (PreH2 : (a <= 10000)) (PreH3 : (a <> 0)) (PreH4 : ((-10000) <= b)) (PreH5 : (b <= 10000)) (PreH6 : (b <> 0)),
  (Int64Array.undef_full out 2 )
|--
  “ ((-10000) <= a) ”
  &&  “ (a <= 10000) ”
  &&  “ ((-10000) <= a) ”
  &&  “ (a <= 10000) ”
  &&  “ (a <> 0) ”
  &&  “ ((-10000) <= b) ”
  &&  “ (b <= 10000) ”
  &&  “ (b <> 0) ”
  &&  (Int64Array.undef_full out 2 )
.

Definition pair_fill_partial_solve_wit_2 :=
forall (a: Z) (b: Z) (out: Z) (retval: Z)  (PreH1 : (retval = (Z.abs (a)))) (PreH2 : ((-10000) <= a)) (PreH3 : (a <= 10000)) (PreH4 : (a <> 0)) (PreH5 : ((-10000) <= b)) (PreH6 : (b <= 10000)) (PreH7 : (b <> 0)),
  (Int64Array.undef_full out 2 )
|--
  “ ((-10000) <= b) ”
  &&  “ (b <= 10000) ”
  &&  “ (retval = (Z.abs (a))) ”
  &&  “ ((-10000) <= a) ”
  &&  “ (a <= 10000) ”
  &&  “ (a <> 0) ”
  &&  “ ((-10000) <= b) ”
  &&  “ (b <= 10000) ”
  &&  “ (b <> 0) ”
  &&  (Int64Array.undef_full out 2 )
.

Definition pair_fill_partial_solve_wit_3_pure :=
(
forall (a: Z) (b: Z) (out: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (Z.abs (b)))) (PreH2 : (retval = (Z.abs (a)))) (PreH3 : ((-10000) <= a)) (PreH4 : (a <= 10000)) (PreH5 : (a <> 0)) (PreH6 : ((-10000) <= b)) (PreH7 : (b <= 10000)) (PreH8 : (b <> 0)),
  ((( &( "g" ) )) # Int64  |->_)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (Int64Array.undef_full out 2 )
|--
  “ (retval_2 <= 10000) ”
  &&  “ (1 <= retval_2) ”
  &&  “ (retval <= 10000) ”
  &&  “ (1 <= retval) ”
) \/
(
forall (a: Z) (b: Z) (out: Z) (retval: Z) (retval_2: Z)  (PreH1 : (b <= INT64_MAX)) (PreH2 : (a <= INT64_MAX)) (PreH3 : (b >= INT64_MIN)) (PreH4 : (a >= INT64_MIN)) (PreH5 : (retval_2 = (Z.abs (b)))) (PreH6 : (retval = (Z.abs (a)))) (PreH7 : ((-10000) <= a)) (PreH8 : (a <= 10000)) (PreH9 : (a <> 0)) (PreH10 : ((-10000) <= b)) (PreH11 : (b <= 10000)) (PreH12 : (b <> 0)),
  ((( &( "g" ) )) # Int64  |->_)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (Int64Array.undef_full out 2 )
|--
  “ (1 <= retval) ”
  &&  “ (retval <= 10000) ”
  &&  “ (1 <= retval_2) ”
  &&  “ (retval_2 <= 10000) ”
).

Definition pair_fill_partial_solve_wit_3_pure_split_goal_1 :=
forall (a: Z) (b: Z) (out: Z) (retval: Z) (retval_2: Z)  (PreH1 : (b <= INT64_MAX)) (PreH2 : (a <= INT64_MAX)) (PreH3 : (b >= INT64_MIN)) (PreH4 : (a >= INT64_MIN)) (PreH5 : (retval_2 = (Z.abs (b)))) (PreH6 : (retval = (Z.abs (a)))) (PreH7 : ((-10000) <= a)) (PreH8 : (a <= 10000)) (PreH9 : (a <> 0)) (PreH10 : ((-10000) <= b)) (PreH11 : (b <= 10000)) (PreH12 : (b <> 0)),
  ((( &( "g" ) )) # Int64  |->_)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (Int64Array.undef_full out 2 )
|--
  “ (1 <= retval) ”
.

Definition pair_fill_partial_solve_wit_3_pure_split_goal_2 :=
forall (a: Z) (b: Z) (out: Z) (retval: Z) (retval_2: Z)  (PreH1 : (b <= INT64_MAX)) (PreH2 : (a <= INT64_MAX)) (PreH3 : (b >= INT64_MIN)) (PreH4 : (a >= INT64_MIN)) (PreH5 : (retval_2 = (Z.abs (b)))) (PreH6 : (retval = (Z.abs (a)))) (PreH7 : ((-10000) <= a)) (PreH8 : (a <= 10000)) (PreH9 : (a <> 0)) (PreH10 : ((-10000) <= b)) (PreH11 : (b <= 10000)) (PreH12 : (b <> 0)),
  ((( &( "g" ) )) # Int64  |->_)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (Int64Array.undef_full out 2 )
|--
  “ (retval <= 10000) ”
.

Definition pair_fill_partial_solve_wit_3_pure_split_goal_3 :=
forall (a: Z) (b: Z) (out: Z) (retval: Z) (retval_2: Z)  (PreH1 : (b <= INT64_MAX)) (PreH2 : (a <= INT64_MAX)) (PreH3 : (b >= INT64_MIN)) (PreH4 : (a >= INT64_MIN)) (PreH5 : (retval_2 = (Z.abs (b)))) (PreH6 : (retval = (Z.abs (a)))) (PreH7 : ((-10000) <= a)) (PreH8 : (a <= 10000)) (PreH9 : (a <> 0)) (PreH10 : ((-10000) <= b)) (PreH11 : (b <= 10000)) (PreH12 : (b <> 0)),
  ((( &( "g" ) )) # Int64  |->_)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (Int64Array.undef_full out 2 )
|--
  “ (1 <= retval_2) ”
.

Definition pair_fill_partial_solve_wit_3_pure_split_goal_4 :=
forall (a: Z) (b: Z) (out: Z) (retval: Z) (retval_2: Z)  (PreH1 : (b <= INT64_MAX)) (PreH2 : (a <= INT64_MAX)) (PreH3 : (b >= INT64_MIN)) (PreH4 : (a >= INT64_MIN)) (PreH5 : (retval_2 = (Z.abs (b)))) (PreH6 : (retval = (Z.abs (a)))) (PreH7 : ((-10000) <= a)) (PreH8 : (a <= 10000)) (PreH9 : (a <> 0)) (PreH10 : ((-10000) <= b)) (PreH11 : (b <= 10000)) (PreH12 : (b <> 0)),
  ((( &( "g" ) )) # Int64  |->_)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (Int64Array.undef_full out 2 )
|--
  “ (retval_2 <= 10000) ”
.

Definition pair_fill_partial_solve_wit_3_aux :=
forall (a: Z) (b: Z) (out: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (Z.abs (b)))) (PreH2 : (retval = (Z.abs (a)))) (PreH3 : ((-10000) <= a)) (PreH4 : (a <= 10000)) (PreH5 : (a <> 0)) (PreH6 : ((-10000) <= b)) (PreH7 : (b <= 10000)) (PreH8 : (b <> 0)),
  (Int64Array.undef_full out 2 )
|--
  “ (1 <= retval) ”
  &&  “ (retval <= 10000) ”
  &&  “ (1 <= retval_2) ”
  &&  “ (retval_2 <= 10000) ”
  &&  “ (retval_2 = (Z.abs (b))) ”
  &&  “ (retval = (Z.abs (a))) ”
  &&  “ ((-10000) <= a) ”
  &&  “ (a <= 10000) ”
  &&  “ (a <> 0) ”
  &&  “ ((-10000) <= b) ”
  &&  “ (b <= 10000) ”
  &&  “ (b <> 0) ”
  &&  (Int64Array.undef_full out 2 )
.

Definition pair_fill_partial_solve_wit_3 := pair_fill_partial_solve_wit_3_pure -> pair_fill_partial_solve_wit_3_aux.

Definition pair_fill_partial_solve_wit_4 :=
forall (a: Z) (b: Z) (out: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 = (GcdValue (retval) (retval_2)))) (PreH2 : (retval_2 = (Z.abs (b)))) (PreH3 : (retval = (Z.abs (a)))) (PreH4 : ((-10000) <= a)) (PreH5 : (a <= 10000)) (PreH6 : (a <> 0)) (PreH7 : ((-10000) <= b)) (PreH8 : (b <= 10000)) (PreH9 : (b <> 0)),
  (Int64Array.undef_full out 2 )
|--
  “ (retval_3 = (GcdValue (retval) (retval_2))) ”
  &&  “ (retval_2 = (Z.abs (b))) ”
  &&  “ (retval = (Z.abs (a))) ”
  &&  “ ((-10000) <= a) ”
  &&  “ (a <= 10000) ”
  &&  “ (a <> 0) ”
  &&  “ ((-10000) <= b) ”
  &&  “ (b <= 10000) ”
  &&  “ (b <> 0) ”
  &&  (((out + (0 * sizeof(INT64)))) # Int64  |->_)
  **  (Int64Array.undef_seg out 1 2 )
.

Definition pair_fill_partial_solve_wit_5 :=
forall (a: Z) (b: Z) (out: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 = (GcdValue (retval) (retval_2)))) (PreH2 : (retval_2 = (Z.abs (b)))) (PreH3 : (retval = (Z.abs (a)))) (PreH4 : ((-10000) <= a)) (PreH5 : (a <= 10000)) (PreH6 : (a <> 0)) (PreH7 : ((-10000) <= b)) (PreH8 : (b <= 10000)) (PreH9 : (b <> 0)),
  (((out + (0 * sizeof(INT64)))) # Int64  |-> (b ÷ retval_3 ))
  **  (Int64Array.undef_seg out 1 2 )
|--
  “ (retval_3 = (GcdValue (retval) (retval_2))) ”
  &&  “ (retval_2 = (Z.abs (b))) ”
  &&  “ (retval = (Z.abs (a))) ”
  &&  “ ((-10000) <= a) ”
  &&  “ (a <= 10000) ”
  &&  “ (a <> 0) ”
  &&  “ ((-10000) <= b) ”
  &&  “ (b <= 10000) ”
  &&  “ (b <> 0) ”
  &&  (((out + (1 * sizeof(INT64)))) # Int64  |->_)
  **  (((out + (0 * sizeof(INT64)))) # Int64  |-> (b ÷ retval_3 ))
.

(*----- Function solver -----*)

Definition solver_safety_wit_1 :=
forall (values: (@list Z)) (a: Z) (n: Z) (b: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 100000)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((-10000) <= (Znth i values 0)) /\ ((Znth i values 0) <= 10000)) /\ ((Znth i values 0) <> 0)))) (PreH4 : (n = ((@Zlength Z) (values)))),
  ((( &( "start" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  (IntArray.full a n values )
  **  (Int64Array.undef_full b n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_2 :=
forall (values: (@list Z)) (a: Z) (n: Z) (b: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 100000)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((-10000) <= (Znth i values 0)) /\ ((Znth i values 0) <= 10000)) /\ ((Znth i values 0) <> 0)))) (PreH4 : (n = ((@Zlength Z) (values)))),
  ((( &( "start" ) )) # Int  |-> 0)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  (IntArray.full a n values )
  **  (Int64Array.undef_full b n )
|--
  “ ((n <> (INT_MIN)) \/ (2 <> (-1))) ”
  &&  “ (2 <> 0) ”
.

Definition solver_safety_wit_3 :=
forall (values: (@list Z)) (a: Z) (n: Z) (b: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 100000)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((-10000) <= (Znth i values 0)) /\ ((Znth i values 0) <= 10000)) /\ ((Znth i values 0) <> 0)))) (PreH4 : (n = ((@Zlength Z) (values)))),
  ((( &( "start" ) )) # Int  |-> 0)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  (IntArray.full a n values )
  **  (Int64Array.undef_full b n )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_4 :=
forall (values: (@list Z)) (a: Z) (n: Z) (b: Z)  (PreH1 : (3 <= n)) (PreH2 : (0 <= INT_MAX)) (PreH3 : (0 >= INT_MIN)) (PreH4 : (2 <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((-10000) <= (Znth i values 0)) /\ ((Znth i values 0) <= 10000)) /\ ((Znth i values 0) <> 0)))) (PreH7 : (n = ((@Zlength Z) (values)))) (PreH8 : ((n % ( 2 ) ) <> 0)),
  ((( &( "z" ) )) # Int64  |->_)
  **  (IntArray.full a n values )
  **  ((( &( "y" ) )) # Int64  |-> (Znth 1 values 0))
  **  ((( &( "x" ) )) # Int64  |-> (Znth 0 values 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "start" ) )) # Int  |-> 0)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  (Int64Array.undef_full b n )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_5 :=
forall (values: (@list Z)) (a: Z) (n: Z) (b: Z)  (PreH1 : (3 <= n)) (PreH2 : (0 <= INT_MAX)) (PreH3 : (0 >= INT_MIN)) (PreH4 : (2 <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((-10000) <= (Znth i values 0)) /\ ((Znth i values 0) <= 10000)) /\ ((Znth i values 0) <> 0)))) (PreH7 : (n = ((@Zlength Z) (values)))) (PreH8 : ((n % ( 2 ) ) <> 0)),
  ((( &( "y" ) )) # Int64  |->_)
  **  (IntArray.full a n values )
  **  ((( &( "x" ) )) # Int64  |-> (Znth 0 values 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "start" ) )) # Int  |-> 0)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  (Int64Array.undef_full b n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_6 :=
forall (values: (@list Z)) (a: Z) (n: Z) (b: Z)  (PreH1 : (3 <= n)) (PreH2 : (0 <= INT_MAX)) (PreH3 : (0 >= INT_MIN)) (PreH4 : (2 <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((-10000) <= (Znth i values 0)) /\ ((Znth i values 0) <= 10000)) /\ ((Znth i values 0) <> 0)))) (PreH7 : (n = ((@Zlength Z) (values)))) (PreH8 : ((n % ( 2 ) ) <> 0)),
  ((( &( "x" ) )) # Int64  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "start" ) )) # Int  |-> 0)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  (IntArray.full a n values )
  **  (Int64Array.undef_full b n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_7 :=
forall (values: (@list Z)) (a: Z) (n: Z) (b: Z)  (PreH1 : (3 <= n)) (PreH2 : (0 <= INT_MAX)) (PreH3 : (0 >= INT_MIN)) (PreH4 : (2 <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((-10000) <= (Znth i values 0)) /\ ((Znth i values 0) <= 10000)) /\ ((Znth i values 0) <> 0)))) (PreH7 : (n = ((@Zlength Z) (values)))) (PreH8 : ((n % ( 2 ) ) <> 0)),
  (IntArray.full a n values )
  **  ((( &( "z" ) )) # Int64  |-> (Znth 2 values 0))
  **  ((( &( "y" ) )) # Int64  |-> (Znth 1 values 0))
  **  ((( &( "x" ) )) # Int64  |-> (Znth 0 values 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "start" ) )) # Int  |-> 0)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  (Int64Array.undef_full b n )
|--
  “ (((Znth 0 values 0) + (Znth 1 values 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth 0 values 0) + (Znth 1 values 0) )) ”
.

Definition solver_safety_wit_8 :=
forall (values: (@list Z)) (a: Z) (n: Z) (b: Z)  (PreH1 : (3 <= n)) (PreH2 : (0 <= INT_MAX)) (PreH3 : (0 >= INT_MIN)) (PreH4 : (2 <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((-10000) <= (Znth i values 0)) /\ ((Znth i values 0) <= 10000)) /\ ((Znth i values 0) <> 0)))) (PreH7 : (n = ((@Zlength Z) (values)))) (PreH8 : ((n % ( 2 ) ) <> 0)),
  (IntArray.full a n values )
  **  ((( &( "z" ) )) # Int64  |-> (Znth 2 values 0))
  **  ((( &( "y" ) )) # Int64  |-> (Znth 1 values 0))
  **  ((( &( "x" ) )) # Int64  |-> (Znth 0 values 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "start" ) )) # Int  |-> 0)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  (Int64Array.undef_full b n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_9 :=
forall (values: (@list Z)) (a: Z) (n: Z) (b: Z)  (PreH1 : (((Znth 0 values 0) + (Znth 1 values 0) ) <> 0)) (PreH2 : (3 <= n)) (PreH3 : (0 <= INT_MAX)) (PreH4 : (0 >= INT_MIN)) (PreH5 : (2 <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((-10000) <= (Znth i values 0)) /\ ((Znth i values 0) <= 10000)) /\ ((Znth i values 0) <> 0)))) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : ((n % ( 2 ) ) <> 0)),
  (IntArray.full a n values )
  **  ((( &( "z" ) )) # Int64  |-> (Znth 2 values 0))
  **  ((( &( "y" ) )) # Int64  |-> (Znth 1 values 0))
  **  ((( &( "x" ) )) # Int64  |-> (Znth 0 values 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "start" ) )) # Int  |-> 0)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  (Int64Array.undef_full b n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_10 :=
forall (values: (@list Z)) (a: Z) (n: Z) (b: Z)  (PreH1 : (((Znth 0 values 0) + (Znth 1 values 0) ) <> 0)) (PreH2 : (3 <= n)) (PreH3 : (0 <= INT_MAX)) (PreH4 : (0 >= INT_MIN)) (PreH5 : (2 <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((-10000) <= (Znth i values 0)) /\ ((Znth i values 0) <= 10000)) /\ ((Znth i values 0) <> 0)))) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : ((n % ( 2 ) ) <> 0)),
  (((b + (0 * sizeof(INT64)))) # Int64  |-> (Znth 2 values 0))
  **  (Int64Array.undef_seg b 1 n )
  **  (IntArray.full a n values )
  **  ((( &( "z" ) )) # Int64  |-> (Znth 2 values 0))
  **  ((( &( "y" ) )) # Int64  |-> (Znth 1 values 0))
  **  ((( &( "x" ) )) # Int64  |-> (Znth 0 values 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "start" ) )) # Int  |-> 0)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_11 :=
forall (values: (@list Z)) (a: Z) (n: Z) (b: Z)  (PreH1 : (((Znth 0 values 0) + (Znth 1 values 0) ) <> 0)) (PreH2 : (3 <= n)) (PreH3 : (0 <= INT_MAX)) (PreH4 : (0 >= INT_MIN)) (PreH5 : (2 <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((-10000) <= (Znth i values 0)) /\ ((Znth i values 0) <= 10000)) /\ ((Znth i values 0) <> 0)))) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : ((n % ( 2 ) ) <> 0)),
  (((b + (1 * sizeof(INT64)))) # Int64  |-> (Znth 2 values 0))
  **  (Int64Array.undef_seg b (1 + 1 ) n )
  **  (((b + (0 * sizeof(INT64)))) # Int64  |-> (Znth 2 values 0))
  **  (IntArray.full a n values )
  **  ((( &( "z" ) )) # Int64  |-> (Znth 2 values 0))
  **  ((( &( "y" ) )) # Int64  |-> (Znth 1 values 0))
  **  ((( &( "x" ) )) # Int64  |-> (Znth 0 values 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "start" ) )) # Int  |-> 0)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_12 :=
forall (values: (@list Z)) (a: Z) (n: Z) (b: Z)  (PreH1 : (((Znth 0 values 0) + (Znth 1 values 0) ) <> 0)) (PreH2 : (3 <= n)) (PreH3 : (0 <= INT_MAX)) (PreH4 : (0 >= INT_MIN)) (PreH5 : (2 <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((-10000) <= (Znth i values 0)) /\ ((Znth i values 0) <= 10000)) /\ ((Znth i values 0) <> 0)))) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : ((n % ( 2 ) ) <> 0)),
  (((b + (1 * sizeof(INT64)))) # Int64  |-> (Znth 2 values 0))
  **  (Int64Array.undef_seg b (1 + 1 ) n )
  **  (((b + (0 * sizeof(INT64)))) # Int64  |-> (Znth 2 values 0))
  **  (IntArray.full a n values )
  **  ((( &( "z" ) )) # Int64  |-> (Znth 2 values 0))
  **  ((( &( "y" ) )) # Int64  |-> (Znth 1 values 0))
  **  ((( &( "x" ) )) # Int64  |-> (Znth 0 values 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "start" ) )) # Int  |-> 0)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
|--
  “ (((Znth 0 values 0) + (Znth 1 values 0) ) <> (INT64_MIN)) ”
.

Definition solver_safety_wit_13 :=
forall (values: (@list Z)) (a: Z) (n: Z) (b: Z)  (PreH1 : (((Znth 0 values 0) + (Znth 1 values 0) ) <> 0)) (PreH2 : (3 <= n)) (PreH3 : (0 <= INT_MAX)) (PreH4 : (0 >= INT_MIN)) (PreH5 : (2 <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((-10000) <= (Znth i values 0)) /\ ((Znth i values 0) <= 10000)) /\ ((Znth i values 0) <> 0)))) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : ((n % ( 2 ) ) <> 0)),
  (((b + (1 * sizeof(INT64)))) # Int64  |-> (Znth 2 values 0))
  **  (Int64Array.undef_seg b (1 + 1 ) n )
  **  (((b + (0 * sizeof(INT64)))) # Int64  |-> (Znth 2 values 0))
  **  (IntArray.full a n values )
  **  ((( &( "z" ) )) # Int64  |-> (Znth 2 values 0))
  **  ((( &( "y" ) )) # Int64  |-> (Znth 1 values 0))
  **  ((( &( "x" ) )) # Int64  |-> (Znth 0 values 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "start" ) )) # Int  |-> 0)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
|--
  “ (((Znth 0 values 0) + (Znth 1 values 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth 0 values 0) + (Znth 1 values 0) )) ”
.

Definition solver_safety_wit_14 :=
forall (values: (@list Z)) (a: Z) (n: Z) (b: Z)  (PreH1 : (((Znth 0 values 0) + (Znth 1 values 0) ) = 0)) (PreH2 : (3 <= n)) (PreH3 : (0 <= INT_MAX)) (PreH4 : (0 >= INT_MIN)) (PreH5 : (2 <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((-10000) <= (Znth i values 0)) /\ ((Znth i values 0) <= 10000)) /\ ((Znth i values 0) <> 0)))) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : ((n % ( 2 ) ) <> 0)),
  (IntArray.full a n values )
  **  ((( &( "z" ) )) # Int64  |-> (Znth 2 values 0))
  **  ((( &( "y" ) )) # Int64  |-> (Znth 1 values 0))
  **  ((( &( "x" ) )) # Int64  |-> (Znth 0 values 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "start" ) )) # Int  |-> 0)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  (Int64Array.undef_full b n )
|--
  “ (((Znth 0 values 0) + (Znth 2 values 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth 0 values 0) + (Znth 2 values 0) )) ”
.

Definition solver_safety_wit_15 :=
forall (values: (@list Z)) (a: Z) (n: Z) (b: Z)  (PreH1 : (((Znth 0 values 0) + (Znth 1 values 0) ) = 0)) (PreH2 : (3 <= n)) (PreH3 : (0 <= INT_MAX)) (PreH4 : (0 >= INT_MIN)) (PreH5 : (2 <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((-10000) <= (Znth i values 0)) /\ ((Znth i values 0) <= 10000)) /\ ((Znth i values 0) <> 0)))) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : ((n % ( 2 ) ) <> 0)),
  (IntArray.full a n values )
  **  ((( &( "z" ) )) # Int64  |-> (Znth 2 values 0))
  **  ((( &( "y" ) )) # Int64  |-> (Znth 1 values 0))
  **  ((( &( "x" ) )) # Int64  |-> (Znth 0 values 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "start" ) )) # Int  |-> 0)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  (Int64Array.undef_full b n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_16 :=
forall (values: (@list Z)) (a: Z) (n: Z) (b: Z)  (PreH1 : (((Znth 0 values 0) + (Znth 2 values 0) ) <> 0)) (PreH2 : (((Znth 0 values 0) + (Znth 1 values 0) ) = 0)) (PreH3 : (3 <= n)) (PreH4 : (0 <= INT_MAX)) (PreH5 : (0 >= INT_MIN)) (PreH6 : (2 <= n)) (PreH7 : (n <= 100000)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((-10000) <= (Znth i values 0)) /\ ((Znth i values 0) <= 10000)) /\ ((Znth i values 0) <> 0)))) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : ((n % ( 2 ) ) <> 0)),
  (IntArray.full a n values )
  **  ((( &( "z" ) )) # Int64  |-> (Znth 2 values 0))
  **  ((( &( "y" ) )) # Int64  |-> (Znth 1 values 0))
  **  ((( &( "x" ) )) # Int64  |-> (Znth 0 values 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "start" ) )) # Int  |-> 0)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  (Int64Array.undef_full b n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_17 :=
forall (values: (@list Z)) (a: Z) (n: Z) (b: Z)  (PreH1 : (((Znth 0 values 0) + (Znth 2 values 0) ) <> 0)) (PreH2 : (((Znth 0 values 0) + (Znth 1 values 0) ) = 0)) (PreH3 : (3 <= n)) (PreH4 : (0 <= INT_MAX)) (PreH5 : (0 >= INT_MIN)) (PreH6 : (2 <= n)) (PreH7 : (n <= 100000)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((-10000) <= (Znth i values 0)) /\ ((Znth i values 0) <= 10000)) /\ ((Znth i values 0) <> 0)))) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : ((n % ( 2 ) ) <> 0)),
  (((b + (0 * sizeof(INT64)))) # Int64  |-> (Znth 1 values 0))
  **  (Int64Array.undef_seg b 1 n )
  **  (IntArray.full a n values )
  **  ((( &( "z" ) )) # Int64  |-> (Znth 2 values 0))
  **  ((( &( "y" ) )) # Int64  |-> (Znth 1 values 0))
  **  ((( &( "x" ) )) # Int64  |-> (Znth 0 values 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "start" ) )) # Int  |-> 0)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_18 :=
forall (values: (@list Z)) (a: Z) (n: Z) (b: Z) (start: Z) (x: Z) (y: Z) (z: Z)  (PreH1 : (start = 0)) (PreH2 : (3 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : ((n % ( 2 ) ) <> 0)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((-10000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 10000)) /\ ((Znth j values 0) <> 0)))) (PreH7 : (x = (Znth 0 values 0))) (PreH8 : (y = (Znth 1 values 0))) (PreH9 : (z = (Znth 2 values 0))) (PreH10 : ((x + y ) = 0)) (PreH11 : ((x + z ) <> 0)),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "y" ) )) # Int64  |-> y)
  **  ((( &( "z" ) )) # Int64  |-> z)
  **  (IntArray.full a n values )
  **  (Int64Array.seg b 0 1 ((@cons Z) (y) ((@nil Z))) )
  **  (Int64Array.undef_seg b 1 2 )
  **  (Int64Array.seg b 2 3 ((@cons Z) (y) ((@nil Z))) )
  **  (Int64Array.undef_seg b 3 n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_19 :=
(
forall (values: (@list Z)) (a: Z) (n: Z) (b: Z) (start: Z) (x: Z) (y: Z) (z: Z)  (PreH1 : (start = 0)) (PreH2 : (3 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : ((n % ( 2 ) ) <> 0)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((-10000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 10000)) /\ ((Znth j values 0) <> 0)))) (PreH7 : (x = (Znth 0 values 0))) (PreH8 : (y = (Znth 1 values 0))) (PreH9 : (z = (Znth 2 values 0))) (PreH10 : ((x + y ) = 0)) (PreH11 : ((x + z ) <> 0)),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "y" ) )) # Int64  |-> y)
  **  ((( &( "z" ) )) # Int64  |-> z)
  **  (IntArray.full a n values )
  **  (Int64Array.seg b 0 1 ((@cons Z) (y) ((@nil Z))) )
  **  (Int64Array.undef_seg b 1 2 )
  **  (Int64Array.seg b 2 3 ((@cons Z) (y) ((@nil Z))) )
  **  (Int64Array.undef_seg b 3 n )
|--
  “ ((x + z ) <> (INT64_MIN)) ”
) \/
(
forall (values: (@list Z)) (a: Z) (n: Z) (b: Z) (start: Z) (x: Z) (y: Z) (z: Z)  (PreH1 : (start = 0)) (PreH2 : (3 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : ((n % ( 2 ) ) <> 0)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((-10000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 10000)) /\ ((Znth j values 0) <> 0)))) (PreH7 : (x = (Znth 0 values 0))) (PreH8 : (y = (Znth 1 values 0))) (PreH9 : (z = (Znth 2 values 0))) (PreH10 : ((x + y ) = 0)) (PreH11 : ((x + z ) <> 0)),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "y" ) )) # Int64  |-> y)
  **  ((( &( "z" ) )) # Int64  |-> z)
  **  (IntArray.full a n values )
  **  (Int64Array.seg b 0 1 ((@cons Z) (y) ((@nil Z))) )
  **  (Int64Array.undef_seg b 1 2 )
  **  (Int64Array.seg b 2 3 ((@cons Z) (y) ((@nil Z))) )
  **  (Int64Array.undef_seg b 3 n )
|--
  “ ((x + z ) <> (INT64_MIN)) ”
).

Definition solver_safety_wit_19_split_goal_1 :=
forall (values: (@list Z)) (a: Z) (n: Z) (b: Z) (start: Z) (x: Z) (y: Z) (z: Z)  (PreH1 : (start = 0)) (PreH2 : (3 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : ((n % ( 2 ) ) <> 0)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((-10000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 10000)) /\ ((Znth j values 0) <> 0)))) (PreH7 : (x = (Znth 0 values 0))) (PreH8 : (y = (Znth 1 values 0))) (PreH9 : (z = (Znth 2 values 0))) (PreH10 : ((x + y ) = 0)) (PreH11 : ((x + z ) <> 0)),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "y" ) )) # Int64  |-> y)
  **  ((( &( "z" ) )) # Int64  |-> z)
  **  (IntArray.full a n values )
  **  (Int64Array.seg b 0 1 ((@cons Z) (y) ((@nil Z))) )
  **  (Int64Array.undef_seg b 1 2 )
  **  (Int64Array.seg b 2 3 ((@cons Z) (y) ((@nil Z))) )
  **  (Int64Array.undef_seg b 3 n )
|--
  “ ((x + z ) <> (INT64_MIN)) ”
.

Definition solver_safety_wit_20 :=
(
forall (values: (@list Z)) (a: Z) (n: Z) (b: Z) (start: Z) (x: Z) (y: Z) (z: Z)  (PreH1 : (start = 0)) (PreH2 : (3 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : ((n % ( 2 ) ) <> 0)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((-10000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 10000)) /\ ((Znth j values 0) <> 0)))) (PreH7 : (x = (Znth 0 values 0))) (PreH8 : (y = (Znth 1 values 0))) (PreH9 : (z = (Znth 2 values 0))) (PreH10 : ((x + y ) = 0)) (PreH11 : ((x + z ) <> 0)),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "y" ) )) # Int64  |-> y)
  **  ((( &( "z" ) )) # Int64  |-> z)
  **  (IntArray.full a n values )
  **  (Int64Array.seg b 0 1 ((@cons Z) (y) ((@nil Z))) )
  **  (Int64Array.undef_seg b 1 2 )
  **  (Int64Array.seg b 2 3 ((@cons Z) (y) ((@nil Z))) )
  **  (Int64Array.undef_seg b 3 n )
|--
  “ ((x + z ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (x + z )) ”
) \/
(
forall (values: (@list Z)) (a: Z) (n: Z) (b: Z) (start: Z) (x: Z) (y: Z) (z: Z)  (PreH1 : (start = 0)) (PreH2 : (3 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : ((n % ( 2 ) ) <> 0)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((-10000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 10000)) /\ ((Znth j values 0) <> 0)))) (PreH7 : (x = (Znth 0 values 0))) (PreH8 : (y = (Znth 1 values 0))) (PreH9 : (z = (Znth 2 values 0))) (PreH10 : ((x + y ) = 0)) (PreH11 : ((x + z ) <> 0)),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "y" ) )) # Int64  |-> y)
  **  ((( &( "z" ) )) # Int64  |-> z)
  **  (IntArray.full a n values )
  **  (Int64Array.seg b 0 1 ((@cons Z) (y) ((@nil Z))) )
  **  (Int64Array.undef_seg b 1 2 )
  **  (Int64Array.seg b 2 3 ((@cons Z) (y) ((@nil Z))) )
  **  (Int64Array.undef_seg b 3 n )
|--
  “ ((x + z ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (x + z )) ”
).

Definition solver_safety_wit_20_split_goal_1 :=
forall (values: (@list Z)) (a: Z) (n: Z) (b: Z) (start: Z) (x: Z) (y: Z) (z: Z)  (PreH1 : (start = 0)) (PreH2 : (3 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : ((n % ( 2 ) ) <> 0)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((-10000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 10000)) /\ ((Znth j values 0) <> 0)))) (PreH7 : (x = (Znth 0 values 0))) (PreH8 : (y = (Znth 1 values 0))) (PreH9 : (z = (Znth 2 values 0))) (PreH10 : ((x + y ) = 0)) (PreH11 : ((x + z ) <> 0)),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "y" ) )) # Int64  |-> y)
  **  ((( &( "z" ) )) # Int64  |-> z)
  **  (IntArray.full a n values )
  **  (Int64Array.seg b 0 1 ((@cons Z) (y) ((@nil Z))) )
  **  (Int64Array.undef_seg b 1 2 )
  **  (Int64Array.seg b 2 3 ((@cons Z) (y) ((@nil Z))) )
  **  (Int64Array.undef_seg b 3 n )
|--
  “ ((x + z ) <= INT64_MAX) ”
.

Definition solver_safety_wit_20_split_goal_2 :=
forall (values: (@list Z)) (a: Z) (n: Z) (b: Z) (start: Z) (x: Z) (y: Z) (z: Z)  (PreH1 : (start = 0)) (PreH2 : (3 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : ((n % ( 2 ) ) <> 0)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((-10000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 10000)) /\ ((Znth j values 0) <> 0)))) (PreH7 : (x = (Znth 0 values 0))) (PreH8 : (y = (Znth 1 values 0))) (PreH9 : (z = (Znth 2 values 0))) (PreH10 : ((x + y ) = 0)) (PreH11 : ((x + z ) <> 0)),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "y" ) )) # Int64  |-> y)
  **  ((( &( "z" ) )) # Int64  |-> z)
  **  (IntArray.full a n values )
  **  (Int64Array.seg b 0 1 ((@cons Z) (y) ((@nil Z))) )
  **  (Int64Array.undef_seg b 1 2 )
  **  (Int64Array.seg b 2 3 ((@cons Z) (y) ((@nil Z))) )
  **  (Int64Array.undef_seg b 3 n )
|--
  “ ((INT64_MIN) <= (x + z )) ”
.

Definition solver_safety_wit_21 :=
forall (values: (@list Z)) (a: Z) (n: Z) (b: Z)  (PreH1 : (((Znth 0 values 0) + (Znth 2 values 0) ) = 0)) (PreH2 : (((Znth 0 values 0) + (Znth 1 values 0) ) = 0)) (PreH3 : (3 <= n)) (PreH4 : (0 <= INT_MAX)) (PreH5 : (0 >= INT_MIN)) (PreH6 : (2 <= n)) (PreH7 : (n <= 100000)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((-10000) <= (Znth i values 0)) /\ ((Znth i values 0) <= 10000)) /\ ((Znth i values 0) <> 0)))) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : ((n % ( 2 ) ) <> 0)),
  (IntArray.full a n values )
  **  ((( &( "z" ) )) # Int64  |-> (Znth 2 values 0))
  **  ((( &( "y" ) )) # Int64  |-> (Znth 1 values 0))
  **  ((( &( "x" ) )) # Int64  |-> (Znth 0 values 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "start" ) )) # Int  |-> 0)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  (Int64Array.undef_full b n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_22 :=
forall (values: (@list Z)) (a: Z) (n: Z) (b: Z)  (PreH1 : (((Znth 0 values 0) + (Znth 2 values 0) ) = 0)) (PreH2 : (((Znth 0 values 0) + (Znth 1 values 0) ) = 0)) (PreH3 : (3 <= n)) (PreH4 : (0 <= INT_MAX)) (PreH5 : (0 >= INT_MIN)) (PreH6 : (2 <= n)) (PreH7 : (n <= 100000)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((-10000) <= (Znth i values 0)) /\ ((Znth i values 0) <= 10000)) /\ ((Znth i values 0) <> 0)))) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : ((n % ( 2 ) ) <> 0)),
  (Int64Array.mixed_full b n ((@replace_Znth (@option Z)) (1) (((@Some Z) ((Znth 0 values 0)))) (((@repeat_Z (@option Z)) ((@None Z)) (n)))) )
  **  (IntArray.full a n values )
  **  ((( &( "z" ) )) # Int64  |-> (Znth 2 values 0))
  **  ((( &( "y" ) )) # Int64  |-> (Znth 1 values 0))
  **  ((( &( "x" ) )) # Int64  |-> (Znth 0 values 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "start" ) )) # Int  |-> 0)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_23 :=
forall (values: (@list Z)) (a: Z) (n: Z) (b: Z)  (PreH1 : (((Znth 0 values 0) + (Znth 2 values 0) ) = 0)) (PreH2 : (((Znth 0 values 0) + (Znth 1 values 0) ) = 0)) (PreH3 : (3 <= n)) (PreH4 : (0 <= INT_MAX)) (PreH5 : (0 >= INT_MIN)) (PreH6 : (2 <= n)) (PreH7 : (n <= 100000)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((-10000) <= (Znth i values 0)) /\ ((Znth i values 0) <= 10000)) /\ ((Znth i values 0) <> 0)))) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : ((n % ( 2 ) ) <> 0)),
  (Int64Array.mixed_full b n ((@replace_Znth (@option Z)) (2) (((@Some Z) ((Znth 0 values 0)))) (((@replace_Znth (@option Z)) (1) (((@Some Z) ((Znth 0 values 0)))) (((@repeat_Z (@option Z)) ((@None Z)) (n)))))) )
  **  (IntArray.full a n values )
  **  ((( &( "z" ) )) # Int64  |-> (Znth 2 values 0))
  **  ((( &( "y" ) )) # Int64  |-> (Znth 1 values 0))
  **  ((( &( "x" ) )) # Int64  |-> (Znth 0 values 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "start" ) )) # Int  |-> 0)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_24 :=
forall (values: (@list Z)) (a: Z) (n: Z) (b: Z)  (PreH1 : (((Znth 0 values 0) + (Znth 2 values 0) ) = 0)) (PreH2 : (((Znth 0 values 0) + (Znth 1 values 0) ) = 0)) (PreH3 : (3 <= n)) (PreH4 : (0 <= INT_MAX)) (PreH5 : (0 >= INT_MIN)) (PreH6 : (2 <= n)) (PreH7 : (n <= 100000)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((-10000) <= (Znth i values 0)) /\ ((Znth i values 0) <= 10000)) /\ ((Znth i values 0) <> 0)))) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : ((n % ( 2 ) ) <> 0)),
  (Int64Array.mixed_full b n ((@replace_Znth (@option Z)) (2) (((@Some Z) ((Znth 0 values 0)))) (((@replace_Znth (@option Z)) (1) (((@Some Z) ((Znth 0 values 0)))) (((@repeat_Z (@option Z)) ((@None Z)) (n)))))) )
  **  (IntArray.full a n values )
  **  ((( &( "z" ) )) # Int64  |-> (Znth 2 values 0))
  **  ((( &( "y" ) )) # Int64  |-> (Znth 1 values 0))
  **  ((( &( "x" ) )) # Int64  |-> (Znth 0 values 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "start" ) )) # Int  |-> 0)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
|--
  “ (((Znth 1 values 0) + (Znth 2 values 0) ) <> (INT64_MIN)) ”
.

Definition solver_safety_wit_25 :=
forall (values: (@list Z)) (a: Z) (n: Z) (b: Z)  (PreH1 : (((Znth 0 values 0) + (Znth 2 values 0) ) = 0)) (PreH2 : (((Znth 0 values 0) + (Znth 1 values 0) ) = 0)) (PreH3 : (3 <= n)) (PreH4 : (0 <= INT_MAX)) (PreH5 : (0 >= INT_MIN)) (PreH6 : (2 <= n)) (PreH7 : (n <= 100000)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((-10000) <= (Znth i values 0)) /\ ((Znth i values 0) <= 10000)) /\ ((Znth i values 0) <> 0)))) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : ((n % ( 2 ) ) <> 0)),
  (Int64Array.mixed_full b n ((@replace_Znth (@option Z)) (2) (((@Some Z) ((Znth 0 values 0)))) (((@replace_Znth (@option Z)) (1) (((@Some Z) ((Znth 0 values 0)))) (((@repeat_Z (@option Z)) ((@None Z)) (n)))))) )
  **  (IntArray.full a n values )
  **  ((( &( "z" ) )) # Int64  |-> (Znth 2 values 0))
  **  ((( &( "y" ) )) # Int64  |-> (Znth 1 values 0))
  **  ((( &( "x" ) )) # Int64  |-> (Znth 0 values 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "start" ) )) # Int  |-> 0)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
|--
  “ (((Znth 1 values 0) + (Znth 2 values 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth 1 values 0) + (Znth 2 values 0) )) ”
.

Definition solver_safety_wit_26 :=
forall (values: (@list Z)) (a: Z) (n: Z) (b: Z)  (PreH1 : (((Znth 0 values 0) + (Znth 1 values 0) ) <> 0)) (PreH2 : (3 <= n)) (PreH3 : (0 <= INT_MAX)) (PreH4 : (0 >= INT_MIN)) (PreH5 : (2 <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((-10000) <= (Znth i values 0)) /\ ((Znth i values 0) <= 10000)) /\ ((Znth i values 0) <> 0)))) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : ((n % ( 2 ) ) <> 0)),
  (Int64Array.undef_seg b ((1 + 1 ) + 1 ) n )
  **  (((b + (2 * sizeof(INT64)))) # Int64  |-> (-((Znth 0 values 0) + (Znth 1 values 0) )))
  **  (((b + (1 * sizeof(INT64)))) # Int64  |-> (Znth 2 values 0))
  **  (((b + (0 * sizeof(INT64)))) # Int64  |-> (Znth 2 values 0))
  **  (IntArray.full a n values )
  **  ((( &( "z" ) )) # Int64  |-> (Znth 2 values 0))
  **  ((( &( "y" ) )) # Int64  |-> (Znth 1 values 0))
  **  ((( &( "x" ) )) # Int64  |-> (Znth 0 values 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "start" ) )) # Int  |-> 0)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
|--
  “ (3 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 3) ”
.

Definition solver_safety_wit_27 :=
forall (values: (@list Z)) (a: Z) (n: Z) (b: Z) (start: Z) (x: Z) (y: Z) (z: Z)  (PreH1 : (start = 0)) (PreH2 : (3 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : ((n % ( 2 ) ) <> 0)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((-10000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 10000)) /\ ((Znth j values 0) <> 0)))) (PreH7 : (x = (Znth 0 values 0))) (PreH8 : (y = (Znth 1 values 0))) (PreH9 : (z = (Znth 2 values 0))) (PreH10 : ((x + y ) = 0)) (PreH11 : ((x + z ) <> 0)),
  (Int64Array.seg b 0 (1 + 1 ) ((@app Z) (((@cons Z) (y) ((@nil Z)))) (((@cons Z) ((-(x + z ))) ((@nil Z))))) )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "y" ) )) # Int64  |-> y)
  **  ((( &( "z" ) )) # Int64  |-> z)
  **  (IntArray.full a n values )
  **  (Int64Array.seg b 2 3 ((@cons Z) (y) ((@nil Z))) )
  **  (Int64Array.undef_seg b 3 n )
|--
  “ (3 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 3) ”
.

Definition solver_safety_wit_28 :=
forall (values: (@list Z)) (a: Z) (n: Z) (b: Z)  (PreH1 : (((Znth 0 values 0) + (Znth 2 values 0) ) = 0)) (PreH2 : (((Znth 0 values 0) + (Znth 1 values 0) ) = 0)) (PreH3 : (3 <= n)) (PreH4 : (0 <= INT_MAX)) (PreH5 : (0 >= INT_MIN)) (PreH6 : (2 <= n)) (PreH7 : (n <= 100000)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((-10000) <= (Znth i values 0)) /\ ((Znth i values 0) <= 10000)) /\ ((Znth i values 0) <> 0)))) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : ((n % ( 2 ) ) <> 0)),
  (Int64Array.mixed_full b n ((@replace_Znth (@option Z)) (0) (((@Some Z) ((-((Znth 1 values 0) + (Znth 2 values 0) ))))) (((@replace_Znth (@option Z)) (2) (((@Some Z) ((Znth 0 values 0)))) (((@replace_Znth (@option Z)) (1) (((@Some Z) ((Znth 0 values 0)))) (((@repeat_Z (@option Z)) ((@None Z)) (n)))))))) )
  **  (IntArray.full a n values )
  **  ((( &( "z" ) )) # Int64  |-> (Znth 2 values 0))
  **  ((( &( "y" ) )) # Int64  |-> (Znth 1 values 0))
  **  ((( &( "x" ) )) # Int64  |-> (Znth 0 values 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "start" ) )) # Int  |-> 0)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
|--
  “ (3 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 3) ”
.

Definition solver_safety_wit_29 :=
forall (values: (@list Z)) (a: Z) (n: Z) (b: Z) (written: (@list Z)) (start: Z) (i: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((-10000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 10000)) /\ ((Znth j values 0) <> 0)))) (PreH5 : (start = 3)) (PreH6 : (0 <= start)) (PreH7 : (start <= i)) (PreH8 : (i <= n)) (PreH9 : ((n % ( 2 ) ) = (start % ( 2 ) ))) (PreH10 : (((i - start ) % ( 2 ) ) = 0)) (PreH11 : (OutputPrefix ((@sublist Z) (0) (i) (values)) written ((10000 * start ) ÷ 3 ) )),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full a n values )
  **  (Int64Array.seg b 0 i written )
  **  (Int64Array.undef_seg b i n )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_30 :=
forall (values: (@list Z)) (a: Z) (n: Z) (b: Z) (written: (@list Z)) (start: Z) (i: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((-10000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 10000)) /\ ((Znth j values 0) <> 0)))) (PreH5 : (start = 0)) (PreH6 : (0 <= start)) (PreH7 : (start <= i)) (PreH8 : (i <= n)) (PreH9 : ((n % ( 2 ) ) = (start % ( 2 ) ))) (PreH10 : (((i - start ) % ( 2 ) ) = 0)) (PreH11 : (OutputPrefix ((@sublist Z) (0) (i) (values)) written ((10000 * start ) ÷ 3 ) )),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full a n values )
  **  (Int64Array.seg b 0 i written )
  **  (Int64Array.undef_seg b i n )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_31 :=
forall (values: (@list Z)) (a: Z) (n: Z) (b: Z) (written: (@list Z)) (start: Z) (i: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((-10000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 10000)) /\ ((Znth j values 0) <> 0)))) (PreH5 : (start = 0)) (PreH6 : (0 <= start)) (PreH7 : (start <= i)) (PreH8 : (i <= n)) (PreH9 : ((n % ( 2 ) ) = (start % ( 2 ) ))) (PreH10 : (((i - start ) % ( 2 ) ) = 0)) (PreH11 : (OutputPrefix ((@sublist Z) (0) (i) (values)) written ((10000 * start ) ÷ 3 ) )),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full a n values )
  **  (Int64Array.seg b 0 i written )
  **  (Int64Array.undef_seg b i n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_32 :=
forall (values: (@list Z)) (a: Z) (n: Z) (b: Z) (written: (@list Z)) (start: Z) (i: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((-10000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 10000)) /\ ((Znth j values 0) <> 0)))) (PreH5 : (start = 3)) (PreH6 : (0 <= start)) (PreH7 : (start <= i)) (PreH8 : (i <= n)) (PreH9 : ((n % ( 2 ) ) = (start % ( 2 ) ))) (PreH10 : (((i - start ) % ( 2 ) ) = 0)) (PreH11 : (OutputPrefix ((@sublist Z) (0) (i) (values)) written ((10000 * start ) ÷ 3 ) )),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full a n values )
  **  (Int64Array.seg b 0 i written )
  **  (Int64Array.undef_seg b i n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_33 :=
forall (values: (@list Z)) (a: Z) (n: Z) (b: Z) (written: (@list Z)) (start: Z) (i: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((-10000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 10000)) /\ ((Znth j values 0) <> 0)))) (PreH5 : (start = 0)) (PreH6 : (0 <= start)) (PreH7 : (start <= i)) (PreH8 : ((i + 1 ) < n)) (PreH9 : ((n % ( 2 ) ) = (start % ( 2 ) ))) (PreH10 : (((i - start ) % ( 2 ) ) = 0)) (PreH11 : (OutputPrefix ((@sublist Z) (0) (i) (values)) written ((10000 * start ) ÷ 3 ) )),
  (IntArray.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.seg b 0 i written )
  **  (Int64Array.undef_full (b + (i * sizeof(INT64))) 2 )
  **  (Int64Array.undef_seg b (i + 2 ) n )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_34 :=
forall (values: (@list Z)) (a: Z) (n: Z) (b: Z) (written: (@list Z)) (start: Z) (i: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((-10000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 10000)) /\ ((Znth j values 0) <> 0)))) (PreH5 : (start = 0)) (PreH6 : (0 <= start)) (PreH7 : (start <= i)) (PreH8 : ((i + 1 ) < n)) (PreH9 : ((n % ( 2 ) ) = (start % ( 2 ) ))) (PreH10 : (((i - start ) % ( 2 ) ) = 0)) (PreH11 : (OutputPrefix ((@sublist Z) (0) (i) (values)) written ((10000 * start ) ÷ 3 ) )),
  (IntArray.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.seg b 0 i written )
  **  (Int64Array.undef_full (b + (i * sizeof(INT64))) 2 )
  **  (Int64Array.undef_seg b (i + 2 ) n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_35 :=
forall (values: (@list Z)) (a: Z) (n: Z) (b: Z) (written: (@list Z)) (start: Z) (i: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((-10000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 10000)) /\ ((Znth j values 0) <> 0)))) (PreH5 : (start = 3)) (PreH6 : (0 <= start)) (PreH7 : (start <= i)) (PreH8 : ((i + 1 ) < n)) (PreH9 : ((n % ( 2 ) ) = (start % ( 2 ) ))) (PreH10 : (((i - start ) % ( 2 ) ) = 0)) (PreH11 : (OutputPrefix ((@sublist Z) (0) (i) (values)) written ((10000 * start ) ÷ 3 ) )),
  (IntArray.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.seg b 0 i written )
  **  (Int64Array.undef_full (b + (i * sizeof(INT64))) 2 )
  **  (Int64Array.undef_seg b (i + 2 ) n )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_36 :=
forall (values: (@list Z)) (a: Z) (n: Z) (b: Z) (written: (@list Z)) (start: Z) (i: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((-10000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 10000)) /\ ((Znth j values 0) <> 0)))) (PreH5 : (start = 3)) (PreH6 : (0 <= start)) (PreH7 : (start <= i)) (PreH8 : ((i + 1 ) < n)) (PreH9 : ((n % ( 2 ) ) = (start % ( 2 ) ))) (PreH10 : (((i - start ) % ( 2 ) ) = 0)) (PreH11 : (OutputPrefix ((@sublist Z) (0) (i) (values)) written ((10000 * start ) ÷ 3 ) )),
  (IntArray.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.seg b 0 i written )
  **  (Int64Array.undef_full (b + (i * sizeof(INT64))) 2 )
  **  (Int64Array.undef_seg b (i + 2 ) n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_37 :=
forall (values: (@list Z)) (a: Z) (n: Z) (b: Z) (written: (@list Z)) (start: Z) (i: Z) (pair_out: (@list Z))  (PreH1 : (OutputPrefix ((@cons Z) ((Znth i values 0)) (((@cons Z) ((Znth (i + 1 ) values 0)) ((@nil Z))))) pair_out 0 )) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((-10000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 10000)) /\ ((Znth j values 0) <> 0)))) (PreH6 : (start = 0)) (PreH7 : (0 <= start)) (PreH8 : (start <= i)) (PreH9 : ((i + 1 ) < n)) (PreH10 : ((n % ( 2 ) ) = (start % ( 2 ) ))) (PreH11 : (((i - start ) % ( 2 ) ) = 0)) (PreH12 : (OutputPrefix ((@sublist Z) (0) (i) (values)) written ((10000 * start ) ÷ 3 ) )),
  (Int64Array.full (b + (i * sizeof(INT64))) 2 pair_out )
  **  (IntArray.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.seg b 0 i written )
  **  (Int64Array.undef_seg b (i + 2 ) n )
|--
  “ ((i + 2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 2 )) ”
.

Definition solver_safety_wit_38 :=
forall (values: (@list Z)) (a: Z) (n: Z) (b: Z) (written: (@list Z)) (start: Z) (i: Z) (pair_out: (@list Z))  (PreH1 : (OutputPrefix ((@cons Z) ((Znth i values 0)) (((@cons Z) ((Znth (i + 1 ) values 0)) ((@nil Z))))) pair_out 0 )) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((-10000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 10000)) /\ ((Znth j values 0) <> 0)))) (PreH6 : (start = 0)) (PreH7 : (0 <= start)) (PreH8 : (start <= i)) (PreH9 : ((i + 1 ) < n)) (PreH10 : ((n % ( 2 ) ) = (start % ( 2 ) ))) (PreH11 : (((i - start ) % ( 2 ) ) = 0)) (PreH12 : (OutputPrefix ((@sublist Z) (0) (i) (values)) written ((10000 * start ) ÷ 3 ) )),
  (Int64Array.full (b + (i * sizeof(INT64))) 2 pair_out )
  **  (IntArray.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.seg b 0 i written )
  **  (Int64Array.undef_seg b (i + 2 ) n )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_39 :=
forall (values: (@list Z)) (a: Z) (n: Z) (b: Z) (written: (@list Z)) (start: Z) (i: Z) (pair_out: (@list Z))  (PreH1 : (OutputPrefix ((@cons Z) ((Znth i values 0)) (((@cons Z) ((Znth (i + 1 ) values 0)) ((@nil Z))))) pair_out 0 )) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((-10000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 10000)) /\ ((Znth j values 0) <> 0)))) (PreH6 : (start = 3)) (PreH7 : (0 <= start)) (PreH8 : (start <= i)) (PreH9 : ((i + 1 ) < n)) (PreH10 : ((n % ( 2 ) ) = (start % ( 2 ) ))) (PreH11 : (((i - start ) % ( 2 ) ) = 0)) (PreH12 : (OutputPrefix ((@sublist Z) (0) (i) (values)) written ((10000 * start ) ÷ 3 ) )),
  (Int64Array.full (b + (i * sizeof(INT64))) 2 pair_out )
  **  (IntArray.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.seg b 0 i written )
  **  (Int64Array.undef_seg b (i + 2 ) n )
|--
  “ ((i + 2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 2 )) ”
.

Definition solver_safety_wit_40 :=
forall (values: (@list Z)) (a: Z) (n: Z) (b: Z) (written: (@list Z)) (start: Z) (i: Z) (pair_out: (@list Z))  (PreH1 : (OutputPrefix ((@cons Z) ((Znth i values 0)) (((@cons Z) ((Znth (i + 1 ) values 0)) ((@nil Z))))) pair_out 0 )) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((-10000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 10000)) /\ ((Znth j values 0) <> 0)))) (PreH6 : (start = 3)) (PreH7 : (0 <= start)) (PreH8 : (start <= i)) (PreH9 : ((i + 1 ) < n)) (PreH10 : ((n % ( 2 ) ) = (start % ( 2 ) ))) (PreH11 : (((i - start ) % ( 2 ) ) = 0)) (PreH12 : (OutputPrefix ((@sublist Z) (0) (i) (values)) written ((10000 * start ) ÷ 3 ) )),
  (Int64Array.full (b + (i * sizeof(INT64))) 2 pair_out )
  **  (IntArray.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.seg b 0 i written )
  **  (Int64Array.undef_seg b (i + 2 ) n )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_entail_wit_1 :=
(
forall (values: (@list Z)) (a: Z) (n: Z) (b: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 100000)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((-10000) <= (Znth i values 0)) /\ ((Znth i values 0) <= 10000)) /\ ((Znth i values 0) <> 0)))) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : ((n % ( 2 ) ) <> 0)),
  ((( &( "start" ) )) # Int  |-> 0)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  (IntArray.full a n values )
  **  (Int64Array.undef_full b n )
|--
  “ (3 <= n) ”
  &&  “ (0 <= INT_MAX) ”
  &&  “ (0 >= INT_MIN) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((-10000) <= (Znth i values 0)) /\ ((Znth i values 0) <= 10000)) /\ ((Znth i values 0) <> 0))) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ ((n % ( 2 ) ) <> 0) ”
  &&  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "start" ) )) # Int  |-> 0)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  (IntArray.full a n values )
  **  (Int64Array.undef_full b n )
) \/
(
forall (values: (@list Z)) (n: Z)  (PreH1 : (n <= INT_MAX)) (PreH2 : (0 <= INT_MAX)) (PreH3 : (n >= INT_MIN)) (PreH4 : (0 >= INT_MIN)) (PreH5 : (2 <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((-10000) <= (Znth i values 0)) /\ ((Znth i values 0) <= 10000)) /\ ((Znth i values 0) <> 0)))) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : ((n % ( 2 ) ) <> 0)),
  TT && emp 
|--
  “ (3 <= n) ”
  &&  emp
).

Definition solver_entail_wit_1_split_goal_1 :=
forall (values: (@list Z)) (n: Z)  (PreH1 : (n <= INT_MAX)) (PreH2 : (0 <= INT_MAX)) (PreH3 : (n >= INT_MIN)) (PreH4 : (0 >= INT_MIN)) (PreH5 : (2 <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((-10000) <= (Znth i values 0)) /\ ((Znth i values 0) <= 10000)) /\ ((Znth i values 0) <> 0)))) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : ((n % ( 2 ) ) <> 0)),
  (3 <= n)
.

Definition solver_entail_wit_2 :=
(
forall (values: (@list Z)) (a: Z) (n: Z) (b: Z)  (PreH1 : (((Znth 0 values 0) + (Znth 2 values 0) ) <> 0)) (PreH2 : (((Znth 0 values 0) + (Znth 1 values 0) ) = 0)) (PreH3 : (3 <= n)) (PreH4 : (0 <= INT_MAX)) (PreH5 : (0 >= INT_MIN)) (PreH6 : (2 <= n)) (PreH7 : (n <= 100000)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((-10000) <= (Znth i values 0)) /\ ((Znth i values 0) <= 10000)) /\ ((Znth i values 0) <> 0)))) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : ((n % ( 2 ) ) <> 0)),
  (Int64Array.mixed_seg b 1 n ((@replace_Znth (@option Z)) ((2 - 1 )) (((@Some Z) ((Znth 1 values 0)))) (((@repeat_Z (@option Z)) ((@None Z)) ((n - 1 ))))) )
  **  (((b + (0 * sizeof(INT64)))) # Int64  |-> (Znth 1 values 0))
  **  (IntArray.full a n values )
|--
  “ (0 = 0) ”
  &&  “ (3 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ ((n % ( 2 ) ) <> 0) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((-10000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 10000)) /\ ((Znth j values 0) <> 0))) ”
  &&  “ ((Znth 0 values 0) = (Znth 0 values 0)) ”
  &&  “ ((Znth 1 values 0) = (Znth 1 values 0)) ”
  &&  “ ((Znth 2 values 0) = (Znth 2 values 0)) ”
  &&  “ (((Znth 0 values 0) + (Znth 1 values 0) ) = 0) ”
  &&  “ (((Znth 0 values 0) + (Znth 2 values 0) ) <> 0) ”
  &&  (IntArray.full a n values )
  **  (Int64Array.seg b 0 1 ((@cons Z) ((Znth 1 values 0)) ((@nil Z))) )
  **  (Int64Array.undef_seg b 1 2 )
  **  (Int64Array.seg b 2 3 ((@cons Z) ((Znth 1 values 0)) ((@nil Z))) )
  **  (Int64Array.undef_seg b 3 n )
) \/
(
forall (values: (@list Z)) (n: Z) (b: Z)  (PreH1 : ((Znth 1 values 0) <= INT64_MAX)) (PreH2 : ((Znth 1 values 0) >= INT64_MIN)) (PreH3 : (((Znth 0 values 0) + (Znth 2 values 0) ) <> 0)) (PreH4 : (((Znth 0 values 0) + (Znth 1 values 0) ) = 0)) (PreH5 : (3 <= n)) (PreH6 : (0 <= INT_MAX)) (PreH7 : (0 >= INT_MIN)) (PreH8 : (2 <= n)) (PreH9 : (n <= 100000)) (PreH10 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((-10000) <= (Znth i values 0)) /\ ((Znth i values 0) <= 10000)) /\ ((Znth i values 0) <> 0)))) (PreH11 : (n = ((@Zlength Z) (values)))) (PreH12 : ((n % ( 2 ) ) <> 0)),
  (Int64Array.mixed_seg b 1 n ((@replace_Znth (@option Z)) ((2 - 1 )) (((@Some Z) ((Znth 1 values 0)))) (((@repeat_Z (@option Z)) ((@None Z)) ((n - 1 ))))) )
  **  (((b + (0 * sizeof(INT64)))) # Int64  |-> (Znth 1 values 0))
|--
  (Int64Array.seg b 0 1 ((@cons Z) ((Znth 1 values 0)) ((@nil Z))) )
  **  (Int64Array.undef_seg b 1 2 )
  **  (Int64Array.seg b 2 3 ((@cons Z) ((Znth 1 values 0)) ((@nil Z))) )
  **  (Int64Array.undef_seg b 3 n )
).

Definition solver_entail_wit_2_split_goal_spatial :=
forall (values: (@list Z)) (n: Z) (b: Z)  (PreH1 : ((Znth 1 values 0) <= INT64_MAX)) (PreH2 : ((Znth 1 values 0) >= INT64_MIN)) (PreH3 : (((Znth 0 values 0) + (Znth 2 values 0) ) <> 0)) (PreH4 : (((Znth 0 values 0) + (Znth 1 values 0) ) = 0)) (PreH5 : (3 <= n)) (PreH6 : (0 <= INT_MAX)) (PreH7 : (0 >= INT_MIN)) (PreH8 : (2 <= n)) (PreH9 : (n <= 100000)) (PreH10 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((-10000) <= (Znth i values 0)) /\ ((Znth i values 0) <= 10000)) /\ ((Znth i values 0) <> 0)))) (PreH11 : (n = ((@Zlength Z) (values)))) (PreH12 : ((n % ( 2 ) ) <> 0)),
  (Int64Array.mixed_seg b 1 n ((@replace_Znth (@option Z)) ((2 - 1 )) (((@Some Z) ((Znth 1 values 0)))) (((@repeat_Z (@option Z)) ((@None Z)) ((n - 1 ))))) )
  **  (((b + (0 * sizeof(INT64)))) # Int64  |-> (Znth 1 values 0))
|--
  (Int64Array.seg b 0 1 ((@cons Z) ((Znth 1 values 0)) ((@nil Z))) )
  **  (Int64Array.undef_seg b 1 2 )
  **  (Int64Array.seg b 2 3 ((@cons Z) ((Znth 1 values 0)) ((@nil Z))) )
  **  (Int64Array.undef_seg b 3 n )
.

Definition solver_entail_wit_3_1 :=
(
forall (values: (@list Z)) (a: Z) (n: Z) (b: Z)  (PreH1 : (((Znth 0 values 0) + (Znth 1 values 0) ) <> 0)) (PreH2 : (3 <= n)) (PreH3 : (0 <= INT_MAX)) (PreH4 : (0 >= INT_MIN)) (PreH5 : (2 <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((-10000) <= (Znth i values 0)) /\ ((Znth i values 0) <= 10000)) /\ ((Znth i values 0) <> 0)))) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : ((n % ( 2 ) ) <> 0)),
  (Int64Array.undef_seg b ((1 + 1 ) + 1 ) n )
  **  (((b + (2 * sizeof(INT64)))) # Int64  |-> (-((Znth 0 values 0) + (Znth 1 values 0) )))
  **  (((b + (1 * sizeof(INT64)))) # Int64  |-> (Znth 2 values 0))
  **  (((b + (0 * sizeof(INT64)))) # Int64  |-> (Znth 2 values 0))
  **  (IntArray.full a n values )
|--
  EX (written: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((-10000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 10000)) /\ ((Znth j values 0) <> 0))) ”
  &&  “ (3 = 3) ”
  &&  “ (0 <= 3) ”
  &&  “ (3 <= n) ”
  &&  “ ((n % ( 2 ) ) = (3 % ( 2 ) )) ”
  &&  “ (OutputPrefix ((@sublist Z) (0) (3) (values)) written ((10000 * 3 ) ÷ 3 ) ) ”
  &&  (IntArray.full a n values )
  **  (Int64Array.seg b 0 3 written )
  **  (Int64Array.undef_seg b 3 n )
) \/
(
forall (values: (@list Z)) (n: Z) (b: Z)  (PreH1 : ((Znth 2 values 0) <= INT64_MAX)) (PreH2 : ((-((Znth 0 values 0) + (Znth 1 values 0) )) <= INT64_MAX)) (PreH3 : ((Znth 2 values 0) >= INT64_MIN)) (PreH4 : ((-((Znth 0 values 0) + (Znth 1 values 0) )) >= INT64_MIN)) (PreH5 : (((Znth 0 values 0) + (Znth 1 values 0) ) <> 0)) (PreH6 : (3 <= n)) (PreH7 : (0 <= INT_MAX)) (PreH8 : (0 >= INT_MIN)) (PreH9 : (2 <= n)) (PreH10 : (n <= 100000)) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((-10000) <= (Znth i values 0)) /\ ((Znth i values 0) <= 10000)) /\ ((Znth i values 0) <> 0)))) (PreH12 : (n = ((@Zlength Z) (values)))) (PreH13 : ((n % ( 2 ) ) <> 0)),
  (((b + (2 * sizeof(INT64)))) # Int64  |-> (-((Znth 0 values 0) + (Znth 1 values 0) )))
  **  (((b + (1 * sizeof(INT64)))) # Int64  |-> (Znth 2 values 0))
  **  (((b + (0 * sizeof(INT64)))) # Int64  |-> (Znth 2 values 0))
|--
  EX (written: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((-10000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 10000)) /\ ((Znth j values 0) <> 0))) ”
  &&  “ (0 <= 3) ”
  &&  “ (3 <= n) ”
  &&  “ ((n % ( 2 ) ) = (3 % ( 2 ) )) ”
  &&  “ (OutputPrefix ((@sublist Z) (0) (3) (values)) written ((10000 * 3 ) ÷ 3 ) ) ”
  &&  (Int64Array.seg b 0 3 written )
).

Definition solver_entail_wit_3_2 :=
(
forall (values: (@list Z)) (a: Z) (n: Z) (b: Z) (start: Z) (x: Z) (y: Z) (z: Z)  (PreH1 : (start = 0)) (PreH2 : (3 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : ((n % ( 2 ) ) <> 0)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((-10000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 10000)) /\ ((Znth j values 0) <> 0)))) (PreH7 : (x = (Znth 0 values 0))) (PreH8 : (y = (Znth 1 values 0))) (PreH9 : (z = (Znth 2 values 0))) (PreH10 : ((x + y ) = 0)) (PreH11 : ((x + z ) <> 0)),
  (Int64Array.seg b 0 (1 + 1 ) ((@app Z) (((@cons Z) (y) ((@nil Z)))) (((@cons Z) ((-(x + z ))) ((@nil Z))))) )
  **  (IntArray.full a n values )
  **  (Int64Array.seg b 2 3 ((@cons Z) (y) ((@nil Z))) )
  **  (Int64Array.undef_seg b 3 n )
|--
  EX (written: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((-10000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 10000)) /\ ((Znth j values 0) <> 0))) ”
  &&  “ (3 = 3) ”
  &&  “ (0 <= 3) ”
  &&  “ (3 <= n) ”
  &&  “ ((n % ( 2 ) ) = (3 % ( 2 ) )) ”
  &&  “ (OutputPrefix ((@sublist Z) (0) (3) (values)) written ((10000 * 3 ) ÷ 3 ) ) ”
  &&  (IntArray.full a n values )
  **  (Int64Array.seg b 0 3 written )
  **  (Int64Array.undef_seg b 3 n )
) \/
(
forall (values: (@list Z)) (n: Z) (b: Z) (start: Z) (x: Z) (y: Z) (z: Z)  (PreH1 : (start = 0)) (PreH2 : (3 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : ((n % ( 2 ) ) <> 0)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((-10000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 10000)) /\ ((Znth j values 0) <> 0)))) (PreH7 : (x = (Znth 0 values 0))) (PreH8 : (y = (Znth 1 values 0))) (PreH9 : (z = (Znth 2 values 0))) (PreH10 : ((x + y ) = 0)) (PreH11 : ((x + z ) <> 0)),
  (Int64Array.seg b 0 (1 + 1 ) ((@app Z) (((@cons Z) (y) ((@nil Z)))) (((@cons Z) ((-(x + z ))) ((@nil Z))))) )
  **  (Int64Array.seg b 2 3 ((@cons Z) (y) ((@nil Z))) )
|--
  EX (written: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((-10000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 10000)) /\ ((Znth j values 0) <> 0))) ”
  &&  “ (0 <= 3) ”
  &&  “ (3 <= n) ”
  &&  “ ((n % ( 2 ) ) = (3 % ( 2 ) )) ”
  &&  “ (OutputPrefix ((@sublist Z) (0) (3) (values)) written ((10000 * 3 ) ÷ 3 ) ) ”
  &&  (Int64Array.seg b 0 3 written )
).

Definition solver_entail_wit_3_3 :=
(
forall (values: (@list Z)) (a: Z) (n: Z) (b: Z)  (PreH1 : (((Znth 0 values 0) + (Znth 2 values 0) ) = 0)) (PreH2 : (((Znth 0 values 0) + (Znth 1 values 0) ) = 0)) (PreH3 : (3 <= n)) (PreH4 : (0 <= INT_MAX)) (PreH5 : (0 >= INT_MIN)) (PreH6 : (2 <= n)) (PreH7 : (n <= 100000)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((-10000) <= (Znth i values 0)) /\ ((Znth i values 0) <= 10000)) /\ ((Znth i values 0) <> 0)))) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : ((n % ( 2 ) ) <> 0)),
  (Int64Array.mixed_full b n ((@replace_Znth (@option Z)) (0) (((@Some Z) ((-((Znth 1 values 0) + (Znth 2 values 0) ))))) (((@replace_Znth (@option Z)) (2) (((@Some Z) ((Znth 0 values 0)))) (((@replace_Znth (@option Z)) (1) (((@Some Z) ((Znth 0 values 0)))) (((@repeat_Z (@option Z)) ((@None Z)) (n)))))))) )
  **  (IntArray.full a n values )
|--
  EX (written: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((-10000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 10000)) /\ ((Znth j values 0) <> 0))) ”
  &&  “ (3 = 3) ”
  &&  “ (0 <= 3) ”
  &&  “ (3 <= n) ”
  &&  “ ((n % ( 2 ) ) = (3 % ( 2 ) )) ”
  &&  “ (OutputPrefix ((@sublist Z) (0) (3) (values)) written ((10000 * 3 ) ÷ 3 ) ) ”
  &&  (IntArray.full a n values )
  **  (Int64Array.seg b 0 3 written )
  **  (Int64Array.undef_seg b 3 n )
) \/
(
forall (values: (@list Z)) (n: Z) (b: Z)  (PreH1 : (((Znth 0 values 0) + (Znth 2 values 0) ) = 0)) (PreH2 : (((Znth 0 values 0) + (Znth 1 values 0) ) = 0)) (PreH3 : (3 <= n)) (PreH4 : (0 <= INT_MAX)) (PreH5 : (0 >= INT_MIN)) (PreH6 : (2 <= n)) (PreH7 : (n <= 100000)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((-10000) <= (Znth i values 0)) /\ ((Znth i values 0) <= 10000)) /\ ((Znth i values 0) <> 0)))) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : ((n % ( 2 ) ) <> 0)),
  (Int64Array.mixed_full b n ((@replace_Znth (@option Z)) (0) (((@Some Z) ((-((Znth 1 values 0) + (Znth 2 values 0) ))))) (((@replace_Znth (@option Z)) (2) (((@Some Z) ((Znth 0 values 0)))) (((@replace_Znth (@option Z)) (1) (((@Some Z) ((Znth 0 values 0)))) (((@repeat_Z (@option Z)) ((@None Z)) (n)))))))) )
|--
  EX (written: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((-10000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 10000)) /\ ((Znth j values 0) <> 0))) ”
  &&  “ (0 <= 3) ”
  &&  “ (3 <= n) ”
  &&  “ ((n % ( 2 ) ) = (3 % ( 2 ) )) ”
  &&  “ (OutputPrefix ((@sublist Z) (0) (3) (values)) written ((10000 * 3 ) ÷ 3 ) ) ”
  &&  (Int64Array.seg b 0 3 written )
  **  (Int64Array.undef_seg b 3 n )
).

Definition solver_entail_wit_3_4 :=
(
forall (values: (@list Z)) (a: Z) (n: Z) (b: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 100000)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((-10000) <= (Znth i values 0)) /\ ((Znth i values 0) <= 10000)) /\ ((Znth i values 0) <> 0)))) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : ((n % ( 2 ) ) = 0)),
  (IntArray.full a n values )
  **  (Int64Array.undef_full b n )
|--
  EX (written: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((-10000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 10000)) /\ ((Znth j values 0) <> 0))) ”
  &&  “ (0 = 0) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ ((n % ( 2 ) ) = (0 % ( 2 ) )) ”
  &&  “ (OutputPrefix ((@sublist Z) (0) (0) (values)) written ((10000 * 0 ) ÷ 3 ) ) ”
  &&  (IntArray.full a n values )
  **  (Int64Array.seg b 0 0 written )
  **  (Int64Array.undef_seg b 0 n )
) \/
(
forall (values: (@list Z)) (n: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 100000)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((-10000) <= (Znth i values 0)) /\ ((Znth i values 0) <= 10000)) /\ ((Znth i values 0) <> 0)))) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : ((n % ( 2 ) ) = 0)),
  TT && emp 
|--
  “ (OutputPrefix ((@sublist Z) (0) (0) (values)) (@nil Z) ((10000 * 0 ) ÷ 3 ) ) ”
  &&  emp
).

Definition solver_entail_wit_3_4_split_goal_1 :=
forall (values: (@list Z)) (n: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 100000)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((-10000) <= (Znth i values 0)) /\ ((Znth i values 0) <= 10000)) /\ ((Znth i values 0) <> 0)))) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : ((n % ( 2 ) ) = 0)),
  (OutputPrefix ((@sublist Z) (0) (0) (values)) (@nil Z) ((10000 * 0 ) ÷ 3 ) )
.

Definition solver_entail_wit_4_1 :=
forall (values: (@list Z)) (a: Z) (n: Z) (b: Z) (written: (@list Z)) (start: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((-10000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 10000)) /\ ((Znth j values 0) <> 0)))) (PreH5 : (start = 0)) (PreH6 : (0 <= start)) (PreH7 : (start <= n)) (PreH8 : ((n % ( 2 ) ) = (start % ( 2 ) ))) (PreH9 : (OutputPrefix ((@sublist Z) (0) (start) (values)) written ((10000 * start ) ÷ 3 ) )),
  (IntArray.full a n values )
  **  (Int64Array.seg b 0 start written )
  **  (Int64Array.undef_seg b start n )
|--
  EX (written_2: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((-10000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 10000)) /\ ((Znth j values 0) <> 0))) ”
  &&  “ (start = 0) ”
  &&  “ (0 <= start) ”
  &&  “ (start <= start) ”
  &&  “ (start <= n) ”
  &&  “ ((n % ( 2 ) ) = (start % ( 2 ) )) ”
  &&  “ (((start - start ) % ( 2 ) ) = 0) ”
  &&  “ (OutputPrefix ((@sublist Z) (0) (start) (values)) written_2 ((10000 * start ) ÷ 3 ) ) ”
  &&  (IntArray.full a n values )
  **  (Int64Array.seg b 0 start written_2 )
  **  (Int64Array.undef_seg b start n )
.

Definition solver_entail_wit_4_2 :=
forall (values: (@list Z)) (a: Z) (n: Z) (b: Z) (written: (@list Z)) (start: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((-10000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 10000)) /\ ((Znth j values 0) <> 0)))) (PreH5 : (start = 3)) (PreH6 : (0 <= start)) (PreH7 : (start <= n)) (PreH8 : ((n % ( 2 ) ) = (start % ( 2 ) ))) (PreH9 : (OutputPrefix ((@sublist Z) (0) (start) (values)) written ((10000 * start ) ÷ 3 ) )),
  (IntArray.full a n values )
  **  (Int64Array.seg b 0 start written )
  **  (Int64Array.undef_seg b start n )
|--
  EX (written_2: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((-10000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 10000)) /\ ((Znth j values 0) <> 0))) ”
  &&  “ (start = 3) ”
  &&  “ (0 <= start) ”
  &&  “ (start <= start) ”
  &&  “ (start <= n) ”
  &&  “ ((n % ( 2 ) ) = (start % ( 2 ) )) ”
  &&  “ (((start - start ) % ( 2 ) ) = 0) ”
  &&  “ (OutputPrefix ((@sublist Z) (0) (start) (values)) written_2 ((10000 * start ) ÷ 3 ) ) ”
  &&  (IntArray.full a n values )
  **  (Int64Array.seg b 0 start written_2 )
  **  (Int64Array.undef_seg b start n )
.

Definition solver_entail_wit_5_1 :=
(
forall (values: (@list Z)) (a: Z) (n: Z) (b: Z) (written: (@list Z)) (start: Z) (i: Z)  (PreH1 : ((i + 1 ) < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((-10000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 10000)) /\ ((Znth j values 0) <> 0)))) (PreH6 : (start = 0)) (PreH7 : (0 <= start)) (PreH8 : (start <= i)) (PreH9 : (i <= n)) (PreH10 : ((n % ( 2 ) ) = (start % ( 2 ) ))) (PreH11 : (((i - start ) % ( 2 ) ) = 0)) (PreH12 : (OutputPrefix ((@sublist Z) (0) (i) (values)) written ((10000 * start ) ÷ 3 ) )),
  (IntArray.full a n values )
  **  (Int64Array.seg b 0 i written )
  **  (Int64Array.undef_seg b i n )
|--
  EX (written_2: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((-10000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 10000)) /\ ((Znth j values 0) <> 0))) ”
  &&  “ (start = 0) ”
  &&  “ (0 <= start) ”
  &&  “ (start <= i) ”
  &&  “ ((i + 1 ) < n) ”
  &&  “ ((n % ( 2 ) ) = (start % ( 2 ) )) ”
  &&  “ (((i - start ) % ( 2 ) ) = 0) ”
  &&  “ (OutputPrefix ((@sublist Z) (0) (i) (values)) written_2 ((10000 * start ) ÷ 3 ) ) ”
  &&  (IntArray.full a n values )
  **  (Int64Array.seg b 0 i written_2 )
  **  (Int64Array.undef_full (b + (i * sizeof(INT64))) 2 )
  **  (Int64Array.undef_seg b (i + 2 ) n )
) \/
(
forall (values: (@list Z)) (n: Z) (b: Z) (written: (@list Z)) (start: Z) (i: Z)  (PreH1 : ((i + 1 ) < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((-10000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 10000)) /\ ((Znth j values 0) <> 0)))) (PreH6 : (start = 0)) (PreH7 : (0 <= start)) (PreH8 : (start <= i)) (PreH9 : (i <= n)) (PreH10 : ((n % ( 2 ) ) = (start % ( 2 ) ))) (PreH11 : (((i - start ) % ( 2 ) ) = 0)) (PreH12 : (OutputPrefix ((@sublist Z) (0) (i) (values)) written ((10000 * start ) ÷ 3 ) )),
  (Int64Array.undef_seg b i n )
|--
  (Int64Array.undef_full (b + (i * sizeof(INT64))) 2 )
  **  (Int64Array.undef_seg b (i + 2 ) n )
).

Definition solver_entail_wit_5_1_split_goal_spatial :=
forall (values: (@list Z)) (n: Z) (b: Z) (written: (@list Z)) (start: Z) (i: Z)  (PreH1 : ((i + 1 ) < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((-10000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 10000)) /\ ((Znth j values 0) <> 0)))) (PreH6 : (start = 0)) (PreH7 : (0 <= start)) (PreH8 : (start <= i)) (PreH9 : (i <= n)) (PreH10 : ((n % ( 2 ) ) = (start % ( 2 ) ))) (PreH11 : (((i - start ) % ( 2 ) ) = 0)) (PreH12 : (OutputPrefix ((@sublist Z) (0) (i) (values)) written ((10000 * start ) ÷ 3 ) )),
  (Int64Array.undef_seg b i n )
|--
  (Int64Array.undef_full (b + (i * sizeof(INT64))) 2 )
  **  (Int64Array.undef_seg b (i + 2 ) n )
.

Definition solver_entail_wit_5_2 :=
(
forall (values: (@list Z)) (a: Z) (n: Z) (b: Z) (written: (@list Z)) (start: Z) (i: Z)  (PreH1 : ((i + 1 ) < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((-10000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 10000)) /\ ((Znth j values 0) <> 0)))) (PreH6 : (start = 3)) (PreH7 : (0 <= start)) (PreH8 : (start <= i)) (PreH9 : (i <= n)) (PreH10 : ((n % ( 2 ) ) = (start % ( 2 ) ))) (PreH11 : (((i - start ) % ( 2 ) ) = 0)) (PreH12 : (OutputPrefix ((@sublist Z) (0) (i) (values)) written ((10000 * start ) ÷ 3 ) )),
  (IntArray.full a n values )
  **  (Int64Array.seg b 0 i written )
  **  (Int64Array.undef_seg b i n )
|--
  EX (written_2: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((-10000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 10000)) /\ ((Znth j values 0) <> 0))) ”
  &&  “ (start = 3) ”
  &&  “ (0 <= start) ”
  &&  “ (start <= i) ”
  &&  “ ((i + 1 ) < n) ”
  &&  “ ((n % ( 2 ) ) = (start % ( 2 ) )) ”
  &&  “ (((i - start ) % ( 2 ) ) = 0) ”
  &&  “ (OutputPrefix ((@sublist Z) (0) (i) (values)) written_2 ((10000 * start ) ÷ 3 ) ) ”
  &&  (IntArray.full a n values )
  **  (Int64Array.seg b 0 i written_2 )
  **  (Int64Array.undef_full (b + (i * sizeof(INT64))) 2 )
  **  (Int64Array.undef_seg b (i + 2 ) n )
) \/
(
forall (values: (@list Z)) (n: Z) (b: Z) (written: (@list Z)) (start: Z) (i: Z)  (PreH1 : ((i + 1 ) < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((-10000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 10000)) /\ ((Znth j values 0) <> 0)))) (PreH6 : (start = 3)) (PreH7 : (0 <= start)) (PreH8 : (start <= i)) (PreH9 : (i <= n)) (PreH10 : ((n % ( 2 ) ) = (start % ( 2 ) ))) (PreH11 : (((i - start ) % ( 2 ) ) = 0)) (PreH12 : (OutputPrefix ((@sublist Z) (0) (i) (values)) written ((10000 * start ) ÷ 3 ) )),
  (Int64Array.undef_seg b i n )
|--
  (Int64Array.undef_full (b + (i * sizeof(INT64))) 2 )
  **  (Int64Array.undef_seg b (i + 2 ) n )
).

Definition solver_entail_wit_5_2_split_goal_spatial :=
forall (values: (@list Z)) (n: Z) (b: Z) (written: (@list Z)) (start: Z) (i: Z)  (PreH1 : ((i + 1 ) < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((-10000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 10000)) /\ ((Znth j values 0) <> 0)))) (PreH6 : (start = 3)) (PreH7 : (0 <= start)) (PreH8 : (start <= i)) (PreH9 : (i <= n)) (PreH10 : ((n % ( 2 ) ) = (start % ( 2 ) ))) (PreH11 : (((i - start ) % ( 2 ) ) = 0)) (PreH12 : (OutputPrefix ((@sublist Z) (0) (i) (values)) written ((10000 * start ) ÷ 3 ) )),
  (Int64Array.undef_seg b i n )
|--
  (Int64Array.undef_full (b + (i * sizeof(INT64))) 2 )
  **  (Int64Array.undef_seg b (i + 2 ) n )
.

Definition solver_entail_wit_6_1 :=
(
forall (values: (@list Z)) (a: Z) (n: Z) (b: Z) (written: (@list Z)) (start: Z) (i: Z) (pair_out: (@list Z))  (PreH1 : (OutputPrefix ((@cons Z) ((Znth i values 0)) (((@cons Z) ((Znth (i + 1 ) values 0)) ((@nil Z))))) pair_out 0 )) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((-10000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 10000)) /\ ((Znth j values 0) <> 0)))) (PreH6 : (start = 0)) (PreH7 : (0 <= start)) (PreH8 : (start <= i)) (PreH9 : ((i + 1 ) < n)) (PreH10 : ((n % ( 2 ) ) = (start % ( 2 ) ))) (PreH11 : (((i - start ) % ( 2 ) ) = 0)) (PreH12 : (OutputPrefix ((@sublist Z) (0) (i) (values)) written ((10000 * start ) ÷ 3 ) )),
  (Int64Array.full (b + (i * sizeof(INT64))) 2 pair_out )
  **  (IntArray.full a n values )
  **  (Int64Array.seg b 0 i written )
  **  (Int64Array.undef_seg b (i + 2 ) n )
|--
  EX (written_2: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((-10000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 10000)) /\ ((Znth j values 0) <> 0))) ”
  &&  “ (start = 0) ”
  &&  “ (0 <= start) ”
  &&  “ (start <= (i + 2 )) ”
  &&  “ ((i + 2 ) <= n) ”
  &&  “ ((n % ( 2 ) ) = (start % ( 2 ) )) ”
  &&  “ ((((i + 2 ) - start ) % ( 2 ) ) = 0) ”
  &&  “ (OutputPrefix ((@sublist Z) (0) ((i + 2 )) (values)) written_2 ((10000 * start ) ÷ 3 ) ) ”
  &&  (IntArray.full a n values )
  **  (Int64Array.seg b 0 (i + 2 ) written_2 )
  **  (Int64Array.undef_seg b (i + 2 ) n )
) \/
(
forall (values: (@list Z)) (n: Z) (b: Z) (written: (@list Z)) (start: Z) (i: Z) (pair_out: (@list Z))  (PreH1 : (OutputPrefix ((@cons Z) ((Znth i values 0)) (((@cons Z) ((Znth (i + 1 ) values 0)) ((@nil Z))))) pair_out 0 )) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((-10000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 10000)) /\ ((Znth j values 0) <> 0)))) (PreH6 : (start = 0)) (PreH7 : (0 <= start)) (PreH8 : (start <= i)) (PreH9 : ((i + 1 ) < n)) (PreH10 : ((n % ( 2 ) ) = (start % ( 2 ) ))) (PreH11 : (((i - start ) % ( 2 ) ) = 0)) (PreH12 : (OutputPrefix ((@sublist Z) (0) (i) (values)) written ((10000 * start ) ÷ 3 ) )),
  (Int64Array.full (b + (i * sizeof(INT64))) 2 pair_out )
  **  (Int64Array.seg b 0 i written )
|--
  EX (written_2: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((-10000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 10000)) /\ ((Znth j values 0) <> 0))) ”
  &&  “ (start = 0) ”
  &&  “ (0 <= start) ”
  &&  “ (start <= (i + 2 )) ”
  &&  “ ((i + 2 ) <= n) ”
  &&  “ ((n % ( 2 ) ) = (start % ( 2 ) )) ”
  &&  “ ((((i + 2 ) - start ) % ( 2 ) ) = 0) ”
  &&  “ (OutputPrefix ((@sublist Z) (0) ((i + 2 )) (values)) written_2 ((10000 * start ) ÷ 3 ) ) ”
  &&  (Int64Array.seg b 0 (i + 2 ) written_2 )
).

Definition solver_entail_wit_6_2 :=
(
forall (values: (@list Z)) (a: Z) (n: Z) (b: Z) (written: (@list Z)) (start: Z) (i: Z) (pair_out: (@list Z))  (PreH1 : (OutputPrefix ((@cons Z) ((Znth i values 0)) (((@cons Z) ((Znth (i + 1 ) values 0)) ((@nil Z))))) pair_out 0 )) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((-10000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 10000)) /\ ((Znth j values 0) <> 0)))) (PreH6 : (start = 3)) (PreH7 : (0 <= start)) (PreH8 : (start <= i)) (PreH9 : ((i + 1 ) < n)) (PreH10 : ((n % ( 2 ) ) = (start % ( 2 ) ))) (PreH11 : (((i - start ) % ( 2 ) ) = 0)) (PreH12 : (OutputPrefix ((@sublist Z) (0) (i) (values)) written ((10000 * start ) ÷ 3 ) )),
  (Int64Array.full (b + (i * sizeof(INT64))) 2 pair_out )
  **  (IntArray.full a n values )
  **  (Int64Array.seg b 0 i written )
  **  (Int64Array.undef_seg b (i + 2 ) n )
|--
  EX (written_2: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((-10000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 10000)) /\ ((Znth j values 0) <> 0))) ”
  &&  “ (start = 3) ”
  &&  “ (0 <= start) ”
  &&  “ (start <= (i + 2 )) ”
  &&  “ ((i + 2 ) <= n) ”
  &&  “ ((n % ( 2 ) ) = (start % ( 2 ) )) ”
  &&  “ ((((i + 2 ) - start ) % ( 2 ) ) = 0) ”
  &&  “ (OutputPrefix ((@sublist Z) (0) ((i + 2 )) (values)) written_2 ((10000 * start ) ÷ 3 ) ) ”
  &&  (IntArray.full a n values )
  **  (Int64Array.seg b 0 (i + 2 ) written_2 )
  **  (Int64Array.undef_seg b (i + 2 ) n )
) \/
(
forall (values: (@list Z)) (n: Z) (b: Z) (written: (@list Z)) (start: Z) (i: Z) (pair_out: (@list Z))  (PreH1 : (OutputPrefix ((@cons Z) ((Znth i values 0)) (((@cons Z) ((Znth (i + 1 ) values 0)) ((@nil Z))))) pair_out 0 )) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((-10000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 10000)) /\ ((Znth j values 0) <> 0)))) (PreH6 : (start = 3)) (PreH7 : (0 <= start)) (PreH8 : (start <= i)) (PreH9 : ((i + 1 ) < n)) (PreH10 : ((n % ( 2 ) ) = (start % ( 2 ) ))) (PreH11 : (((i - start ) % ( 2 ) ) = 0)) (PreH12 : (OutputPrefix ((@sublist Z) (0) (i) (values)) written ((10000 * start ) ÷ 3 ) )),
  (Int64Array.full (b + (i * sizeof(INT64))) 2 pair_out )
  **  (Int64Array.seg b 0 i written )
|--
  EX (written_2: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((-10000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 10000)) /\ ((Znth j values 0) <> 0))) ”
  &&  “ (start = 3) ”
  &&  “ (0 <= start) ”
  &&  “ (start <= (i + 2 )) ”
  &&  “ ((i + 2 ) <= n) ”
  &&  “ ((n % ( 2 ) ) = (start % ( 2 ) )) ”
  &&  “ ((((i + 2 ) - start ) % ( 2 ) ) = 0) ”
  &&  “ (OutputPrefix ((@sublist Z) (0) ((i + 2 )) (values)) written_2 ((10000 * start ) ÷ 3 ) ) ”
  &&  (Int64Array.seg b 0 (i + 2 ) written_2 )
).

Definition solver_return_wit_1 :=
(
forall (values: (@list Z)) (a: Z) (n: Z) (b: Z) (written: (@list Z)) (start: Z) (i: Z)  (PreH1 : ((i + 1 ) >= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((-10000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 10000)) /\ ((Znth j values 0) <> 0)))) (PreH6 : (start = 0)) (PreH7 : (0 <= start)) (PreH8 : (start <= i)) (PreH9 : (i <= n)) (PreH10 : ((n % ( 2 ) ) = (start % ( 2 ) ))) (PreH11 : (((i - start ) % ( 2 ) ) = 0)) (PreH12 : (OutputPrefix ((@sublist Z) (0) (i) (values)) written ((10000 * start ) ÷ 3 ) )),
  (IntArray.full a n values )
  **  (Int64Array.seg b 0 i written )
  **  (Int64Array.undef_seg b i n )
|--
  EX (out: (@list Z)) ,
  “ (Spec values out ) ”
  &&  (IntArray.full a n values )
  **  (Int64Array.full b n out )
) \/
(
forall (values: (@list Z)) (n: Z) (b: Z) (written: (@list Z)) (start: Z) (i: Z)  (PreH1 : ((i + 1 ) >= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((-10000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 10000)) /\ ((Znth j values 0) <> 0)))) (PreH6 : (start = 0)) (PreH7 : (0 <= start)) (PreH8 : (start <= i)) (PreH9 : (i <= n)) (PreH10 : ((n % ( 2 ) ) = (start % ( 2 ) ))) (PreH11 : (((i - start ) % ( 2 ) ) = 0)) (PreH12 : (OutputPrefix ((@sublist Z) (0) (i) (values)) written ((10000 * start ) ÷ 3 ) )),
  (Int64Array.seg b 0 i written )
  **  (Int64Array.undef_seg b i n )
|--
  EX (out: (@list Z)) ,
  “ (Spec values out ) ”
  &&  (Int64Array.full b n out )
).

Definition solver_return_wit_2 :=
(
forall (values: (@list Z)) (a: Z) (n: Z) (b: Z) (written: (@list Z)) (start: Z) (i: Z)  (PreH1 : ((i + 1 ) >= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((-10000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 10000)) /\ ((Znth j values 0) <> 0)))) (PreH6 : (start = 3)) (PreH7 : (0 <= start)) (PreH8 : (start <= i)) (PreH9 : (i <= n)) (PreH10 : ((n % ( 2 ) ) = (start % ( 2 ) ))) (PreH11 : (((i - start ) % ( 2 ) ) = 0)) (PreH12 : (OutputPrefix ((@sublist Z) (0) (i) (values)) written ((10000 * start ) ÷ 3 ) )),
  (IntArray.full a n values )
  **  (Int64Array.seg b 0 i written )
  **  (Int64Array.undef_seg b i n )
|--
  EX (out: (@list Z)) ,
  “ (Spec values out ) ”
  &&  (IntArray.full a n values )
  **  (Int64Array.full b n out )
) \/
(
forall (values: (@list Z)) (n: Z) (b: Z) (written: (@list Z)) (start: Z) (i: Z)  (PreH1 : ((i + 1 ) >= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((-10000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 10000)) /\ ((Znth j values 0) <> 0)))) (PreH6 : (start = 3)) (PreH7 : (0 <= start)) (PreH8 : (start <= i)) (PreH9 : (i <= n)) (PreH10 : ((n % ( 2 ) ) = (start % ( 2 ) ))) (PreH11 : (((i - start ) % ( 2 ) ) = 0)) (PreH12 : (OutputPrefix ((@sublist Z) (0) (i) (values)) written ((10000 * start ) ÷ 3 ) )),
  (Int64Array.seg b 0 i written )
  **  (Int64Array.undef_seg b i n )
|--
  EX (out: (@list Z)) ,
  “ (Spec values out ) ”
  &&  (Int64Array.full b n out )
).

Definition solver_partial_solve_wit_1 :=
forall (values: (@list Z)) (a: Z) (n: Z) (b: Z)  (PreH1 : (3 <= n)) (PreH2 : (0 <= INT_MAX)) (PreH3 : (0 >= INT_MIN)) (PreH4 : (2 <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((-10000) <= (Znth i values 0)) /\ ((Znth i values 0) <= 10000)) /\ ((Znth i values 0) <> 0)))) (PreH7 : (n = ((@Zlength Z) (values)))) (PreH8 : ((n % ( 2 ) ) <> 0)),
  (IntArray.full a n values )
  **  (Int64Array.undef_full b n )
|--
  “ (3 <= n) ”
  &&  “ (0 <= INT_MAX) ”
  &&  “ (0 >= INT_MIN) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((-10000) <= (Znth i values 0)) /\ ((Znth i values 0) <= 10000)) /\ ((Znth i values 0) <> 0))) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ ((n % ( 2 ) ) <> 0) ”
  &&  (((a + (2 * sizeof(INT)))) # Int  |-> (Znth 2 values 0))
  **  (IntArray.missing_i a 2 0 n values )
  **  (Int64Array.undef_full b n )
.

Definition solver_partial_solve_wit_2 :=
forall (values: (@list Z)) (a: Z) (n: Z) (b: Z)  (PreH1 : (3 <= n)) (PreH2 : (0 <= INT_MAX)) (PreH3 : (0 >= INT_MIN)) (PreH4 : (2 <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((-10000) <= (Znth i values 0)) /\ ((Znth i values 0) <= 10000)) /\ ((Znth i values 0) <> 0)))) (PreH7 : (n = ((@Zlength Z) (values)))) (PreH8 : ((n % ( 2 ) ) <> 0)),
  (IntArray.full a n values )
  **  (Int64Array.undef_full b n )
|--
  “ (3 <= n) ”
  &&  “ (0 <= INT_MAX) ”
  &&  “ (0 >= INT_MIN) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((-10000) <= (Znth i values 0)) /\ ((Znth i values 0) <= 10000)) /\ ((Znth i values 0) <> 0))) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ ((n % ( 2 ) ) <> 0) ”
  &&  (((a + (1 * sizeof(INT)))) # Int  |-> (Znth 1 values 0))
  **  (IntArray.missing_i a 1 0 n values )
  **  (Int64Array.undef_full b n )
.

Definition solver_partial_solve_wit_3 :=
forall (values: (@list Z)) (a: Z) (n: Z) (b: Z)  (PreH1 : (3 <= n)) (PreH2 : (0 <= INT_MAX)) (PreH3 : (0 >= INT_MIN)) (PreH4 : (2 <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((-10000) <= (Znth i values 0)) /\ ((Znth i values 0) <= 10000)) /\ ((Znth i values 0) <> 0)))) (PreH7 : (n = ((@Zlength Z) (values)))) (PreH8 : ((n % ( 2 ) ) <> 0)),
  (IntArray.full a n values )
  **  (Int64Array.undef_full b n )
|--
  “ (3 <= n) ”
  &&  “ (0 <= INT_MAX) ”
  &&  “ (0 >= INT_MIN) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((-10000) <= (Znth i values 0)) /\ ((Znth i values 0) <= 10000)) /\ ((Znth i values 0) <> 0))) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ ((n % ( 2 ) ) <> 0) ”
  &&  (((a + (0 * sizeof(INT)))) # Int  |-> (Znth 0 values 0))
  **  (IntArray.missing_i a 0 0 n values )
  **  (Int64Array.undef_full b n )
.

Definition solver_partial_solve_wit_4 :=
forall (values: (@list Z)) (a: Z) (n: Z) (b: Z)  (PreH1 : (((Znth 0 values 0) + (Znth 1 values 0) ) <> 0)) (PreH2 : (3 <= n)) (PreH3 : (0 <= INT_MAX)) (PreH4 : (0 >= INT_MIN)) (PreH5 : (2 <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((-10000) <= (Znth i values 0)) /\ ((Znth i values 0) <= 10000)) /\ ((Znth i values 0) <> 0)))) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : ((n % ( 2 ) ) <> 0)),
  (IntArray.full a n values )
  **  (Int64Array.undef_full b n )
|--
  “ (((Znth 0 values 0) + (Znth 1 values 0) ) <> 0) ”
  &&  “ (3 <= n) ”
  &&  “ (0 <= INT_MAX) ”
  &&  “ (0 >= INT_MIN) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((-10000) <= (Znth i values 0)) /\ ((Znth i values 0) <= 10000)) /\ ((Znth i values 0) <> 0))) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ ((n % ( 2 ) ) <> 0) ”
  &&  (((b + (0 * sizeof(INT64)))) # Int64  |->_)
  **  (Int64Array.undef_seg b 1 n )
  **  (IntArray.full a n values )
.

Definition solver_partial_solve_wit_5 :=
forall (values: (@list Z)) (a: Z) (n: Z) (b: Z)  (PreH1 : (((Znth 0 values 0) + (Znth 1 values 0) ) <> 0)) (PreH2 : (3 <= n)) (PreH3 : (0 <= INT_MAX)) (PreH4 : (0 >= INT_MIN)) (PreH5 : (2 <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((-10000) <= (Znth i values 0)) /\ ((Znth i values 0) <= 10000)) /\ ((Znth i values 0) <> 0)))) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : ((n % ( 2 ) ) <> 0)),
  (((b + (0 * sizeof(INT64)))) # Int64  |-> (Znth 2 values 0))
  **  (Int64Array.undef_seg b 1 n )
  **  (IntArray.full a n values )
|--
  “ (((Znth 0 values 0) + (Znth 1 values 0) ) <> 0) ”
  &&  “ (3 <= n) ”
  &&  “ (0 <= INT_MAX) ”
  &&  “ (0 >= INT_MIN) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((-10000) <= (Znth i values 0)) /\ ((Znth i values 0) <= 10000)) /\ ((Znth i values 0) <> 0))) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ ((n % ( 2 ) ) <> 0) ”
  &&  (((b + (1 * sizeof(INT64)))) # Int64  |->_)
  **  (Int64Array.undef_seg b (1 + 1 ) n )
  **  (((b + (0 * sizeof(INT64)))) # Int64  |-> (Znth 2 values 0))
  **  (IntArray.full a n values )
.

Definition solver_partial_solve_wit_6 :=
forall (values: (@list Z)) (a: Z) (n: Z) (b: Z)  (PreH1 : (((Znth 0 values 0) + (Znth 1 values 0) ) <> 0)) (PreH2 : (3 <= n)) (PreH3 : (0 <= INT_MAX)) (PreH4 : (0 >= INT_MIN)) (PreH5 : (2 <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((-10000) <= (Znth i values 0)) /\ ((Znth i values 0) <= 10000)) /\ ((Znth i values 0) <> 0)))) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : ((n % ( 2 ) ) <> 0)),
  (((b + (1 * sizeof(INT64)))) # Int64  |-> (Znth 2 values 0))
  **  (Int64Array.undef_seg b (1 + 1 ) n )
  **  (((b + (0 * sizeof(INT64)))) # Int64  |-> (Znth 2 values 0))
  **  (IntArray.full a n values )
|--
  “ (((Znth 0 values 0) + (Znth 1 values 0) ) <> 0) ”
  &&  “ (3 <= n) ”
  &&  “ (0 <= INT_MAX) ”
  &&  “ (0 >= INT_MIN) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((-10000) <= (Znth i values 0)) /\ ((Znth i values 0) <= 10000)) /\ ((Znth i values 0) <> 0))) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ ((n % ( 2 ) ) <> 0) ”
  &&  (((b + (2 * sizeof(INT64)))) # Int64  |->_)
  **  (Int64Array.undef_missing_i b 2 (1 + 1 ) n )
  **  (((b + (1 * sizeof(INT64)))) # Int64  |-> (Znth 2 values 0))
  **  (((b + (0 * sizeof(INT64)))) # Int64  |-> (Znth 2 values 0))
  **  (IntArray.full a n values )
.

Definition solver_partial_solve_wit_7 :=
forall (values: (@list Z)) (a: Z) (n: Z) (b: Z)  (PreH1 : (((Znth 0 values 0) + (Znth 2 values 0) ) <> 0)) (PreH2 : (((Znth 0 values 0) + (Znth 1 values 0) ) = 0)) (PreH3 : (3 <= n)) (PreH4 : (0 <= INT_MAX)) (PreH5 : (0 >= INT_MIN)) (PreH6 : (2 <= n)) (PreH7 : (n <= 100000)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((-10000) <= (Znth i values 0)) /\ ((Znth i values 0) <= 10000)) /\ ((Znth i values 0) <> 0)))) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : ((n % ( 2 ) ) <> 0)),
  (IntArray.full a n values )
  **  (Int64Array.undef_full b n )
|--
  “ (((Znth 0 values 0) + (Znth 2 values 0) ) <> 0) ”
  &&  “ (((Znth 0 values 0) + (Znth 1 values 0) ) = 0) ”
  &&  “ (3 <= n) ”
  &&  “ (0 <= INT_MAX) ”
  &&  “ (0 >= INT_MIN) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((-10000) <= (Znth i values 0)) /\ ((Znth i values 0) <= 10000)) /\ ((Znth i values 0) <> 0))) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ ((n % ( 2 ) ) <> 0) ”
  &&  (((b + (0 * sizeof(INT64)))) # Int64  |->_)
  **  (Int64Array.undef_seg b 1 n )
  **  (IntArray.full a n values )
.

Definition solver_partial_solve_wit_8 :=
forall (values: (@list Z)) (a: Z) (n: Z) (b: Z)  (PreH1 : (((Znth 0 values 0) + (Znth 2 values 0) ) <> 0)) (PreH2 : (((Znth 0 values 0) + (Znth 1 values 0) ) = 0)) (PreH3 : (3 <= n)) (PreH4 : (0 <= INT_MAX)) (PreH5 : (0 >= INT_MIN)) (PreH6 : (2 <= n)) (PreH7 : (n <= 100000)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((-10000) <= (Znth i values 0)) /\ ((Znth i values 0) <= 10000)) /\ ((Znth i values 0) <> 0)))) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : ((n % ( 2 ) ) <> 0)),
  (((b + (0 * sizeof(INT64)))) # Int64  |-> (Znth 1 values 0))
  **  (Int64Array.undef_seg b 1 n )
  **  (IntArray.full a n values )
|--
  “ (((Znth 0 values 0) + (Znth 2 values 0) ) <> 0) ”
  &&  “ (((Znth 0 values 0) + (Znth 1 values 0) ) = 0) ”
  &&  “ (3 <= n) ”
  &&  “ (0 <= INT_MAX) ”
  &&  “ (0 >= INT_MIN) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((-10000) <= (Znth i values 0)) /\ ((Znth i values 0) <= 10000)) /\ ((Znth i values 0) <> 0))) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ ((n % ( 2 ) ) <> 0) ”
  &&  (((b + (2 * sizeof(INT64)))) # Int64  |->_)
  **  (Int64Array.undef_missing_i b 2 1 n )
  **  (((b + (0 * sizeof(INT64)))) # Int64  |-> (Znth 1 values 0))
  **  (IntArray.full a n values )
.

Definition solver_partial_solve_wit_9 :=
forall (values: (@list Z)) (a: Z) (n: Z) (b: Z) (start: Z) (x: Z) (y: Z) (z: Z)  (PreH1 : (start = 0)) (PreH2 : (3 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : ((n % ( 2 ) ) <> 0)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((-10000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 10000)) /\ ((Znth j values 0) <> 0)))) (PreH7 : (x = (Znth 0 values 0))) (PreH8 : (y = (Znth 1 values 0))) (PreH9 : (z = (Znth 2 values 0))) (PreH10 : ((x + y ) = 0)) (PreH11 : ((x + z ) <> 0)),
  (IntArray.full a n values )
  **  (Int64Array.seg b 0 1 ((@cons Z) (y) ((@nil Z))) )
  **  (Int64Array.undef_seg b 1 2 )
  **  (Int64Array.seg b 2 3 ((@cons Z) (y) ((@nil Z))) )
  **  (Int64Array.undef_seg b 3 n )
|--
  “ (start = 0) ”
  &&  “ (3 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ ((n % ( 2 ) ) <> 0) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((-10000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 10000)) /\ ((Znth j values 0) <> 0))) ”
  &&  “ (x = (Znth 0 values 0)) ”
  &&  “ (y = (Znth 1 values 0)) ”
  &&  “ (z = (Znth 2 values 0)) ”
  &&  “ ((x + y ) = 0) ”
  &&  “ ((x + z ) <> 0) ”
  &&  (((b + (1 * sizeof(INT64)))) # Int64  |->_)
  **  (IntArray.full a n values )
  **  (Int64Array.seg b 0 1 ((@cons Z) (y) ((@nil Z))) )
  **  (Int64Array.seg b 2 3 ((@cons Z) (y) ((@nil Z))) )
  **  (Int64Array.undef_seg b 3 n )
.

Definition solver_partial_solve_wit_10 :=
forall (values: (@list Z)) (a: Z) (n: Z) (b: Z)  (PreH1 : (((Znth 0 values 0) + (Znth 2 values 0) ) = 0)) (PreH2 : (((Znth 0 values 0) + (Znth 1 values 0) ) = 0)) (PreH3 : (3 <= n)) (PreH4 : (0 <= INT_MAX)) (PreH5 : (0 >= INT_MIN)) (PreH6 : (2 <= n)) (PreH7 : (n <= 100000)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((-10000) <= (Znth i values 0)) /\ ((Znth i values 0) <= 10000)) /\ ((Znth i values 0) <> 0)))) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : ((n % ( 2 ) ) <> 0)),
  (IntArray.full a n values )
  **  (Int64Array.undef_full b n )
|--
  “ (((Znth 0 values 0) + (Znth 2 values 0) ) = 0) ”
  &&  “ (((Znth 0 values 0) + (Znth 1 values 0) ) = 0) ”
  &&  “ (3 <= n) ”
  &&  “ (0 <= INT_MAX) ”
  &&  “ (0 >= INT_MIN) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((-10000) <= (Znth i values 0)) /\ ((Znth i values 0) <= 10000)) /\ ((Znth i values 0) <> 0))) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ ((n % ( 2 ) ) <> 0) ”
  &&  (((b + (1 * sizeof(INT64)))) # Int64  |->_)
  **  (Int64Array.undef_missing_i b 1 0 n )
  **  (IntArray.full a n values )
.

Definition solver_partial_solve_wit_11 :=
forall (values: (@list Z)) (a: Z) (n: Z) (b: Z)  (PreH1 : (((Znth 0 values 0) + (Znth 2 values 0) ) = 0)) (PreH2 : (((Znth 0 values 0) + (Znth 1 values 0) ) = 0)) (PreH3 : (3 <= n)) (PreH4 : (0 <= INT_MAX)) (PreH5 : (0 >= INT_MIN)) (PreH6 : (2 <= n)) (PreH7 : (n <= 100000)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((-10000) <= (Znth i values 0)) /\ ((Znth i values 0) <= 10000)) /\ ((Znth i values 0) <> 0)))) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : ((n % ( 2 ) ) <> 0)),
  (Int64Array.mixed_full b n ((@replace_Znth (@option Z)) (1) (((@Some Z) ((Znth 0 values 0)))) (((@repeat_Z (@option Z)) ((@None Z)) (n)))) )
  **  (IntArray.full a n values )
|--
  “ (((Znth 0 values 0) + (Znth 2 values 0) ) = 0) ”
  &&  “ (((Znth 0 values 0) + (Znth 1 values 0) ) = 0) ”
  &&  “ (3 <= n) ”
  &&  “ (0 <= INT_MAX) ”
  &&  “ (0 >= INT_MIN) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((-10000) <= (Znth i values 0)) /\ ((Znth i values 0) <= 10000)) /\ ((Znth i values 0) <> 0))) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ ((n % ( 2 ) ) <> 0) ”
  &&  (((b + (2 * sizeof(INT64)))) # Int64  |->_)
  **  (Int64Array.mixed_missing_i b 2 0 n ((@replace_Znth (@option Z)) (1) (((@Some Z) ((Znth 0 values 0)))) (((@repeat_Z (@option Z)) ((@None Z)) (n)))) )
  **  (IntArray.full a n values )
.

Definition solver_partial_solve_wit_12 :=
forall (values: (@list Z)) (a: Z) (n: Z) (b: Z)  (PreH1 : (((Znth 0 values 0) + (Znth 2 values 0) ) = 0)) (PreH2 : (((Znth 0 values 0) + (Znth 1 values 0) ) = 0)) (PreH3 : (3 <= n)) (PreH4 : (0 <= INT_MAX)) (PreH5 : (0 >= INT_MIN)) (PreH6 : (2 <= n)) (PreH7 : (n <= 100000)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((-10000) <= (Znth i values 0)) /\ ((Znth i values 0) <= 10000)) /\ ((Znth i values 0) <> 0)))) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : ((n % ( 2 ) ) <> 0)),
  (Int64Array.mixed_full b n ((@replace_Znth (@option Z)) (2) (((@Some Z) ((Znth 0 values 0)))) (((@replace_Znth (@option Z)) (1) (((@Some Z) ((Znth 0 values 0)))) (((@repeat_Z (@option Z)) ((@None Z)) (n)))))) )
  **  (IntArray.full a n values )
|--
  “ (((Znth 0 values 0) + (Znth 2 values 0) ) = 0) ”
  &&  “ (((Znth 0 values 0) + (Znth 1 values 0) ) = 0) ”
  &&  “ (3 <= n) ”
  &&  “ (0 <= INT_MAX) ”
  &&  “ (0 >= INT_MIN) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((-10000) <= (Znth i values 0)) /\ ((Znth i values 0) <= 10000)) /\ ((Znth i values 0) <> 0))) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ ((n % ( 2 ) ) <> 0) ”
  &&  (((b + (0 * sizeof(INT64)))) # Int64  |->_)
  **  (Int64Array.mixed_missing_i b 0 0 n ((@replace_Znth (@option Z)) (2) (((@Some Z) ((Znth 0 values 0)))) (((@replace_Znth (@option Z)) (1) (((@Some Z) ((Znth 0 values 0)))) (((@repeat_Z (@option Z)) ((@None Z)) (n)))))) )
  **  (IntArray.full a n values )
.

Definition solver_partial_solve_wit_13 :=
forall (values: (@list Z)) (a: Z) (n: Z) (b: Z) (written: (@list Z)) (start: Z) (i: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((-10000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 10000)) /\ ((Znth j values 0) <> 0)))) (PreH5 : (start = 0)) (PreH6 : (0 <= start)) (PreH7 : (start <= i)) (PreH8 : ((i + 1 ) < n)) (PreH9 : ((n % ( 2 ) ) = (start % ( 2 ) ))) (PreH10 : (((i - start ) % ( 2 ) ) = 0)) (PreH11 : (OutputPrefix ((@sublist Z) (0) (i) (values)) written ((10000 * start ) ÷ 3 ) )),
  (IntArray.full a n values )
  **  (Int64Array.seg b 0 i written )
  **  (Int64Array.undef_full (b + (i * sizeof(INT64))) 2 )
  **  (Int64Array.undef_seg b (i + 2 ) n )
|--
  “ (2 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((-10000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 10000)) /\ ((Znth j values 0) <> 0))) ”
  &&  “ (start = 0) ”
  &&  “ (0 <= start) ”
  &&  “ (start <= i) ”
  &&  “ ((i + 1 ) < n) ”
  &&  “ ((n % ( 2 ) ) = (start % ( 2 ) )) ”
  &&  “ (((i - start ) % ( 2 ) ) = 0) ”
  &&  “ (OutputPrefix ((@sublist Z) (0) (i) (values)) written ((10000 * start ) ÷ 3 ) ) ”
  &&  (((a + (i * sizeof(INT)))) # Int  |-> (Znth i values 0))
  **  (IntArray.missing_i a i 0 n values )
  **  (Int64Array.seg b 0 i written )
  **  (Int64Array.undef_full (b + (i * sizeof(INT64))) 2 )
  **  (Int64Array.undef_seg b (i + 2 ) n )
.

Definition solver_partial_solve_wit_14 :=
forall (values: (@list Z)) (a: Z) (n: Z) (b: Z) (written: (@list Z)) (start: Z) (i: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((-10000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 10000)) /\ ((Znth j values 0) <> 0)))) (PreH5 : (start = 0)) (PreH6 : (0 <= start)) (PreH7 : (start <= i)) (PreH8 : ((i + 1 ) < n)) (PreH9 : ((n % ( 2 ) ) = (start % ( 2 ) ))) (PreH10 : (((i - start ) % ( 2 ) ) = 0)) (PreH11 : (OutputPrefix ((@sublist Z) (0) (i) (values)) written ((10000 * start ) ÷ 3 ) )),
  (IntArray.full a n values )
  **  (Int64Array.seg b 0 i written )
  **  (Int64Array.undef_full (b + (i * sizeof(INT64))) 2 )
  **  (Int64Array.undef_seg b (i + 2 ) n )
|--
  “ (2 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((-10000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 10000)) /\ ((Znth j values 0) <> 0))) ”
  &&  “ (start = 0) ”
  &&  “ (0 <= start) ”
  &&  “ (start <= i) ”
  &&  “ ((i + 1 ) < n) ”
  &&  “ ((n % ( 2 ) ) = (start % ( 2 ) )) ”
  &&  “ (((i - start ) % ( 2 ) ) = 0) ”
  &&  “ (OutputPrefix ((@sublist Z) (0) (i) (values)) written ((10000 * start ) ÷ 3 ) ) ”
  &&  (((a + ((i + 1 ) * sizeof(INT)))) # Int  |-> (Znth (i + 1 ) values 0))
  **  (IntArray.missing_i a (i + 1 ) 0 n values )
  **  (Int64Array.seg b 0 i written )
  **  (Int64Array.undef_full (b + (i * sizeof(INT64))) 2 )
  **  (Int64Array.undef_seg b (i + 2 ) n )
.

Definition solver_partial_solve_wit_15 :=
forall (values: (@list Z)) (a: Z) (n: Z) (b: Z) (written: (@list Z)) (start: Z) (i: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((-10000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 10000)) /\ ((Znth j values 0) <> 0)))) (PreH5 : (start = 3)) (PreH6 : (0 <= start)) (PreH7 : (start <= i)) (PreH8 : ((i + 1 ) < n)) (PreH9 : ((n % ( 2 ) ) = (start % ( 2 ) ))) (PreH10 : (((i - start ) % ( 2 ) ) = 0)) (PreH11 : (OutputPrefix ((@sublist Z) (0) (i) (values)) written ((10000 * start ) ÷ 3 ) )),
  (IntArray.full a n values )
  **  (Int64Array.seg b 0 i written )
  **  (Int64Array.undef_full (b + (i * sizeof(INT64))) 2 )
  **  (Int64Array.undef_seg b (i + 2 ) n )
|--
  “ (2 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((-10000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 10000)) /\ ((Znth j values 0) <> 0))) ”
  &&  “ (start = 3) ”
  &&  “ (0 <= start) ”
  &&  “ (start <= i) ”
  &&  “ ((i + 1 ) < n) ”
  &&  “ ((n % ( 2 ) ) = (start % ( 2 ) )) ”
  &&  “ (((i - start ) % ( 2 ) ) = 0) ”
  &&  “ (OutputPrefix ((@sublist Z) (0) (i) (values)) written ((10000 * start ) ÷ 3 ) ) ”
  &&  (((a + (i * sizeof(INT)))) # Int  |-> (Znth i values 0))
  **  (IntArray.missing_i a i 0 n values )
  **  (Int64Array.seg b 0 i written )
  **  (Int64Array.undef_full (b + (i * sizeof(INT64))) 2 )
  **  (Int64Array.undef_seg b (i + 2 ) n )
.

Definition solver_partial_solve_wit_16 :=
forall (values: (@list Z)) (a: Z) (n: Z) (b: Z) (written: (@list Z)) (start: Z) (i: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((-10000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 10000)) /\ ((Znth j values 0) <> 0)))) (PreH5 : (start = 3)) (PreH6 : (0 <= start)) (PreH7 : (start <= i)) (PreH8 : ((i + 1 ) < n)) (PreH9 : ((n % ( 2 ) ) = (start % ( 2 ) ))) (PreH10 : (((i - start ) % ( 2 ) ) = 0)) (PreH11 : (OutputPrefix ((@sublist Z) (0) (i) (values)) written ((10000 * start ) ÷ 3 ) )),
  (IntArray.full a n values )
  **  (Int64Array.seg b 0 i written )
  **  (Int64Array.undef_full (b + (i * sizeof(INT64))) 2 )
  **  (Int64Array.undef_seg b (i + 2 ) n )
|--
  “ (2 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((-10000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 10000)) /\ ((Znth j values 0) <> 0))) ”
  &&  “ (start = 3) ”
  &&  “ (0 <= start) ”
  &&  “ (start <= i) ”
  &&  “ ((i + 1 ) < n) ”
  &&  “ ((n % ( 2 ) ) = (start % ( 2 ) )) ”
  &&  “ (((i - start ) % ( 2 ) ) = 0) ”
  &&  “ (OutputPrefix ((@sublist Z) (0) (i) (values)) written ((10000 * start ) ÷ 3 ) ) ”
  &&  (((a + ((i + 1 ) * sizeof(INT)))) # Int  |-> (Znth (i + 1 ) values 0))
  **  (IntArray.missing_i a (i + 1 ) 0 n values )
  **  (Int64Array.seg b 0 i written )
  **  (Int64Array.undef_full (b + (i * sizeof(INT64))) 2 )
  **  (Int64Array.undef_seg b (i + 2 ) n )
.

Definition solver_partial_solve_wit_17 :=
forall (values: (@list Z)) (a: Z) (n: Z) (b: Z) (written: (@list Z)) (start: Z) (i: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((-10000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 10000)) /\ ((Znth j values 0) <> 0)))) (PreH5 : (start = 0)) (PreH6 : (0 <= start)) (PreH7 : (start <= i)) (PreH8 : ((i + 1 ) < n)) (PreH9 : ((n % ( 2 ) ) = (start % ( 2 ) ))) (PreH10 : (((i - start ) % ( 2 ) ) = 0)) (PreH11 : (OutputPrefix ((@sublist Z) (0) (i) (values)) written ((10000 * start ) ÷ 3 ) )),
  (IntArray.full a n values )
  **  (Int64Array.seg b 0 i written )
  **  (Int64Array.undef_full (b + (i * sizeof(INT64))) 2 )
  **  (Int64Array.undef_seg b (i + 2 ) n )
|--
  “ ((-10000) <= (Znth i values 0)) ”
  &&  “ ((Znth i values 0) <= 10000) ”
  &&  “ ((Znth i values 0) <> 0) ”
  &&  “ ((-10000) <= (Znth (i + 1 ) values 0)) ”
  &&  “ ((Znth (i + 1 ) values 0) <= 10000) ”
  &&  “ ((Znth (i + 1 ) values 0) <> 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((-10000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 10000)) /\ ((Znth j values 0) <> 0))) ”
  &&  “ (start = 0) ”
  &&  “ (0 <= start) ”
  &&  “ (start <= i) ”
  &&  “ ((i + 1 ) < n) ”
  &&  “ ((n % ( 2 ) ) = (start % ( 2 ) )) ”
  &&  “ (((i - start ) % ( 2 ) ) = 0) ”
  &&  “ (OutputPrefix ((@sublist Z) (0) (i) (values)) written ((10000 * start ) ÷ 3 ) ) ”
  &&  (Int64Array.undef_full (b + (i * sizeof(INT64))) 2 )
  **  (IntArray.full a n values )
  **  (Int64Array.seg b 0 i written )
  **  (Int64Array.undef_seg b (i + 2 ) n )
.

Definition solver_partial_solve_wit_18 :=
forall (values: (@list Z)) (a: Z) (n: Z) (b: Z) (written: (@list Z)) (start: Z) (i: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((-10000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 10000)) /\ ((Znth j values 0) <> 0)))) (PreH5 : (start = 3)) (PreH6 : (0 <= start)) (PreH7 : (start <= i)) (PreH8 : ((i + 1 ) < n)) (PreH9 : ((n % ( 2 ) ) = (start % ( 2 ) ))) (PreH10 : (((i - start ) % ( 2 ) ) = 0)) (PreH11 : (OutputPrefix ((@sublist Z) (0) (i) (values)) written ((10000 * start ) ÷ 3 ) )),
  (IntArray.full a n values )
  **  (Int64Array.seg b 0 i written )
  **  (Int64Array.undef_full (b + (i * sizeof(INT64))) 2 )
  **  (Int64Array.undef_seg b (i + 2 ) n )
|--
  “ ((-10000) <= (Znth i values 0)) ”
  &&  “ ((Znth i values 0) <= 10000) ”
  &&  “ ((Znth i values 0) <> 0) ”
  &&  “ ((-10000) <= (Znth (i + 1 ) values 0)) ”
  &&  “ ((Znth (i + 1 ) values 0) <= 10000) ”
  &&  “ ((Znth (i + 1 ) values 0) <> 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((-10000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 10000)) /\ ((Znth j values 0) <> 0))) ”
  &&  “ (start = 3) ”
  &&  “ (0 <= start) ”
  &&  “ (start <= i) ”
  &&  “ ((i + 1 ) < n) ”
  &&  “ ((n % ( 2 ) ) = (start % ( 2 ) )) ”
  &&  “ (((i - start ) % ( 2 ) ) = 0) ”
  &&  “ (OutputPrefix ((@sublist Z) (0) (i) (values)) written ((10000 * start ) ÷ 3 ) ) ”
  &&  (Int64Array.undef_full (b + (i * sizeof(INT64))) 2 )
  **  (IntArray.full a n values )
  **  (Int64Array.seg b 0 i written )
  **  (Int64Array.undef_seg b (i + 2 ) n )
.

Module Type VC_Correct.


Axiom proof_of_llabs_safety_wit_1 : llabs_safety_wit_1.
Axiom proof_of_llabs_safety_wit_2 : llabs_safety_wit_2.
Axiom proof_of_llabs_return_wit_1 : llabs_return_wit_1.
Axiom proof_of_llabs_return_wit_2 : llabs_return_wit_2.
Axiom proof_of_gcdll_safety_wit_1 : gcdll_safety_wit_1.
Axiom proof_of_gcdll_safety_wit_2 : gcdll_safety_wit_2.
Axiom proof_of_gcdll_safety_wit_3 : gcdll_safety_wit_3.
Axiom proof_of_gcdll_entail_wit_1 : gcdll_entail_wit_1.
Axiom proof_of_gcdll_entail_wit_2 : gcdll_entail_wit_2.
Axiom proof_of_gcdll_return_wit_1 : gcdll_return_wit_1.
Axiom proof_of_pair_fill_safety_wit_1 : pair_fill_safety_wit_1.
Axiom proof_of_pair_fill_safety_wit_2 : pair_fill_safety_wit_2.
Axiom proof_of_pair_fill_safety_wit_3 : pair_fill_safety_wit_3.
Axiom proof_of_pair_fill_safety_wit_4 : pair_fill_safety_wit_4.
Axiom proof_of_pair_fill_safety_wit_5 : pair_fill_safety_wit_5.
Axiom proof_of_pair_fill_return_wit_1 : pair_fill_return_wit_1.
Axiom proof_of_pair_fill_partial_solve_wit_1 : pair_fill_partial_solve_wit_1.
Axiom proof_of_pair_fill_partial_solve_wit_2 : pair_fill_partial_solve_wit_2.
Axiom proof_of_pair_fill_partial_solve_wit_3_pure : pair_fill_partial_solve_wit_3_pure.
Axiom proof_of_pair_fill_partial_solve_wit_3 : pair_fill_partial_solve_wit_3.
Axiom proof_of_pair_fill_partial_solve_wit_4 : pair_fill_partial_solve_wit_4.
Axiom proof_of_pair_fill_partial_solve_wit_5 : pair_fill_partial_solve_wit_5.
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
Axiom proof_of_solver_entail_wit_1 : solver_entail_wit_1.
Axiom proof_of_solver_entail_wit_2 : solver_entail_wit_2.
Axiom proof_of_solver_entail_wit_3_1 : solver_entail_wit_3_1.
Axiom proof_of_solver_entail_wit_3_2 : solver_entail_wit_3_2.
Axiom proof_of_solver_entail_wit_3_3 : solver_entail_wit_3_3.
Axiom proof_of_solver_entail_wit_3_4 : solver_entail_wit_3_4.
Axiom proof_of_solver_entail_wit_4_1 : solver_entail_wit_4_1.
Axiom proof_of_solver_entail_wit_4_2 : solver_entail_wit_4_2.
Axiom proof_of_solver_entail_wit_5_1 : solver_entail_wit_5_1.
Axiom proof_of_solver_entail_wit_5_2 : solver_entail_wit_5_2.
Axiom proof_of_solver_entail_wit_6_1 : solver_entail_wit_6_1.
Axiom proof_of_solver_entail_wit_6_2 : solver_entail_wit_6_2.
Axiom proof_of_solver_return_wit_1 : solver_return_wit_1.
Axiom proof_of_solver_return_wit_2 : solver_return_wit_2.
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

End VC_Correct.
